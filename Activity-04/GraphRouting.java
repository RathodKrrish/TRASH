import java.io.*;
import java.util.*;

/** Graph traversal and routing benchmarks. Run: java GraphRouting [optional DIMACS .gr file] */
public class GraphRouting {
    static final long INF = Long.MAX_VALUE / 4;

    /** Compressed sparse row graph: edges of u are head[u] .. head[u+1]-1. */
    static final class Graph {
        final int n, m; final int[] head, to, w;
        Graph(int n, int m, int[] from, int[] dst, int[] weight) {
            this.n = n; this.m = m; head = new int[n + 1]; to = new int[m]; w = new int[m];
            for (int i = 0; i < m; i++) head[from[i] + 1]++;
            for (int i = 0; i < n; i++) head[i + 1] += head[i];
            int[] next = head.clone();
            for (int i = 0; i < m; i++) { int p = next[from[i]]++; to[p] = dst[i]; w[p] = weight[i]; }
        }
        Graph reverse() {
            int[] f = new int[m], t = new int[m], c = new int[m];
            for (int u = 0; u < n; u++)
                for (int e = head[u]; e < head[u + 1]; e++) { f[e] = to[e]; t[e] = u; c[e] = w[e]; }
            return new Graph(n, m, f, t, c);
        }
    }

    /** Primitive binary min-heap: avoids allocating one object per entry. */
    static final class Heap {
        long[] key = new long[16]; int[] val = new int[16]; int size; long topKey;
        void push(long k, int v) {
            if (size == key.length) { key = Arrays.copyOf(key, size * 2); val = Arrays.copyOf(val, size * 2); }
            int i = size++;
            while (i > 0) {
                int p = (i - 1) >>> 1;
                if (key[p] <= k) break;
                key[i] = key[p]; val[i] = val[p]; i = p;
            }
            key[i] = k; val[i] = v;
        }
        int pop() {
            int top = val[0]; topKey = key[0];
            long k = key[--size]; int v = val[size], i = 0;
            while (2 * i + 1 < size) {
                int c = 2 * i + 1;
                if (c + 1 < size && key[c + 1] < key[c]) c++;
                if (key[c] >= k) break;
                key[i] = key[c]; val[i] = val[c]; i = c;
            }
            key[i] = k; val[i] = v;
            return top;
        }
    }

    // ---------- Traversals: O(V + E) time, O(V) space ----------
    static int bfs(Graph g, int s) {
        boolean[] seen = new boolean[g.n]; int[] queue = new int[g.n];
        int front = 0, back = 0; queue[back++] = s; seen[s] = true;
        while (front < back) {
            int u = queue[front++];
            for (int e = g.head[u]; e < g.head[u + 1]; e++)
                if (!seen[g.to[e]]) { seen[g.to[e]] = true; queue[back++] = g.to[e]; }
        }
        return back;
    }

    /** Iterative, so large graphs cannot overflow the call stack. */
    static int dfs(Graph g, int s) {
        boolean[] seen = new boolean[g.n]; int[] stack = new int[g.n], next = g.head.clone();
        int top = 0, count = 1; stack[0] = s; seen[s] = true;
        while (top >= 0) {
            int u = stack[top];
            if (next[u] == g.head[u + 1]) { top--; continue; }
            int v = g.to[next[u]++];
            if (!seen[v]) { seen[v] = true; stack[++top] = v; count++; }
        }
        return count;
    }

    // ---------- Shortest paths ----------
    /** Baseline: linear scan for the minimum. O(V^2 + E). */
    static long[] dijkstraArray(Graph g, int s) {
        long[] d = new long[g.n]; Arrays.fill(d, INF); d[s] = 0;
        boolean[] done = new boolean[g.n];
        for (int it = 0; it < g.n; it++) {
            int u = -1;
            for (int i = 0; i < g.n; i++) if (!done[i] && (u < 0 || d[i] < d[u])) u = i;
            if (d[u] == INF) break;
            done[u] = true;
            for (int e = g.head[u]; e < g.head[u + 1]; e++) d[g.to[e]] = Math.min(d[g.to[e]], d[u] + g.w[e]);
        }
        return d;
    }

    /** java.util.PriorityQueue version. O((V + E) log V). */
    static long[] dijkstraPQ(Graph g, int s) {
        long[] d = new long[g.n]; Arrays.fill(d, INF); d[s] = 0;
        PriorityQueue<long[]> q = new PriorityQueue<>((a, b) -> Long.compare(a[0], b[0]));
        q.add(new long[]{0, s});
        while (!q.isEmpty()) {
            long[] top = q.poll(); int u = (int) top[1];
            if (top[0] > d[u]) continue;
            for (int e = g.head[u]; e < g.head[u + 1]; e++) {
                long nd = d[u] + g.w[e]; int v = g.to[e];
                if (nd < d[v]) { d[v] = nd; q.add(new long[]{nd, v}); }
            }
        }
        return d;
    }

    /** Tuned version with the primitive heap. O((V + E) log V). */
    static long[] dijkstraHeap(Graph g, int s) {
        long[] d = new long[g.n]; Arrays.fill(d, INF); d[s] = 0;
        Heap q = new Heap(); q.push(0, s);
        while (q.size > 0) {
            int u = q.pop();
            if (q.topKey > d[u]) continue;   // stale entry
            for (int e = g.head[u]; e < g.head[u + 1]; e++) {
                long nd = d[u] + g.w[e]; int v = g.to[e];
                if (nd < d[v]) { d[v] = nd; q.push(nd, v); }
            }
        }
        return d;
    }

    static int settled;   // vertices expanded by the last point-to-point query

    /** A* on a grid; side = 0 disables the heuristic (early-exit Dijkstra). */
    static long aStar(Graph g, int s, int t, int side) {
        long[] d = new long[g.n]; Arrays.fill(d, INF); d[s] = 0; settled = 0;
        Heap q = new Heap(); q.push(h(s, t, side), s);
        while (q.size > 0) {
            int u = q.pop();
            if (q.topKey > d[u] + h(u, t, side)) continue;
            settled++;
            if (u == t) return d[t];
            for (int e = g.head[u]; e < g.head[u + 1]; e++) {
                long nd = d[u] + g.w[e]; int v = g.to[e];
                if (nd < d[v]) { d[v] = nd; q.push(nd + h(v, t, side), v); }
            }
        }
        return INF;
    }
    /** Manhattan distance times the minimum edge weight (10): never overestimates. */
    static long h(int u, int t, int side) {
        return side == 0 ? 0 : 10L * (Math.abs(u / side - t / side) + Math.abs(u % side - t % side));
    }

    static long bidirectional(Graph g, Graph rev, int s, int t) {
        settled = 0;
        if (s == t) return 0;
        Graph[] graph = {g, rev}; long[][] d = new long[2][g.n]; Heap[] q = {new Heap(), new Heap()};
        Arrays.fill(d[0], INF); Arrays.fill(d[1], INF);
        d[0][s] = 0; d[1][t] = 0; q[0].push(0, s); q[1].push(0, t);
        long best = INF;
        while (q[0].size > 0 && q[1].size > 0 && q[0].key[0] + q[1].key[0] < best) {
            int side = q[0].key[0] <= q[1].key[0] ? 0 : 1;
            int u = q[side].pop();
            if (q[side].topKey > d[side][u]) continue;
            settled++;
            Graph x = graph[side];
            for (int e = x.head[u]; e < x.head[u + 1]; e++) {
                int v = x.to[e]; long nd = d[side][u] + x.w[e];
                if (nd < d[side][v]) { d[side][v] = nd; q[side].push(nd, v); }
                if (d[1 - side][v] < INF) best = Math.min(best, nd + d[1 - side][v]);
            }
        }
        return best;
    }

    // ---------- Data ----------
    static Graph grid(int side, long seed) {
        Random r = new Random(seed); int n = side * side, max = 4 * side * (side - 1), m = 0;
        int[] f = new int[max], t = new int[max], w = new int[max];
        for (int u = 0; u < n; u++) {
            int[] nb = {u % side + 1 < side ? u + 1 : -1, u + side < n ? u + side : -1};
            for (int v : nb) {
                if (v < 0) continue;
                int c = 10 + r.nextInt(11);
                f[m] = u; t[m] = v; w[m++] = c;
                f[m] = v; t[m] = u; w[m++] = c;
            }
        }
        return new Graph(n, m, f, t, w);
    }

    static Graph dimacs(String path) throws IOException {
        try (BufferedReader in = new BufferedReader(new FileReader(path))) {
            int n = 0, m = 0, i = 0; int[] f = null, t = null, w = null; String line;
            while ((line = in.readLine()) != null) {
                String[] p = line.trim().split("\\s+");
                if (p[0].equals("p")) { n = Integer.parseInt(p[2]); m = Integer.parseInt(p[3]);
                    f = new int[m]; t = new int[m]; w = new int[m]; }
                else if (p[0].equals("a")) { f[i] = Integer.parseInt(p[1]) - 1;
                    t[i] = Integer.parseInt(p[2]) - 1; w[i++] = Integer.parseInt(p[3]); }
            }
            return new Graph(n, i, f, t, w);
        }
    }

    // ---------- Validation and benchmarking ----------
    static int checks;
    static void check(boolean ok, String what) {
        if (!ok) throw new AssertionError("FAILED: " + what);
        checks++;
    }

    static void knownAnswerTest() {
        // 0->1(4), 0->2(1), 2->1(2), 1->3(1), 2->3(5); shortest: 0, 3, 1, 4
        Graph g = new Graph(4, 5, new int[]{0,0,2,1,2}, new int[]{1,2,1,3,3}, new int[]{4,1,2,1,5});
        long[] expect = {0, 3, 1, 4};
        check(Arrays.equals(dijkstraArray(g, 0), expect), "array");
        check(Arrays.equals(dijkstraPQ(g, 0), expect), "pq");
        check(Arrays.equals(dijkstraHeap(g, 0), expect), "heap");
        check(aStar(g, 0, 3, 0) == 4, "early exit");
        check(bidirectional(g, g.reverse(), 0, 3) == 4, "bidirectional");
        check(bfs(g, 0) == 4 && dfs(g, 0) == 4, "traversal");
    }

    static long sink;     // keeps the JIT from removing benchmarked work
    static PrintWriter csv;
    interface Task { long run(); }

    static void bench(String data, String name, Graph g, int queries, Task task) {
        for (int i = 0; i < 5; i++) sink += task.run();            // JIT warm-up
        for (int trial = 1; trial <= 10; trial++) {
            settled = 0;
            long start = System.nanoTime();
            sink += task.run();
            double ms = (System.nanoTime() - start) / 1e6 / queries;
            csv.printf(Locale.ROOT, "%s,%s,%d,%d,%d,%.4f%n", data, name, g.n, g.m, trial, ms);
        }
    }

    static void run(String data, Graph g, int side) {
        Graph rev = g.reverse();
        long[] base = dijkstraHeap(g, 0);
        check(Arrays.equals(base, dijkstraPQ(g, 0)), data + " pq = heap");
        boolean small = g.n <= 40_000;
        if (small) check(Arrays.equals(base, dijkstraArray(g, 0)), data + " array = heap");

        Random r = new Random(7); int k = 5; int[][] pairs = new int[k][2];
        long[] want = new long[k]; long[] visited = new long[3];
        for (int i = 0; i < k; i++) {
            pairs[i] = new int[]{r.nextInt(g.n), r.nextInt(g.n)};
            int s = pairs[i][0], t = pairs[i][1];
            want[i] = dijkstraHeap(g, s)[t];
            check(aStar(g, s, t, 0) == want[i], data + " early exit"); visited[0] += settled;
            check(bidirectional(g, rev, s, t) == want[i], data + " bidirectional"); visited[1] += settled;
            if (side > 0) { check(aStar(g, s, t, side) == want[i], data + " A*"); visited[2] += settled; }
        }
        System.out.printf("%s: V=%d E=%d | avg vertices expanded: early-exit %d, bidirectional %d%s%n",
            data, g.n, g.m, visited[0] / k, visited[1] / k, side > 0 ? ", A* " + visited[2] / k : "");

        bench(data, "BFS", g, 1, () -> bfs(g, 0));
        bench(data, "DFS", g, 1, () -> dfs(g, 0));
        if (small) bench(data, "Dijkstra-Array", g, 1, () -> dijkstraArray(g, 0)[g.n - 1]);
        bench(data, "Dijkstra-PriorityQueue", g, 1, () -> dijkstraPQ(g, 0)[g.n - 1]);
        bench(data, "Dijkstra-PrimitiveHeap", g, 1, () -> dijkstraHeap(g, 0)[g.n - 1]);
        bench(data, "P2P-EarlyExit", g, k, () -> { long x = 0; for (int[] p : pairs) x += aStar(g, p[0], p[1], 0); return x; });
        bench(data, "P2P-Bidirectional", g, k, () -> { long x = 0; for (int[] p : pairs) x += bidirectional(g, rev, p[0], p[1]); return x; });
        if (side > 0) bench(data, "P2P-AStar", g, k, () -> { long x = 0; for (int[] p : pairs) x += aStar(g, p[0], p[1], side); return x; });
    }

    public static void main(String[] args) throws IOException {
        knownAnswerTest();
        try (PrintWriter out = new PrintWriter("benchmark_raw.csv")) {
            csv = out;
            csv.println("dataset,algorithm,vertices,edges,trial,time_ms");
            if (args.length > 0) run("dimacs", dimacs(args[0]), 0);
            else for (int side : new int[]{100, 200, 400, 800}) run("grid-" + side, grid(side, 42), side);
        }
        // Small graph exported for an independent check with NetworkX
        Graph g = grid(30, 99); long[] d = dijkstraHeap(g, 0);
        try (PrintWriter e = new PrintWriter("check_edges.csv"); PrintWriter o = new PrintWriter("check_dist.csv")) {
            for (int u = 0; u < g.n; u++) {
                for (int i = g.head[u]; i < g.head[u + 1]; i++) e.println(u + "," + g.to[i] + "," + g.w[i]);
                o.println(u + "," + d[u]);
            }
        }
        System.out.println("All " + checks + " validation checks passed.");
    }
}
