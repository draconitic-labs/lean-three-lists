# Three colours per list

Give every vertex of a planar bipartite graph a list of at least three colours. Even if no two lists are alike, one can choose a colour from each so that adjacent vertices get different colours.

[ThreeLists.three_choosable](ThreeLists.lean) proves [Erdős problem 630](https://www.erdosproblems.com/630) in Lean 4. The mathematical result is due to Noga Alon and Michael Tarsi, [*Colorings and orientations of graphs*, Corollary 3.4, p. 131](https://kostochk.web.illinois.edu/math581/Alon-Tarsi92.pdf#page=7) (1992).

## Check the proof

With [Elan](https://github.com/leanprover/elan) installed, run these commands from a fresh checkout.

```sh
lake exe cache get
lake build ThreeLists
lake env lean ThreeLists.lean
```

The last command prints the axiom dependencies of the theorem. [lean-toolchain](lean-toolchain) selects Lean 4.36.0. [lake-manifest.json](lake-manifest.json) pins Mathlib and its dependencies.

## How the graph is represented

The vertices have type `V`. A function `side` assigns each vertex to the black or white part. Each edge occurs once in `G`, with the black endpoint first. This represents a simple bipartite graph. Parallel edges impose the same colouring constraint as a single edge. Isolated vertices still receive colours. The palette `C` and vertex set can both be infinite. A list is a finite set, so its cardinality counts distinct colours.

`Planar` uses genus zero on every finite edge subgraph. A rotation at each black vertex and each white vertex gives two permutations of the edges. Following a face through one black and one white turn gives their product. Its orbits count the faces. The Euler characteristic is two per component with edges, each drawn on a separate sphere. This is the permutation description of a planar bipartite map, also called a planar hypermap. See Cori and Machì, [*Flows on hypermaps*, §2, formula (1) and Definition 2](https://doi.org/10.1017/S0017089500006996).

An ordinary plane drawing gives these rotations by restricting to the finite edges in question and reading the cyclic orders around their endpoints. In the reverse direction for a finite graph, thicken each vertex to a disc and each edge to an untwisted strip in the given cyclic orders. Cap the boundary circuits with discs. The Euler identity says that each resulting connected orientable surface is a sphere. This correspondence explains the definition. The Lean development works directly with rotations.

## Proof

1. **Count edges.** Delete a black leaf if one exists. Otherwise a fixed point of the face permutation would force two edges to share both endpoints, making the black turn fix an edge. Each face therefore uses at least two edges in the permutation representation. The Euler identity now gives at most twice as many edges as incident vertices.
2. **Orient the graph.** Give every vertex two slots. Each edge can occupy any slot at either endpoint. The bound for every edge subset is Hall's condition, so the edges can take distinct slots. Orient each edge away from the vertex whose slot it takes.
3. **Assign a colour.** Among vertices offering that colour, choose an independent set that every omitted vertex in that group can reach in one outgoing step. Such a set is called a kernel. To find it, let A(X) consist of the eligible vertices with no outgoing neighbour in X. Applying A twice gives a monotone map. Use a fixed point X on the black side and A(X) on the white side. Each uncoloured vertex losing this colour loses at least one outgoing neighbour, so induction preserves the strict inequality between list size and remaining outdegree.
4. **Pass to all vertices.** Rado's selection lemma gives a global choice agreeing on each finite set with a colouring of some larger finite induced subgraph. Apply this to each pair of adjacent vertices.
