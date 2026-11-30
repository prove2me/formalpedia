-- Prove2me | Definitions.hex_e6.hex_54.Def_SPGT_Core
-- name    : SPGT_Core
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:31:41.421497+00:00
-- url     : https://prove2.me/theorems/e654b0e2-eaaf-5174-acc8-52fe4ad3a3d9
-- title:
--   Strong perfect graph theorem: shared vocabulary (M-joins, star cutsets, even pairs, prisms, double diamonds, odd wheels, K4 appearances, classes F1–F7)
-- statement:
--   Shared vocabulary for the Strong Perfect Graph Theorem, following Chudnovsky–Robertson–Seymour–Thomas (CRST, *The strong perfect graph theorem*, Ann. of Math. 164 (2006)) and Chudnovsky–Seymour, *Even pairs in Berge graphs* (JCTB 2009). All graphs are finite and simple; paths and holes are induced, as in the platform definitions `IsInducedPath` and `IsHole`; $\overline G$ is the complement.
--
--   1. **M-join** (CRST arXiv version p. 2): disjoint nonempty sets $A,B$ such that every vertex of $A$ has a neighbour and a nonneighbour in $B$ and vice versa, every vertex outside $A\cup B$ is complete or anticomplete to $A$ and to $B$, and the four classes (complete/anticomplete to $A$ × complete/anticomplete to $B$) are all nonempty. This is the proper homogeneous pair of CRST p. 53 read with the outside classes taken in $V(G)\setminus(A\cup B)$.
--   2. **Star cutset**: a set $C$ containing a vertex adjacent to all other members of $C$, such that $V(G)\setminus C$ is not connected.
--   3. **Even pair**: distinct nonadjacent $x,y$ such that every induced path between them has even length. **Dominant pair**: distinct nonadjacent $x,y$ such that every other vertex is adjacent to $x$ or $y$.
--   4. **Prism** (CRST p. 69): three vertex-disjoint induced paths $P_1,P_2,P_3$, each of length $\ge 1$, with ends $a_i,b_i$, such that the only edges between $P_i$ and $P_j$ are $a_ia_j$ and $b_ib_j$. It is **long** if some $P_i$ has length $\ge 2$, **even** if all lengths are even, and a **long odd prism** if it is long and all lengths are odd.
--   5. **Double diamond** (CRST p. 69): eight vertices $a_1,\dots,a_4,b_1,\dots,b_4$; all pairs $a_ia_j$ adjacent except $a_3a_4$, all pairs $b_ib_j$ adjacent except $b_3b_4$, and $a_ib_j$ adjacent iff $i=j$.
--   6. **Odd wheel** (CRST §16): a hole $C$ of length $\ge 6$ and a nonempty anticonnected set $Y$ disjoint from $C$, such that $C$ has two disjoint $Y$-complete edges and some $Y$-segment of $C$ (a maximal subpath all of whose vertices are $Y$-complete) has odd length.
--   7. **Appearances of $K_4$** (CRST §5): a subdivision $H$ of $K_4$ is given by four branch vertices and six internally disjoint tracks; $K_4$ *appears* in $G$ if $L(H)$ is an induced subgraph of $G$ for a bipartite such $H$; the appearance is *degenerate* if some 4-cycle of $H$ contains the four branch vertices.
--   8. The classes $F_1,\dots,F_7$ of CRST p. 58: $F_1$ = Berge with every appearance of $K_4$ degenerate; $F_2$ = $G,\overline G\in F_1$ and no induced $L(K_{3,3})$; $F_3$ = Berge with no appearance of $K_4$ in $G$ or $\overline G$; $F_4$ = $F_3$ without even prisms; $F_5$ = $F_3$ without long prisms in $G$ or $\overline G$; $F_6$ = $F_5$ without double diamonds; $F_7$ = $F_6$ without odd wheels in $G$ or $\overline G$.
--
--   **Formalization Note.** Paths, holes and tracks are lists; cyclic positions on a hole are read modulo its length (`cyc`). Line graphs use Mathlib's `SimpleGraph.lineGraph` and induced embeddings `↪g`.
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51–229, pp. 52–58, 69, 72–75, 165; arXiv math/0212070 p. 2 (M-join); Chudnovsky–Seymour, Even pairs in Berge graphs, JCTB 99 (2009), Section 1

import Mathlib
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_03.hex_82.Def_StrongPerfectGraph_Main_AdmitsBalancedSkewPartition
import Definitions.hex_1f.hex_d6.Def_StrongPerfectGraph_Main_IsProperHomogeneousPair

namespace SPGT

open StrongPerfectGraph.Main

variable {V : Type*}

/-- An M-join (the homogeneous-pair decomposition of CRST, arXiv math/0212070 p. 2):
disjoint nonempty `A, B`, every vertex of `A` has a neighbour and a nonneighbour in `B` and
vice versa, every other vertex is complete or anticomplete to `A` and to `B`, and all four
outside classes are nonempty. -/
def IsMJoin (G : SimpleGraph V) : Prop :=
  ∃ A B : Set V, A.Nonempty ∧ B.Nonempty ∧ Disjoint A B ∧
    (∀ a ∈ A, (∃ b ∈ B, G.Adj a b) ∧ ∃ b ∈ B, ¬ G.Adj a b) ∧
    (∀ b ∈ B, (∃ a ∈ A, G.Adj b a) ∧ ∃ a ∈ A, ¬ G.Adj b a) ∧
    (∀ v, v ∉ A → v ∉ B →
      (IsCompleteTo G v A ∨ IsAnticompleteTo G v A) ∧
      (IsCompleteTo G v B ∨ IsAnticompleteTo G v B)) ∧
    (∃ v, v ∉ A ∧ v ∉ B ∧ IsCompleteTo G v A ∧ IsCompleteTo G v B) ∧
    (∃ v, v ∉ A ∧ v ∉ B ∧ IsCompleteTo G v A ∧ IsAnticompleteTo G v B) ∧
    (∃ v, v ∉ A ∧ v ∉ B ∧ IsAnticompleteTo G v A ∧ IsCompleteTo G v B) ∧
    (∃ v, v ∉ A ∧ v ∉ B ∧ IsAnticompleteTo G v A ∧ IsAnticompleteTo G v B)

/-- A star cutset: a set `C` with a vertex adjacent to all other members of `C`, such that
`V(G) \ C` is not connected (in particular nonempty). -/
def IsStarCutset (G : SimpleGraph V) (C : Set V) : Prop :=
  (∃ c ∈ C, ∀ x ∈ C, x ≠ c → G.Adj c x) ∧ ¬ IsConnectedSet G Cᶜ

/-- `G` admits a star cutset. -/
def AdmitsStarCutset (G : SimpleGraph V) : Prop :=
  ∃ C : Set V, IsStarCutset G C

/-- An even pair: distinct nonadjacent `x, y` such that every induced path between them has
even length. -/
def IsEvenPair (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G.Adj x y ∧
    ∀ p : List V, IsInducedPath G p → p.head? = some x → p.getLast? = some y →
      Even (p.length - 1)

/-- A dominant pair: distinct nonadjacent `x, y` such that every other vertex is adjacent to
at least one of them. -/
def IsDominantPair (G : SimpleGraph V) (x y : V) : Prop :=
  x ≠ y ∧ ¬ G.Adj x y ∧ ∀ v, v ≠ x → v ≠ y → G.Adj v x ∨ G.Adj v y

/-- Three induced paths `P 0, P 1, P 2` (each with at least one edge) form a prism: they are
pairwise vertex-disjoint and the only edges between `P i` and `P j` (`i ≠ j`) are the edge
between their first vertices and the edge between their last vertices. -/
def IsPrism (G : SimpleGraph V) (P : Fin 3 → List V) : Prop :=
  (∀ i, IsInducedPath G (P i) ∧ 2 ≤ (P i).length) ∧
  (∀ i j, i ≠ j → ∀ x ∈ P i, x ∉ P j) ∧
  (∀ i j, i ≠ j → ∀ x ∈ P i, ∀ y ∈ P j,
    (G.Adj x y ↔
      ((P i).head? = some x ∧ (P j).head? = some y) ∨
      ((P i).getLast? = some x ∧ (P j).getLast? = some y)))

/-- A long prism: some path of the prism has length (number of edges) at least two. -/
def IsLongPrism (G : SimpleGraph V) (P : Fin 3 → List V) : Prop :=
  IsPrism G P ∧ ∃ i, 3 ≤ (P i).length

/-- An even prism: all three paths have even length. -/
def IsEvenPrism (G : SimpleGraph V) (P : Fin 3 → List V) : Prop :=
  IsPrism G P ∧ ∀ i, Even ((P i).length - 1)

def ContainsLongPrism (G : SimpleGraph V) : Prop := ∃ P, IsLongPrism G P

def ContainsEvenPrism (G : SimpleGraph V) : Prop := ∃ P, IsEvenPrism G P

/-- A long odd prism: a long prism all of whose paths have odd length. -/
def ContainsLongOddPrism (G : SimpleGraph V) : Prop :=
  ∃ P, IsLongPrism G P ∧ ∀ i, Odd ((P i).length - 1)

/-- `G` itself is an even prism on exactly nine vertices (every vertex lies on the prism). -/
def IsNineVertexEvenPrism [Fintype V] (G : SimpleGraph V) : Prop :=
  Fintype.card V = 9 ∧ ∃ P, IsEvenPrism G P ∧ ∀ v, ∃ i, v ∈ P i

/-- Adjacency of the double diamond on `Fin 4 ⊕ Fin 4` (`a i = inl i`, `b i = inr i`):
two `a`'s are adjacent except `a 2, a 3`; two `b`'s are adjacent except `b 2, b 3`;
`a i` is adjacent to `b j` iff `i = j`. -/
def DDAdj : Fin 4 ⊕ Fin 4 → Fin 4 ⊕ Fin 4 → Prop
  | Sum.inl i, Sum.inl j => i ≠ j ∧ ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)
  | Sum.inr i, Sum.inr j => i ≠ j ∧ ¬ (i = 2 ∧ j = 3) ∧ ¬ (i = 3 ∧ j = 2)
  | Sum.inl i, Sum.inr j => i = j
  | Sum.inr i, Sum.inl j => i = j

/-- `G` contains a double diamond as an induced subgraph. -/
def ContainsDoubleDiamond (G : SimpleGraph V) : Prop :=
  ∃ f : Fin 4 ⊕ Fin 4 → V, Function.Injective f ∧ ∀ x y, G.Adj (f x) (f y) ↔ DDAdj x y

/-- The vertex `cl[(i + t) mod |cl|]` of a cyclically listed hole. -/
def cyc (cl : List V) (i t : ℕ) : Option V := cl[(i + t) % cl.length]?

/-- An odd wheel `(C, Y)` (CRST §16): `C` is a hole of length at least six, `Y` a nonempty
anticonnected set disjoint from `C`, there are two disjoint `Y`-complete edges of `C`, and some
`Y`-segment of `C` (a maximal subpath all of whose vertices are `Y`-complete) has odd length.
The segment is `cl[i], …, cl[i+k]` (indices mod `|C|`, `k` odd, `k + 2 ≤ |C|`) and its two
neighbours `cl[i-1] = cl[i+|C|-1]` and `cl[i+k+1]` on `C` are not `Y`-complete. -/
def IsOddWheel (G : SimpleGraph V) (cl : List V) (Y : Set V) : Prop :=
  IsHole G cl ∧ 6 ≤ cl.length ∧ Y.Nonempty ∧ IsConnectedSet Gᶜ Y ∧ (∀ v ∈ cl, v ∉ Y) ∧
  (∃ i j : ℕ, i < cl.length ∧ j < cl.length ∧
    i ≠ j ∧ (i + 1) % cl.length ≠ j ∧ i ≠ (j + 1) % cl.length ∧
    (i + 1) % cl.length ≠ (j + 1) % cl.length ∧
    (∀ t, t ≤ 1 → ∀ v, cyc cl i t = some v → IsCompleteTo G v Y) ∧
    (∀ t, t ≤ 1 → ∀ v, cyc cl j t = some v → IsCompleteTo G v Y)) ∧
  (∃ i k : ℕ, i < cl.length ∧ Odd k ∧ k + 2 ≤ cl.length ∧
    (∀ t, t ≤ k → ∀ v, cyc cl i t = some v → IsCompleteTo G v Y) ∧
    (∀ v, cyc cl i (cl.length - 1) = some v → ¬ IsCompleteTo G v Y) ∧
    (∀ v, cyc cl i (k + 1) = some v → ¬ IsCompleteTo G v Y))

def ContainsOddWheel (G : SimpleGraph V) : Prop := ∃ cl Y, IsOddWheel G cl Y

/-- `H` (on `W`) is a subdivision of `K₄` with branch vertices `br 0, …, br 3`: for `i < j`
the track `R i j` is a duplicate-free list from `br i` to `br j` with at least one edge; the
tracks cover `W`, pairwise share only branch vertices, contain no branch vertex other than
their ends, and the edges of `H` are exactly the consecutive pairs of the tracks. -/
def IsK4Subdivision {W : Type*} (H : SimpleGraph W) (br : Fin 4 → W)
    (R : Fin 4 → Fin 4 → List W) : Prop :=
  Function.Injective br ∧
  (∀ i j, i < j → 2 ≤ (R i j).length ∧ (R i j).Nodup ∧
    (R i j).head? = some (br i) ∧ (R i j).getLast? = some (br j)) ∧
  (∀ w, ∃ i j, i < j ∧ w ∈ R i j) ∧
  (∀ i j, i < j → ∀ k, br k ∈ R i j → k = i ∨ k = j) ∧
  (∀ i j k l, i < j → k < l → (i, j) ≠ (k, l) → ∀ w, w ∈ R i j → w ∈ R k l →
    ∃ m, w = br m) ∧
  (∀ u v, H.Adj u v ↔ ∃ i j, i < j ∧ ∃ t, t + 1 < (R i j).length ∧
    (((R i j)[t]? = some u ∧ (R i j)[t + 1]? = some v) ∨
     ((R i j)[t]? = some v ∧ (R i j)[t + 1]? = some u)))

/-- The appearance `L(H)` is degenerate: some 4-cycle of `H` contains all four branch
vertices. -/
def IsDegenerateK4 {W : Type*} (H : SimpleGraph W) (br : Fin 4 → W) : Prop :=
  ∃ σ : Equiv.Perm (Fin 4), ∀ k : Fin 4, H.Adj (br (σ k)) (br (σ (k + 1)))

/-- `K₄` appears in `G`: `L(H)` is an induced subgraph of `G` for some bipartite subdivision
`H` of `K₄`. -/
def AppearsK4 (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (br : Fin 4 → Fin n) (R : Fin 4 → Fin 4 → List (Fin n)),
    IsK4Subdivision H br R ∧ H.IsBipartite ∧ Nonempty (H.lineGraph ↪g G)

/-- `K₄` has a nondegenerate appearance in `G`. -/
def AppearsK4Nondegenerate (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (br : Fin 4 → Fin n) (R : Fin 4 → Fin 4 → List (Fin n)),
    IsK4Subdivision H br R ∧ H.IsBipartite ∧ ¬ IsDegenerateK4 H br ∧
      Nonempty (H.lineGraph ↪g G)

/-- `K_{3,3}`. -/
abbrev K33 : SimpleGraph (Fin 3 ⊕ Fin 3) := completeBipartiteGraph (Fin 3) (Fin 3)

/-- `L(K_{3,3})` is an induced subgraph of `G`. -/
def ContainsLK33 (G : SimpleGraph V) : Prop := Nonempty (K33.lineGraph ↪g G)

/-- `G` is isomorphic to `L(K_{3,3})`. -/
def IsLK33 (G : SimpleGraph V) : Prop := Nonempty (G ≃g K33.lineGraph)

/-- `G` is (isomorphic to) the line graph of a bipartite graph. -/
def IsLineGraphOfBipartite (G : SimpleGraph V) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)), H.IsBipartite ∧ Nonempty (G ≃g H.lineGraph)

/-- `F₁` (CRST p. 58): `G` is Berge and every appearance of `K₄` in `G` is degenerate. -/
def F1 (G : SimpleGraph V) : Prop := IsBerge G ∧ ¬ AppearsK4Nondegenerate G

/-- `F₂`: `G, Ḡ ∈ F₁` and `L(K_{3,3})` is not an induced subgraph of `G`. -/
def F2 (G : SimpleGraph V) : Prop := F1 G ∧ F1 Gᶜ ∧ ¬ ContainsLK33 G

/-- `F₃`: `G` is Berge and `K₄` appears in neither `G` nor `Ḡ`. -/
def F3 (G : SimpleGraph V) : Prop := IsBerge G ∧ ¬ AppearsK4 G ∧ ¬ AppearsK4 Gᶜ

/-- `F₄`: `G ∈ F₃` and `G` contains no even prism. -/
def F4 (G : SimpleGraph V) : Prop := F3 G ∧ ¬ ContainsEvenPrism G

/-- `F₅`: `G ∈ F₃` and neither `G` nor `Ḡ` contains a long prism. -/
def F5 (G : SimpleGraph V) : Prop := F3 G ∧ ¬ ContainsLongPrism G ∧ ¬ ContainsLongPrism Gᶜ

/-- `F₆`: `G ∈ F₅` and `G` contains no double diamond. -/
def F6 (G : SimpleGraph V) : Prop := F5 G ∧ ¬ ContainsDoubleDiamond G

/-- `F₇`: `G ∈ F₆` and neither `G` nor `Ḡ` contains an odd wheel. -/
def F7 (G : SimpleGraph V) : Prop := F6 G ∧ ¬ ContainsOddWheel G ∧ ¬ ContainsOddWheel Gᶜ

end SPGT


