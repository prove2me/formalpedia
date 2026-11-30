-- Prove2me | Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
-- name    : SPGT_LineGraph
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T09:45:59.394171+00:00
-- url     : https://prove2.me/theorems/e3f0d002-ace5-59e2-b561-743fce066c83
-- title:
--   Appearances, enlargements and strip systems (CRST §§5–8)
-- statement:
--   This file sets up the language of **appearances** and **strip systems** used in Sections 5–8 of Chudnovsky–Robertson–Seymour–Thomas, *The strong perfect graph theorem*.
--
--   Let $J$ be a graph and $G$ a graph. Recall that $J$ is **3-connected** if it has at least four vertices and stays connected after deleting any at most two vertices. An **appearance** of $J$ in $G$ is an induced subgraph $L(H)$ of $G$, where $H$ is a bipartite subdivision of $J$. We describe it inside $G$: every edge $uv$ of $J$ corresponds to a branch $B_{uv}$ of $H$, and the edges of $B_{uv}$ form an induced path $R_{uv}$ of $G$ (the **rung** of $uv$), listed from the end at $u$ to the end at $v$. The data must satisfy:
--
--   1. rungs of distinct edges of $J$ are vertex-disjoint;
--   2. there are no edges of $G$ between the rungs of two disjoint edges of $J$;
--   3. if $uv, uw$ are distinct edges of $J$ at $u$, the only edge of $G$ between $R_{uv}$ and $R_{uw}$ joins their first vertices (two edges of $H$ at $u$);
--   4. $H$ is bipartite: there is $\chi : V(J) \to \mathbb{Z}/2$ with $\chi(u)+\chi(v) \equiv |V(R_{uv})|$ for every edge $uv$.
--
--   The length of the branch $B_{uv}$ is $|V(R_{uv})|$. We write $V(L(H))$ for the union of the rungs, $N_v=\delta_H(v)$ for the set of first vertices of the rungs at $v$, and we call the appearance **degenerate** if either $J\cong K_4$ and four branches of length one form a 4-cycle through all branch vertices, or $J\not\cong K_4$ and $J=H=K_{3,3}$ (all branches of length one). A **$J$-enlargement** is a 3-connected graph $J'$ having a proper subgraph that is a subdivision of $J$. An appearance is **overshadowed** if some branch $B_{c_1c_2}$ has odd length at least $3$ and some vertex of $G$ has at most one non-neighbour in $N_{c_1}$ and at most one in $N_{c_2}$.
--
--   For strip systems $(S,N)$ (as in the definition `StrongPerfectGraph.LineGraph.IsStripSystem`) we define: a **choice of rungs**, the union $V(S,N)$ of the strips, **saturation** of a set $X$ (for every $u$ at most one neighbour $v$ of $u$ in $J$ has $N_u\cap S_{uv}\not\subseteq X$), **major** vertices (outside $V(S,N)$ whose neighbourhood saturates), **local** sets ($X\subseteq N_v$ or $X\subseteq S_{uv}$), **attachments** of a set $F$, **nondegenerate** strip systems (some choice of rungs is a nondegenerate appearance) and **maximal** strip systems (no strip system with strictly larger union that restricts to the given strips and enlarges each $N_v$). Finally the vertices of $H$ (branch vertices and internal vertices of branches), their edge sets $\delta_H(c)$ as cliques of $L(H)$, and incidence of a vertex of $H$ with a branch are encoded for the statement of 5.8.
--
--   These notions are used to state Theorems 5.3–8.6 of the source, which together show that a Berge graph containing a suitable appearance is a line graph or decomposes.
--
--   **Formalization Note** Appearances are encoded by their rung lists `R : W → W → List V` rather than by an explicit graph $H$ and isomorphism; rungs are nonempty induced paths and `R v u` is the reverse of `R u v`.
-- source:
--   Chudnovsky, Robertson, Seymour, Thomas, The strong perfect graph theorem, Ann. of Math. 164 (2006) 51-229, pp. 74-75 (appearance, enlargement), p. 85 (overshadowed), pp. 98-102 (strip systems, saturation, major, local, maximal)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath
import Definitions.hex_aa.hex_5d.Def_StrongPerfectGraph_LineGraph_IsStripSystem

namespace SPGT

open StrongPerfectGraph.Main

/-- `J` is 3-connected (CRST p. 74; a `k`-connected graph has more than `k` vertices): `J` has
at least four vertices and remains connected after deleting any set of at most two vertices. -/
def IsThreeConn {W : Type*} [Fintype W] (J : SimpleGraph W) : Prop :=
  4 ≤ Fintype.card W ∧
    ∀ S : Finset W, S.card ≤ 2 → (J.induce ((↑S : Set W)ᶜ)).Connected

/-- `J` is (isomorphic to) `K₄`. -/
def IsK4Graph {W : Type*} (J : SimpleGraph W) : Prop :=
  Nonempty (J ≃g (⊤ : SimpleGraph (Fin 4)))

/-- `J` is (isomorphic to) `K_{3,3}`. -/
def IsK33Graph {W : Type*} (J : SimpleGraph W) : Prop := Nonempty (J ≃g K33)

/-- An appearance of `J` in `G` (CRST p. 75), described inside `G`: for each edge `uv` of `J`
the rung `R u v` is an induced path of `G` (`R v u` is its reverse); it is the path `L(B_{uv})`
of `L(H)` whose vertices are the edges of the branch `B_{uv}` of the subdivision `H` of `J`, so
the branch has length `(R u v).length`. Rungs of distinct edges are disjoint; there are no edges
between rungs of disjoint edges of `J`; between the rungs of two edges `uv, uw` sharing the end
`u` the only edge joins their first vertices (both are edges of `H` at `u`); and `H` is bipartite,
i.e. some `col : W → ZMod 2` has `col u + col v = |B_{uv}|` for every edge. -/
def IsAppearance {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V) :
    Prop :=
  (∀ u v, J.Adj u v → IsInducedPath G (R u v) ∧ R v u = (R u v).reverse) ∧
  (∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) → ∀ y ∈ R u v, y ∉ R w x) ∧
  (∀ u v w x, J.Adj u v → J.Adj w x → u ≠ w → u ≠ x → v ≠ w → v ≠ x →
    ∀ y ∈ R u v, ∀ z ∈ R w x, ¬ G.Adj y z) ∧
  (∀ u v w, J.Adj u v → J.Adj u w → v ≠ w → ∀ y ∈ R u v, ∀ z ∈ R u w,
    (G.Adj y z ↔ (R u v).head? = some y ∧ (R u w).head? = some z)) ∧
  (∃ col : W → ZMod 2, ∀ u v, J.Adj u v → col u + col v = ((R u v).length : ZMod 2))

/-- The vertex set `V(L(H))` of an appearance. -/
def appVerts {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) : Set V :=
  {y | ∃ u v, J.Adj u v ∧ y ∈ R u v}

/-- `N_v = δ_H(v)`: the first vertices of the rungs at `v` (a clique of `L(H)`). -/
def appN {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) (v : W) : Set V :=
  {y | ∃ u, J.Adj v u ∧ (R v u).head? = some y}

/-- The strip `S_{uv}` of an appearance: the vertex set of the rung `R u v`. -/
def appS {W V : Type*} (R : W → W → List V) (u v : W) : Set V := {y | y ∈ R u v}

/-- `L(H) = H`-is-`K_{3,3}`: `J ≅ K_{3,3}` and every branch has length one. -/
def IsK33App {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) : Prop :=
  IsK33Graph J ∧ ∀ u v, J.Adj u v → (R u v).length = 1

/-- The appearance is degenerate (CRST pp. 72, 75): for `J = K₄`, some 4-cycle of `H` contains
the four branch vertices (four branches of length one forming a cycle `a b c d`); for
`J ≠ K₄`, `J = H = K_{3,3}`. -/
def IsDegenerateApp {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) : Prop :=
  (IsK4Graph J ∧ ∃ a b c d : W, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      (R a b).length = 1 ∧ (R b c).length = 1 ∧ (R c d).length = 1 ∧ (R d a).length = 1) ∨
  (¬ IsK4Graph J ∧ IsK33App J R)

/-- `T` is a track of `J'` (a subgraph that is a path): a nonempty duplicate-free list with
consecutive entries adjacent. -/
def IsTrackIn {W : Type*} (J : SimpleGraph W) (T : List W) : Prop :=
  T ≠ [] ∧ T.Nodup ∧ T.IsChain J.Adj

/-- `J'` is a `J`-enlargement (CRST p. 75): `J'` is 3-connected and has a proper subgraph
isomorphic to a subdivision of `J`. The subdivision is given by an injection `φ` of the
vertices of `J` and, for each edge `uv` of `J`, a track `T u v` of `J'` from `φ u` to `φ v`
(`T v u` its reverse) whose interior avoids `φ`'s image and all other tracks; properness means
that some edge of `J'` lies on no track. -/
def IsEnlargement {W W' : Type*} [Fintype W'] (J : SimpleGraph W) (J' : SimpleGraph W') : Prop :=
  IsThreeConn J' ∧ ∃ (φ : W → W') (T : W → W → List W'), Function.Injective φ ∧
    (∀ u v, J.Adj u v → IsTrackIn J' (T u v) ∧ (T u v).head? = some (φ u) ∧
      (T u v).getLast? = some (φ v) ∧ T v u = (T u v).reverse ∧
      ∀ z ∈ (T u v).tail.dropLast, z ∉ Set.range φ) ∧
    (∀ u v w x, J.Adj u v → J.Adj w x → s(u, v) ≠ s(w, x) →
      ∀ z ∈ (T u v).tail.dropLast, z ∉ T w x) ∧
    (∃ a b, J'.Adj a b ∧ ∀ u v, J.Adj u v → ∀ t, t + 1 < (T u v).length →
      ¬ (((T u v)[t]? = some a ∧ (T u v)[t + 1]? = some b) ∨
         ((T u v)[t]? = some b ∧ (T u v)[t + 1]? = some a)))

/-- Some `J`-enlargement has an appearance in `G`. -/
def EnlargementAppears {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (J' : SimpleGraph (Fin m)) (R' : Fin m → Fin m → List V),
    IsEnlargement J J' ∧ IsAppearance J' G R'

/-- Some `J`-enlargement has a nondegenerate appearance in `G`. -/
def EnlargementAppearsNondeg {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (m : ℕ) (J' : SimpleGraph (Fin m)) (R' : Fin m → Fin m → List V),
    IsEnlargement J J' ∧ IsAppearance J' G R' ∧ ¬ IsDegenerateApp J' R'

/-- An appearance is overshadowed (CRST p. 85): some branch `B_{c₁c₂}` has odd length `≥ 3`
and some vertex of `G` is nonadjacent to at most one vertex of `N_{c₁}` and at most one vertex
of `N_{c₂}`. -/
def IsOvershadowed {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (R : W → W → List V) :
    Prop :=
  ∃ c₁ c₂, J.Adj c₁ c₂ ∧ Odd (R c₁ c₂).length ∧ 3 ≤ (R c₁ c₂).length ∧
    ∃ y : V, {x | x ∈ appN J R c₁ ∧ ¬ G.Adj y x}.ncard ≤ 1 ∧
      {x | x ∈ appN J R c₂ ∧ ¬ G.Adj y x}.ncard ≤ 1

/-- `R` is a choice of rungs of the strip system `(S, N)` (CRST p. 99). -/
def IsChoiceOfRungs {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (S : W → W → Set V)
    (N : W → Set V) (R : W → W → List V) : Prop :=
  ∀ u v, J.Adj u v → StrongPerfectGraph.LineGraph.IsRung G S N u v (R u v) ∧
    R v u = (R u v).reverse

/-- `V(S, N)`, the union of the strips. -/
def ssVerts {W V : Type*} (J : SimpleGraph W) (S : W → W → Set V) : Set V :=
  {y | ∃ u v, J.Adj u v ∧ y ∈ S u v}

/-- `X` saturates the strip system (CRST p. 100): for every vertex `u` of `J` there is at most
one neighbour `v` of `u` with `N_{uv} = N_u ∩ S_{uv} ⊄ X`. For an appearance (`S = appS R`,
`N = appN J R`) this is "`X` saturates `L(H)`" (CRST p. 81). -/
def Saturates {W V : Type*} (J : SimpleGraph W) (S : W → W → Set V) (N : W → Set V) (X : Set V) :
    Prop :=
  ∀ u v w, J.Adj u v → J.Adj u w → ¬ (N u ∩ S u v ⊆ X) → ¬ (N u ∩ S u w ⊆ X) → v = w

/-- `y` is major with respect to the strip system: `y ∉ V(S, N)` and its neighbours saturate it. -/
def IsMajor {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (S : W → W → Set V)
    (N : W → Set V) (y : V) : Prop :=
  y ∉ ssVerts J S ∧ Saturates J S N {x | G.Adj y x}

/-- `X` is local (CRST pp. 81, 100): `X ⊆ N_v` for some `v`, or `X ⊆ S_{uv}` for some edge. -/
def IsLocal {W V : Type*} (J : SimpleGraph W) (S : W → W → Set V) (N : W → Set V) (X : Set V) :
    Prop :=
  (∃ v, X ⊆ N v) ∨ (∃ u v, J.Adj u v ∧ X ⊆ S u v)

/-- The attachments of `F` in `Z`: the vertices of `Z` with a neighbour in `F`. -/
def attachments {V : Type*} (G : SimpleGraph V) (F Z : Set V) : Set V :=
  {z | z ∈ Z ∧ ∃ f ∈ F, G.Adj f z}

/-- The strip system is nondegenerate: some choice of rungs forms a nondegenerate appearance. -/
def IsNondegenerateSS {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (S : W → W → Set V)
    (N : W → Set V) : Prop :=
  ∃ R, IsChoiceOfRungs J G S N R ∧ ¬ IsDegenerateApp J R

/-- The strip system is maximal (CRST p. 102). -/
def IsMaximalSS {W V : Type*} (J : SimpleGraph W) (G : SimpleGraph V) (S : W → W → Set V)
    (N : W → Set V) : Prop :=
  StrongPerfectGraph.LineGraph.IsStripSystem J G S N ∧
    ¬ ∃ (S' : W → W → Set V) (N' : W → Set V),
      StrongPerfectGraph.LineGraph.IsStripSystem J G S' N' ∧
      ssVerts J S ⊂ ssVerts J S' ∧ (∀ u v, J.Adj u v → S' u v ∩ ssVerts J S = S u v) ∧
      ∀ v, N v ⊆ N' v

/-- The vertices of the subdivision `H` underlying an appearance: a branch vertex `inl w`, or
`inr (u, v, k)`, the internal vertex of the branch `B_{uv}` shared by its edges `(R u v)[k]`
and `(R u v)[k+1]`. -/
def IsHVertex {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) : W ⊕ (W × W × ℕ) → Prop
  | Sum.inl _ => True
  | Sum.inr (u, v, k) => J.Adj u v ∧ k + 1 < (R u v).length

/-- `δ_H(c)`, as a clique of `L(H)`. -/
def HDelta {W V : Type*} (J : SimpleGraph W) (R : W → W → List V) : W ⊕ (W × W × ℕ) → Set V
  | Sum.inl w => appN J R w
  | Sum.inr (u, v, k) => {y | (R u v)[k]? = some y ∨ (R u v)[k + 1]? = some y}

/-- The vertex `c` of `H` lies on the branch `B_{ab}`. -/
def HOnBranch {W : Type*} : W ⊕ (W × W × ℕ) → W → W → Prop
  | Sum.inl w, a, b => w = a ∨ w = b
  | Sum.inr (u, v, _), a, b => s(u, v) = s(a, b)

end SPGT


