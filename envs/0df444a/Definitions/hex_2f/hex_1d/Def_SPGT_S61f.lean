-- Prove2me | Definitions.hex_2f.hex_1d.Def_SPGT_S61f
-- name    : SPGT_S61f
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T13:23:04.496222+00:00
-- url     : https://prove2.me/theorems/2f1d21a6-c118-46f7-b9b9-fd2ecbf42ba5
-- title:
--   Auxiliary notions for claims (10)-(13) of CRST 6.1
-- statement:
--   Auxiliary notions for the even-antipath part of the proof of CRST Theorem 6.1 (claims (10)–(13)). Throughout, $G$ is a graph containing a line graph $L(H)$, where $H$ is a bipartite subdivision of a cyclically 3-connected graph $J$; the edges of $H$ are the vertices of $L(H)$, the branch of $H$ between adjacent branch-vertices $u,v$ is given by the list $R(u,v)$ of its edges (so the head of $R(u,v)$ is the edge of that branch incident with $u$), and $Q$ is an antipath with vertex set $Y$.
--
--   1. **Track pairs.** Two tracks $P, P'$ of $H$ with a common end and otherwise disjoint correspond to induced paths of $G$ (listed from the edges at the common end); $\mathrm{TrackPair}(P,P')$ says that these paths are vertex-disjoint and that the only edge of $G$ between them joins their first vertices.
--
--   2. **Penultimate property.** For a set $A$ of vertices of $G$ (the vertex set of $L(H)$) and a set $W$ (of edges of $H$), $\mathrm{PenultProp}(A,W)$ is the statement of claim (9): for every even track of length at least $4$ whose two end-edges lie in $W$ and whose internal edges do not, every edge in $W$ is incident with a penultimate vertex of the track, i.e. meets both of its first two edges or both of its last two edges.
--
--   3. **Core setting / core outcome.** $\mathrm{CoreSetting}$ bundles all hypotheses of the even case of 6.1 after claims (1)–(9) (Berge, cyclically 3-connected $J$, appearance of $J$, the antipath $Q$ of odd length with $|V(Q)|\\ge 2$, every $y\\in Y$ major, $X$ not saturating while $X\\cup X_1$ and $X\\cup X_2$ saturate, and claims (8), (9)); $\mathrm{CoreOut}$ is the list of outcomes reached in claims (12), (13) and the final paragraph of the proof.
--
--   4. **Configuration at $b$.** $\mathrm{BConfig}(b,b_1,b_2,b_3)$: $b$ is a branch-vertex with three distinct neighbours $b_1,b_2,b_3$ in $J$, and the edges $e_1,e_2,e_3$ of the branches $B_1,B_2,B_3$ incident with $b$ satisfy $e_1\\in X_1$, $e_2\\in X_2$, $e_3\\in X$. $\mathrm{FGood}(f)$ for a branch-vertex $v$: $f\\in X$ is an edge incident with $v$ that does not meet $e_3$ (claim (11)).
--
--   **Formalization Note** "$f$ meets $e$" is rendered in $G$ as $f=e$ or $f$ adjacent to $e$; "$f$ incident with $v$" as $f\\in N_v$ (the edges of $H$ at $v$).
-- source:
--   Chudnovsky–Robertson–Seymour–Thomas, The strong perfect graph theorem, Annals of Math. 164 (2006), pp. 89–92, proof of Theorem 6.1, claims (9)–(13)

import Mathlib
import Definitions.hex_e6.hex_54.Def_SPGT_Core
import Definitions.hex_e3.hex_f0.Def_SPGT_LineGraph
import Definitions.hex_a4.hex_19.Def_SPGT_S61
import Definitions.hex_8f.hex_72.Def_StrongPerfectGraph_Main_IsBerge
import Definitions.hex_33.hex_51.Def_StrongPerfectGraph_Main_IsInducedPath

namespace SPGT.S61f

open StrongPerfectGraph.Main SPGT

/-- Two tracks of `H`, given as induced paths `P, P'` of `G = L(H)` starting at the edges of `H`
at their common end: they share no vertex of `G`, and the only adjacency between them joins
their first vertices. -/
def TrackPair {V : Type*} (G : SimpleGraph V) (P P' : List V) : Prop :=
  ∀ x ∈ P, ∀ z ∈ P', x ≠ z ∧ (G.Adj x z ↔ (P.head? = some x ∧ P'.head? = some z))

/-- Claim (9) of CRST 6.1 for one set `W` of edges of `H` (vertices of `L(H) ⊆ G`, `A = V(L(H))`):
for every even track of length at least four (an induced path of `G` inside `A` with an even
number of vertices, at least four) whose end-edges lie in `W` and whose internal edges do not,
every edge in `W` is incident with a penultimate vertex (meets both of the first two or both of
the last two edges of the track). -/
def PenultProp {V : Type*} (G : SimpleGraph V) (A Ws : Set V) : Prop :=
  ∀ P : List V, IsInducedPath G P → (∀ x ∈ P, x ∈ A) → 4 ≤ P.length → Even P.length →
    (∀ x ∈ P.head?, x ∈ Ws) → (∀ x ∈ P.getLast?, x ∈ Ws) → (∀ x ∈ P.tail.dropLast, x ∉ Ws) →
    ∀ f ∈ A, f ∈ Ws →
      (∀ x ∈ P.take 2, f = x ∨ G.Adj f x) ∨ (∀ x ∈ P.reverse.take 2, f = x ∨ G.Adj f x)

/-- The hypotheses of the even-antipath core of CRST 6.1 (claims (10)–(13)), exactly the
hypotheses of `SPGT.S58.lemma_6_1_even_core_c`. -/
def CoreSetting {W V : Type*} [Fintype W] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Y : Set V) (Q : List V) : Prop :=
  IsBerge G ∧ IsThreeConn J ∧ IsAppearance J G R ∧ IsInducedPath Gᶜ Q ∧ 2 ≤ Q.length ∧
  (∀ y, y ∈ Y ↔ y ∈ Q) ∧ (∀ y ∈ Y, IsMajor J G (appS R) (appN J R) y) ∧
  ¬ Saturates J (appS R) (appN J R) {x | IsCompleteTo G x Y} ∧
  Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.tail}} ∧
  Saturates J (appS R) (appN J R) {x | IsCompleteTo G x {y | y ∈ Q.dropLast}} ∧
  Even (Q.length - 1) ∧
  (∀ h₁ ∈ appVerts J R, ∀ h₂ ∈ appVerts J R, IsCompleteTo G h₁ {y | y ∈ Q.tail} →
      ¬ IsCompleteTo G h₁ Y → IsCompleteTo G h₂ {y | y ∈ Q.dropLast} → ¬ IsCompleteTo G h₂ Y →
      G.Adj h₁ h₂) ∧
  (∀ Z : Set V, (Z = Y ∨ Z = {y | y ∈ Q.tail} ∨ Z = {y | y ∈ Q.dropLast}) →
      ∀ P : List V, IsInducedPath G P → (∀ x ∈ P, x ∈ appVerts J R) → 4 ≤ P.length →
      Even P.length → (∀ x ∈ P.head?, IsCompleteTo G x Z) → (∀ x ∈ P.getLast?, IsCompleteTo G x Z) →
      (∀ x ∈ P.tail.dropLast, ¬ IsCompleteTo G x Z) →
      ∀ f ∈ appVerts J R, IsCompleteTo G f Z →
        (∀ x ∈ P.take 2, f = x ∨ G.Adj f x) ∨ (∀ x ∈ P.reverse.take 2, f = x ∨ G.Adj f x))

/-- The conclusion of `SPGT.S58.lemma_6_1_even_core_c` (the outcomes reached in claims (12),
(13) and the final paragraph of the proof of CRST 6.1). -/
def CoreOut {W V : Type*} [Fintype W] (G : SimpleGraph V) (J : SimpleGraph W)
    (R : W → W → List V) (Y : Set V) (Q : List V) : Prop :=
    ((IsK33Graph J ∨ IsK4Graph J) ∧
      ∃ c₁ c₂, J.Adj c₁ c₂ ∧ Odd (R c₁ c₂).length ∧ 3 ≤ (R c₁ c₂).length) ∨
    (IsK4Graph J ∧ IsDegenerateApp J R ∧
      ∃ e₁ d₂ e₂ d₁ f₁ f₂ e₃ g : V,
        (∀ x ∈ [e₁, d₂], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y) ∧
        (∀ x ∈ [e₂, d₁], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y) ∧
        (∀ x ∈ [f₁, f₂, e₃], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y) ∧
        (e₁ ≠ d₂ ∧ e₂ ≠ d₁ ∧ f₁ ≠ e₃ ∧ f₂ ≠ e₃) ∧
        (G.Adj e₁ d₁ ∧ G.Adj e₁ e₂ ∧ G.Adj e₁ f₁ ∧ G.Adj e₁ e₃ ∧ G.Adj f₂ d₂ ∧ G.Adj f₂ e₂ ∧
          G.Adj f₂ f₁ ∧ G.Adj d₂ d₁ ∧ G.Adj d₂ e₂ ∧ G.Adj d₁ f₁ ∧ G.Adj e₂ e₃) ∧
        (¬ G.Adj e₁ d₂ ∧ ¬ G.Adj e₁ f₂ ∧ ¬ G.Adj d₂ f₁ ∧ ¬ G.Adj d₂ e₃ ∧ ¬ G.Adj e₂ d₁ ∧
          ¬ G.Adj e₂ f₁ ∧ ¬ G.Adj d₁ f₂ ∧ ¬ G.Adj d₁ e₃ ∧ ¬ G.Adj f₁ e₃ ∧ ¬ G.Adj f₂ e₃) ∧
        (∀ x ∈ [e₁, d₂, e₂, d₁], g ≠ x ∧ ¬ G.Adj g x)) ∨
    (IsK33Graph J ∧ IsDegenerateApp J R ∧
      ∃ ε : Fin 3 → Fin 3 → V, (∀ i j k l, ε i j = ε k l → i = k ∧ j = l) ∧
        (∀ i j k l, G.Adj (ε i j) (ε k l) ↔ (i = k ∨ j = l) ∧ ¬ (i = k ∧ j = l)) ∧
        (∀ x ∈ [ε 0 0, ε 1 1], x ∉ Q ∧ (∀ y ∈ Q.tail, G.Adj x y) ∧ ∀ y ∈ Q.head?, ¬ G.Adj x y) ∧
        (∀ x ∈ [ε 0 1, ε 1 0], x ∉ Q ∧ (∀ y ∈ Q.dropLast, G.Adj x y) ∧ ∀ y ∈ Q.getLast?, ¬ G.Adj x y) ∧
        (∀ x ∈ [ε 0 2, ε 1 2, ε 2 0, ε 2 1], x ∉ Q ∧ ∀ y ∈ Q, G.Adj x y)) ∨
    (IsK4Graph J ∧ (appVerts J R).ncard = 8) ∨
    (IsK4Graph J ∧ ∃ w₁ w₂ w₃ w₄ : W, w₁ ≠ w₂ ∧ w₁ ≠ w₃ ∧ w₁ ≠ w₄ ∧ w₂ ≠ w₃ ∧ w₂ ≠ w₄ ∧ w₃ ≠ w₄ ∧
      ∃ ea eb ec ed : V,
        R w₁ w₂ = [ea] ∧ R w₂ w₃ = [eb] ∧ R w₃ w₄ = [ec] ∧ R w₄ w₁ = [ed] ∧
        (∀ x ∈ appVerts J R, IsCompleteTo G x Y → x = ea ∨ x = eb ∨ x = ec ∨ x = ed) ∧
        ¬ (IsCompleteTo G ea Y ∧ IsCompleteTo G eb Y ∧ IsCompleteTo G ec Y ∧ IsCompleteTo G ed Y))

/-- The configuration at the chosen branch-vertex `b` (CRST p. 87): `b` has three distinct
neighbours `v₁, v₂, v₃` in `J`; the edge `e₁` of `H` at `b` on the branch `B₁` towards `v₁`
lies in `X₁`, the edge `e₂` on `B₂` lies in `X₂`, and the third edge `e₃` on `B₃` lies in `X`
(here `X, X₁, X₂` are taken with respect to the antipath `Q`). -/
def BConfig {W V : Type*} (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V)
    (Q : List V) (b v₁ v₂ v₃ : W) : Prop :=
  SPGT.S61.Start G J R Q b v₁ v₂ v₃ ∧ ∃ e, (R b v₃).head? = some e ∧ e ∈ SPGT.S61.Ycomp G Q

/-- An edge `f ∈ X` of `H` incident with the branch-vertex `v` that does not meet the edge
`e₃` of `B₃` at `b` (as in claim (11) of CRST 6.1, with `v = bᵢ`). -/
def FGood {W V : Type*} (G : SimpleGraph V) (J : SimpleGraph W) (R : W → W → List V)
    (Q : List V) (b v₃ v : W) (f : V) : Prop :=
  f ∈ appN J R v ∧ f ∈ SPGT.S61.Ycomp G Q ∧
    ∀ e, (R b v₃).head? = some e → f ≠ e ∧ ¬ G.Adj f e

end SPGT.S61f


