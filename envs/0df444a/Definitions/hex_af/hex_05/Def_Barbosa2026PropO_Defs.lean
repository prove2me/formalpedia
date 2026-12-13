-- Prove2me | Definitions.hex_af.hex_05.Def_Barbosa2026PropO_Defs
-- name    : Barbosa2026PropO_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-13T18:00:07.74272+00:00
-- url     : https://prove2.me/theorems/af055d0d-b4e7-58cc-86a9-428cc2b0f246
-- title:
--   k-digraphs, consistency with a linear order, Property O, critical k-digraphs, f(k), first and last vertices, blocking orders, the digraphs of Prop. 11, Rem. 13, Sec. 5.3
-- statement:
--   IsKDigraph k V E: each diedge e : Fin k → α is injective with all vertices in V, and distinct diedges have distinct underlying sets. A linear order of V is a rank function r : α → ℕ injective on V; e is consistent with it when r ∘ e is strictly increasing. PropO V E (Def. 1): every such order has a consistent diedge. IsCritical (Def. 4): Property O and no proper subdigraph (V' ⊆ V, E' ⊆ E, |V'| + |E'| < |V| + |E|) has it. fO k = sInf of the diedge counts of k-digraphs on Fin n with Property O. first, last: e 0 and e (k-1). IsBlocking (Def. 6): every arc (first e, last e) is backward or short (no vertex of V strictly between). prop11Digraph, kklmtDigraph, controlDigraph: the 3-digraphs of Proposition 11, Remark 13 and Section 5.3 with vertex i written as i - 1.
-- source:
--   R. P. Barbosa, The minimum number of edges in 3-digraphs with Property O, arXiv:2612.16926 (2026), Sections 1, 2, 4, 5.3

import Mathlib

/-!
# Definitions for R. P. Barbosa (2026), "The minimum number of edges in 3-digraphs with
Property O", arXiv:2612.16926.

A `k`-digraph on a finite vertex set `V : Finset α` is a finite set `E` of diedges; a diedge is
an injective map `e : Fin k → α` (the ordered `k`-tuple `(e 0, ..., e (k-1))` of distinct
vertices), all of whose vertices lie in `V`, and distinct diedges have distinct underlying sets.

A linear order on `V` is encoded by a rank function `r : α → ℕ` that is injective on `V`
(`x < y` iff `r x < r y`); every linear order of a finite set arises this way. A diedge is
consistent with the order when `r ∘ e` is strictly increasing.

The concrete digraphs of the paper are written on `Fin n` with the paper's vertex `i` encoded as
`i - 1`.
-/

namespace Barbosa2026PropO

variable {α : Type*}

/-- `E` is a `k`-digraph on the vertex set `V`: diedges have distinct vertices, all in `V`, and
distinct diedges have distinct underlying sets. -/
def IsKDigraph [DecidableEq α] (k : ℕ) (V : Finset α) (E : Finset (Fin k → α)) : Prop :=
  (∀ e ∈ E, Function.Injective e) ∧ (∀ e ∈ E, ∀ i, e i ∈ V) ∧
    ∀ e ∈ E, ∀ e' ∈ E, Finset.univ.image e = Finset.univ.image e' → e = e'

/-- The diedge `e` is consistent with the order given by the rank function `r`. -/
def IsConsistent {k : ℕ} (r : α → ℕ) (e : Fin k → α) : Prop :=
  StrictMono (r ∘ e)

/-- Property O (Definition 1): every linear order of `V` has a consistent diedge. -/
def PropO {k : ℕ} (V : Finset α) (E : Finset (Fin k → α)) : Prop :=
  ∀ r : α → ℕ, Set.InjOn r V → ∃ e ∈ E, IsConsistent r e

/-- A critical `k`-digraph (Definition 4): it has Property O and no proper subdigraph
`(V', E')` (with `V' ⊆ V`, `E' ⊆ E`, `|V'| + |E'| < |V| + |E|`) has Property O. -/
def IsCritical [DecidableEq α] (k : ℕ) (V : Finset α) (E : Finset (Fin k → α)) : Prop :=
  IsKDigraph k V E ∧ PropO V E ∧
    ∀ V' ⊆ V, ∀ E' ⊆ E, IsKDigraph k V' E' → V'.card + E'.card < V.card + E.card →
      ¬ PropO V' E'

/-- `f(k)`: the minimum number of diedges of a `k`-digraph with Property O (vertex sets
`Fin n`, any `n`). -/
noncomputable def fO (k : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ n : ℕ, ∃ E : Finset (Fin k → Fin n),
    IsKDigraph k Finset.univ E ∧ PropO Finset.univ E ∧ E.card = m}

/-- The first vertex of a diedge (`k ≥ 1`). -/
def first {k : ℕ} (hk : 0 < k) (e : Fin k → α) : α := e ⟨0, hk⟩

/-- The last vertex of a diedge (`k ≥ 1`). -/
def last {k : ℕ} (hk : 0 < k) (e : Fin k → α) : α := e ⟨k - 1, Nat.sub_lt hk Nat.one_pos⟩

/-- A blocking order (Definition 6): `r` is injective on `V`, and every arc
`(first e, last e)` of the auxiliary digraph is backward (`last < first`) or short
(`first < last` with no vertex of `V` strictly between them). -/
def IsBlocking {k : ℕ} (hk : 0 < k) (V : Finset α) (E : Finset (Fin k → α)) (r : α → ℕ) :
    Prop :=
  Set.InjOn r V ∧ ∀ e ∈ E, r (last hk e) < r (first hk e) ∨
    (r (first hk e) < r (last hk e) ∧
      ∀ x ∈ V, ¬ (r (first hk e) < r x ∧ r x < r (last hk e)))

/-- Proposition 11: the 3-digraph on `{1, ..., 7}` with diedges (1,2,3), (1,3,5), (5,3,2),
(6,1,2), (3,1,6), (2,1,4), (2,4,5), (5,4,1), (4,2,7), (7,2,1), shifted to `Fin 7`. -/
def prop11Digraph : Finset (Fin 3 → Fin 7) :=
  {![0, 1, 2], ![0, 2, 4], ![4, 2, 1], ![5, 0, 1], ![2, 0, 5],
   ![1, 0, 3], ![1, 3, 4], ![4, 3, 0], ![3, 1, 6], ![6, 1, 0]}

/-- Remark 13: the 8-vertex construction of Kronenberg et al., obtained by replacing vertex 5
in (2,4,5) and (5,4,1) by a new vertex 8, shifted to `Fin 8`. -/
def kklmtDigraph : Finset (Fin 3 → Fin 8) :=
  {![0, 1, 2], ![0, 2, 4], ![4, 2, 1], ![5, 0, 1], ![2, 0, 5],
   ![1, 0, 3], ![1, 3, 7], ![7, 3, 0], ![3, 1, 6], ![6, 1, 0]}

/-- Section 5.3: the 6-vertex example found by the control run, (1,2,3), (1,2,4), (3,4,2),
(4,3,5), (4,5,6), (5,3,2), (2,6,5), (2,5,4), (5,2,1), (6,2,1), shifted to `Fin 6`. -/
def controlDigraph : Finset (Fin 3 → Fin 6) :=
  {![0, 1, 2], ![0, 1, 3], ![2, 3, 1], ![3, 2, 4], ![3, 4, 5],
   ![4, 2, 1], ![1, 5, 4], ![1, 4, 3], ![4, 1, 0], ![5, 1, 0]}

end Barbosa2026PropO


