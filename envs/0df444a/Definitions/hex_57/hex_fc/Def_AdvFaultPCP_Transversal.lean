-- Prove2me | Definitions.hex_57.hex_fc.Def_AdvFaultPCP_Transversal
-- name    : AdvFaultPCP_Transversal
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:39:52.264473+00:00
-- url     : https://prove2.me/theorems/57fc4081-7d89-5569-b020-eea5715c7ba1
-- title:
--   Slices $K|_{i\to j}$, transversal applications of a gate and the transversal structure of Lemma 4.3
-- statement:
--   Definitions 3.13 (p. 34), 4.2 (p. 38), Lemma 4.3 Items 1-2 and its illustration (p. 38).
--
--   - $K|_{i\to j}=\{\kappa\in\prod[k_i]:\kappa_i=j\}$; the inclusion $[k]^u\subseteq[8k]^u$.
--   - A transversal application of a gate $G$ (on $m$ dits) to slices $K'_{b_1}|_{i\to j_1},\dots,K'_{b_m}|_{i\to j_m}$ applies $G$ to every tuple of dits of these slices that agree off coordinate $i$.
--   - A circuit on $K'_{[3]}$ has transversal structure if every timestep decomposes into gates of $\mathcal G$ such that either all are $X^*$ gates, or for one direction $i$ and one gate $G\in\{\mathrm{Init},\mathrm{Term},CX^a,CCX^a\}$ every non-identity gate belongs to a transversal application of $G$ to slices in direction $i$.
-- source:
--   A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, Classical Adversarial Fault-Tolerance and PCPs, arXiv:2608.16860v1, Definitions 3.13, 4.2 and Lemma 4.3, pp. 34, 38

import Mathlib
import Definitions.hex_d6.hex_37.Def_AdvFaultPCP_Circuits

set_option autoImplicit false

/-!
# Slices and transversal structure (Definitions 3.13, 4.2 and Lemma 4.3)

A. Anshu, N. P. Breuckmann, L. Golowich, Q. T. Nguyen, U. Vazirani, *Classical Adversarial
Fault-Tolerance and PCPs*, arXiv:2608.16860v1, Definition 3.13 (p. 34), Definition 4.2 and the
statement and illustration of Lemma 4.3 (p. 38).

Dits are `K'_{[3]} = K'_1 ⊔ K'_2 ⊔ K'_3` with each `K'_b = [k']^u`, written
`Fin 3 × (Fin u → Fin k')`. The slice `K'_b|_{i→j} = {κ ∈ K'_b : κ_i = j}` (Definition 4.2).

A transversal application of a gate `G` (acting on `m = max(m_in, m_out)` dits) to the slices
`K'_{b_1}|_{i→j_1}, …, K'_{b_m}|_{i→j_m}` (Definition 3.13) applies `G` to every tuple of dits
`(b_l, κ_l)` with `κ_l ∈ [k']^u`, `(κ_l)_i = j_l`, and all `κ_l` agreeing off coordinate `i`
(the illustration on p. 38). In a layer decomposition this means: the dits of each such gate
application are `(b_l, w[i ↦ j_l])_l` for one pattern `(b_l, j_l)_l` and some `w`, and for that
pattern every `w'` gives a gate application of `G` in the same layer.

`HasTransversalStructure R` (Lemma 4.3, Items 1-2; "transversal structure" in the proof of
Claim 4.6): every timestep of `R` decomposes into gates of `{Init, Term, X^*, CX^*, CCX^*}` such
that either (1) all gates are `X^*` gates, or (2) for one direction `i` and one gate
`G ∈ {Init, Term, CX^a, CCX^a}` every non-identity gate is part of a transversal application of
`G` to slices in direction `i`.
-/

noncomputable section

open Classical

namespace AdvFaultPCP

/-- The slice `K|_{i→j} = {κ ∈ ∏[k_i] : κ_i = j}` (Definition 4.2). -/
def slice {u k : ℕ} (i : Fin u) (j : Fin k) : Finset (Fin u → Fin k) :=
  Finset.univ.filter (fun κ => κ i = j)

/-- The inclusion `[k]^u ⊆ [8k]^u = [k']^u` (Lemma 4.3, `k' = 8k`). -/
def liftK {u k : ℕ} (κ : Fin u → Fin k) : Fin u → Fin (8 * k) :=
  fun i => ⟨κ i, lt_of_lt_of_le (κ i).isLt (by omega)⟩

/-- The dits of a gate application in order: its inputs, then the outputs beyond `m_in`
(the first `min(m_in, m_out)` outputs are the input dits). -/
def GateApp.ditList {F N : Type*} (a : GateApp F N) : List N :=
  List.ofFn a.ins ++ (List.ofFn a.outs).drop a.g.nIn

/-- The dits `(b_l, w[i ↦ j_l])_l` of the gate application of the slice pattern `bj` at `w`. -/
def slicePattern {u k' : ℕ} (i : Fin u) (bj : List (Fin 3 × Fin k')) (w : Fin u → Fin k') :
    List (Fin 3 × (Fin u → Fin k')) :=
  bj.map (fun p => (p.1, Function.update w i p.2))

/-- Every non-identity gate application of `apps` is part of a transversal application of `g0`
to slices in direction `i` (Definition 3.13). -/
def IsTransversalLayer {F : Type*} {u k' m : ℕ} (i : Fin u) (g0 : Gate F)
    (apps : Fin m → GateApp F (Fin 3 × (Fin u → Fin k'))) : Prop :=
  ∀ a, (apps a).g.IsIdentity ∨
    ((apps a).g = g0 ∧
      ∃ (bj : List (Fin 3 × Fin k')) (w : Fin u → Fin k'),
        (apps a).ditList = slicePattern i bj w ∧
        ∀ w' : Fin u → Fin k', ∃ a', (apps a').g = g0 ∧ (apps a').ditList = slicePattern i bj w')

/-- Transversal structure (Lemma 4.3, Items 1 and 2). -/
def HasTransversalStructure {F : Type*} [Field F] {u k' : ℕ}
    (R : Circuit F (Fin 3 × (Fin u → Fin k'))) : Prop :=
  ∀ t, t < R.T → ∃ (m : ℕ) (apps : Fin m → GateApp F (Fin 3 × (Fin u → Fin k'))),
    LayerRealizes R t apps ∧ (∀ a, (apps a).g ∈ stdGates F) ∧
    ((∀ a, ∃ c : F, (apps a).g = Gate.X c) ∨
      ∃ (i : Fin u) (g0 : Gate F),
        g0 ∈ ({Gate.init, Gate.term} ∪ Set.range Gate.CX ∪ Set.range Gate.CCX : Set (Gate F)) ∧
        IsTransversalLayer i g0 apps)

end AdvFaultPCP


