-- Prove2me | Definitions.hex_a1.hex_a5.Def_LocalLindbladLearn_Learners
-- name    : LocalLindbladLearn_Learners
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:12:32.845084+00:00
-- url     : https://prove2.me/theorems/a1a599de-1d6e-53f9-a357-0eafd28d31a9
-- title:
--   General adaptive learners and their success probability
-- statement:
--   The lower bounds of Section 4 hold for every adaptive learner with access to $\{e^{t\mathcal L}\}_{t\ge0}$ that may use arbitrary ancillas, entangling operations and measurements, and choose each evolution time adaptively (Section 1.1, p. 2; Section 4, pp. 35–40). In each experiment the learner applies $e^{t\mathcal L}$ once; the experiment count is the number of such applications and the total evolution time is $\sum_jt_j$.
--
--   A learner with a fixed number of experiments is a published bounded-query protocol `LindbladTolerant.Testing.Protocol` (an initial state on the system and a memory of any finite dimension; then $N$ rounds, each applying $e^{t\mathcal L}\otimes\mathrm{id}$ for a duration $t\ge0$ depending on all earlier outcomes, followed by a quantum instrument with arbitrary measurable outcomes) together with an estimator mapping the outcome history to estimated coefficients $(\hat h,\hat\gamma)$. A learner with an adaptive stopping rule is a published `ArbLindbladLearn.Supplement.OpenProtocol` with an estimator. This module defines:
--
--   1. $\varepsilon$-closeness on every coefficient of a $k$-local Lindbladian: $|\hat h_a-h_a|\le\varepsilon$ for $a\in\mathcal P_{n,k}$ and $|\hat\gamma_{bc}-\gamma_{bc}|\le\varepsilon$ for $(b,c)\in\Gamma_k$;
--   2. measurability of the estimator on every finite history cylinder;
--   3. the success probability of a learner on the Lindbladian with coefficients $c$: the Born probability, through the actual channels $e^{t\mathcal L}$, that the final estimate is $\varepsilon$-close to $c$ (for open-ended learners, that the run halts with such an estimate).
--
--   **Formalization Note** The success event replaces the protocol's final binary effect by the projector onto "the estimate is $\varepsilon$-close"; the published `outputProbability` and `decisionProbability` compute its Born probability.
-- source:
--   Arad, Chen, Guo, Rebentrost, Yu, Near-Optimal Learning of Local Lindbladians, arXiv:2606.20535v3, Section 1.1, p. 2 (PDF 4); Section 4, pp. 35–40 (PDF 37–42)

import Mathlib
import Definitions.hex_c8.hex_cc.Def_LocalLindbladLearn_PauliLabels
import Definitions.hex_f4.hex_8e.Def_ArbLindbladLearn_gen
import Definitions.hex_49.hex_66.Def_LindbladTolerant_Testing_protocols
import Definitions.hex_d1.hex_67.Def_ArbLindbladLearn_Supplement_decisionProbability

set_option autoImplicit false
open scoped ComplexOrder BigOperators Matrix ENNReal

/-!
# General adaptive learners and their success probability

Arad, Chen, Guo, Rebentrost, Yu, *Near-Optimal Learning of Local Lindbladians*,
arXiv:2606.20535v3, Section 1.1 (p. 2, PDF 4) and Section 4 (pp. 35–40, PDF 37–42): the lower
bounds hold for adaptive learners that "use arbitrary ancillas, entangling operations, and
arbitrary measurements" and choose evolution times adaptively.

A learner with a fixed number of experiments is a published bounded-query protocol
`LindbladTolerant.Testing.Protocol` (an initial state on the system and a memory of any finite
dimension; then `p.queries` rounds, each applying `e^{tℒ} ⊗ id` for a duration `t ≥ 0` that may
depend on all earlier outcomes, followed by a quantum instrument with arbitrary measurable
outcomes) together with an estimator mapping the outcome history to estimated coefficients. A
learner with a stopping rule is a published `ArbLindbladLearn.Supplement.OpenProtocol` with an
estimator.
-/

noncomputable section

namespace LocalLindbladLearn

open MeasureTheory LindbladTolerant.Testing ArbLindbladLearn ArbLindbladLearn.Supplement

/-- The estimated coefficients `ĉ` are within `ℓ∞` error `ε` of `c` on every coefficient of a
`k`-local Lindbladian: `|ĥ_a − h_a| ≤ ε` for `a ∈ 𝒫_{n,k}` and `|γ̂_bc − γ_bc| ≤ ε` for
`(b, c) ∈ Γ_k`. -/
def CoeffClose {n : ℕ} (k : ℕ) (ε : ℝ) (est c : Coeffs n) : Prop :=
  (∀ a ∈ Pnk n k, |est.h a - c.h a| ≤ ε) ∧
    ∀ p ∈ Gammak n k, ‖est.γ p.1 p.2 - c.γ p.1 p.2‖ ≤ ε

/-- Measurability of the classical estimator on every finite history cylinder (each estimated
coefficient is a measurable function of the outcomes of the first `r` rounds). -/
def EstMeasurable {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (est : List Ω → Coeffs n) : Prop :=
  ∀ r : ℕ, (∀ a : Pauli n, Measurable (fun h : Fin r → Ω => (est (List.ofFn h)).h a)) ∧
    ∀ a b : Pauli n, Measurable (fun h : Fin r → Ω => (est (List.ofFn h)).γ a b)

/-- The success probability of the learner `(p, est)` on the Lindbladian with coefficients `c`:
the Born probability, computed by the published `outputProbability` with the actual channels
`e^{t ℒ}` (`ℒ = gen c`), that the final estimate is `ε`-close to `c` on every coefficient (the
protocol's final binary effect is replaced by the projector onto this event). -/
def learnSuccess {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : Protocol n Ω)
    (est : List Ω → Coeffs n) (k : ℕ) (ε : ℝ) (c : Coeffs n) : ℝ≥0∞ := by
  classical
  exact outputProbability
    { p with effect := fun h => if CoeffClose k ε (est h) c then 1 else 0 } (gen c) true

/-- The success probability of the open-ended learner `(p, est)` (adaptive stopping rule, no
bound on the number of experiments) on the Lindbladian with coefficients `c`: the probability,
computed by the published `decisionProbability`, that the run halts with an estimate `ε`-close
to `c` on every coefficient. -/
def openLearnSuccess {n : ℕ} {Ω : Type*} [MeasurableSpace Ω] (p : OpenProtocol n Ω)
    (est : List Ω → Coeffs n) (k : ℕ) (ε : ℝ) (c : Coeffs n) : ℝ≥0∞ := by
  classical
  exact decisionProbability
    { p with effect := fun h => if CoeffClose k ε (est h) c then 1 else 0 } (gen c) true

end LocalLindbladLearn


