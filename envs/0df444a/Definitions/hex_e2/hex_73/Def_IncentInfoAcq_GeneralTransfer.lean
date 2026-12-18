-- Prove2me | Definitions.hex_e2.hex_73.Def_IncentInfoAcq_GeneralTransfer
-- name    : IncentInfoAcq_GeneralTransfer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:47.482403+00:00
-- url     : https://prove2.me/theorems/e273f9ac-55bc-5061-8d28-9aed5d38be84
-- title:
--   General transfers $t(\theta,a)$ and the $A$-averaged expected transfer (Appendix B)
-- statement:
--   A **general transfer rule** $t(\theta, a)$ is measurable with values in $[0,1]$, the maps $a \mapsto t(y + a, a)$ ($y \in \mathbb R$) are equicontinuous, and $t(\theta, \theta + x) \to 0$ uniformly in $\theta$ as $|x| \to \infty$. For a measurable $A$ with $0 < |A| < \infty$,
--   $$E(\lambda; t) = \frac{1}{|A|}\int_{s\in A} \max_a \int t(\theta', a)\,\phi(\theta'; s, \lambda)\,d\theta'\,ds ,$$
--   and $\lambda(t) = \max[\arg\max E(\cdot;t) - c(\cdot)]$ if $\max E(\cdot;t) - c(\cdot) \ge 0$, else $0$.
--
--   **Formalization Note** The inner maximum is written as a supremum (attained by Lemma 3; the supremum over $a$ equals the supremum over rational $a$ by continuity, so it is measurable in $s$). $E(0;t) = 0$ as in the baseline.
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, Appendix B, pp. 36–38

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem

namespace IncentInfoAcq

/-- A **general transfer rule** `t(θ, a)` depending on the state and the report
(arXiv:2410.13978v5, Appendix B, p. 36): measurable with values in `[0, 1]`, the family of maps
`a ↦ t(y + a, a)` parametrized by `y` is equicontinuous, and `t(θ, θ + x)` vanishes uniformly in
`θ` as `|x| → ∞`. -/
def IsGeneralTransfer (t : ℝ → ℝ → ℝ) : Prop :=
  Measurable (Function.uncurry t) ∧ (∀ θ a, 0 ≤ t θ a ∧ t θ a ≤ 1) ∧
    Equicontinuous (fun y : ℝ => fun a : ℝ => t (y + a) a) ∧
    ∀ ε > 0, ∃ K, ∀ θ x, K < |x| → t θ (θ + x) < ε

/-- The agent's expected transfer after signal `s` at precision `λ` when he reports `a`
(Appendix B, p. 37): `T(a) = ∫ t(θ′, a) φ(θ′; s, λ) dθ′`. -/
noncomputable def generalPayoff (ϕ : ℝ → ℝ) (t : ℝ → ℝ → ℝ) (lam s a : ℝ) : ℝ :=
  ∫ θ', t θ' a * sigDens ϕ θ' s lam

/-- `max_a ∫ t(θ′, a) φ(θ′; s, λ) dθ′` (Appendix B, p. 36), written as the supremum of the payoffs,
which lie in `[0, 1]`; attainment is Lemma 3. -/
noncomputable def generalValue (ϕ : ℝ → ℝ) (t : ℝ → ℝ → ℝ) (lam s : ℝ) : ℝ :=
  sSup (Set.range fun a => generalPayoff ϕ t lam s a)

/-- The agent's expected transfer conditional on the signal lying in a measurable set `A` with
`0 < |A| < ∞` (Appendix B, p. 38): `E(λ; t) = (1/|A|) ∫_{s ∈ A} max_a ∫ t(θ′, a) φ(θ′; s, λ) dθ′ ds`,
with `E(0; t) = 0` as in the baseline (footnote 12). -/
noncomputable def EA (ϕ : ℝ → ℝ) (A : Set ℝ) (t : ℝ → ℝ → ℝ) (lam : ℝ) : ℝ :=
  if 0 < lam then (MeasureTheory.volume A).toReal⁻¹ * ∫ s in A, generalValue ϕ t lam s else 0

/-- `λ(t)` for a general transfer (Appendix B, p. 38): `max[argmax E(·; t) − c(·)]` if
`max E(·; t) − c(·) ≥ 0`, else `0`, with `E` the `A`-averaged expected transfer. -/
noncomputable def inducedPrecisionGeneral (ϕ c : ℝ → ℝ) (A : Set ℝ) (t : ℝ → ℝ → ℝ) : ℝ :=
  precisionOf (EA ϕ A t) c

end IncentInfoAcq


