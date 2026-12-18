-- Prove2me | Definitions.hex_37.hex_3b.Def_IncentInfoAcq_MultiDim
-- name    : IncentInfoAcq_MultiDim
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T22:00:43.91732+00:00
-- url     : https://prove2.me/theorems/373b1693-9c12-511e-a272-919ab78ced17
-- title:
--   The $n$-dimensional model: radial density, transfers, cutoffs, $E$, $\lambda(t)$ and optimality
-- statement:
--   The state, signal and report lie in $\mathbb R^n$. The noise has density $x \mapsto \varphi(\|x\|)$ on $\mathbb R^n$, with $\varphi$ continuously differentiable and nonincreasing on $[0,\infty)$; the signal has density $\lambda^n \varphi(\lambda\|x - \theta\|)$. Transfers are measurable $[0,1]$-valued functions of $\theta - a$ vanishing at infinity; the cutoff transfer pays $1$ when $\|\theta - a\| \le d$. $E$, truthful reporting, $\lambda(t)$, $\pi$, well-posedness and optimality are as in the baseline, with the report displacement in $\mathbb R^n$.
--
--   **Formalization Note** The radial profile $\varphi$ is an even $C^1$ function on $\mathbb R$ (equivalently $x \mapsto \varphi(\|x\|)$ is $C^1$); for $n = 1$ this is the baseline signal density.
-- source:
--   F. Wu, Incentivizing Information Acquisition, arXiv:2410.13978v5, §5.1, p. 23; proof of Proposition 1, p. 56

import Mathlib
import Definitions.hex_9f.hex_b1.Def_IncentInfoAcq_AgentProblem

namespace IncentInfoAcq

/-- The **multi-dimensional model** (arXiv:2410.13978v5, §5.1, p. 23): the state, signal and report
lie in `ℝⁿ`, and the noise density depends only on the Euclidean distance, `x ↦ ϕ(‖x‖)`, with `ϕ`
nonincreasing on `[0, ∞)` (symmetric and single-peaked) and continuously differentiable.

**Formalization Note** The radial profile `ϕ` is given as an even `C¹` function on `ℝ` (equivalently,
`x ↦ ϕ(‖x‖)` is `C¹` on `ℝⁿ`); for `n = 1` this is `IsSignalDensity`. -/
def IsRadialDensity (n : ℕ) (ϕ : ℝ → ℝ) : Prop :=
  ContDiff ℝ 1 ϕ ∧ (∀ r, 0 ≤ ϕ r) ∧ (∀ r, ϕ (-r) = ϕ r) ∧ AntitoneOn ϕ (Set.Ici 0) ∧
    MeasureTheory.Integrable (fun x : EuclideanSpace ℝ (Fin n) => ϕ ‖x‖) ∧
    (∫ x : EuclideanSpace ℝ (Fin n), ϕ ‖x‖) = 1

/-- The signal density in `ℝⁿ`, `λⁿ ϕ(λ ‖x − θ‖)`: the density of `θ + ε/λ` (§5.1, p. 23, and the
proof of Proposition 1, p. 56). -/
noncomputable def sigDensN (n : ℕ) (ϕ : ℝ → ℝ) (x θ : EuclideanSpace ℝ (Fin n)) (lam : ℝ) : ℝ :=
  lam ^ n * ϕ (lam * ‖x - θ‖)

/-- An admissible transfer in `ℝⁿ` (§5.1): a measurable function of `θ − a` with values in `[0, 1]`
that vanishes at infinity. -/
def IsAdmissibleN (n : ℕ) (t : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  Measurable t ∧ (∀ x, 0 ≤ t x ∧ t x ≤ 1) ∧ Filter.Tendsto t (Filter.cocompact _) (nhds 0)

/-- The cutoff transfer in `ℝⁿ` (§5.1, p. 23): pays `1` when `‖θ − a‖ ≤ d`. -/
noncomputable def cutoffN (n : ℕ) (d : ℝ) : EuclideanSpace ℝ (Fin n) → ℝ :=
  fun x => if ‖x‖ ≤ d then 1 else 0

/-- The agent's payoff from the report displacement `b = a − s` in `ℝⁿ`. -/
noncomputable def reportPayoffN (n : ℕ) (ϕ : ℝ → ℝ) (lam : ℝ) (t : EuclideanSpace ℝ (Fin n) → ℝ)
    (b : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, t (x - b) * sigDensN n ϕ x 0 lam

/-- The expected transfer `E(λ; t)` in `ℝⁿ` (maximum over reports; `E(0; t) = 0`). -/
noncomputable def EN (n : ℕ) (ϕ : ℝ → ℝ) (lam : ℝ) (t : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  if 0 < lam then sSup (Set.range fun b => reportPayoffN n ϕ lam t b) else 0

/-- Truthful reporting at precision `λ` in `ℝⁿ`. -/
def IsTruthfulN (n : ℕ) (ϕ : ℝ → ℝ) (lam : ℝ) (t : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ b, reportPayoffN n ϕ lam t b ≤ reportPayoffN n ϕ lam t 0

/-- `λ(t)` in `ℝⁿ`. -/
noncomputable def inducedPrecisionN (n : ℕ) (ϕ c : ℝ → ℝ) (t : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  precisionOf (fun lam => EN n ϕ lam t) c

/-- `π(t) ≥ 0` in `ℝⁿ`. -/
def ParticipatesN (n : ℕ) (ϕ c : ℝ → ℝ) (t : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ParticipatesFor (fun lam => EN n ϕ lam t) c

/-- The agent's problem in `ℝⁿ` is well posed for `c` (largest optimal precision exists for every
admissible transfer). -/
def WellPosedN (n : ℕ) (ϕ c : ℝ → ℝ) : Prop :=
  ∀ t, IsAdmissibleN n t → WellPosedFor (fun lam => EN n ϕ lam t) c

/-- An optimal transfer in `ℝⁿ`: maximal induced precision among admissible transfers, and
truthful reporting at the induced precision. -/
def IsOptimalN (n : ℕ) (ϕ c : ℝ → ℝ) (t : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  IsAdmissibleN n t ∧
    (∀ t', IsAdmissibleN n t' → inducedPrecisionN n ϕ c t' ≤ inducedPrecisionN n ϕ c t) ∧
    IsTruthfulN n ϕ (inducedPrecisionN n ϕ c t) t

end IncentInfoAcq


