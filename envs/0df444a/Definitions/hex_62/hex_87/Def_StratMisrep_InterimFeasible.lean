-- Prove2me | Definitions.hex_62.hex_87.Def_StratMisrep_InterimFeasible
-- name    : StratMisrep_InterimFeasible
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:52:25.205211+00:00
-- url     : https://prove2.me/theorems/6287cf70-eed1-5ee8-9b1a-3bb953f8aff8
-- title:
--   Interim feasibility (Definition 1)
-- statement:
--   **Definition 1 (feasibility).** An interim allocation rule $\mathbf Q = (Q_i)_{i=1}^n$ with $Q_i : \Theta \to [0,1]$ is feasible if there is an ex-post allocation rule $q : \Theta^n \to X$ with $Q_i(\theta_i) = E_{\theta_{-i}}[q_i(\theta_i, \theta_{-i})]$ for every agent $i$ and every type $\theta_i$.
--
--   **Formalization Note** $q$ is measurable and $X$-valued on all of $\mathbb R^n$.
-- source:
--   Li, Qiu, Allocating Resources under Strategic Misrepresentation, arXiv:2603.04173v1, Definition 1, p. 22

import Mathlib
import Definitions.hex_01.hex_60.Def_StratMisrep_Mechanism

namespace StratMisrep

open MeasureTheory

/-- **Definition 1 (feasibility)** (arXiv:2603.04173v1, Definition 1, p. 22). An interim
allocation rule `𝐐 = (Qᵢ)ᵢ` with `Qᵢ : Θ → [0, 1]` is feasible if there is an ex-post allocation
rule `q : Θⁿ → X` with `Qᵢ(θᵢ) = E_{θ₋ᵢ}[qᵢ(θᵢ, θ₋ᵢ)]` for every agent `i` and every type `θᵢ`.

**Formalization Note** `q` is measurable and `X`-valued on all of `ℝⁿ` (its values off `Θⁿ` are
never used); the expectation over `θ₋ᵢ` is the integral over the profile law with coordinate `i`
replaced by `θᵢ`. -/
def InterimFeasible (D : CHMSPricing.SpmMatroid.ValueDist) (n k : ℕ) (Q : Fin n → ℝ → ℝ) : Prop :=
  (∀ i, ∀ θ ∈ Set.Icc D.lo D.hi, 0 ≤ Q i θ ∧ Q i θ ≤ 1) ∧
    ∃ q : (Fin n → ℝ) → Fin n → ℝ, Measurable q ∧ (∀ θ, q θ ∈ AllocSet n k) ∧
      ∀ i, ∀ θi ∈ Set.Icc D.lo D.hi, Q i θi = ∫ θ, q (Function.update θ i θi) i ∂(profileLaw D n)

end StratMisrep


