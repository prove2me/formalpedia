-- Prove2me | Definitions.hex_9b.hex_3c.Def_ProphetLDP_V
-- name    : ProphetLDP_V
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:17:49.350645+00:00
-- url     : https://prove2.me/theorems/9b3c5ee0-8259-5300-a4fb-a42da951ce7e
-- title:
--   Non-private benchmarks: optimal stopping value V(X) (eq. (3)) and prophet value M(X) (eq. (5))
-- statement:
--   For independent values $X_i\sim F_i$:
--   - $\mathcal V(X)=\sup_{\tau\in\mathcal T(n)}\mathbb E[X_\tau]$ (eq. (3)), over stopping rules adapted to $\sigma(X_{1:i})$, with $X_\infty=0$;
--   - $\mathcal M(X)=\mathbb E[\max_{i\in[n]}X_i]$ (eq. (5)).
--
--   **Formalization Note.** The values are the coordinates of $\omega\in\mathbb R_{\ge0}^n$ under the product law `Measure.pi F`. Expectations are lower integrals in $[0,\infty]$. The paper's $\max$ in (3) is attained (Chow et al.); the Lean value is the supremum.
-- source:
--   Azize, Molina, Richard and Perchet, Prophet Inequalities under Local Differential Privacy, arXiv:2606.21524v1, §3.2, eqs. (3) and (5), p. 7

import Mathlib
import Definitions.hex_a7.hex_02.Def_ProphetLDP_IsStoppingRule

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace ProphetLDP

/-!
# The non-private benchmarks: optimal stopping value `V(X)` and prophet value `M(X)`

Azize, Molina, Richard and Perchet, *Prophet Inequalities under Local Differential Privacy*,
arXiv:2606.21524v1, §3.2, eqs. (3) and (5), p. 7 (PDF 8).

"The optimal strategy for the decision maker is given by the stopping rule `τ* ∈ T(n)` that reaches the
maximum expected value `V(X)` at stopping time, `V(X) = max_{τ∈T(n)} E[X_τ]` (3)." "If the prophet knows all
the values in advance, then the best it can do is select the maximum when it arrives, achieving the
performance of `M(X) = E[max_{i∈[n]} (X_i)]` (5)."

**Formalization Note.**
* The values are the coordinates of `ω : Fin n → ℝ≥0` under the product law `Measure.pi F`
  (independent `X_i ∼ F i`).
* `V F` is the supremum of `E[X_τ]` over the stopping rules adapted to `σ(X_{1:i})`
  (`IsStoppingRule`); the paper's `max` is attained (Chow et al.), the Lean value is the supremum.
  Expectations are lower Lebesgue integrals in `[0, ∞]` (no integrability side condition).
* `M F = E[max_i X_i]`, in `[0, ∞]`.
-/

/-- The optimal non-private stopping value `V(X) = sup_{τ ∈ T(n)} E[X_τ]` (eq. (3)). -/
noncomputable def V {n : ℕ} (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ⨆ (τ : (Fin n → ℝ≥0) → WithTop (Fin n))
    (_ : IsStoppingRule (fun i (ω : Fin n → ℝ≥0) => ω i) τ),
    ∫⁻ ω, stopped (fun i ω => ω i) τ ω ∂(Measure.pi F)

/-- The prophet value `M(X) = E[max_i X_i]` (eq. (5)). -/
noncomputable def M {n : ℕ} (F : Fin n → Measure ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ ω, ⨆ i : Fin n, ((ω i : ℝ≥0) : ℝ≥0∞) ∂(Measure.pi F)

end ProphetLDP


