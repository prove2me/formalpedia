-- Prove2me | Definitions.hex_4c.hex_a1.Def_Chemotaxis_Paper2_IntervalDomainL2UniquenessCertificate
-- name    : Chemotaxis_Paper2_IntervalDomainL2UniquenessCertificate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:53:25.642988+00:00
-- url     : https://prove2.me/theorems/4ca1419f-8dc6-534b-9cc1-0602619ee2ea
-- title:
--   A Gronwall inequality for a function with a bounded right derivative
-- statement:
--   Let $E,E':\mathbb R\to\mathbb R$ be functions and let $K,s,t$ be real numbers with $s\le t$. No object is defined in this bundle. One auxiliary statement is given.
--
--   Assume that $E$ is continuous on the closed interval $[s,t]$. Assume that for every $\tau\in[s,t)$ the function $E$ has the right derivative $E'(\tau)$ at $\tau$, that is, $E$ is differentiable within $[\tau,\infty)$ at $\tau$ with derivative $E'(\tau)$. Assume that
--   $$
--   E'(\tau)\le K\,E(\tau)\qquad\text{for every }\tau\in[s,t).
--   $$
--   Then
--   $$
--   E(t)\,\le\,E(s)\,\exp\bigl(K\,(t-s)\bigr).
--   $$
--
--   The inequality is the Gronwall bound for a function whose right derivative is dominated by a multiple of the function itself. In the form stated it needs no sign condition on $E$ or on $K$. It converts a differential inequality for an energy into an exponential bound between two times.
-- source:
--   Chemotaxis/Paper2/IntervalDomainL2UniquenessCertificate.lean, lines 69-93, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

set_option maxSynthPendingDepth 3

section
open scoped Topology
namespace Chemotaxis.Paper2
noncomputable section
/-- **Grönwall step (proved in full).**  If `E` is continuous on `[s, t]`,
nonnegative, has a right derivative `E' τ` at every `τ ∈ [s, t)` bounded by
`E' τ ≤ K · E τ` with `0 ≤ K`, then `E t ≤ E s · exp (K (t - s))`.

This is the analytic heart of the L² energy uniqueness method; it is derived
honestly from Mathlib's `le_gronwallBound_of_liminf_deriv_right_le` with `ε = 0`,
for which `gronwallBound δ K 0 x = δ * exp (K * x)`. -/
theorem intervalDomainL2_gronwall_exp_of_diffIneq
    {E E' : ℝ → ℝ} {K s t : ℝ}
    (hst : s ≤ t)
    (hcont : ContinuousOn E (Set.Icc s t))
    (hderiv : ∀ τ ∈ Set.Ico s t, HasDerivWithinAt E (E' τ) (Set.Ici τ) τ)
    (hbound : ∀ τ ∈ Set.Ico s t, E' τ ≤ K * E τ) :
    E t ≤ E s * Real.exp (K * (t - s)) := by
  -- Apply Grönwall with δ = E s, ε = 0.
  have hgr :=
    le_gronwallBound_of_liminf_deriv_right_le (f := E) (f' := E')
      (δ := E s) (K := K) (ε := 0) (a := s) (b := t)
      hcont
      (fun τ hτ r hr => (hderiv τ hτ).liminf_right_slope_le hr)
      (le_refl (E s))
      (fun τ hτ => by simpa using hbound τ hτ)
      t ⟨hst, le_refl t⟩
  -- `gronwallBound (E s) K 0 (t - s) = E s * exp (K * (t - s))`.
  rwa [gronwallBound_ε0] at hgr
end
end Chemotaxis.Paper2
end


