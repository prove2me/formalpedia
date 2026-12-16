-- Prove2me | Definitions.hex_31.hex_eb.Def_Chemotaxis_Paper2_IntervalDomainWeightedGradientEstimate
-- name    : Chemotaxis_Paper2_IntervalDomainWeightedGradientEstimate
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:55:56.726738+00:00
-- url     : https://prove2.me/theorems/31ebeed5-cf41-557a-893a-a61107bcc1e3
-- title:
--   A Young inequality for the elliptic source and the associated constants of the weighted gradient estimate
-- statement:
--   Let $\mu,\nu>0$ and $q>1$. The auxiliary fact stated in this bundle is the following Young type inequality with an explicit quantifier order. There exists a constant $C>0$ such that for all real numbers $A,B\ge0$
--   $$
--   \nu\,A\,B^{q-1}\le\frac{\mu}{2}\,B^{q}+C\,A^{q}.
--   $$
--   The constant $C$ depends only on $\mu$, $\nu$ and $q$, and the powers are real powers of nonnegative numbers.
--
--   Two constants are defined for a parameter record $p$ with elliptic parameters $\mu=\mu(p)>0$ and $\nu=\nu(p)>0$, and for a real number $q$. The Young coefficient is
--   $$
--   C_q=\begin{cases}\text{a fixed constant satisfying the inequality above for }(\mu,\nu,q), & q>1,\\ 1, & q\le1,\end{cases}
--   $$
--   where for $q>1$ one fixed constant is selected once and for all for each triple, so that $C_q$ depends only on the equation parameters $\mu,\nu$ and on $q$, and not on any solution or time horizon. The weighted gradient constant is
--   $$
--   D_q=\mu^{q}\cdot\frac{2C_q}{\mu}=2\,\mu^{q-1}C_q.
--   $$
--
--   The Young inequality bounds the mixed product $\nu AB^{q-1}$ by a small multiple of $B^{q}$ plus a multiple of $A^{q}$. The two constants are coefficients depending only on the equation parameters and the exponent $q$, and not on any solution or time horizon, intended for weighted estimates of the chemical gradient.
-- source:
--   Chemotaxis/Paper2/IntervalDomainWeightedGradientEstimate.lean, lines 332-616, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_5e.hex_eb.Def_Chemotaxis_Paper2_ChemotaxisParameters
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2
theorem elliptic_source_young_exists
    {mu nu q : ℝ} (hmu : 0 < mu) (hnu : 0 < nu) (hq : 1 < q) :
    ∃ C > 0, ∀ A B : ℝ, 0 ≤ A → 0 ≤ B →
      nu * A * B ^ (q - 1) ≤ mu / 2 * B ^ q + C * A ^ q := by
  let pH : ℝ := q / (q - 1)
  have hq1 : 0 < q - 1 := sub_pos.mpr hq
  have hpH : 1 < pH := by
    dsimp [pH]
    rw [one_lt_div hq1]
    linarith
  have hpHpos : 0 < pH := zero_lt_one.trans hpH
  have hpHne : pH ≠ 0 := ne_of_gt hpHpos
  have hconj : pH.HolderConjugate q := by
    rw [Real.holderConjugate_iff]
    refine ⟨hpH, ?_⟩
    dsimp [pH]
    field_simp [ne_of_gt hq1, ne_of_gt (zero_lt_one.trans hq)]
    ring
  let scale : ℝ := ((mu / 2) * pH) ^ (1 / pH)
  have hscale : 0 < scale := by
    dsimp [scale]
    exact Real.rpow_pos_of_pos (mul_pos (by positivity) hpHpos) _
  let C : ℝ := (nu / scale) ^ q / q
  have hC : 0 < C := by
    dsimp [C]
    exact div_pos (Real.rpow_pos_of_pos (div_pos hnu hscale) _) (zero_lt_one.trans hq)
  refine ⟨C, hC, ?_⟩
  intro A B hA hB
  have hleft : 0 ≤ scale * B ^ (q - 1) :=
    mul_nonneg hscale.le (Real.rpow_nonneg hB _)
  have hright : 0 ≤ nu * A / scale :=
    div_nonneg (mul_nonneg hnu.le hA) hscale.le
  have hY := Real.young_inequality_of_nonneg
    (a := scale * B ^ (q - 1)) (b := nu * A / scale) hleft hright hconj
  have hprod :
      (scale * B ^ (q - 1)) * (nu * A / scale) = nu * A * B ^ (q - 1) := by
    field_simp [ne_of_gt hscale]
  have hscalePow : scale ^ pH = (mu / 2) * pH := by
    dsimp [scale]
    rw [← Real.rpow_mul (mul_pos (by positivity) hpHpos).le]
    have hone : (1 / pH) * pH = 1 := by field_simp [hpHne]
    rw [hone, Real.rpow_one]
  have hBpow : (B ^ (q - 1)) ^ pH = B ^ q := by
    rw [← Real.rpow_mul hB]
    dsimp [pH]
    have : (q - 1) * (q / (q - 1)) = q := by field_simp [ne_of_gt hq1]
    rw [this]
  have hterm1 : (scale * B ^ (q - 1)) ^ pH / pH = mu / 2 * B ^ q := by
    rw [Real.mul_rpow hscale.le (Real.rpow_nonneg hB _), hscalePow, hBpow]
    field_simp [hpHne]
  have hterm2 : (nu * A / scale) ^ q / q = C * A ^ q := by
    have hbase : nu * A / scale = (nu / scale) * A := by ring
    rw [hbase, Real.mul_rpow (div_nonneg hnu.le hscale.le) hA]
    dsimp [C]
    ring
  calc
    nu * A * B ^ (q - 1) =
        (scale * B ^ (q - 1)) * (nu * A / scale) := hprod.symm
    _ ≤ (scale * B ^ (q - 1)) ^ pH / pH + (nu * A / scale) ^ q / q := hY
    _ = mu / 2 * B ^ q + C * A ^ q := by rw [hterm1, hterm2]
/-- A fixed Young coefficient for the elliptic source estimate.  The
definition depends only on the equation parameters and the exponent, not on
the solution or its time horizon. -/
def ellipticSourceYoungConstant (p : CM2Params) (q : ℝ) : ℝ :=
  if hq : 1 < q then
    Classical.choose (elliptic_source_young_exists p.hμ p.hν hq)
  else 1
/-- Explicit horizon-independent coefficient in the weighted elliptic
gradient estimate. -/
def intervalDomainWeightedGradientConstant (p : CM2Params) (q : ℝ) : ℝ :=
  p.μ ^ q * (2 * ellipticSourceYoungConstant p q / p.μ)
end Chemotaxis.Paper2
end
end


