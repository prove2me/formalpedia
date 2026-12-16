-- Prove2me | Definitions.hex_83.hex_2f.Def_Chemotaxis_Paper1_WaveConvRepr
-- name    : Chemotaxis_Paper1_WaveConvRepr
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:09:23.791434+00:00
-- url     : https://prove2.me/theorems/832f0f6d-e307-5393-98fc-7810caa3382e
-- title:
--   Two-sided representation of the Green convolution
-- statement:
--   For any real-valued function $G$ on $\mathbb R$ and any $x\in\mathbb R$, the integrand $K_\lambda(x-y)G(y)$ equals $\delta^{-1}e^{r_-x}e^{-r_-y}G(y)$ on $(-\infty,x]$ and $\delta^{-1}e^{r_+x}e^{-r_+y}G(y)$ on $(x,\infty)$. If the convolution integrand is integrable on both half-lines, then
--   $$
--   \int_{\mathbb R}K_\lambda(x-y)G(y)\,dy
--   =\delta^{-1}\left(e^{r_-x}\int_{(-\infty,x]}e^{-r_-y}G(y)\,dy+e^{r_+x}\int_{(x,\infty)}e^{-r_+y}G(y)\,dy\right).
--   $$
--
--   These auxiliary identities identify the whole-line convolution with the two weighted tail integrals at the observation point.
-- source:
--   Chemotaxis/Paper1/WaveConvRepr.lean, lines 43-119, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_8f.hex_8c.Def_Chemotaxis_Paper1_WaveGreenIdentity
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Filter Topology MeasureTheory Real Set intervalIntegral
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- On `Iic x` the kernel `Kλ(x−y)` is the `r₋` branch, so the integrand equals
`(1/δ)·e^{r₋ x}·(e^{−r₋ y}·G y)`. -/
theorem kernel_eqOn_Iic (G : ℝ → ℝ) (x : ℝ) :
    Set.EqOn (fun y => greenKernel c lam (x - y) * G y)
      (fun y => (greenDelta c lam)⁻¹ * Real.exp (greenRootMinus c lam * x)
        * gWeight (greenRootMinus c lam) G y) (Set.Iic x) := by
  intro y hy
  have hyx : y ≤ x := by simpa using hy
  -- Reduce both kernel branches to the `r₋(x−y)` exponential: at the kink
  -- `x−y = 0` both branch values coincide (`exp 0 = 1`), so we may pick `r₋`.
  have hkern : greenKernel c lam (x - y)
      = (greenDelta c lam)⁻¹ * Real.exp (greenRootMinus c lam * (x - y)) := by
    simp only [greenKernel]
    by_cases hz : x - y ≤ 0
    · have hz0 : x - y = 0 := le_antisymm hz (by linarith)
      rw [if_pos hz, hz0]; simp
    · rw [if_neg hz]
  simp only [gWeight]
  rw [hkern]
  rw [show greenRootMinus c lam * (x - y)
      = greenRootMinus c lam * x + (-greenRootMinus c lam) * y by ring,
    Real.exp_add]
  ring
/-- On `Ioi x` the kernel `Kλ(x−y)` is the `r₊` branch, so the integrand equals
`(1/δ)·e^{r₊ x}·(e^{−r₊ y}·G y)`. -/
theorem kernel_eqOn_Ioi (G : ℝ → ℝ) (x : ℝ) :
    Set.EqOn (fun y => greenKernel c lam (x - y) * G y)
      (fun y => (greenDelta c lam)⁻¹ * Real.exp (greenRootPlus c lam * x)
        * gWeight (greenRootPlus c lam) G y) (Set.Ioi x) := by
  intro y hy
  have hxy : x < y := by simpa using hy
  have hz : x - y ≤ 0 := by linarith
  simp only [greenKernel, gWeight]
  rw [if_pos hz]
  rw [show greenRootPlus c lam * (x - y)
      = greenRootPlus c lam * x + (-greenRootPlus c lam) * y by ring,
    Real.exp_add]
  ring
/-- **Step 1.** The kernel convolution equals the explicit two-sided split
`greenConv c λ G x`. -/
theorem kernelConv_eq_greenConv (G : ℝ → ℝ) (x : ℝ)
    (hIic : IntegrableOn (fun y => greenKernel c lam (x - y) * G y) (Set.Iic x))
    (hIoi : IntegrableOn (fun y => greenKernel c lam (x - y) * G y) (Set.Ioi x)) :
    (∫ y, greenKernel c lam (x - y) * G y) = greenConv c lam G x := by
  -- Split ℝ = Iic x ∪ Ioi x.
  have hfi : Integrable (fun y => greenKernel c lam (x - y) * G y) := by
    rw [← integrableOn_univ,
      show (Set.univ : Set ℝ) = Set.Iic x ∪ Set.Ioi x by
        ext y; constructor
        · intro _; rcases le_or_gt y x with h | h
          · exact Or.inl h
          · exact Or.inr h
        · intro _; trivial]
    exact hIic.union hIoi
  have hsplit := MeasureTheory.integral_add_compl
    (s := Set.Iic x) measurableSet_Iic hfi
  simp only [Set.compl_Iic] at hsplit
  -- Left branch (Iic x): factor e^{r₋ x}.
  have hLeft : ∫ y in Set.Iic x, greenKernel c lam (x - y) * G y
      = (greenDelta c lam)⁻¹ * Real.exp (greenRootMinus c lam * x)
          * tailLo (greenRootMinus c lam) G x := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Iic
      (kernel_eqOn_Iic (c := c) (lam := lam) G x)]
    rw [MeasureTheory.integral_const_mul]
    rfl
  -- Right branch (Ioi x): factor e^{r₊ x}.
  have hRight : ∫ y in Set.Ioi x, greenKernel c lam (x - y) * G y
      = (greenDelta c lam)⁻¹ * Real.exp (greenRootPlus c lam * x)
          * tailHi (greenRootPlus c lam) G x := by
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
      (kernel_eqOn_Ioi (c := c) (lam := lam) G x)]
    rw [MeasureTheory.integral_const_mul]
    rfl
  rw [← hsplit, hLeft, hRight, greenConv]
  ring
end Chemotaxis.Paper1
end
end


