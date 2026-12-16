-- Prove2me | Definitions.hex_d3.hex_d5.Def_Chemotaxis_Paper1_WaveAuxMap
-- name    : Chemotaxis_Paper1_WaveAuxMap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T20:49:56.866266+00:00
-- url     : https://prove2.me/theorems/d3d51e5f-7a97-504a-bd9d-4b64dee40e74
-- title:
--   Characteristic roots and the whole-line Green kernel
-- statement:
--   For real parameters $c$ and $\lambda$, define $\delta=\sqrt{c^2+4\lambda}$ and $r_\pm=(-c\pm\delta)/2$. In these definitions the real square root is zero for a negative radicand and the reciprocal of zero is taken as zero. The Green kernel $K_\lambda$ and its branchwise derivative $J_\lambda$ are defined on $\mathbb R$ by
--   $$
--   \bigl(K_\lambda(z),J_\lambda(z)\bigr)=\begin{cases}
--   \delta^{-1}e^{r_+z}(1,r_+),&z\le0,\\
--   \delta^{-1}e^{r_-z}(1,r_-),&z>0.
--   \end{cases}
--   $$
--   The auxiliary root identities give $r_++r_-=-c$ for all parameters. If $\lambda>0$, then $\delta>0$, $\delta^2=c^2+4\lambda$, $\delta>|c|$, $r_+>0>r_-$, $r_+r_-=-\lambda$, and $r_\pm^2+cr_\pm=\lambda$. Under the same restriction, $K_\lambda(z)>0$ and hence $K_\lambda(z)\ge0$ for every $z$. The kernel is integrable on $(-\infty,0]$, on $(0,\infty)$, and on the whole line.
--
--   These definitions supply the exponential branches for the whole-line Green representation. The auxiliary facts record the characteristic relations and the positivity and integrability of its kernel.
-- source:
--   Chemotaxis/Paper1/WaveAuxMap.lean, lines 36-172, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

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
open Filter Topology MeasureTheory Real
noncomputable section
namespace Chemotaxis.Paper1
/-- Discriminant `δ = √(c² + 4λ)` of the characteristic polynomial. -/
def greenDelta (c lam : ℝ) : ℝ := Real.sqrt (c ^ 2 + 4 * lam)
/-- Positive characteristic root `r₊ = (−c + δ)/2`. -/
def greenRootPlus (c lam : ℝ) : ℝ := (-c + greenDelta c lam) / 2
/-- Negative characteristic root `r₋ = (−c − δ)/2`. -/
def greenRootMinus (c lam : ℝ) : ℝ := (-c - greenDelta c lam) / 2
end Chemotaxis.Paper1
end
end

section
open Filter Topology MeasureTheory Real
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
theorem greenDelta_pos (hlam : 0 < lam) : 0 < greenDelta c lam := by
  unfold greenDelta
  apply Real.sqrt_pos.mpr
  nlinarith [sq_nonneg c]
theorem greenDelta_sq (hlam : 0 < lam) :
    greenDelta c lam ^ 2 = c ^ 2 + 4 * lam := by
  unfold greenDelta
  rw [Real.sq_sqrt]; nlinarith [sq_nonneg c]
/-- `δ > |c|`, hence `r₊ > 0`. -/
theorem greenDelta_gt_abs (hlam : 0 < lam) : |c| < greenDelta c lam := by
  have hδ := greenDelta_pos (c := c) hlam
  have hsq := greenDelta_sq (c := c) hlam
  have : c ^ 2 < greenDelta c lam ^ 2 := by nlinarith
  nlinarith [abs_nonneg c, sq_abs c, hδ, this]
theorem greenRootPlus_pos (hlam : 0 < lam) : 0 < greenRootPlus c lam := by
  have hgt := greenDelta_gt_abs (c := c) hlam
  have h := le_abs_self c
  have hpos : 0 < -c + greenDelta c lam := by linarith
  unfold greenRootPlus
  linarith
theorem greenRootMinus_neg (hlam : 0 < lam) : greenRootMinus c lam < 0 := by
  have hgt := greenDelta_gt_abs (c := c) hlam
  have h := neg_abs_le c
  have hneg : -c - greenDelta c lam < 0 := by linarith
  unfold greenRootMinus
  linarith
/-- Vieta: `r₊ + r₋ = −c`. -/
theorem greenRoots_add : greenRootPlus c lam + greenRootMinus c lam = -c := by
  unfold greenRootPlus greenRootMinus; ring
/-- Vieta: `r₊ · r₋ = −λ`. -/
theorem greenRoots_mul (hlam : 0 < lam) :
    greenRootPlus c lam * greenRootMinus c lam = -lam := by
  unfold greenRootPlus greenRootMinus
  have hsq := greenDelta_sq (c := c) hlam
  field_simp
  nlinarith [hsq]
/-- Each root solves the characteristic equation `s² + c s − λ = 0`,
in the `Lλ`-friendly form `s² + c s = λ`. -/
theorem greenRootPlus_char (hlam : 0 < lam) :
    greenRootPlus c lam ^ 2 + c * greenRootPlus c lam = lam := by
  have hadd := greenRoots_add (c := c) (lam := lam)
  have hmul := greenRoots_mul (c := c) hlam
  linear_combination greenRootPlus c lam * hadd - hmul
theorem greenRootMinus_char (hlam : 0 < lam) :
    greenRootMinus c lam ^ 2 + c * greenRootMinus c lam = lam := by
  have hadd := greenRoots_add (c := c) (lam := lam)
  have hmul := greenRoots_mul (c := c) hlam
  linear_combination greenRootMinus c lam * hadd - hmul
/-- Green kernel `Kλ(z) = (1/δ)·exp(r₊ z)` for `z ≤ 0`, `(1/δ)·exp(r₋ z)`
for `z ≥ 0`.  (At `z = 0` both branches agree, value `1/δ`.) -/
def greenKernel (c lam z : ℝ) : ℝ :=
  if z ≤ 0 then (greenDelta c lam)⁻¹ * Real.exp (greenRootPlus c lam * z)
  else (greenDelta c lam)⁻¹ * Real.exp (greenRootMinus c lam * z)
/-- Derivative of `Kλ` away from the kink: `(r±/δ)·exp(r± z)`. -/
def greenKernelDeriv (c lam z : ℝ) : ℝ :=
  if z ≤ 0 then
    (greenDelta c lam)⁻¹ * greenRootPlus c lam * Real.exp (greenRootPlus c lam * z)
  else
    (greenDelta c lam)⁻¹ * greenRootMinus c lam * Real.exp (greenRootMinus c lam * z)
/-- `Kλ` is strictly positive everywhere. -/
theorem greenKernel_pos (hlam : 0 < lam) (z : ℝ) : 0 < greenKernel c lam z := by
  unfold greenKernel
  have hδ : 0 < (greenDelta c lam)⁻¹ := inv_pos.mpr (greenDelta_pos (c := c) hlam)
  split
  · exact mul_pos hδ (Real.exp_pos _)
  · exact mul_pos hδ (Real.exp_pos _)
theorem greenKernel_nonneg (hlam : 0 < lam) (z : ℝ) : 0 ≤ greenKernel c lam z :=
  (greenKernel_pos hlam z).le
theorem greenKernel_integrableOn_Iic (hlam : 0 < lam) :
    IntegrableOn (greenKernel c lam) (Set.Iic 0) := by
  have hr := greenRootPlus_pos (c := c) hlam
  have hbase : IntegrableOn
      (fun z => (greenDelta c lam)⁻¹ * Real.exp (greenRootPlus c lam * z))
      (Set.Iic 0) :=
    (integrableOn_exp_mul_Iic (a := greenRootPlus c lam) hr 0).const_mul _
  refine IntegrableOn.congr_fun hbase ?_ measurableSet_Iic
  intro z hz
  rw [Set.mem_Iic] at hz
  simp only [greenKernel, if_pos hz]
theorem greenKernel_integrableOn_Ioi (hlam : 0 < lam) :
    IntegrableOn (greenKernel c lam) (Set.Ioi 0) := by
  have hr := greenRootMinus_neg (c := c) hlam
  have hbase : IntegrableOn
      (fun z => (greenDelta c lam)⁻¹ * Real.exp (greenRootMinus c lam * z))
      (Set.Ioi 0) :=
    (integrableOn_exp_mul_Ioi (a := greenRootMinus c lam) hr 0).const_mul _
  refine IntegrableOn.congr_fun hbase ?_ measurableSet_Ioi
  intro z hz
  rw [Set.mem_Ioi] at hz
  simp only [greenKernel, if_neg (not_le.mpr hz)]
/-- `Kλ` is integrable on the whole line. -/
theorem greenKernel_integrable (hlam : 0 < lam) :
    Integrable (greenKernel c lam) := by
  have hIic := greenKernel_integrableOn_Iic (c := c) hlam
  have hIoi := greenKernel_integrableOn_Ioi (c := c) hlam
  have hsplit : (Set.univ : Set ℝ) = Set.Iic 0 ∪ Set.Ioi 0 := by
    ext x
    simp only [Set.mem_univ, Set.mem_union, Set.mem_Iic, Set.mem_Ioi, true_iff]
    exact le_or_gt x 0
  rw [← integrableOn_univ, hsplit]
  exact hIic.union hIoi
end Chemotaxis.Paper1
end
end


