-- Prove2me | Definitions.hex_e1.hex_6c.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientL2
-- name    : Chemotaxis_Paper1_WholeLineWeightedRegularityHeatGradientL2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T23:33:56.063288+00:00
-- url     : https://prove2.me/theorems/e16c8d83-3be8-5f3d-9a33-65dd42950434
-- title:
--   Signed Weighted Heat Gradient Kernel on the Whole Line
-- statement:
--   For real $\eta,c$ and positive lag $r$, let $G_r$ denote the whole-line heat kernel. The signed kernel and its common absolute row and column mass are
--   $$
--   K_r(x,y)=e^{(\eta^2-c\eta)r}G_r'\bigl(x+(c-2\eta)r-y\bigr),\qquad
--   M_r=\frac{e^{(\eta^2-c\eta)r}}{\sqrt{\pi r}}.
--   $$
--   The kernel and its absolute value are jointly measurable. For every $x\in\mathbb R$ the absolute row is integrable in $y$, and for every $y\in\mathbb R$ the absolute column is integrable in $x$, both with integral $M_r\ge0$. The normalization uses $2/\sqrt{4\pi r}=1/\sqrt{\pi r}$. Every signed row belongs to $L^2(\mathbb R)$ and is integrable against each real $L^2$ input in the sense that their product is integrable. The collection defines the positive-lag gradient as a bounded linear operator on real $L^2(\mathbb R)$ and extends the family by the zero operator for $r\le0$.
--
--   The common absolute mass supplies the Schur bound for the integral operator that represents the first spatial derivative of the exponentially conjugated moving heat flow.
-- source:
--   Chemotaxis/Paper1/WholeLineWeightedRegularityHeatGradientL2.lean, lines 21-496, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_41.hex_70.Def_Chemotaxis_Paper1_WholeLineWeightedRegularityL2Semigroup
import Mathlib

set_option maxSynthPendingDepth 3

section
open Chemotaxis.PDE
open Filter MeasureTheory Set Topology
open scoped RealInnerProductSpace
noncomputable section
namespace Chemotaxis.Paper1
/-- The signed convolution kernel of the first spatial derivative of the
conjugated moving heat flow. -/
def weightedMovingHeatGradientKernel
    (eta c t x y : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t *
    deriv (fun z : ℝ => heatKernel t z)
      (x + (c - 2 * eta) * t - y)
/-- The sharp `L²` Schur mass of the conjugated heat-gradient kernel. -/
def weightedMovingHeatGradientMass (eta c t : ℝ) : ℝ :=
  weightedMovingHeatGrowth eta c t /
    Real.sqrt (Real.pi * t)
theorem weightedMovingHeatGradientKernel_measurable
    {eta c t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry
      (weightedMovingHeatGradientKernel eta c t)) := by
  unfold weightedMovingHeatGradientKernel Function.uncurry
  simp_rw [deriv_heatKernel ht]
  unfold heatKernel
  fun_prop
theorem weightedMovingHeatGradientKernel_abs_measurable
    {eta c t : ℝ} (ht : 0 < t) :
    Measurable (Function.uncurry
      (fun x y => |weightedMovingHeatGradientKernel eta c t x y|)) :=
  (weightedMovingHeatGradientKernel_measurable
    (eta := eta) (c := c) ht).abs
 theorem weightedMovingHeatGradient_sqrt_identity
    {t : ℝ} (ht : 0 < t) :
    2 / Real.sqrt (4 * Real.pi * t) =
      1 / Real.sqrt (Real.pi * t) := by
  have hpit : 0 < Real.pi * t := by positivity
  have hs : 0 < Real.sqrt (Real.pi * t) := Real.sqrt_pos.mpr hpit
  have hs4 : Real.sqrt (4 * Real.pi * t) =
      2 * Real.sqrt (Real.pi * t) := by
    rw [show 4 * Real.pi * t = 4 * (Real.pi * t) by ring,
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
    norm_num
  rw [hs4]
  field_simp [ne_of_gt hs]
theorem weightedMovingHeatGradientKernel_abs_row_integrable
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) :
    Integrable
      (fun y => |weightedMovingHeatGradientKernel eta c t x y|) volume := by
  have hbase := (heatKernel_deriv_abs_integrable ht).comp_neg.comp_add_right
    (-(x + (c - 2 * eta) * t))
  have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
  have hscaled := hbase.const_mul (weightedMovingHeatGrowth eta c t)
  refine hscaled.congr (Eventually.of_forall fun y => ?_)
  simp only [weightedMovingHeatGradientKernel, abs_mul, abs_of_nonneg hg]
  congr 2
  ring_nf
theorem weightedMovingHeatGradientKernel_abs_row_mass
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) :
    (∫ y : ℝ, |weightedMovingHeatGradientKernel eta c t x y|) =
      weightedMovingHeatGradientMass eta c t := by
  have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
  unfold weightedMovingHeatGradientKernel weightedMovingHeatGradientMass
  rw [show (fun y : ℝ =>
      |weightedMovingHeatGrowth eta c t *
        deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
      fun y => weightedMovingHeatGrowth eta c t *
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)| by
    funext y
    rw [abs_mul, abs_of_nonneg hg]]
  rw [integral_const_mul]
  let a := x + (c - 2 * eta) * t
  let F : ℝ → ℝ := fun z =>
    |deriv (fun w : ℝ => heatKernel t w) z|
  have hshift : (∫ y : ℝ,
      |deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * eta) * t - y)|) =
      ∫ z : ℝ, F z := by
    calc
      (∫ y : ℝ,
          |deriv (fun z : ℝ => heatKernel t z)
            (x + (c - 2 * eta) * t - y)|) =
          ∫ y : ℝ, F (-(y - a)) := by
            apply integral_congr_ae
            filter_upwards with y
            dsimp [F, a]
            congr 2
            ring
      _ = ∫ q : ℝ, F (-q) :=
        integral_sub_right_eq_self (fun q => F (-q)) a
      _ = ∫ z : ℝ, F z := integral_neg_eq_self F volume
  rw [hshift]
  change weightedMovingHeatGrowth eta c t *
      (∫ z : ℝ, |deriv (fun w : ℝ => heatKernel t w) z|) = _
  rw [heatKernel_deriv_abs_integral ht,
    weightedMovingHeatGradient_sqrt_identity ht]
  ring
theorem weightedMovingHeatGradientKernel_abs_col_integrable
    {eta c t : ℝ} (ht : 0 < t) (y : ℝ) :
    Integrable
      (fun x => |weightedMovingHeatGradientKernel eta c t x y|) volume := by
  have hbase := (heatKernel_deriv_abs_integrable ht).comp_add_right
    ((c - 2 * eta) * t - y)
  have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
  have hscaled := hbase.const_mul (weightedMovingHeatGrowth eta c t)
  refine hscaled.congr (Eventually.of_forall fun x => ?_)
  simp only [weightedMovingHeatGradientKernel, abs_mul, abs_of_nonneg hg]
  congr 2
  ring_nf
theorem weightedMovingHeatGradientKernel_abs_col_mass
    {eta c t : ℝ} (ht : 0 < t) (y : ℝ) :
    (∫ x : ℝ, |weightedMovingHeatGradientKernel eta c t x y|) =
      weightedMovingHeatGradientMass eta c t := by
  have hg : 0 ≤ weightedMovingHeatGrowth eta c t := Real.exp_nonneg _
  unfold weightedMovingHeatGradientKernel weightedMovingHeatGradientMass
  rw [show (fun x : ℝ =>
      |weightedMovingHeatGrowth eta c t *
        deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
      fun x => weightedMovingHeatGrowth eta c t *
        |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)| by
    funext x
    rw [abs_mul, abs_of_nonneg hg]]
  rw [integral_const_mul]
  have htranslate :
      (∫ x : ℝ, |deriv (fun z : ℝ => heatKernel t z)
        (x + (c - 2 * eta) * t - y)|) =
      ∫ z : ℝ, |deriv (fun w : ℝ => heatKernel t w) z| := by
    let F : ℝ → ℝ := fun z =>
      |deriv (fun w : ℝ => heatKernel t w) z|
    calc
      (∫ x : ℝ, |deriv (fun z : ℝ => heatKernel t z)
          (x + (c - 2 * eta) * t - y)|) =
          ∫ x : ℝ, F (x + ((c - 2 * eta) * t - y)) := by
            apply integral_congr_ae
            filter_upwards with x
            dsimp [F]
            congr 2
            ring
      _ = ∫ z : ℝ, F z := integral_add_right_eq_self _ _
  rw [htranslate, heatKernel_deriv_abs_integral ht,
    weightedMovingHeatGradient_sqrt_identity ht]
  ring
theorem weightedMovingHeatGradientKernel_row_memLp_two
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) :
    MemLp (weightedMovingHeatGradientKernel eta c t x) 2 volume := by
  let a := x + (c - 2 * eta) * t
  have hmpNeg : MeasurePreserving (fun y : ℝ => -y) volume volume :=
    Measure.measurePreserving_neg volume
  have hmpAdd : MeasurePreserving (fun y : ℝ => a + y) volume volume :=
    measurePreserving_add_left volume a
  have hcomp := (heatKernel_deriv_memLp_two ht).comp_measurePreserving
    (hmpAdd.comp hmpNeg)
  have hscaled := hcomp.const_mul (weightedMovingHeatGrowth eta c t)
  exact hscaled
theorem weightedMovingHeatGradientKernel_row_mul_l2_integrable
    {eta c t : ℝ} (ht : 0 < t) (x : ℝ) (Z : WholeLineRealL2) :
    Integrable
      (fun y => weightedMovingHeatGradientKernel eta c t x y * Z y)
      volume := by
  have hmul := (weightedMovingHeatGradientKernel_row_memLp_two
    (eta := eta) (c := c) ht x).integrable_mul (Lp.memLp Z)
  exact hmul
theorem weightedMovingHeatGradientMass_nonneg
    {eta c t : ℝ} (_ht : 0 < t) :
    0 ≤ weightedMovingHeatGradientMass eta c t := by
  unfold weightedMovingHeatGradientMass
  exact div_nonneg (Real.exp_nonneg _) (Real.sqrt_nonneg _)
/-- Concrete signed-Schur data for the first spatial heat derivative. -/
theorem weightedMovingHeatGradientSchurData
    (eta c t : ℝ) (ht : 0 < t) :
    WholeLineL2SchurKernelData
      (weightedMovingHeatGradientKernel eta c t)
      (weightedMovingHeatGradientMass eta c t) where
  mass_nonneg := weightedMovingHeatGradientMass_nonneg ht
  kernel_measurable := weightedMovingHeatGradientKernel_measurable ht
  absKernel_measurable := weightedMovingHeatGradientKernel_abs_measurable ht
  abs_row_integrable := weightedMovingHeatGradientKernel_abs_row_integrable ht
  abs_row_mass := weightedMovingHeatGradientKernel_abs_row_mass ht
  abs_col_integrable := weightedMovingHeatGradientKernel_abs_col_integrable ht
  abs_col_mass := weightedMovingHeatGradientKernel_abs_col_mass ht
  row_mul_l2_integrable := weightedMovingHeatGradientKernel_row_mul_l2_integrable ht
/-- The positive-time first spatial derivative of the conjugated moving heat
flow as a continuous linear map on `L²(ℝ)`. -/
def weightedMovingHeatGradientL2CLM
    (eta c t : ℝ) (ht : 0 < t) :
    WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
  (weightedMovingHeatGradientSchurData eta c t ht).toCLM
/-- Totalized first spatial heat-gradient family: its value at nonpositive
time is zero. -/
def weightedMovingHeatL2Gradient (eta c r : ℝ) :
    WholeLineRealL2 →L[ℝ] WholeLineRealL2 :=
  if hr : 0 < r then weightedMovingHeatGradientL2CLM eta c r hr else 0
@[simp]
theorem weightedMovingHeatL2Gradient_zero (eta c : ℝ) :
    weightedMovingHeatL2Gradient eta c 0 = 0 := by
  simp [weightedMovingHeatL2Gradient]
end Chemotaxis.Paper1
end
end


