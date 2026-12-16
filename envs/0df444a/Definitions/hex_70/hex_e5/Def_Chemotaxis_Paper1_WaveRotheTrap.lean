-- Prove2me | Definitions.hex_70.hex_e5.Def_Chemotaxis_Paper1_WaveRotheTrap
-- name    : Chemotaxis_Paper1_WaveRotheTrap
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:44:08.281681+00:00
-- url     : https://prove2.me/theorems/70e532fa-3ea7-520b-a8db-48b7ea190da6
-- title:
--   Bounded Convolution and the Cross-Frozen Implicit Source
-- statement:
--   For a kernel $K\colon\mathbb R\to\mathbb R$ and a bounded continuous $g\colon\mathbb R\to\mathbb R$, define the convolution value by
--   $$
--   (K*g)(x)=\int_{\mathbb R}K(x-y)g(y)\,dy=\int_{\mathbb R}K(z)g(x-z)\,dz.
--   $$
--   If $K$ is integrable, the shifted integrand has the integrable majorant $|K(z)|\|g\|_\infty$, and $|(K*g)(x)|\le\|K\|_{L^1}\|g\|_\infty$ for every $x$. For continuous integrable $K$, the original integrand is integrable at every $x$ and the convolution is defined as a bounded continuous function. Under these same hypotheses, convolution preserves subtraction pointwise and satisfies
--   $$
--   |(K*g_1)(x)-(K*g_2)(x)|\le\|K\|_{L^1}\|g_1-g_2\|_\infty
--   $$
--   for every $x$ and all bounded continuous $g_1,g_2$. For profiles $u,Z,W$ on $\mathbb R$, the source with drift frozen at $u$ is defined by
--   $$
--   R_W(y)=W(y)\bigl(1-W(y)^\alpha\bigr)+\lambda Z(y)-\chi\frac{d}{dy}\bigl(W(y)^mV_u'(y)\bigr).
--   $$
--   The associated implicit map convolves $R_W$ with the Green kernel $K_{c,\lambda}$. For any real-valued $G$ on $\mathbb R$ and any $x\in\mathbb R$, the translated Green convolution identity is
--   $$
--   \int_{\mathbb R}K_{c,\lambda}(x-y)G(y)\,dy=\int_{\mathbb R}K_{c,\lambda}(-t)G(x+t)\,dt.
--   $$
--
--   The convolution facts give supremum norm control of the Green inversion with respect to its source. The source definition identifies the reaction, preceding profile, and frozen flux contributions to the implicit step.
-- source:
--   Chemotaxis/Paper1/WaveRotheTrap.lean, lines 60-266, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
import Definitions.hex_b1.hex_55.Def_Chemotaxis_Paper1_WaveRotheStep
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
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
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
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real Set
open scoped BoundedContinuousFunction
noncomputable section
namespace Chemotaxis.Paper1
variable {c lam : ℝ}
/-- The raw convolution value `∫ y, K(x−y)·g(y) dy` for a kernel `K` and a
bounded-continuous `g`. -/
def kernelConvVal (K : ℝ → ℝ) (g : ℝ →ᵇ ℝ) (x : ℝ) : ℝ :=
  ∫ y, K (x - y) * g y
/-- Change of variables `∫ y, K(x−y)·g(y) = ∫ z, K(z)·g(x−z)`: the convolution
in `x`-independent-bound form (the integrand is dominated by the fixed
`z ↦ |K z|·‖g‖`). -/
theorem kernelConvVal_eq_shift (K : ℝ → ℝ) (g : ℝ →ᵇ ℝ) (x : ℝ) :
    kernelConvVal K g x = ∫ z, K z * g (x - z) := by
  unfold kernelConvVal
  have h := integral_sub_left_eq_self (fun z => K z * g (x - z)) (volume : Measure ℝ) x
  -- h : ∫ w, K (x - w) * g (x - (x - w)) = ∫ z, K z * g (x - z)
  simp only [sub_sub_cancel] at h
  exact h
/-- The `x`-independent dominating function `z ↦ |K z|·‖g‖` is integrable when
`K` is. -/
theorem kernelConv_dom_integrable {K : ℝ → ℝ} (hK_int : Integrable K)
    (g : ℝ →ᵇ ℝ) : Integrable (fun z => |K z| * ‖g‖) :=
  (hK_int.abs).mul_const _
/-- **PART A engine — boundedness.**  `|∫ y, K(x−y)·g(y)| ≤ (∫|K|)·‖g‖`. -/
theorem kernelConvVal_abs_le {K : ℝ → ℝ} (hK_int : Integrable K)
    (g : ℝ →ᵇ ℝ) (x : ℝ) :
    |kernelConvVal K g x| ≤ (∫ z, |K z|) * ‖g‖ := by
  rw [kernelConvVal_eq_shift K g x]
  -- |∫ z, K z * g(x-z)| ≤ ∫ z, |K z * g(x-z)| ≤ ∫ z, |K z| * ‖g‖ = (∫|K|)*‖g‖
  have hstep1 : |∫ z, K z * g (x - z)| ≤ ∫ z, |K z * g (x - z)| := by
    simpa [Real.norm_eq_abs] using
      norm_integral_le_integral_norm (μ := (volume : Measure ℝ))
        (fun z => K z * g (x - z))
  have hpt : ∀ z, |K z * g (x - z)| ≤ |K z| * ‖g‖ := by
    intro z
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (x - z))
      (abs_nonneg _)
  have hgshift_cont : Continuous (fun z : ℝ => g (x - z)) :=
    g.continuous.comp (by fun_prop)
  have hshift_int : Integrable (fun z => K z * g (x - z)) := by
    refine hK_int.mul_bdd (c := ‖g‖) hgshift_cont.aestronglyMeasurable ?_
    · exact Eventually.of_forall (fun z => by
        simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (x - z))
  have hmono : (∫ z, |K z * g (x - z)|) ≤ ∫ z, |K z| * ‖g‖ :=
    integral_mono hshift_int.abs (kernelConv_dom_integrable hK_int g) hpt
  calc |∫ z, K z * g (x - z)| ≤ ∫ z, |K z * g (x - z)| := hstep1
    _ ≤ ∫ z, |K z| * ‖g‖ := hmono
    _ = (∫ z, |K z|) * ‖g‖ := by rw [integral_mul_const]
/-- The convolution `x ↦ ∫ y, K(x−y)·g(y)` is continuous (change of variables to
the `x`-independent-bound form + `continuous_of_dominated`). -/
theorem kernelConvVal_continuous {K : ℝ → ℝ}
    (_hK_cont : Continuous K) (hK_int : Integrable K) (g : ℝ →ᵇ ℝ) :
    Continuous (kernelConvVal K g) := by
  have hEq : kernelConvVal K g = fun x => ∫ z, K z * g (x - z) := by
    funext x; exact kernelConvVal_eq_shift K g x
  rw [hEq]
  -- F x z := K z * g (x - z); dominated by |K z| * ‖g‖, continuous in x for each z.
  refine continuous_of_dominated
    (F := fun x z => K z * g (x - z)) (bound := fun z => |K z| * ‖g‖)
    ?_ ?_ (kernelConv_dom_integrable hK_int g) ?_
  · -- AE strong measurability in z, for each x
    intro x
    have hg_cont : Continuous (fun z => g (x - z)) :=
      g.continuous.comp (by fun_prop)
    exact hK_int.aestronglyMeasurable.mul hg_cont.aestronglyMeasurable
  · -- pointwise bound
    intro x
    refine Eventually.of_forall (fun z => ?_)
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using g.norm_coe_le_norm (x - z)) (abs_nonneg _)
  · -- continuity in x for each fixed z
    refine Eventually.of_forall (fun z => ?_)
    exact continuous_const.mul (g.continuous.comp (by fun_prop))
/-- **PART A engine.**  For a continuous integrable kernel `K`, the convolution
`x ↦ ∫ y, K(x−y)·g(y) dy` is a bounded continuous function with sup norm
`≤ (∫|K|)·‖g‖`. -/
def greenConvBCF {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_int : Integrable K) (g : ℝ →ᵇ ℝ) : ℝ →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (kernelConvVal K g)
    (kernelConvVal_continuous hK_cont hK_int g)
    ((∫ z, |K z|) * ‖g‖)
    (fun x => by
      simpa [Real.norm_eq_abs] using kernelConvVal_abs_le hK_int g x)
@[simp] theorem greenConvBCF_apply {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_int : Integrable K) (g : ℝ →ᵇ ℝ) (x : ℝ) :
    greenConvBCF hK_cont hK_int g x = kernelConvVal K g x := rfl
/-- The convolution integrand `y ↦ K(x−y)·g(y)` is integrable (dominated by
`‖g‖·|K(x−y)|`, and `y ↦ K(x−y)` is integrable by reflection/translation
invariance). -/
theorem kernelConv_integrand_integrable {K : ℝ → ℝ}
    (_hK_cont : Continuous K) (hK_int : Integrable K) (g : ℝ →ᵇ ℝ) (x : ℝ) :
    Integrable (fun y => K (x - y) * g y) := by
  -- y ↦ K (x - y) is integrable: it is the reflection/translate of K
  -- (`Integrable.comp_sub_left`, the additive `comp_div_left`).
  have hKshift_int : Integrable (fun y => K (x - y)) :=
    hK_int.comp_sub_left x
  -- bounded factor g
  refine hKshift_int.mul_bdd (c := ‖g‖) g.continuous.aestronglyMeasurable ?_
  · exact Eventually.of_forall (fun y => by
      simpa [Real.norm_eq_abs] using g.norm_coe_le_norm y)
/-- Pointwise linearity: `kernelConvVal K (g₁ − g₂) x
= kernelConvVal K g₁ x − kernelConvVal K g₂ x`. -/
theorem kernelConvVal_sub {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_int : Integrable K)
    (g₁ g₂ : ℝ →ᵇ ℝ) (x : ℝ) :
    kernelConvVal K (g₁ - g₂) x
      = kernelConvVal K g₁ x - kernelConvVal K g₂ x := by
  unfold kernelConvVal
  rw [← integral_sub (kernelConv_integrand_integrable hK_cont hK_int g₁ x)
    (kernelConv_integrand_integrable hK_cont hK_int g₂ x)]
  apply integral_congr_ae
  refine Eventually.of_forall (fun y => ?_)
  simp only [BoundedContinuousFunction.coe_sub, Pi.sub_apply]
  ring
/-- **PART A engine — Lipschitz difference estimate.**  The convolution map is
Lipschitz in `g` with the `L¹` constant: `|conv g₁ x − conv g₂ x| ≤ (∫|K|)·dist g₁ g₂`.
Linearity reduces the difference to the convolution of `g₁ − g₂`, then
`kernelConvVal_abs_le` and `dist g₁ g₂ = ‖g₁ − g₂‖` finish. -/
theorem kernelConvVal_dist_le {K : ℝ → ℝ}
    (hK_cont : Continuous K) (hK_int : Integrable K)
    (g₁ g₂ : ℝ →ᵇ ℝ) (x : ℝ) :
    dist (kernelConvVal K g₁ x) (kernelConvVal K g₂ x)
      ≤ (∫ z, |K z|) * dist g₁ g₂ := by
  rw [Real.dist_eq, ← kernelConvVal_sub hK_cont hK_int g₁ g₂ x, dist_eq_norm]
  exact kernelConvVal_abs_le hK_int (g₁ - g₂) x
/-- The cross-frozen implicit-step source
`R_W(y) = reaction(W y) + λ·Z y − χ·∂ₓ(W^m·V_u')(y)`, so that the step map is
`crossImplicitMap p c λ u Z W = greenConv c λ R_W` (the Green inversion of
`A_λ W = R_W`). -/
def crossSource (p : CMParams) (lam : ℝ) (u Z W : ℝ → ℝ) (y : ℝ) : ℝ :=
  reactionFun p.α (W y) + lam * Z y
    - p.χ * deriv (fun t => (W t) ^ p.m * deriv (frozenElliptic p u) t) y
/-- The convolution `x ↦ ∫ y, Kλ(x−y)·G(y) dy` in translated form
`∫ t, Kλ(−t)·G(x+t) dt`. -/
theorem greenKernelConv_eq_translated (G : ℝ → ℝ) (x : ℝ) :
    (∫ y, greenKernel c lam (x - y) * G y)
      = ∫ t, greenKernel c lam (-t) * G (x + t) := by
  have h := integral_add_left_eq_self (μ := (volume : Measure ℝ))
    (fun t : ℝ => greenKernel c lam (x - t) * G t) x
  -- h : ∫ t, K (x - (x + t)) * G (x + t) = ∫ t, K (x - t) * G t
  simp only [show ∀ t : ℝ, x - (x + t) = -t from fun t => by ring] at h
  exact h.symm
end Chemotaxis.Paper1
end
end


