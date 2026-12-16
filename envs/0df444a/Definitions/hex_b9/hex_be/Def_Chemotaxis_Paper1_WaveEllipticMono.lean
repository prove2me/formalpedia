-- Prove2me | Definitions.hex_b9.hex_be.Def_Chemotaxis_Paper1_WaveEllipticMono
-- name    : Chemotaxis_Paper1_WaveEllipticMono
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:43:56.395272+00:00
-- url     : https://prove2.me/theorems/b9be19ad-f20a-5ffb-a2fb-5bee868d19d5
-- title:
--   Integral representations and monotonicity of the frozen elliptic field
-- statement:
--   For a profile $U$ on $\mathbb R$ and the production exponent $\gamma\ge0$, the frozen elliptic field $V_U$ has the representation
--   $$
--   V_U(x)=\frac12\int_{\mathbb R}e^{-|x-y|}U(y)^\gamma\,dy.
--   $$
--   If $U$ is continuous, bounded, and nonnegative on $\mathbb R$, then for every $x$ the function $t\mapsto e^{-|t|}U(x+t)^\gamma$ is integrable and $V_U(x)$ equals one half of its integral. If $U$ is nonnegative and nonincreasing, then $U^\gamma$ is nonincreasing. For a profile in the prescribed nonincreasing wave class between its barriers, $V_U$ is nonincreasing on $\mathbb R$.
--
--   These auxiliary facts express the field using a fixed exponential weight on translated profiles and record the transfer of monotonicity from the admissible profile to its elliptic field.
-- source:
--   Chemotaxis/Paper1/WaveEllipticMono.lean, lines 37-126, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_c1.hex_a4.Def_Chemotaxis_Paper1_TravelingWaveEstimatesBase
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
open Chemotaxis.Paper1
open Filter Topology MeasureTheory Real
namespace Chemotaxis.Paper1
/-- The frozen elliptic field written as the (½-normalized) exponential
convolution of `U^γ` against the Green kernel `e^{-|x-y|}`. -/
theorem frozenElliptic_eq_kernel_integral
    (p : CMParams) (U : ℝ → ℝ) (x : ℝ) :
    frozenElliptic p U x =
      1 / 2 * ∫ y : ℝ, Real.exp (-1 * |x - y|) * (U y) ^ p.γ := by
  unfold frozenElliptic Psi
  rw [Real.sqrt_one]
  norm_num
/-- After the translation `y ↦ x + t`, the convolution becomes an integral of
the fixed kernel `e^{-|t|}` against the translated profile `(U (x+t))^γ`. -/
theorem frozenElliptic_eq_translated_integral
    (p : CMParams) {U : ℝ → ℝ}
    (hU_bdd : IsCUnifBdd U) (hU_nonneg : ∀ y, 0 ≤ U y) (x : ℝ) :
    frozenElliptic p U x =
      1 / 2 * ∫ t : ℝ, Real.exp (-1 * |t|) * (U (x + t)) ^ p.γ := by
  have _ := hU_bdd
  have _ := hU_nonneg
  rw [frozenElliptic_eq_kernel_integral]
  congr 1
  -- translation invariance of the Lebesgue integral: ∫ F(x+t) dt = ∫ F y dy
  have htrans :
      (∫ t : ℝ, Real.exp (-1 * |x - (x + t)|) * (U (x + t)) ^ p.γ) =
        ∫ y : ℝ, Real.exp (-1 * |x - y|) * (U y) ^ p.γ :=
    integral_add_left_eq_self
      (fun y : ℝ => Real.exp (-1 * |x - y|) * (U y) ^ p.γ) x
  rw [← htrans]
  apply MeasureTheory.integral_congr_ae
  refine Filter.Eventually.of_forall (fun t => ?_)
  dsimp only
  have hsimp : |x - (x + t)| = |t| := by
    rw [show x - (x + t) = -t by ring, abs_neg]
  rw [hsimp]
/-- The integrand `t ↦ e^{-|t|} (U (x+t))^γ` is integrable. -/
theorem frozenElliptic_translated_integrand_integrable
    (p : CMParams) {U : ℝ → ℝ}
    (hU_bdd : IsCUnifBdd U) (hU_nonneg : ∀ y, 0 ≤ U y) (x : ℝ) :
    Integrable (fun t : ℝ => Real.exp (-1 * |t|) * (U (x + t)) ^ p.γ) := by
  -- It is the translate of the integrable kernel `e^{-|x-y|} (U y)^γ`.
  have hfg_bdd : IsCUnifBdd (fun y => (U y) ^ p.γ) :=
    rpow_cunif_bdd_of_nonneg p hU_bdd hU_nonneg
  have hbase :
      Integrable
        (fun y : ℝ => Real.exp (-Real.sqrt 1 * |x - y|) * (U y) ^ p.γ) :=
    Psi_kernel_integrable_of_isCUnifBdd (by norm_num) hfg_bdd x
  have hbase' :
      Integrable (fun y : ℝ => Real.exp (-1 * |x - y|) * (U y) ^ p.γ) := by
    simpa [Real.sqrt_one] using hbase
  have hshift :
      Integrable
        (fun t : ℝ => Real.exp (-1 * |x - (x + t)|) * (U (x + t)) ^ p.γ) :=
    (measurePreserving_add_left (μ := (volume : Measure ℝ)) x).integrable_comp_emb
      (MeasurableEquiv.addLeft x).measurableEmbedding |>.mpr hbase'
  refine hshift.congr (Filter.Eventually.of_forall (fun t => ?_))
  dsimp only
  have hsimp : |x - (x + t)| = |t| := by
    rw [show x - (x + t) = -t by ring, abs_neg]
  rw [hsimp]
/-- `(U ·)^γ` is antitone whenever `U` is antitone and nonnegative (`γ ≥ 0`). -/
theorem rpow_gamma_antitone
    (p : CMParams) {U : ℝ → ℝ}
    (hU_anti : Antitone U) (hU_nonneg : ∀ y, 0 ≤ U y) :
    Antitone (fun y => (U y) ^ p.γ) := by
  intro a b hab
  exact Real.rpow_le_rpow (hU_nonneg b) (hU_anti hab) (by linarith [p.hγ])
/-- The frozen elliptic field is antitone on a monotone wave trap. -/
theorem frozenElliptic_antitone_of_monotone_trap
    (p : CMParams) {κ M : ℝ} {U : ℝ → ℝ}
    (hU : InMonotoneWaveTrapSet κ M U) :
    Antitone (frozenElliptic p U) := by
  have hU_bdd : IsCUnifBdd U := hU.trap.cunif_bdd
  have hU_nonneg : ∀ y, 0 ≤ U y := fun y => hU.nonneg y
  have hU_anti : Antitone U := hU.antitone
  have hfanti : Antitone (fun y => (U y) ^ p.γ) :=
    rpow_gamma_antitone p hU_anti hU_nonneg
  intro x₁ x₂ hx
  rw [frozenElliptic_eq_translated_integral p hU_bdd hU_nonneg,
      frozenElliptic_eq_translated_integral p hU_bdd hU_nonneg]
  apply mul_le_mul_of_nonneg_left _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  apply MeasureTheory.integral_mono
  · exact frozenElliptic_translated_integrand_integrable p hU_bdd hU_nonneg x₂
  · exact frozenElliptic_translated_integrand_integrable p hU_bdd hU_nonneg x₁
  intro t
  -- pointwise: kernel ≥ 0, and (U (x₂+t))^γ ≤ (U (x₁+t))^γ
  apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
  exact hfanti (by linarith : x₁ + t ≤ x₂ + t)
end Chemotaxis.Paper1
end


