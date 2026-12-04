-- Prove2me | solution 1 for Kyprianou.Ch07.realWalkCharacteristicQuadraticLowerBoundV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T18:26:50.396968+00:00
-- url     : https://prove2.me/submissions/4441e76f-f9af-4bf2-ba9d-6ec7b597ffc0

import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Measure.Prod
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_50.hex_4c.Def_Kyprianou_Ch07_TransienceAndRecurrence
import Mathlib.Analysis.SpecificLimits.Basic
open MeasureTheory Set Filter ProbabilityTheory
open scoped ENNReal Topology
set_option autoImplicit false
set_option maxHeartbeats 900000
set_option linter.style.haveILetI false

theorem solution
    (M : Measure ℝ) [IsProbabilityMeasure M] (hne : M ≠ Measure.dirac 0) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ θ : ℝ, |θ| < ε → c*θ^2 ≤ 1-(charFun M θ).re := by
  have hex : ∃ x ∈ M.support, x ≠ 0 := by
    by_contra! h
    have hae : (fun x : ℝ => x) =ᵐ[M] fun _ => 0 := by
      filter_upwards [Measure.support_mem_ae (μ := M)] with x hx using h x hx
    have he : M.map (fun x : ℝ => x) = M.map (fun _ : ℝ => (0:ℝ)) := Measure.map_congr hae
    simp only [Measure.map_id', Measure.map_const,measure_univ,one_smul] at he
    exact hne he
  obtain ⟨x,hx,h0⟩ := hex
  let a := |x|/2
  let b := |x|+1
  have ha : 0 < a := by dsimp [a]; positivity
  have hb : 0 < b := by dsimp [b]; positivity
  let B := {y : ℝ | a < |y| ∧ |y| < b}
  have hBo : IsOpen B := (isOpen_lt continuous_const continuous_abs).inter
    (isOpen_lt continuous_abs continuous_const)
  have hBp : 0 < M B := (Measure.mem_support_iff_forall x).mp hx B (hBo.mem_nhds
    ⟨by dsimp [a]; linarith [abs_pos.mpr h0],by dsimp [b]; linarith⟩)
  have hreal : 0 < M.real B := ENNReal.toReal_pos hBp.ne' (measure_ne_top _ _)
  have hpi := Real.pi_pos
  refine ⟨Real.pi/b,M.real B*(2/Real.pi^2*a^2),div_pos hpi hb,by positivity,?_⟩
  intro θ hθ
  let F := BoundedContinuousFunction.innerProbChar (E := ℝ) θ
  let G := fun y : ℝ => 1-Real.cos (θ*y)
  have hF : Integrable (fun y : ℝ => F y) M := F.integrable _
  have hcos : (fun y : ℝ => (F y).re) = (fun y : ℝ => Real.cos (θ*y)) := by
    funext y
    simp [F,BoundedContinuousFunction.innerProbChar_apply,Complex.exp_re,mul_comm]
  have hgI : Integrable G M := (integrable_const 1).sub (hcos ▸ hF.re)
  have hrep : (∫ y, G y ∂M) = 1-(charFun M θ).re := by
    rw [charFun_eq_integral_innerProbChar]
    change _ = 1-(∫ y, F y ∂M).re
    have he : (∫ y, (F y).re ∂M) = (∫ y, F y ∂M).re := integral_re hF
    rw [← he]
    change _ = 1-∫ y, (F y).re ∂M
    rw [show (∫ y, (F y).re ∂M) = ∫ y, Real.cos (θ*y) ∂M from congrArg (fun g : ℝ → ℝ => ∫ y, g y ∂M) hcos,show (∫ y, G y ∂M) = _ from integral_sub (integrable_const 1) (hcos ▸ hF.re)]
    simp
  have hθb := (lt_div_iff₀ hb).mp hθ
  have hpt (y : ℝ) (hy : y ∈ B) : (2/Real.pi^2*a^2)*θ^2 ≤ G y := by
    have harg : |θ*y| ≤ Real.pi := by
      rw [abs_mul]
      exact ((mul_le_mul_of_nonneg_left hy.2.le (abs_nonneg θ)).trans hθb.le)
    have hl := Real.cos_le_one_sub_mul_cos_sq harg
    have hs : a^2 ≤ y^2 := by simpa using pow_le_pow_left₀ ha.le hy.1.le 2
    have hscale := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs
      (show 0 ≤ 2/Real.pi^2 by positivity)) (sq_nonneg θ)
    dsimp [G]
    rw [mul_pow] at hl
    linarith only [hscale,hl]
  rw [← hrep]
  calc
    _ = ∫ y in B, (2/Real.pi^2*a^2)*θ^2 ∂M := by
      rw [setIntegral_const]; simp [smul_eq_mul]; ring
    _ ≤ ∫ y in B, G y ∂M := setIntegral_mono_on (integrable_const _).integrableOn
      hgI.integrableOn hBo.measurableSet hpt
    _ ≤ ∫ y, G y ∂M := setIntegral_le_integral hgI
      (Eventually.of_forall fun y => sub_nonneg.mpr (Real.cos_le_one _))
