-- Prove2me | solution 1 for RefractedLevy2010.Bridges.levyCharacteristicContinuity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-13T12:25:40.168657+00:00
-- url     : https://prove2.me/submissions/93bc5b9b-1e7e-4395-b6b2-0de6508b2a37

import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent

open MeasureTheory ProbabilityTheory Set Filter Complex
open scoped ENNReal Topology
noncomputable section

private theorem imaginaryExpQuadratic (z : ℂ) (hz : z.re = 0) :
    ‖Complex.exp z-1-z‖ ≤ 3*‖z‖^2 := by
  by_cases h : ‖z‖ ≤ 1
  · exact (Complex.norm_exp_sub_one_sub_id_le h).trans (by nlinarith)
  have he : ‖Complex.exp z‖ = 1 := by simp [Complex.norm_exp,hz]
  calc
    ‖Complex.exp z-1-z‖ ≤ ‖Complex.exp z-1‖+‖z‖ := norm_sub_le _ _
    _ ≤ (‖Complex.exp z‖+‖(1 : ℂ)‖)+‖z‖ := add_le_add_left (norm_sub_le _ _) _
    _ ≤ 3*‖z‖^2 := by
      rw [he,norm_one]
      nlinarith [lt_of_not_ge h]

private theorem compensationDom (ξ y R : ℝ) (hR : 1 ≤ R) (hξ : |ξ| ≤ R) :
    ‖levyCompensatedIntegrand ξ y‖ ≤ (3*R^2)*min 1 (y^2) := by
  let z : ℂ := (y : ℂ)*(ξ : ℂ)*Complex.I
  have hz : z.re = 0 := by simp [z,Complex.mul_re,Complex.mul_im]
  have he : ‖Complex.exp z‖ = 1 := by simp [Complex.norm_exp,hz]
  have hn : ‖z‖ = |y| * |ξ| := by simp [z,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  by_cases hy : |y| < 1
  · have hy' : y^2 ≤ 1 := by nlinarith [sq_abs y,abs_nonneg y]
    simp only [levyCompensatedIntegrand,if_pos hy,mul_one,min_eq_right hy']
    change ‖Complex.exp z-1-z‖ ≤ 3*R^2*y^2
    refine (imaginaryExpQuadratic z hz).trans ?_
    rw [hn,mul_pow,sq_abs]
    have hQ : |ξ|^2 ≤ R^2 := by nlinarith [abs_nonneg ξ]
    nlinarith [mul_le_mul_of_nonneg_left hQ (sq_nonneg y)]
  · have hy' : 1 ≤ y^2 := by nlinarith [sq_abs y,le_of_not_gt hy]
    simp only [levyCompensatedIntegrand,if_neg hy,mul_zero,sub_zero,min_eq_left hy',mul_one]
    change ‖Complex.exp z-1‖ ≤ 3*R^2
    exact (norm_sub_le _ _).trans (by rw [he,norm_one]; nlinarith)

theorem solution (T : LevyKhintchineTriple) :
    Continuous (Kyprianou.Ch01.levyTripleExponent T) ∧
      Kyprianou.Ch01.levyTripleExponent T 0 = 0 := by
  let ν := T.levyMeasure
  have hM : Measurable (fun y : ℝ => min 1 (y^2)) := by fun_prop
  have hI : Integrable (fun y : ℝ => min 1 (y^2)) ν := by
    refine ⟨hM.aestronglyMeasurable,?_⟩
    have hnn (x : ℝ) : 0 ≤ min 1 (x^2) := le_min zero_le_one (sq_nonneg x)
    simpa only [hasFiniteIntegral_def,Real.enorm_eq_ofReal_abs,
      abs_of_nonneg (hnn _)] using T.levyMeasure_isLevyMeasure.2
  have hc (y : ℝ) : Continuous (fun ξ : ℝ => levyCompensatedIntegrand ξ y) := by
    unfold levyCompensatedIntegrand
    split_ifs <;> fun_prop
  have hm (ξ : ℝ) : Measurable (levyCompensatedIntegrand ξ) := by
    let z (y : ℝ) : ℂ := (y : ℂ)*(ξ : ℂ)*Complex.I
    have hz : Measurable z := by fun_prop
    exact ((Complex.continuous_exp.measurable.comp hz).sub measurable_const).sub
      (hz.mul (measurable_const.ite (measurableSet_lt measurable_id.abs measurable_const) measurable_const))
  have hCI : Continuous (fun ξ : ℝ => ∫ y, levyCompensatedIntegrand ξ y ∂ν) := by
    rw [continuous_iff_continuousAt]
    intro ξ
    let R := |ξ|+1
    have hR : 1 ≤ R := by dsimp [R]; linarith [abs_nonneg ξ]
    have hξ : |ξ| < R := by dsimp [R]; linarith
    apply tendsto_integral_filter_of_dominated_convergence (fun y => (3*R^2)*min 1 (y^2))
    · exact Eventually.of_forall fun η => (hm η).aestronglyMeasurable
    · have hE : ∀ᶠ η : ℝ in 𝓝 ξ, |η| < R :=
        (continuous_abs.continuousAt (x := ξ)).tendsto (Iio_mem_nhds hξ)
      filter_upwards [hE] with η hη
      exact Eventually.of_forall fun y => compensationDom η y R hR hη.le
    · exact hI.const_mul _
    · exact Eventually.of_forall fun y => (hc y).continuousAt
  constructor
  · unfold Kyprianou.Ch01.levyTripleExponent
    refine Continuous.add ?_ hCI
    fun_prop
  · simp [Kyprianou.Ch01.levyTripleExponent,levyCompensatedIntegrand]
