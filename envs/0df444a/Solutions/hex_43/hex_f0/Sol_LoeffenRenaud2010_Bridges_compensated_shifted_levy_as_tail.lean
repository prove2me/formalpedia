-- Prove2me | solution 1 for LoeffenRenaud2010.Bridges.compensated_shifted_levy_as_tail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T12:06:34.27995+00:00
-- url     : https://prove2.me/submissions/4b02965f-024d-4058-9bc1-023c78a4c98d

import Theorems.hex_70.hex_94.Thm_LoeffenRenaud2010_Bridges_actual_shifted_finite_levy_tail
import Theorems.hex_c2.hex_b2.Thm_LoeffenRenaud2010_Bridges_finite_activity_jump_tail_laplace
import Definitions.hex_8a.hex_11.Def_LoeffenRenaud2010_Model
import Mathlib.MeasureTheory.Integral.Bochner.Set

open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (ν : Measure ℝ) (δ θ : ℝ) (hδ : 0 < δ) (hθ : 0 < θ)
    (hν : ∫⁻ y, ENNReal.ofReal (min 1 (y^2)) ∂ν < ⊤) :
    let η := (ν.restrict (Iio (-δ))).map (fun y => y+δ)
    let z := fun y : ℝ => min (y+δ) 0
    let c := (Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ))
    (∫ y in Iio (0 : ℝ), Real.exp (θ*z y)-1-θ*z y*c y ∂ν) =
      -θ*(∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*LoeffenRenaud2010.jumpTail η x) -
        θ*(∫ y in Iio (0 : ℝ), z y*c y ∂ν) := by
  let μ := ν.restrict (Iio (-δ))
  let η := μ.map (fun y => y+δ)
  let z := fun y : ℝ => min (y+δ) 0
  let c := (Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)).indicator (fun _ => (1 : ℝ))
  have hm : Measurable (fun y : ℝ => y+δ) := measurable_id.add_const _
  have hc : Measurable c := measurable_const.indicator (measurableSet_Iio.inter measurableSet_Ioi)
  obtain ⟨hFin,hZero,_⟩ := LoeffenRenaud2010.Bridges.actual_shifted_finite_levy_tail ν δ hδ hν
  change η univ < ⊤ at hFin
  change η (Ici 0) = 0 at hZero
  letI : IsFiniteMeasure η := ⟨hFin⟩
  have hMass : μ univ = η univ := by rw [show η = μ.map (fun y => y+δ) from rfl, Measure.map_apply hm MeasurableSet.univ,preimage_univ]
  letI : IsFiniteMeasure μ := ⟨hMass.trans_lt hFin⟩
  let K := fun y : ℝ => Real.exp (θ*(y+δ))-1
  let L := fun y : ℝ => (y+δ)*c y
  have hKi : Integrable K μ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((Real.continuous_exp.measurable.comp (hm.const_mul θ)).sub measurable_const).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iio (a := -δ))] with y hy
    have hy0 : y+δ ≤ 0 := by linarith [mem_Iio.mp hy]
    have hh : Real.exp (θ*(y+δ)) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hθ.le hy0)
    change |Real.exp (θ*(y+δ))-1| ≤ 1
    rw [abs_of_nonpos (sub_nonpos.mpr hh)]
    linarith [Real.exp_nonneg (θ*(y+δ))]
  have hLi : Integrable L μ := by
    refine (integrable_const (1 : ℝ)).mono' (hm.mul hc).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (μ := ν) (measurableSet_Iio (a := -δ))] with y hy
    change |(y+δ)*c y| ≤ 1
    by_cases h : y ∈ Iio (0 : ℝ) ∩ Ioi (-1 : ℝ)
    · rw [show c y = 1 from indicator_of_mem h _,mul_one,abs_of_neg (by linarith [mem_Iio.mp hy])]
      linarith [mem_Ioi.mp h.2, hδ]
    · rw [show c y = 0 from indicator_of_notMem h _,mul_zero,abs_zero]
      exact zero_le_one
  have hK (y : ℝ) : Real.exp (θ*z y)-1 = (Iio (-δ)).indicator K y := by
    by_cases h : y < -δ
    · simp [z,min_eq_left (show y+δ ≤ 0 by linarith),K,Set.indicator_of_mem (show y ∈ Iio (-δ) from h)]
    · simp [z,min_eq_right (show 0 ≤ y+δ by linarith [le_of_not_gt h]),Set.indicator_of_notMem (show y ∉ Iio (-δ) from h)]
  have hL (y : ℝ) : z y*c y = (Iio (-δ)).indicator L y := by
    by_cases h : y < -δ
    · simp [z,min_eq_left (show y+δ ≤ 0 by linarith),L,Set.indicator_of_mem (show y ∈ Iio (-δ) from h)]
    · simp [z,min_eq_right (show 0 ≤ y+δ by linarith [le_of_not_gt h]),Set.indicator_of_notMem (show y ∉ Iio (-δ) from h)]
  have hki : IntegrableOn (fun y => Real.exp (θ*z y)-1) (Iio 0) ν := by
    simp_rw [hK]
    exact ((show IntegrableOn K (Iio (-δ)) ν from hKi).integrable_indicator measurableSet_Iio).integrableOn
  have hli : IntegrableOn (fun y => z y*c y) (Iio 0) ν := by
    simp_rw [hL]
    exact ((show IntegrableOn L (Iio (-δ)) ν from hLi).integrable_indicator measurableSet_Iio).integrableOn
  have hki' : (∫ y in Iio (0 : ℝ), Real.exp (θ*z y)-1 ∂ν) = ∫ y, K y ∂μ := by
    simp_rw [hK]
    rw [setIntegral_indicator measurableSet_Iio,inter_eq_right.mpr (Iio_subset_Iio (neg_nonpos.mpr hδ.le))]
  have hηR : η.restrict (Iio (0 : ℝ)) = η := by
    apply Measure.restrict_eq_self_of_ae_mem
    apply ae_iff.mpr
    change η (Iio (0 : ℝ))ᶜ = 0
    rw [compl_Iio]
    exact hZero
  have hBound := LoeffenRenaud2010.Bridges.finite_activity_jump_tail_laplace η θ hθ
  change (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*(η (Iio (-x))).toReal) =
    (∫ y, (1-Real.exp (θ*y))/θ ∂(η.restrict (Iio 0))) at hBound
  have hmap : (∫ y, (1-Real.exp (θ*y))/θ ∂η) =
      ∫ y, (1-Real.exp (θ*(y+δ)))/θ ∂μ := by
    have hmg : Measurable (fun y : ℝ => (1-Real.exp (θ*y))/θ) := by fun_prop
    exact integral_map hm.aemeasurable hmg.aestronglyMeasurable
  rw [hηR,hmap] at hBound
  have hBound' : (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*LoeffenRenaud2010.jumpTail η x) =
      -(∫ y, K y ∂μ)/θ := by
    change (∫ x in Ioi (0 : ℝ), Real.exp (-θ*x)*(η (Iio (-x))).toReal) = _
    rw [hBound,← integral_neg,← integral_div]
    apply integral_congr_ae (Eventually.of_forall (fun y => by dsimp [K]; ring))
  change (∫ y in Iio (0 : ℝ), Real.exp (θ*z y)-1-θ*z y*c y ∂ν) = _
  simp_rw [mul_assoc θ]
  rw [integral_sub (f := fun y => Real.exp (θ*z y)-1)
    (g := fun y => θ*(z y*c y)) hki (hli.const_mul θ),integral_const_mul,hki',hBound']
  field_simp [hθ.ne']
  rfl
