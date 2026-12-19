-- Prove2me | solution 1 for CVQKD.Amplitude.alignedField_lifting
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:16:15.67997+00:00
-- url     : https://prove2.me/submissions/5f7a052c-7064-49cd-8092-3a3b88aa6953

import Definitions.hex_ef.hex_b6.Def_CVQKD_Amplitude_Fields
import Definitions.hex_2a.hex_be.Def_CVQKD_Amplitude_Synthesis
import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_c1.hex_47.Def_CVQKD_TraceClass_DensityOrder
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Theorems.hex_6c.hex_2e.Thm_CVQKD_Amplitude_field_radial_properties
import Theorems.hex_43.hex_1a.Thm_CVQKD_Amplitude_rankOne_field_distance
import Theorems.hex_6a.hex_ec.Thm_CVQKD_Amplitude_synthesis_memLp_energy
import Theorems.hex_85.hex_06.Thm_CVQKD_Amplitude_synthesis_operator_le
import Theorems.hex_88.hex_4a.Thm_CVQKD_Amplitude_synthesis_sub_ae
import Theorems.hex_ca.hex_38.Thm_CVQKD_TraceClass_HermitianTC_operator_le_iff_positive_sub
import Theorems.hex_55.hex_b3.Thm_CVQKD_TraceClass_HermitianTC_rankOneHermitian_smul_complex

noncomputable section

section
/-! Aligned-field lifting with one global radial mass correction. This is
a reusable analytic lemma; the Gaussian application constructs its fields. -/

set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
namespace CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

omit [SeparableSpace H] in
private theorem rankOne_radial_operator_le (v : H) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    operator (rankOneHermitian (r • v)) ≤ operator (rankOneHermitian v) := by
  rw [RCLike.real_smul_eq_coe_smul (K := ℂ), rankOneHermitian_smul_complex]
  change operator (‖(r : ℂ)‖ ^ 2 • rankOneHermitian v) ≤ operator (rankOneHermitian v)
  rw [Complex.norm_real, Real.norm_of_nonneg hr0, operator_le_iff_positive_sub]
  have h : 0 ≤ 1 - r ^ 2 := by nlinarith
  simpa only [sub_smul, one_smul] using (rankOneHermitian_positive v).smul h
end CVQKD.Amplitude
end

/-! Aligned-field lifting with one global radial mass correction. This is
a reusable analytic lemma; the Gaussian application constructs its fields. -/
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Filter TopologicalSpace
open scoped ComplexOrder
open CVQKD
open CVQKD.Amplitude
open CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {H X Y : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [SeparableSpace H] [MeasurableSpace X] [MeasurableSpace Y]
  {μ : Measure X} {ν : Measure Y}

theorem solution [SFinite μ] [SFinite ν]
    {a : X → ℂ} {v w : X × Y → H} {v₀ : Y → H} {c ε : ℝ}
    (hc : 0 ≤ c) (ha : MemLp a 2 μ)
    (hac : (∫ x, ‖a x‖ ^ 2 ∂μ) ≤ c)
    (hv : MemLp v 2 (μ.prod ν)) (hw : MemLp w 2 (μ.prod ν))
    (hv₀ : MemLp v₀ 2 ν) (heq : synthesis a v μ =ᵐ[ν] v₀)
    (hvm : (∫ y, ‖v₀ y‖ ^ 2 ∂ν) ≤ 1)
    (herr : (∫ z, ‖v z - w z‖ ^ 2 ∂μ.prod ν) ≤ ε) :
    ∃ w₀ : Y → H,
      MemLp w₀ 2 ν ∧ (∫ y, ‖w₀ y‖ ^ 2 ∂ν) ≤ 1 ∧
      (∫ y, ‖v₀ y - w₀ y‖ ^ 2 ∂ν) ≤ c * ε ∧
      Integrable (fun y => ‖rankOneHermitian (v₀ y) - rankOneHermitian (w₀ y)‖) ν ∧
      (∫ y, ‖rankOneHermitian (v₀ y) - rankOneHermitian (w₀ y)‖ ∂ν) ≤
        2 * Real.sqrt (c * ε) ∧
      (∀ᵐ y ∂ν, operator (rankOneHermitian (w₀ y)) ≤
        c • operator (densityIntegral (fun x => rankOneHermitian (w (x,y))) μ)) ∧
      (∀ y, (∀ x, w (x,y) = 0) → w₀ y = 0) := by
  let s := synthesis a w μ
  let w₀ := fun y => fieldScale s ν • s y
  have hs : MemLp s 2 ν := (synthesis_memLp_energy ha hw).1
  have hw₀ : MemLp w₀ 2 ν := hs.const_smul (fieldScale s ν)
  have hse : (∫ y, ‖v₀ y - s y‖ ^ 2 ∂ν) ≤ c * ε := by
    have hds := (synthesis_memLp_energy ha (hv.sub hw)).2
    have hid : (∫ y, ‖synthesis a (v-w) μ y‖ ^ 2 ∂ν) =
        ∫ y, ‖v₀ y - s y‖ ^ 2 ∂ν := by
      apply integral_congr_ae
      filter_upwards [synthesis_sub_ae ha hv hw, heq] with y hsub heq
      rw [hsub, Pi.sub_apply, heq]
    rw [hid] at hds
    exact hds.trans (mul_le_mul hac herr
      (integral_nonneg (fun _ => sq_nonneg _)) hc)
  obtain ⟨hm, hr⟩ := field_radial_properties hv₀ hs hvm
  have he : (∫ y, ‖v₀ y - w₀ y‖ ^ 2 ∂ν) ≤ c * ε := hr.trans hse
  obtain ⟨hei, hed⟩ := rankOne_field_distance hv₀ hw₀ hvm hm he
  refine ⟨w₀, hw₀, hm, he, hei, hed, ?_, ?_⟩
  · filter_upwards [memLp_fiber_right hw] with y hy
    calc
      _ ≤ operator (rankOneHermitian (s y)) :=
        rankOne_radial_operator_le _ (fieldScale_nonneg s) (fieldScale_le_one s)
      _ ≤ (∫ x, ‖a x‖ ^ 2 ∂μ) •
          operator (densityIntegral (fun x => rankOneHermitian (w (x,y))) μ) :=
        synthesis_operator_le ha hy
      _ ≤ _ := smul_le_smul_of_nonneg_right hac
        ((ContinuousLinearMap.nonneg_iff_isPositive _).mpr
          (densityIntegral_positive (integrable_rankOne_field hy)
            (Eventually.of_forall (fun _ => rankOneHermitian_positive _))))
  · intro y hy
    simp only [w₀, s, synthesis, hy, smul_zero, integral_zero]
