-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.integral_setIntegral_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:58:19.044088+00:00
-- url     : https://prove2.me/submissions/134346eb-9b6b-4cc3-acfc-ed43321b6fa1

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Theorems.hex_88.hex_d3.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_isFundamentalDomain
import Theorems.hex_47.hex_27.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_measurable_weight
import Theorems.hex_ce.hex_61.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_tsum_weight
import Theorems.hex_0f.hex_28.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_weight_le
import Theorems.hex_c0.hex_1a.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_lintegral_weight_mul
import Theorems.hex_6a.hex_15.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_lintegral_indicator_mul
import Theorems.hex_7e.hex_80.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_enorm_indicator_real
import Theorems.hex_b0.hex_27.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_enorm_toReal_coe
import Theorems.hex_40.hex_a9.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_integral_indicator_real

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Function
open scoped ENNReal
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GJGlobal
noncomputable section
open GroundTheory.Automorphic.GJGlobal.Unfold
variable {G : Type*} [Group G] [MeasurableSpace G]
  {V : Type*} [AddCommGroup V] [MeasurableSpace V]
set_option linter.unusedSectionVars false
variable [MeasurableMul G] [MeasurableMul₂ G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {μ : Measure G} [μ.IsMulLeftInvariant] [SFinite μ]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (h : Hyp ν u L D Λ E S) {Ψ : G → ℂ} (hΨ : Measurable Ψ)
    (hΛ : ∀ p ∈ Λ, ∀ g, Ψ (p * g) = Ψ g) (hint : ∫⁻ g in E, ‖Ψ g‖ₑ ∂μ < ∞) (hDtop : ν D ≠ ∞) :
    ∫ X in D, ∫ g in E, Ψ (u X * g) ∂μ ∂ν = (ν D).toReal * ∫ g in E, Ψ g ∂μ := by
  set ind : V → G → ℂ := fun X g => ((E.indicator (1 : G → ℝ) (u (-X) * g) : ℝ) : ℂ) with hind
  have hmind : Measurable (uncurry ind) := by
    refine Complex.measurable_ofReal.comp ?_
    exact (measurable_one.indicator h.measurableSet_E).comp
      (((h.measurable.comp measurable_neg).comp measurable_fst).mul measurable_snd)
  have hHm : Measurable fun g => ‖Ψ g‖ₑ := hΨ.enorm
  have hHΛ : ∀ p ∈ Λ, ∀ g, ‖Ψ (p * g)‖ₑ = ‖Ψ g‖ₑ := fun p hp g => by rw [hΛ p hp g]

  have hfin : ∫⁻ g, weight ν u D E g * ‖Ψ g‖ₑ ∂μ < ∞ := by
    rw [h.lintegral_weight_mul hHm hHΛ]
    exact ENNReal.mul_lt_top hDtop.lt_top hint

  have ha : ∀ X, ∫ g in E, Ψ (u X * g) ∂μ = ∫ g, ind X g * Ψ g ∂μ := by
    intro X
    rw [← integral_indicator h.measurableSet_E,
      ← integral_mul_left_eq_self (fun g => ind X g * Ψ g) (u X)]
    refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
    simp only [hind, ← mul_assoc]
    rw [← h.map_add, neg_add_cancel, h.map_zero, one_mul]
    by_cases hg : g ∈ E <;> simp [hg]
  simp_rw [ha]

  have hm0 : Measurable (uncurry fun X g => ind X g * Ψ g) := hmind.mul (hΨ.comp measurable_snd)
  have hI : Integrable (uncurry fun X g => ind X g * Ψ g) ((ν.restrict D).prod μ) := by
    refine ⟨hm0.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm0.enorm.aemeasurable]
    simp only [uncurry_apply_pair, enorm_mul, hind, enorm_indicator_real]
    rw [h.lintegral_indicator_mul hHm]
    exact hfin
  rw [integral_integral_swap hI]

  have hc : ∀ g, ∫ X in D, ind X g * Ψ g ∂ν = ((weight ν u D E g).toReal : ℂ) * Ψ g := by
    intro g
    rw [integral_mul_const, hind]
    simp only
    rw [integral_complex_ofReal, h.integral_indicator_real]
  simp_rw [hc]

  have hwm : Measurable fun g => ((weight ν u D E g).toReal : ℂ) * Ψ g :=
    (Complex.measurable_ofReal.comp h.measurable_weight.ennreal_toReal).mul hΨ
  have hen : ∀ g, ‖((weight ν u D E g).toReal : ℂ) * Ψ g‖ₑ = weight ν u D E g * ‖Ψ g‖ₑ := by
    intro g
    rw [enorm_mul, enorm_toReal_coe (ne_top_of_le_ne_top hDtop (weight_le g))]
  have hInt : Integrable (fun g => ((weight ν u D E g).toReal : ℂ) * Ψ g) μ := by
    refine ⟨hwm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    simp_rw [hen]
    exact hfin
  rw [(h.isFundamentalDomain (μ := μ)).integral_eq_tsum'' _ hInt]
  simp only [Subgroup.smul_def, smul_eq_mul]
  have hinv : ∀ (p : Λ) g, ((weight ν u D E (p * g)).toReal : ℂ) * Ψ (p * g) =
      ((weight ν u D E (p * g)).toReal : ℂ) * Ψ g := fun p g => by rw [hΛ p p.2 g]
  simp_rw [hinv]
  rw [← integral_tsum, ← integral_const_mul]
  · refine setIntegral_congr_fun h.measurableSet_E (fun g _ => ?_)
    rw [tsum_mul_right, ← Complex.ofReal_tsum, ← ENNReal.tsum_toReal_eq
      (fun p => ne_top_of_le_ne_top hDtop (weight_le _)), h.tsum_weight]
  · intro p
    exact ((Complex.measurable_ofReal.comp
      (h.measurable_weight.comp (measurable_const_mul (p : G))).ennreal_toReal).mul
        hΨ).aestronglyMeasurable.restrict
  · have : ∀ p : Λ, ∫⁻ g in E, ‖((weight ν u D E (p * g)).toReal : ℂ) * Ψ g‖ₑ ∂μ =
        ∫⁻ g in E, weight ν u D E (p * g) * ‖Ψ g‖ₑ ∂μ := by
      intro p
      refine lintegral_congr fun g => ?_
      rw [enorm_mul, enorm_toReal_coe (ne_top_of_le_ne_top hDtop (weight_le _))]
    simp_rw [this]
    rw [← lintegral_tsum]
    · simp_rw [ENNReal.tsum_mul_right, h.tsum_weight]
      rw [lintegral_const_mul _ hHm]
      exact (ENNReal.mul_lt_top hDtop.lt_top hint).ne
    · intro p
      exact ((h.measurable_weight.comp (measurable_const_mul (p : G))).mul hHm).aemeasurable.restrict
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
