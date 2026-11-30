-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.setIntegral_mul_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T02:23:51.371045+00:00
-- url     : https://prove2.me/submissions/0ed9e053-17cd-44e4-8f06-4c6b1b4b54f9

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Theorems.hex_33.hex_50.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_lintegral_setLIntegral_eq
import Theorems.hex_42.hex_55.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_integral_setIntegral_eq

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
theorem _root_.solution (h : Hyp ν u L D Λ E S) {ψ F : G → ℂ} (hψ : Measurable ψ)
    (hF : Measurable F) (hΛ : ∀ p ∈ Λ, ∀ g, ψ (p * g) * F (p * g) = ψ g * F g)
    (hFu : ∀ X g, F (u X * g) = F g) (hint : ∫⁻ g in E, ‖ψ g * F g‖ₑ ∂μ < ∞)
    (hct : ∀ g, ∫ X in D, ψ (u X * g) ∂ν = 0) (hD0 : ν D ≠ 0) (hDtop : ν D ≠ ∞) :
    ∫ g in E, ψ g * F g ∂μ = 0 := by
  have key := h.integral_setIntegral_eq (μ := μ) (Ψ := fun g => ψ g * F g) (hψ.mul hF) hΛ hint hDtop
  have hm : Measurable (uncurry fun (X : V) (g : G) => ψ (u X * g) * F g) :=
    (hψ.comp ((h.measurable.comp measurable_fst).mul measurable_snd)).mul (hF.comp measurable_snd)
  have hI : Integrable (uncurry fun (X : V) (g : G) => ψ (u X * g) * F g)
      ((ν.restrict D).prod (μ.restrict E)) := by
    refine ⟨hm.aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ hm.enorm.aemeasurable]
    simp only [uncurry_apply_pair]
    have : ∀ X g, ‖ψ (u X * g) * F g‖ₑ = ‖ψ (u X * g) * F (u X * g)‖ₑ := fun X g => by rw [hFu]
    simp_rw [this]
    rw [h.lintegral_setLIntegral_eq (H := fun g => ‖ψ g * F g‖ₑ) (hψ.mul hF).enorm
      (fun p hp g => by rw [hΛ p hp g])]
    exact ENNReal.mul_lt_top hDtop.lt_top hint
  have hzero : ∫ X in D, ∫ g in E, ψ (u X * g) * F (u X * g) ∂μ ∂ν = 0 := by
    simp_rw [hFu]
    rw [integral_integral_swap hI]
    simp_rw [integral_mul_const, hct, zero_mul, integral_zero]
  rw [hzero] at key
  have hne : ((ν D).toReal : ℂ) ≠ 0 := by
    exact_mod_cast (ENNReal.toReal_pos hD0 hDtop).ne'
  exact (mul_eq_zero.1 key.symm).resolve_left hne
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
