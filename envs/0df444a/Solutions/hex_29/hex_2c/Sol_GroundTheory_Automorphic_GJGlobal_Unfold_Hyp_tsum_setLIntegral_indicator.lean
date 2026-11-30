-- Prove2me | solution 1 for GroundTheory.Automorphic.GJGlobal.Unfold.Hyp.tsum_setLIntegral_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:08:06.449958+00:00
-- url     : https://prove2.me/submissions/5f137d9d-4410-4ab2-a916-fc5629bbe648

import Mathlib
import Definitions.hex_fa.hex_53.Def_GroundTheory_AutomorphicForms_GL2_GJGlobalUnfoldCount
import Theorems.hex_f8.hex_2e.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_tsum_eq_tsum_quotient
import Theorems.hex_33.hex_4e.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_coe_unipEquiv
import Theorems.hex_20.hex_f8.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_measurable_indicator
import Theorems.hex_49.hex_15.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_tsum_setLIntegral_right
import Theorems.hex_0d.hex_d4.Thm_GroundTheory_Automorphic_GJGlobal_Unfold_Hyp_tsum_setLIntegral_left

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
variable [MeasurableMul G] [MeasurableAdd V] [MeasurableNeg V]
  {ν : Measure V} [ν.IsAddLeftInvariant] [ν.IsNegInvariant] [SFinite ν]
  {u : V → G} {L : AddSubgroup V} {D : Set V} {Λ : Subgroup G} {E : Set G} {S : G → V →+ V}
  [Countable Λ] [Countable L]
open GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
namespace GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
theorem _root_.solution (h : Hyp ν u L D Λ E S) (g : G) :
    ∑' p : Λ, ∫⁻ X in D, E.indicator 1 (u (-X) * p * g) ∂ν = ν D := by
  have hb : ∑' p : Λ, ∫⁻ Y in D, E.indicator 1 ((p : G) * u Y * g) ∂ν = ν D := by
    rw [← lintegral_tsum fun p : Λ => (h.measurable_indicator (p : G) g).aemeasurable]
    have hone : ∀ Y, ∑' p : Λ, E.indicator (1 : G → ℝ≥0∞) ((p : G) * u Y * g) = 1 := by
      intro Y
      obtain ⟨p, hp, hpu⟩ := h.existsUnique (u Y * g)
      rw [tsum_eq_single p]
      · rw [mul_assoc, indicator_of_mem hp]
        rfl
      · intro p' hp'
        rw [mul_assoc, indicator_of_notMem]
        exact fun hm => hp' (hpu p' hm)
    simp_rw [hone]
    simp
  rw [← hb, tsum_eq_tsum_quotient h.unipSubgroup,
    tsum_eq_tsum_quotient h.unipSubgroup (fun p : Λ => ∫⁻ Y in D, E.indicator 1 ((p : G) * u Y * g) ∂ν)]
  refine tsum_congr fun c => ?_
  rw [← h.unipEquiv.tsum_eq, ← h.unipEquiv.tsum_eq]
  simp only [Subgroup.coe_mul, coe_unipEquiv]
  rw [h.tsum_setLIntegral_left c.out.2 g, h.tsum_setLIntegral_right]
end GroundTheory.Automorphic.GJGlobal.Unfold.Hyp
