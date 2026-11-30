-- Prove2me | solution 1 for GlobalTheory.normOp_iterate_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T17:13:57.552094+00:00
-- url     : https://prove2.me/submissions/138fa3ba-a366-4645-a10c-ab1875f1e2b0

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_19.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpCongrStatement
import Definitions.hex_34.hex_09.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormOpFrobStatement
import Definitions.hex_e1.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapCommStatement
import Definitions.hex_0f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorIterateSuccCongrFrobenius
import Theorems.hex_f2.hex_f0.Thm_GlobalTheory_normOp_iterate_isUnit
import Theorems.hex_0b.hex_f8.Thm_GlobalTheory_T_colemanNormOperator_powerSeriesCoeffAutMap_comm
import Theorems.hex_b9.hex_e7.Thm_GlobalTheory_T_normOp_congr_mod_pow_succ
import Theorems.hex_29.hex_84.Thm_GlobalTheory_T_normOp_eq_smap_add_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : ∀ (R : Type) [CommRing R] (p : ℕ) [hp : Fact p.Prime] (σ : R ≃+* R), FrobLift R p σ →
    ∀ (h : PowerSeries R), IsUnit h → ∀ j : ℕ, ∃ r : PowerSeries R,
      (normOp p)^[j + 1] h = smap σ ((normOp p)^[j] h) + (p : PowerSeries R) ^ (j + 1) * r := by
  intro R _ p hp σ hσ h hu j
  induction j with
  | zero =>
    obtain ⟨r, hr⟩ := GlobalTheory.T.normOp_eq_smap_add_mul R p σ hσ h
    exact ⟨r, by simpa using hr⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    have hu2 : IsUnit (smap σ ((normOp p)^[j] h)) := (normOp_iterate_isUnit p hu j).map _
    obtain ⟨r', hr'⟩ := GlobalTheory.T.normOp_congr_mod_pow_succ R p σ hσ _ _ r (j + 1) (by omega) hu2 hr
    refine ⟨r', ?_⟩
    rw [Function.iterate_succ_apply' (normOp p) (j + 1), hr', GlobalTheory.T.colemanNormOperator_powerSeriesCoeffAutMap_comm R p σ, ← Function.iterate_succ_apply' (normOp p) j]
end GlobalTheory
