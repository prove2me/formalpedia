-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Cusp.LocB.exists_reps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T12:06:36.24059+00:00
-- url     : https://prove2.me/submissions/5b8bd23f-5469-4daf-b998-ec039e897084

import Definitions.hex_cd.hex_7a.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_KeyThree
import Definitions.hex_31.hex_61.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_CuspidalAverages_LeSuccIff
import Theorems.hex_41.hex_d5.Thm_PositivityTheory_ThKEnd_Cusp_LocB_le_one_iff
import Theorems.hex_99.hex_fd.Thm_PositivityTheory_ThKEnd_Cusp_LocB_le_zero_iff
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_c7.hex_ee.Thm_Formalism_L2_DIV_CoF_val_injective
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Cusp PositivityTheory.ThKEnd.Cusp.LocB
open ValuativeRel GlobalTheory.WeilM GlobalTheory.SplitFlip
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n d : ℕ} {ϖ : kˣ}
namespace PositivityTheory.ThKEnd.Cusp.LocB
theorem _root_.solution (h : IsUnif ϖ) : ∃ R : Finset k, R.card = GlobalTheory.SplitWeil.resCard k ∧ (∀ ρ ∈ R, Le ϖ 0 ρ) ∧
    ∀ x, Le ϖ 0 x → ∃ ρ ∈ R, Le ϖ 1 (x - ρ) ∧ ∀ ρ' ∈ R, Le ϖ 1 (x - ρ') → ρ' = ρ := by
  classical
  have : Fintype 𝓀[k] := Fintype.ofFinite _
  obtain ⟨s, hs⟩ := (IsLocalRing.residue_surjective (R := 𝒪[k])).hasRightInverse
  have key : ∀ (x : 𝒪[k]) (z : 𝓀[k]), Le ϖ 1 ((x : k) - (s z : k)) ↔ IsLocalRing.residue _ x = z := by
    intro x z
    rw [le_one_iff h, ← hs z, ← sub_eq_zero, ← map_sub, IsLocalRing.residue_eq_zero_iff, hs z,
      IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, Valuation.Integer.not_isUnit_iff_valuation_lt_one]
    rfl
  refine ⟨Finset.univ.image fun z => (s z : k), ?_, ?_, fun x hx => ?_⟩
  · rw [Finset.card_image_of_injective (f := fun z => (s z : k)) _ (Subtype.val_injective.comp hs.injective), Finset.card_univ,
      GlobalTheory.SplitWeil.resCard, Nat.card_eq_fintype_card]
  · intro ρ hρ
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hρ
    exact le_zero_iff.2 (s z).2
  · let x' : 𝒪[k] := ⟨x, le_zero_iff.1 hx⟩
    refine ⟨s (IsLocalRing.residue _ x'), Finset.mem_image_of_mem _ (Finset.mem_univ _), (key x' _).2 rfl, fun ρ' hρ' h' => ?_⟩
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.1 hρ'
    rw [(key x' z).1 h']
end PositivityTheory.ThKEnd.Cusp.LocB
