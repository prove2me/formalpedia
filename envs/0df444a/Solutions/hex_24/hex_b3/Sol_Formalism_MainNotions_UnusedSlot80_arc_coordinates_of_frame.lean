-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.arc_coordinates_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:40:49.647511+00:00
-- url     : https://prove2.me/submissions/46c191d6-0197-4158-a665-fab887bdef1e

import Definitions.hex_10.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_JumpsLetOfWin
import Definitions.hex_f5.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_SaturationPullbackOfRingCondition
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_7a.hex_6f.Def_Formalism_SharpRestriction_LevelLetterCocycles_WachFrobeniusLatticeUnramifiedFunctor
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_c4.hex_24.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcCoordinatesOfFrame
import Theorems.hex_94.hex_33.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arcL_at
import Theorems.hex_b0.hex_6e.Thm_Formalism_MainNotions_UnusedSlot80_ArcC_arcCore_of
import Theorems.hex_36.hex_cb.Thm_Formalism_MainNotions_LiftingTheory_gen_one_crys
import Theorems.hex_78.hex_e9.Thm_Formalism_MainNotions_LiftingTheory_lkd_local
import Theorems.hex_68.hex_7e.Thm_Formalism_MainNotions_UnusedSlot80_finrank_K0_eq_one_of_le_Kur
import Theorems.hex_ad.hex_57.Thm_Formalism_MainNotions_UnusedSlot80_neZero_finrank_max_unramified
import Theorems.hex_70.hex_5d.Thm_Formalism_MainNotions_UnusedSlot80_ring_condition_uniformizer_polynomial
import Theorems.hex_64.hex_7f.Thm_Formalism_MainNotions_UnusedSlot80_saturation_pullback_of_ring_condition
import Theorems.hex_57.hex_11.Thm_Formalism_MainNotions_WachCoordinates_Br_card_DelF
import Theorems.hex_f6.hex_4c.Thm_Formalism_MainNotions_WachCoordinates_Br_not_isUnit_p
import Theorems.hex_91.hex_3f.Thm_Formalism_MainNotions_WachCoordinates_Br_valRing_rec
import Theorems.hex_8a.hex_f3.Thm_P2M_Formalism_MainNotions_UnusedSlot80_caseA_of_unram__92712bd70041
import Theorems.hex_27.hex_61.Thm_P2M_Formalism_MainNotions_WachCoordinates_Br_card__of_df2f423a32e2


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.WachCoordinates.Br
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW)
    (Cm : CmpOf D.loc D.locA HW F) (hFr : ArcFrameL D HW) : ArcCoordinatesTheorem D HW F Cm := by
  rintro ⟨-, -, h5, h9, -, hTr, -, hSat⟩ l _ K LL hG hCA h5l
  have := neZero_finrank_max_unramified K
  have : FiniteDimensional ℚ_[l] ↥LL.1 := LL.2
  have hCW : Formalism.MainNotions.LiftingTheory.CaseA ((HW l).W K 1 LL hG) := caseA_of_unram' (D.loc l) (HW l) hG hCA.1 hCA.2.1
  have hs : ((HW l).W K 1 LL hG).s = 1 := (HW l).W_s K 1 LL hG
  have hp : ((D.loc l).PD K).p ≠ 2 := by rw [(D.loc l).PD_p]; exact hCA.2.1
  have hK := finrank_K0_eq_one_of_le_Kur hCA.1
  have hR := ring_condition_uniformizer_polynomial D HW F h9 l K LL hCA
  have hmod : ∀ T, IsCrys ((D.loc l).PD K) T.ρ → Formalism.MainNotions.DeltaInvariantLattices.wachModuleOverLetters ((HW l).W K 1 LL hG) T
      ((HW l).W K 1 LL hG).π₀ := fun T hT => ((h9 l K 1 LL hG T hT hs hp).2.2 hK).2
  have hc1 := Formalism.MainNotions.LiftingTheory.gen_one_crys ((HW l).W K 1 LL hG)
  have := Formalism.MainNotions.LiftingTheory.lkd_local (D.loc l) LL
  have hΔ : IsUnit ((((HW l).W K 1 LL hG).DelF.card : ℕ) : ↥(OL LL)) :=
    cardΔ_of (W := (HW l).W K 1 LL hG) (not_isUnit_p ((HW l).W K 1 LL hG) (valRing_rec (D.loc l) LL))
      (card_DelF (W := (HW l).W K 1 LL hG) hs hp hK (h9 l K 1 LL hG _ hc1))
  exact ⟨ArcC.arcCore_of _ (hTr l K 1 LL hG) hR (h5 l K 1 LL hG) hmod hΔ (hSat l K LL hG hCA h5l)
      (saturation_pullback_of_ring_condition D HW F h9 l K LL hG hCA h5l) (hFr l K LL hG hCA h5l),
    ArcC.arcL_at _ hΔ⟩
end Formalism.MainNotions.UnusedSlot80
