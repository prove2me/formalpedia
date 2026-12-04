-- Prove2me | solution 1 for GlobalTheory.Unfold.GenLoc.locBBne_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T15:29:38.328328+00:00
-- url     : https://prove2.me/submissions/74430d52-9e5e-494e-b673-95d799e6e6a8

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_b0.hex_03.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SaturatedPf
import Definitions.hex_ae.hex_84.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_SatGram
import Definitions.hex_0b.hex_50.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_GenericRatioOfBoundHolds
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_e1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalUnitriangularFrameChangeLocalScalings
import Definitions.hex_1c.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnsignedLocalTermRowLatticeIsTerm
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_ce.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RationalIsometryExtendsLocalIsometryStatement
import Definitions.hex_5f.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermDefectEqOfLatticeEqStatement
import Definitions.hex_36.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermAtBasePointOfFramesStatement
import Definitions.hex_dd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsGenericTermIffNoLocalDefectBaseFrames
import Theorems.hex_4d.hex_0b.Thm_GlobalTheory_Unfold_GenLoc_bbne_sign
import Theorems.hex_d9.hex_9c.Thm_GlobalTheory_LocOver_locU_f_eq
import Theorems.hex_e5.hex_b4.Thm_P2M_GlobalTheory_LocOver_locU_f__eq_fd92ea0e9999
import Theorems.hex_25.hex_85.Thm_PI_PoincareSeriesInner_W_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.GenLoc
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
namespace GlobalTheory.Unfold.GenLoc
theorem _root_.solution (Z : LocDat D) (p : PlF D) (Λ : LV D) {T T' : D.host.E}
    (F : LFlag (VS D) D.R.rS T) (F' : LFlag (VS D) D.R.rS T') (Tn T'n : ℕ) :
    LocNG.BBne (H := locH Z p) (GlobalTheory.LocOver.locU Z p Λ F F' Tn T'n) ↔ locBBne Z p Λ F F' Tn T'n := by
  have hmem : ∀ x : (D.s.atP p).Ep, x * x = 1 → x ∈ (Z.M p).L.O := fun x hx => by
    rw [(Z.M p).L.O_def]
    exact IsIntegral.of_pow two_pos (by rw [sq, hx]; exact isIntegral_one)
  have hsplit : ∀ g, (Z.M p).split = some g → ∀ b, sgnP' D p b = sgnP D p b := by
    intro g hg b
    have ag := Z.agree p
    unfold Agree at ag
    obtain ⟨-, -, -, -, -, hm⟩ := ag
    rw [hg] at hm
    unfold sgnP'
    rcases hs : (D.s.atP p).split with _ | sg
    · rw [hs] at hm; exact (hm : False).elim
    · rfl
  let s : Fin (D.R.rS + 1) → (Z.M p).L.O := fun a => ⟨sgnP D p a, hmem _ (localSign_sq p a)⟩
  let s' : Fin (D.R.rS + 1) → (Z.M p).L.O := fun a => ⟨sgnP' D p a, hmem _ (sgnP'_sq p a)⟩
  unfold locBBne
  exact bbne_sign (locH Z p) (locTerm Z p Λ F F' Tn T'n) (GlobalTheory.LocOver.locU Z p Λ F F' Tn T'n) s s'
    (fun a => Subtype.ext (localSign_sq p a)) (fun a => Subtype.ext (sgnP'_sq p a)) rfl
    (fun a => congrFun (GlobalTheory.LocOver.locU_f_eq Z p Λ F F' Tn T'n) a)
    (fun a => congrFun (GlobalTheory.LocOver.locU_f'_eq Z p Λ F F' Tn T'n) a)
    (fun g hg => funext fun b => Subtype.ext (hsplit g hg b))
end GlobalTheory.Unfold.GenLoc
