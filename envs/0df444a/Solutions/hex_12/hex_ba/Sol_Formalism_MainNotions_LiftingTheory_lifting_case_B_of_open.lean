-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lifting_case_B_of_open
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T14:00:11.730155+00:00
-- url     : https://prove2.me/submissions/8c616b46-3d78-4c12-8ef1-8006163a2f11

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_0e.hex_92.Thm_Formalism_MainNotions_LiftingTheory_coreLiftB_of
import Theorems.hex_01.hex_c4.Thm_Formalism_MainNotions_LiftingTheory_linj_HExact_of
import Theorems.hex_23.hex_25.Thm_Formalism_MainNotions_LiftingTheory_lker_HKer_D
import Theorems.hex_58.hex_a4.Thm_Formalism_MainNotions_LiftingTheory_liftb_HOne_holds
import Theorems.hex_7c.hex_1c.Thm_Formalism_MainNotions_LiftingTheory_liftb_HExt_holds
import Theorems.hex_4f.hex_cd.Thm_Formalism_MainNotions_LiftingTheory_gam_zl


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (a2 : adm2 D HW F) (a5 : adm5 D HW F) (a6 : adm6 D HW F) (a11 : adm11 D HW F)
    (a13 : adm13 D HW F) (a14 : adm14 D HW F) (a15 : adm15 D HW F) (a17 : adm17 D HW F) (a21 : Formalism.MainNotions.CrystallineLiftingBounds.adm21 D HW F)
    (a22 : Formalism.MainNotions.CrystallineLiftingBounds.adm22 D HW F) (a23 : Formalism.MainNotions.CrystallineLiftingBounds.adm23 D HW F) (hWB : WachKillsCaseB D HW F) (hO : liftOpen D HW F) (hOB : liftBOpen D HW F) :
    LiftTheoremCaseB D HW F := by
  intro l _ K s LL h
  obtain ⟨z, hz, hzv⟩ := gam_zl (P := D.loc l) (H := HW l) h
  exact coreLiftB_of (ℓ := l) ((HW l).W K s LL h) ((D.loc l).PD_p K) z hz
    (by rw [(HW l).W_s]; exact hzv) (fun _ _ _ => True) (a2 l K s LL h) (a5 l K s LL h) (a6 l K s LL h)
    (a11 l K s LL h) (a13 l K s LL h) (a14 l K s LL h) (a15 l K s LL h) (a17 l K s LL h)
    (a21 l K s LL h).1 (a23 l K LL) (hWB l K s LL h) (lker_HKer_D D HW F a22 l K s LL h)
    (linj_HExact_of _ ((F l).E K s LL h).tie (hO l K s LL h)) (hOB l K s LL h)
    (liftb_HExt_holds D HW F l K s LL h) (liftb_HOne_holds D HW F l K s LL h)
end Formalism.MainNotions.LiftingTheory
