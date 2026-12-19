-- Prove2me | solution 2 for GlobalTheory.TheoremTBRecords.aux_of_blochKato_tateDuality_eulerChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-19T07:19:41.759682+00:00
-- url     : https://prove2.me/submissions/c0da3448-8b82-4652-b989-946baebcbaa9

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_96.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedTorsionClassTheoremGoodCaseStatement
import Definitions.hex_03.hex_55.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiesAndInputsOfDualityEuler
import Definitions.hex_14.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlochKatoLocalAllOfTateDualityEulerCharStatement
import Definitions.hex_aa.hex_04.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TheoremTbOfLocalBlochKatoDualityEuler
import Theorems.hex_c5.hex_e7.Thm_GlobalTheory_LocInputs_ties_and_inputs_of_duality_euler
import Theorems.hex_6b.hex_20.Thm_GlobalTheory_T_blochKatoLocal_all_of_tateDuality_eulerChar
import Theorems.hex_fd.hex_9c.Thm_GlobalTheory_T_twistedTorsionClassTheorem_goodCase


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
open GlobalTheory GlobalTheory.TheoremTBRecords
namespace GlobalTheory.TheoremTBRecords
theorem _root_.solution :
    GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK →
      ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F),
        LocalSituation.Conclusion4 D HW F := by
  intro hBK hTD hEC D HW F _Cm
  obtain ⟨_J, hA⟩ := GlobalTheory.LocInputs.ties_and_inputs_of_duality_euler hTD hEC D HW F
  exact GlobalTheory.T.twistedTorsionClassTheorem_goodCase D HW F hA (GlobalTheory.T.blochKatoLocal_all_of_tateDuality_eulerChar hBK hTD hEC D)
end GlobalTheory.TheoremTBRecords
