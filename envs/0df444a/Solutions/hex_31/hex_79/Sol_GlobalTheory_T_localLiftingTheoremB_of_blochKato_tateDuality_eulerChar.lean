-- Prove2me | solution 1 for GlobalTheory.T.localLiftingTheoremB_of_blochKato_tateDuality_eulerChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-19T08:27:14.203997+00:00
-- url     : https://prove2.me/submissions/5375a716-2973-4b43-b1fe-a378b7d98b3c

import Mathlib
import Definitions.hex_bb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremBOfBlochKatoTateDualityEulerC
import Definitions.hex_f6.hex_33.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArcLiftingSetup
import Definitions.hex_60.hex_6f.Def_Formalism_GaloisCohomology_LocalTateDualityK
import Definitions.hex_43.hex_ff.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__RationalDualityOfAllCoefficients_8c9efc4f333ec483
import Definitions.hex_04.hex_64.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalLiftingTheoremBOfBlochKatoTateDualityEulerCStatement
import Theorems.hex_6e.hex_9c.Thm_GlobalTheory_Cyc_Cont_Bd_apply
import Theorems.hex_be.hex_e3.Thm_GlobalTheory_theoremB_closing


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.BlochKatoLocal → Formalism.GaloisCohomology.LocalTateDualityK → Formalism.GaloisCohomology.LocalEulerCharK → ∀ (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), ∀ C : ℝ, (320 : ℝ) ≤ C → ArcLiftingSetup.aux₃ D HW F C := by
  first | exact @GlobalTheory.theoremB_closing | exact GlobalTheory.theoremB_closing | (intros; apply GlobalTheory.theoremB_closing <;> assumption)
end _root_.GlobalTheory.T
