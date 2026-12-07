-- Prove2me | solution 1 for GlobalTheory.T.cokernel_crystalline_surjection_killed_by_X_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:36:35.389929+00:00
-- url     : https://prove2.me/submissions/3d725190-ac76-405c-9524-cec3177a8c16

import Mathlib
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelCrystallineSurjectionKilledByXPow
import Definitions.hex_2f.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_UsedLocalConclusion
import Definitions.hex_49.hex_df.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NotFullBot
import Definitions.hex_cd.hex_42.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CokernelCrystallineSurjectionKilledByXPowStatement
import Theorems.hex_6e.hex_2f.Thm_GlobalTheory_NL_CokerKill_X_pow_kills_coker


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc TensorProduct GlobalTheory.NL Formalism.MainNotions.DeltaInvariantLattices
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : Formalism.BasicNotions.D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (Cm : CmpOf D.loc D.locA HW F), lem3 D HW F := by
  first | exact @GlobalTheory.NL.CokerKill.X_pow_kills_coker | exact GlobalTheory.NL.CokerKill.X_pow_kills_coker | (intros; apply GlobalTheory.NL.CokerKill.X_pow_kills_coker <;> assumption)
end _root_.GlobalTheory.T
