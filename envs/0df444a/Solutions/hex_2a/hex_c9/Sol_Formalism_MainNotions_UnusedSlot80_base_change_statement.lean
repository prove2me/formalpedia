-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.base_change_statement
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-30T16:45:51.974814+00:00
-- url     : https://prove2.me/submissions/680f1e9a-34ba-4458-8f6a-ed41124c99d2

import Definitions.hex_43.hex_c1.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeOfCoefficientJump
import Definitions.hex_9b.hex_2d.Def_Formalism_SharpRestriction_LevelLetterCocycles_JointConditionsZpowers_BaseCoefJumpProof
import Definitions.hex_21.hex_b4.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangeEveryTheory
import Theorems.hex_8c.hex_c3.Thm_Formalism_MainNotions_N_GlobalTheory_coefficient_jump_general
import Theorems.hex_98.hex_a7.Thm_Formalism_MainNotions_UnusedSlot80_BCF_base_change_statement_of_jump


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80
open Formalism.BasicNotions
namespace Formalism.MainNotions.UnusedSlot80
theorem _root_.solution (D : D7) : H1fBaseChangeTheorem D := BCF.base_change_statement_of_jump Formalism.MainNotions.N.GlobalTheory.coefficient_jump_general D
end Formalism.MainNotions.UnusedSlot80
