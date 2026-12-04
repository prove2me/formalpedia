-- Prove2me | solution 1 for GlobalTheory.torusAlgebraic_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T11:52:36.526286+00:00
-- url     : https://prove2.me/submissions/54424880-f25d-404b-83d9-2af42e63bf6a

import Mathlib
import Definitions.hex_01.hex_70.Def_Development_AbelianVarietyTheory_Statements_ThetaLevelCharacters_MemThetaLevelCharDimZero
import Definitions.hex_3f.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TorusAlgebraicOfSectionsOfVeryAmple
import Definitions.hex_c4.hex_43.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_SectionsPowEqThetaLevelChar
import Definitions.hex_bd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FormallyUnramifiedOfDerivations
import Definitions.hex_ef.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TorusAlgebraicHolds
import Theorems.hex_ef.hex_24.Thm_GlobalTheory_ThetaBundleSec_sections_pow_eq_thetaLevelChar
import Theorems.hex_51.hex_3e.Thm_GlobalTheory_thetaBundle_veryAmpleAt
import Theorems.hex_fb.hex_0e.Thm_GlobalTheory_torusAlgebraic_of_sections_of_veryAmple


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution : TorusAlgebraic :=
  torusAlgebraic_of_sections_of_veryAmple ThetaBundleSec.sections_pow_eq_thetaLevelChar thetaBundle_veryAmpleAt
end GlobalTheory
