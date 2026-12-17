-- Prove2me | solution 1 for GlobalTheory.T.gram_matrix_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T14:19:27.81749+00:00
-- url     : https://prove2.me/submissions/754a22b2-2d2e-4c68-a767-523caef75ea7

import Mathlib
import Definitions.hex_95.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_00.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramMatrixResultStatement
import Theorems.hex_13.hex_87.Thm_GlobalTheory_HalfGeo_gram
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HalfGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GramSt := by
  first | exact @GlobalTheory.HalfGeo.gram | exact GlobalTheory.HalfGeo.gram | (intros; apply GlobalTheory.HalfGeo.gram <;> assumption)
end _root_.GlobalTheory.T
