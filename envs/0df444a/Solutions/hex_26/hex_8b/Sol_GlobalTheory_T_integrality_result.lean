-- Prove2me | solution 1 for GlobalTheory.T.integrality_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T13:18:17.161345+00:00
-- url     : https://prove2.me/submissions/5d15db09-4e06-4930-a50c-6fa464b75b65

import Mathlib
import Definitions.hex_e5.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_49.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralityResultStatement
import Theorems.hex_a2.hex_12.Thm_GlobalTheory_HalfGeo_IntProof_intSt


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
theorem _root_.solution : IntSt := by
  first | exact @GlobalTheory.HalfGeo.IntProof.intSt | exact GlobalTheory.HalfGeo.IntProof.intSt | (intros; apply GlobalTheory.HalfGeo.IntProof.intSt <;> assumption)
end _root_.GlobalTheory.T
