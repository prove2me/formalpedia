-- Prove2me | solution 1 for GlobalTheory.T.vector_bundle_result
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T15:09:03.022608+00:00
-- url     : https://prove2.me/submissions/5b1ce33b-1141-4286-8f44-9dda7367ac50

import Mathlib
import Definitions.hex_a1.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleResult
import Mathlib
import Definitions.hex_5b.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsWeilChar
import Definitions.hex_de.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorBundleResultStatement
import Theorems.hex_5d.hex_0e.Thm_GlobalTheory_HalfGeo_bundleSt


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
theorem _root_.solution : BundleSt := by
  first | exact @GlobalTheory.HalfGeo.bundleSt | exact GlobalTheory.HalfGeo.bundleSt | (intros; apply GlobalTheory.HalfGeo.bundleSt <;> assumption)
end _root_.GlobalTheory.T
