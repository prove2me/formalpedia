-- Prove2me | solution 1 for GlobalTheory.T.torsor_trivial_strict_henselisation_origin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:10:43.011305+00:00
-- url     : https://prove2.me/submissions/d7d8d67a-3e42-4db2-b8b9-22f1ac4aa198

import Mathlib
import Definitions.hex_7a.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialStrictHenselisationOrigin
import Mathlib
import Definitions.hex_15.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorsTrivial
import Definitions.hex_49.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsorTrivialStrictHenselisationOriginStatement
import Theorems.hex_3d.hex_1c.Thm_GlobalTheory_KeyOriginCut_keyOrigin


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing Polynomial
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.LocAcyc.KeyOrigin := by
  first | (exact @GlobalTheory.KeyOriginCut.keyOrigin) | (exact GlobalTheory.KeyOriginCut.keyOrigin) | (intros; apply GlobalTheory.KeyOriginCut.keyOrigin  <;> assumption)
end _root_.GlobalTheory.T
