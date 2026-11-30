-- Prove2me | solution 1 for GlobalTheory.KZ.FreeAct.key
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:48:47.081278+00:00
-- url     : https://prove2.me/submissions/3f4650ed-dd2b-4e7f-82a3-59dd10e40bbe

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_13.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GlTwoPosRatMobiusBasicLaws
import Definitions.hex_d7.hex_12.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Gamma1CapGamma0LevelActsFreelyUpperHalfPlane

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.FreeAct
namespace GlobalTheory.KZ.FreeAct
theorem _root_.solution (a b c d x y : ℝ) (h1 : a - d = 2 * c * x) (h2 : c * (x ^ 2 - y ^ 2) + (d - a) * x - b = 0)
    (hdet : a * d - b * c = 1) : 4 * c ^ 2 * y ^ 2 = 4 - (a + d) ^ 2 := by
  linear_combination (-4 * c) * h2 + 4 * hdet + (a - d - 2 * c * x) * h1
end GlobalTheory.KZ.FreeAct
