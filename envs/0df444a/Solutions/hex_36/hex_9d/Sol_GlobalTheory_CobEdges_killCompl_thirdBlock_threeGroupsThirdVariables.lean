-- Prove2me | solution 1 for GlobalTheory.CobEdges.killCompl_thirdBlock_threeGroupsThirdVariables
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T01:57:53.958809+00:00
-- url     : https://prove2.me/submissions/d2dca83f-a4a3-4f5c-ad60-78a80a74225a

import Mathlib
import Definitions.hex_ee.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqZeroOfForallPowDvd
import Definitions.hex_22.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoeffEdgesMemOfCoboundaryTwoCoeffsInIdeal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open MvPowerSeries GlobalTheory GlobalTheory.Katz GlobalTheory.QLog
open GlobalTheory GlobalTheory.CobEdges
variable {Q : Type} [CommRing Q] {d : ℕ}
namespace GlobalTheory.CobEdges
theorem _root_.solution : (fun i => killCompl (e3 d) (x3 (R := Q) (d := d) i)) = fun i => X i :=
  funext fun i => killCompl_X (e := e3 d) i
end GlobalTheory.CobEdges
