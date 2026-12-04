-- Prove2me | solution 1 for GlobalTheory.CobEdges.killCompl_thirdBlock_threeGroupsFirstVariables
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:53:21.899846+00:00
-- url     : https://prove2.me/submissions/fee9570c-b181-4b4d-bf18-60e63adb209d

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
theorem _root_.solution : (fun i => killCompl (e3 d) (x1 (R := Q) (d := d) i)) = fun _ => 0 :=
  funext fun _ => killCompl_X_eq_zero (by rintro ⟨j, hj⟩; exact Sum.inr_ne_inl hj)
end GlobalTheory.CobEdges
