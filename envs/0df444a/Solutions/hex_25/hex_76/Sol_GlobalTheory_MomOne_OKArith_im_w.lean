-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.im_w
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:46:40.481135+00:00
-- url     : https://prove2.me/submissions/745605fa-81a8-43d6-bd64-7194cc111178

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne
open scoped ComplexConjugate BigOperators Topology
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.OKArith
namespace GlobalTheory.MomOne.OKArith
theorem _root_.solution (d : ℕ) : (wK d).im = Real.sqrt d / 2 := by
  unfold wK; simp
end GlobalTheory.MomOne.OKArith
