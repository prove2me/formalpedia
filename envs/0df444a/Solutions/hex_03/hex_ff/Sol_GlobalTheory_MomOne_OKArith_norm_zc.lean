-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.norm_zc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:47:32.619466+00:00
-- url     : https://prove2.me/submissions/13f7ae79-5d5d-420e-baf5-c9f23ac38050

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
variable {q : ℕ} [hq : Fact q.Prime]
namespace GlobalTheory.MomOne.OKArith
theorem _root_.solution (a : ℤ_[q]) : ‖zcHom q a‖ = ‖a‖ := by
  change ‖algebraMap ℚ_[q] ℂ_[q] (a : ℚ_[q])‖ = _
  rw [norm_algebraMap']; rfl
end GlobalTheory.MomOne.OKArith
