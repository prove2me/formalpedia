-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.w_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:54:02.562085+00:00
-- url     : https://prove2.me/submissions/e437c5f0-48f9-4e60-9f99-0699faec17b5

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_40.hex_a6.Thm_GlobalTheory_MomOne_OKArith_sq_two_w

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
theorem _root_.solution {d k : ℕ} (hk : 4 * k = d + 1) : wK d ^ 2 = wK d - k := by
  have h := sq_two_w d
  have hk' : (4 : ℂ) * k = d + 1 := by exact_mod_cast hk
  linear_combination (1/4 : ℂ) * h + (1/4 : ℂ) * hk'
end GlobalTheory.MomOne.OKArith
