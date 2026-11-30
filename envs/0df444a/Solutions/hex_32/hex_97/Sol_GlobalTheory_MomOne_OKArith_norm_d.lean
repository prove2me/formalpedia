-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.norm_d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T12:52:49.831604+00:00
-- url     : https://prove2.me/submissions/dbbeb226-0dd2-413d-aded-c74e8663de8f

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Theorems.hex_e0.hex_6e.Thm_GlobalTheory_MomOne_OKArith_not_dvd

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
theorem _root_.solution {d : ℕ} (hs : Split d q) : ‖(d : ℤ_[q])‖ = 1 := by
  have h := not_dvd hs
  have h1 : ¬ ‖((d : ℤ) : ℤ_[q])‖ < 1 := by
    rw [PadicInt.norm_int_lt_one_iff_dvd]; exact_mod_cast h
  push_cast at h1
  exact le_antisymm (PadicInt.norm_le_one _) (not_lt.1 h1)
end GlobalTheory.MomOne.OKArith
