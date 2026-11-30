-- Prove2me | solution 1 for GlobalTheory.MomOne.OKArith.int_dvd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T12:47:24.977513+00:00
-- url     : https://prove2.me/submissions/014d4cad-2a50-462d-a9f9-88d169c1ac88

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
theorem _root_.solution {n : ℕ} {a : ℤ} (h : (q : ℤ_[q]) ^ n ∣ (a : ℤ_[q])) : (q : ℤ) ^ n ∣ a := by
  rw [← Ideal.mem_span_singleton, ← PadicInt.norm_le_pow_iff_mem_span_pow,
    PadicInt.norm_int_le_pow_iff_dvd] at h
  exact_mod_cast h
end GlobalTheory.MomOne.OKArith
