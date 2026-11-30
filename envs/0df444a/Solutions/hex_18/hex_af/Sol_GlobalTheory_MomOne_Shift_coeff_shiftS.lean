-- Prove2me | solution 1 for GlobalTheory.MomOne.Shift.coeff_shiftS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:52:57.768697+00:00
-- url     : https://prove2.me/submissions/44d1852c-8e91-4ede-b957-e510355e280a

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
import Theorems.hex_9a.hex_4c.Thm_GlobalTheory_MomOne_Shift_coeff_sS_pow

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
noncomputable section
open GlobalTheory GlobalTheory.MomOne GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
namespace GlobalTheory.MomOne.Shift
theorem _root_.solution (ζ : ℂ_[q]) (f : ℂ_[q]⟦X⟧) (n : ℕ) :
    coeff n (shiftS ζ f) = ∑' m, coeff m f * coeff n (sS ζ ^ m) := by
  simp only [shiftS, PowerSeries.coeff_mk, coeff_sS_pow]
end GlobalTheory.MomOne.Shift
