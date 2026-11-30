-- Prove2me | Definitions.hex_24.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffShiftS
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T12:31:41.194323+00:00
-- url     : https://prove2.me/theorems/24e5e484-acbd-4161-9c95-84d132979dcb
-- title:
--   Constant Coeff Shift S
-- statement:
--   Definitions and structural lemmas for Constant Coeff Shift S, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffShiftS.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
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
namespace GlobalTheory.MomOne.Shift
variable {q : ℕ} [Fact q.Prime]
def sS (ζ : ℂ_[q]) : ℂ_[q]⟦X⟧ := C ζ * (1 + X) - 1
end GlobalTheory.MomOne.Shift


