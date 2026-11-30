-- Prove2me | Definitions.hex_f0.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_ConstantCoeffSubstEq
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-27T12:39:22.693957+00:00
-- url     : https://prove2.me/theorems/f0a86ac7-6bb1-58eb-b346-9d8944de4558
-- title:
--   Constant Coeff Subst Eq
-- statement:
--   Definitions and structural lemmas for Constant Coeff Subst Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/ConstantCoeffSubstEq.lean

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
namespace GlobalTheory.MomOne.FeUniq
variable {q : ℕ} [Fact q.Prime]
end GlobalTheory.MomOne.FeUniq


