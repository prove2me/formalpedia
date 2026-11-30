-- Prove2me | Definitions.hex_39.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_UwEllipticFlow
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T12:40:01.347482+00:00
-- url     : https://prove2.me/theorems/399acf2e-3fed-5d2f-8903-dc884853a4c5
-- title:
--   Uw Elliptic Flow
-- statement:
--   Definitions and structural lemmas for Uw Elliptic Flow, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/UwEllipticFlow.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.MomOne Filter PeriodPair
open scoped ComplexConjugate BigOperators Topology
namespace GlobalTheory.MomOne.UW
variable {q : ℕ} [Fact q.Prime] (M : Mdl q)
end GlobalTheory.MomOne.UW
namespace GlobalTheory.MomOne
open UW
end GlobalTheory.MomOne


