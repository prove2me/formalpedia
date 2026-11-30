-- Prove2me | Definitions.hex_04.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowers
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallTorsionKilledByPrimePowers
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T11:56:30.572187+00:00
-- url     : https://prove2.me/theorems/04a89c78-be4b-5d71-a502-52c154aacac8
-- title:
--   Small Torsion Killed By Prime Powers
-- statement:
--   Definitions and structural lemmas for Small Torsion Killed By Prime Powers, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/SmallTorsionKilledByPrimePowers.lean

import Mathlib
import Definitions.hex_99.hex_f2.Def_Development_AbelianVarietyTheory_Definitions_Jets_CmLatticeCommutatorPairingPowEqOneOfGoodLift
import Definitions.hex_22.hex_91.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ImagQuadraticMaximalOrderArithmeticAtSplitPrime
import Definitions.hex_8f.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MultiplicativeCoordAddAndComplexMulStatement
import Definitions.hex_5b.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmallPointMultiplicativeCoordinateExistsUniqueStatement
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
namespace GlobalTheory.MomOne.SmallTors
variable {q : ℕ} [hq : Fact q.Prime]
end GlobalTheory.MomOne.SmallTors
namespace GlobalTheory.MomOne
open SmallTors
end GlobalTheory.MomOne


