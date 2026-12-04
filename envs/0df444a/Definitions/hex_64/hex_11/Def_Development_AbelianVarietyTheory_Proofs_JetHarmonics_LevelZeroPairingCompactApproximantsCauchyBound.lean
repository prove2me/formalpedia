-- Prove2me | Definitions.hex_64.hex_11.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingCompactApproximantsCauchyBound
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroPairingCompactApproximantsCauchyBound
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:32:19.891546+00:00
-- url     : https://prove2.me/theorems/6411725c-b5bf-5c73-ab39-5d43627d2a13
-- title:
--   Level Zero Pairing Compact Approximants Cauchy Bound
-- statement:
--   Definitions and structural lemmas for Level Zero Pairing Compact Approximants Cauchy Bound, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/LevelZeroPairingCompactApproximantsCauchyBound.lean

import Mathlib
import Definitions.hex_06.hex_97.Def_Formalism_HermitianCurvature_StatementTBB
import Definitions.hex_d6.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CccoefMono
import Definitions.hex_51.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CutoffCompactApproximantsConvergeDecayClassStatement
import Definitions.hex_52.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliProductLevelZeroPairingNormLeStatement
import Definitions.hex_7e.hex_93.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CapelliProductLevelZeroPairingSesquilinearStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants Filter Topology MeasureTheory
namespace GlobalTheory.LevelZeroApprox
section
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
end
end GlobalTheory.LevelZeroApprox


