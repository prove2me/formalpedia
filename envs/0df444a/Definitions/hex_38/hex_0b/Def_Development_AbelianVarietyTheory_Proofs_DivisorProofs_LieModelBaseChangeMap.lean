-- Prove2me | Definitions.hex_38.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieModelBaseChangeMap
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieModelBaseChangeMap
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T12:48:04.386627+00:00
-- url     : https://prove2.me/theorems/380b450c-cab3-52e1-bb9e-5a255fb0e666
-- title:
--   Lie Model Base Change Map
-- statement:
--   Definitions and structural lemmas for Lie Model Base Change Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LieModelBaseChangeMap.lean

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_de.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTraceDefiniteFormEqSumConjClassesStatement
import Definitions.hex_c6.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentSumEqZeroOfOrbitalIntegralEqZeroStatement
import Definitions.hex_cf.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BiInvariantTestFunctionSum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
namespace GlobalTheory.LKDef
end GlobalTheory.LKDef


