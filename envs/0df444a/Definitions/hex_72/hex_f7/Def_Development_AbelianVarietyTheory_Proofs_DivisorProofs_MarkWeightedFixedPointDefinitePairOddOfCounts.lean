-- Prove2me | Definitions.hex_72.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkWeightedFixedPointDefinitePairOddOfCounts
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkWeightedFixedPointDefinitePairOddOfCounts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T08:37:52.053432+00:00
-- url     : https://prove2.me/theorems/72f7c7a5-3e6b-568e-9c3c-3bf2c41339a6
-- title:
--   Mark Weighted Fixed Point Definite Pair Odd Of Counts
-- statement:
--   Definitions and structural lemmas for Mark Weighted Fixed Point Definite Pair Odd Of Counts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MarkWeightedFixedPointDefinitePairOddOfCounts.lean

import Mathlib
import Definitions.hex_5f.hex_17.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DPairOneIrr
import Definitions.hex_cf.hex_c7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_MarkWeightedFixedPointEqDefinitePairOdd
import Definitions.hex_3a.hex_49.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_FinitelyManyMarkedClassesTermDegreeOne
import Definitions.hex_9b.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedFieldPairsEquivDefiniteFieldPairsOdd
import Definitions.hex_52.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MarkedRootRealSignatureOne
import Definitions.hex_78.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DotConjTransposeMulMul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount GlobalTheory.LKCx GlobalTheory.LKDef
open scoped TensorProduct Classical
namespace GlobalTheory.RootSumWeights
end GlobalTheory.RootSumWeights


