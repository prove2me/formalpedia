-- Prove2me | Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormMeanInfPosLogLeDefiniteThetaPairStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormMeanInfPosLogLeDefiniteThetaPairStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-04T02:50:35.735306+00:00
-- url     : https://prove2.me/theorems/b6a19247-125d-5e6b-8543-b6a5de1ee859
-- title:
--   Norm Mean Inf Pos Log Le Definite Theta Pair Statement
-- statement:
--   Definitions and structural lemmas for Norm Mean Inf Pos Log Le Definite Theta Pair Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/NormMeanInfPosLogLeDefiniteThetaPairStatement.lean

import Mathlib
import Definitions.hex_14.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormMeanInfPosLogLeDefiniteThetaPair
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators


