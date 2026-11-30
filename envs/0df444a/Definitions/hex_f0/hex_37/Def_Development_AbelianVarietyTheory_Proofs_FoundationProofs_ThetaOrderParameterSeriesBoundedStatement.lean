-- Prove2me | Definitions.hex_f0.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOrderParameterSeriesBoundedStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOrderParameterSeriesBoundedStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:34:05.360935+00:00
-- url     : https://prove2.me/theorems/f03746f2-d001-43e7-8189-111c05889f01
-- title:
--   Theta Order Parameter Series Bounded Statement
-- statement:
--   Definitions and structural lemmas for Theta Order Parameter Series Bounded Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaOrderParameterSeriesBoundedStatement.lean

import Mathlib
import Definitions.hex_09.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaOrderParameterSeriesBounded
import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.EvenTheta
open scoped BigOperators


