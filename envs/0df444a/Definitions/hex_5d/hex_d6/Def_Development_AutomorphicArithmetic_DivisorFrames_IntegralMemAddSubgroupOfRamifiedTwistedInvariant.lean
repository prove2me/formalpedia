-- Prove2me | Definitions.hex_5d.hex_d6.Def_Development_AutomorphicArithmetic_DivisorFrames_IntegralMemAddSubgroupOfRamifiedTwistedInvariant
-- name    : Development_AutomorphicArithmetic_DivisorFrames_IntegralMemAddSubgroupOfRamifiedTwistedInvariant
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-04T20:37:29.883103+00:00
-- url     : https://prove2.me/theorems/5dd68daf-ab7d-5060-816c-dc56c51b2700
-- title:
--   Integral Mem Add Subgroup Of Ramified Twisted Invariant
-- statement:
--   Definitions and structural lemmas for Integral Mem Add Subgroup Of Ramified Twisted Invariant, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/IntegralMemAddSubgroupOfRamifiedTwistedInvariant.lean

import Mathlib
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_cc.hex_15.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ScaledIntegerPeriodic
import Definitions.hex_9b.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ShellSumEquivariantNonzero
import Definitions.hex_c6.hex_62.Def_Development_AutomorphicArithmetic_DivisorFrames_SetIntegralMemAddSubgroupOfOpenSubgroupInvariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory ValuativeRel Matrix GlobalTheory.SplitWeil GlobalTheory.SplitFlip
open scoped Pointwise
attribute [-instance] Formalism.DoubleCosetMeasures.instMeasGL Formalism.DoubleCosetMeasures.instMeasMat
section SlopeTestRemainingChoices
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
end SlopeTestRemainingChoices


