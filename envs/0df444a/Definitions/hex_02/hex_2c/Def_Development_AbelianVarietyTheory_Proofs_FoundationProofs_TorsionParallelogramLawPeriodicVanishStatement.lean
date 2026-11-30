-- Prove2me | Definitions.hex_02.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionParallelogramLawPeriodicVanishStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionParallelogramLawPeriodicVanishStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T14:08:07.319717+00:00
-- url     : https://prove2.me/theorems/022c58dc-77bb-5df7-9f9e-0fded3865e36
-- title:
--   Torsion Parallelogram Law Periodic Vanish Statement
-- statement:
--   Definitions and structural lemmas for Torsion Parallelogram Law Periodic Vanish Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionParallelogramLawPeriodicVanishStatement.lean

import Mathlib
import Definitions.hex_90.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionParallelogramLawPeriodicVanish
import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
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
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators


