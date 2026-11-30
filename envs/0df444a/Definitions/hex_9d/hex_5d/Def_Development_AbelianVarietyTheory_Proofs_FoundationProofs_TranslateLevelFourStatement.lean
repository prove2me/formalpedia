-- Prove2me | Definitions.hex_9d.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateLevelFourStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateLevelFourStatement
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T12:29:20.231576+00:00
-- url     : https://prove2.me/theorems/9d5db16e-2fb2-519c-ab1b-28266e2fbacb
-- title:
--   Translate Level Four Statement
-- statement:
--   Definitions and structural lemmas for Translate Level Four Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TranslateLevelFourStatement.lean

import Mathlib
import Definitions.hex_f8.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateLevelFour
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_44.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.GalTheta
open scoped BigOperators


