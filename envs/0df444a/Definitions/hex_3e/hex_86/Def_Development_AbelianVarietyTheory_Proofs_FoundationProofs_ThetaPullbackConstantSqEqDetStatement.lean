-- Prove2me | Definitions.hex_3e.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDetStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDetStatement
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T15:02:21.460512+00:00
-- url     : https://prove2.me/theorems/3e864a91-cbe0-5a08-969e-13fad0aebaeb
-- title:
--   Theta Pullback Constant Sq Eq Det Statement
-- statement:
--   Definitions and structural lemmas for Theta Pullback Constant Sq Eq Det Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThetaPullbackConstantSqEqDetStatement.lean

import Mathlib
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDet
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


