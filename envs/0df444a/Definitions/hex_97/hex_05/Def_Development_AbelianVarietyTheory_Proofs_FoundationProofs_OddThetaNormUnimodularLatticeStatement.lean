-- Prove2me | Definitions.hex_97.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLatticeStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLatticeStatement
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:04:18.0785+00:00
-- url     : https://prove2.me/theorems/9705376d-ba7d-5eb8-a65c-325da0db518b
-- title:
--   Odd Theta Norm Unimodular Lattice Statement
-- statement:
--   Definitions and structural lemmas for Odd Theta Norm Unimodular Lattice Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/OddThetaNormUnimodularLatticeStatement.lean

import Mathlib
import Definitions.hex_c8.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaNormUnimodularLattice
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


