-- Prove2me | Definitions.hex_7b.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeTranslateHalfPeriodSigmaStarPowEightMulEq
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_LatticeTranslateHalfPeriodSigmaStarPowEightMulEq
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-28T14:13:06.274674+00:00
-- url     : https://prove2.me/theorems/7b02444f-8cbb-4a35-ba8b-fd3458476a0a
-- title:
--   Lattice Translate Half Period Sigma Star Pow Eight Mul Eq
-- statement:
--   Definitions and structural lemmas for Lattice Translate Half Period Sigma Star Pow Eight Mul Eq, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/LatticeTranslateHalfPeriodSigmaStarPowEightMulEq.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_d7.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_Cval
import Definitions.hex_69.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TranslateModifiedSigmaTwoMulAtZero
import Definitions.hex_76.hex_25.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_WeierstrassPAddOfNeOfDerivNeZero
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
noncomputable section
namespace GlobalTheory.HalfPeriodValue
open Filter Topology
end GlobalTheory.HalfPeriodValue


