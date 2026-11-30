-- Prove2me | Definitions.hex_30.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomLatticeCommensurableOrthonormalStatement
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomLatticeCommensurableOrthonormalStatement
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T11:33:41.138899+00:00
-- url     : https://prove2.me/theorems/309c9bc2-fbda-5f62-b3c2-5cb52a806734
-- title:
--   Exists Hom Lattice Commensurable Orthonormal Statement
-- statement:
--   Definitions and structural lemmas for Exists Hom Lattice Commensurable Orthonormal Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsHomLatticeCommensurableOrthonormalStatement.lean

import Mathlib
import Definitions.hex_a7.hex_15.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHomLatticeCommensurableOrthonormal
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.ThetaConj
open scoped BigOperators


