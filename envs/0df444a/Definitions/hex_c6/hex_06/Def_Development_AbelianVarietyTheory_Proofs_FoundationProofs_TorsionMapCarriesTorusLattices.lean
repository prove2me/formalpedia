-- Prove2me | Definitions.hex_c6.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionMapCarriesTorusLattices
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_TorsionMapCarriesTorusLattices
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T13:12:56.237234+00:00
-- url     : https://prove2.me/theorems/c606979f-7815-5e71-9912-5eaf37c5155c
-- title:
--   Torsion Map Carries Torus Lattices
-- statement:
--   Definitions and structural lemmas for Torsion Map Carries Torus Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TorsionMapCarriesTorusLattices.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_18.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_PderivIterEqPderivListOfDifferentiableOn
import Definitions.hex_b2.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsTraceCompatibleTorusEmbeddingStandardTorus
import Definitions.hex_14.hex_64.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OkLinearTorsionCorrespondenceMapsLatticeStatement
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
namespace GlobalTheory.ThetaConj
end GlobalTheory.ThetaConj


