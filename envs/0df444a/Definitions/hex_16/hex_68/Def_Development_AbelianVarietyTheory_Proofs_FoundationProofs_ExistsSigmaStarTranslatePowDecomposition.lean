-- Prove2me | Definitions.hex_16.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSigmaStarTranslatePowDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSigmaStarTranslatePowDecomposition
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T11:10:08.324042+00:00
-- url     : https://prove2.me/theorems/1668ec4f-0ac4-5908-a691-fcca77087963
-- title:
--   Exists Sigma Star Translate Pow Decomposition
-- statement:
--   Definitions and structural lemmas for Exists Sigma Star Translate Pow Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsSigmaStarTranslatePowDecomposition.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_5a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SqThD
import Definitions.hex_48.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsAnalyticOfTendsto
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
open GlobalTheory.EvenTheta GlobalTheory.ThetaTransl
open Filter
open scoped Topology
noncomputable section
namespace GlobalTheory.ThetaTranslDecomp
variable {Λ : AddSubgroup ℂ}
end GlobalTheory.ThetaTranslDecomp


