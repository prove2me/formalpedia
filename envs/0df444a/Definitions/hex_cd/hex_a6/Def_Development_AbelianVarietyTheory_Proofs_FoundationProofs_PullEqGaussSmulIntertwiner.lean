-- Prove2me | Definitions.hex_cd.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PullEqGaussSmulIntertwiner
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_PullEqGaussSmulIntertwiner
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T15:08:14.026762+00:00
-- url     : https://prove2.me/theorems/cda6edfd-ff8e-590b-9ab7-89e7159af3e4
-- title:
--   Pull Eq Gauss Smul Intertwiner
-- statement:
--   Definitions and structural lemmas for Pull Eq Gauss Smul Intertwiner, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PullEqGaussSmulIntertwiner.lean

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_94.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpec
import Definitions.hex_5c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralHeisKerSumDiag
import Definitions.hex_7d.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralKerSumGraphEq
import Definitions.hex_11.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTransport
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
namespace GlobalTheory.UnitaryTheta.Constant
section General
open Complex MeasureTheory
open scoped Real ComplexConjugate
variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
  [MeasurableSpace V] [BorelSpace V]
end General
end GlobalTheory.UnitaryTheta.Constant


