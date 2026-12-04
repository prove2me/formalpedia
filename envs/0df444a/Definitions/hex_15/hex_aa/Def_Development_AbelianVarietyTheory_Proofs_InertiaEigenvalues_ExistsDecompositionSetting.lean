-- Prove2me | Definitions.hex_15.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionSetting
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsDecompositionSetting
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:41:02.95289+00:00
-- url     : https://prove2.me/theorems/15aa7c34-9ccb-50b8-b6b0-fdfbc8ba5d4d
-- title:
--   Exists Decomposition Setting
-- statement:
--   Definitions and structural lemmas for Exists Decomposition Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsDecompositionSetting.lean

import Mathlib
import Definitions.hex_99.hex_56.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsWildInertiaCyclotomicElement
import Definitions.hex_4d.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_GaloisSideTwistedSelmerAuxiliaryPrimes
import Definitions.hex_88.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SemisimpleOfInjective
import Definitions.hex_68.hex_ff.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverStd
import Definitions.hex_e6.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleDistinctConstituents
import Definitions.hex_93.hex_88.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PointGaloisRepsConjugateOverFractionField
import Definitions.hex_9e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqBotOrTopOfSpanEqTop
import Definitions.hex_9d.hex_91.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ResidualAbsIrredGoodPointOfResidualIrred
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 NumberField IsDedekindDomain Polynomial GlobalTheory.EtaJoin GlobalTheory.CoefDuty
noncomputable section
namespace GlobalTheory.AbsoluteIrreducibilityOfTraceSpan
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
end GlobalTheory.AbsoluteIrreducibilityOfTraceSpan
namespace GlobalTheory.AbsoluteIrreducibilityOfTraceSpan
open GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices
end GlobalTheory.AbsoluteIrreducibilityOfTraceSpan
end


