-- Prove2me | Definitions.hex_18.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLinearWittModelNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TripleLinearWittModelNonvanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T21:33:18.933217+00:00
-- url     : https://prove2.me/theorems/18a99070-ffd2-5c29-b229-3a7199326c29
-- title:
--   Triple Linear Witt Model Nonvanishing
-- statement:
--   Definitions and structural lemmas for Triple Linear Witt Model Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TripleLinearWittModelNonvanishing.lean

import Mathlib
import Definitions.hex_a2.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MatchingOfParts
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_fa.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RankEqCardIffExistsFrameMatrixFirstColumnBlock
import Definitions.hex_75.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LinearWeilFunctionalUnramifiedVector
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqSmulOfCommuteHeisenbergLinearModelSchwartzBruh
import Definitions.hex_65.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchroedingerOperatorHeisenbergInnerPreserving
import Definitions.hex_e5.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsOpenSubgroupPeriodicStatement
import Definitions.hex_e5.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFinsetEqSumAddCosetIndicatorStatement
import Definitions.hex_c1.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CharacterTrivialMatrixLatticeOpenCompactBasisStatement
import Definitions.hex_ac.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerPreservesSchwartzBruhat
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun MeasureTheory Topology
open scoped Matrix
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
namespace GlobalTheory.LinearModelL2
section General
variable {X : Type} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
def ip (μ : Measure X) (f g : X → ℂ) : ℂ := ∫ y, f y * (starRingEnd ℂ) (g y) ∂μ
end General
end GlobalTheory.LinearModelL2
namespace GlobalTheory.LinearModelL2
open GlobalTheory.LinSchur
section Cosets
variable {T : Type} [TopologicalSpace T] [MeasurableSpace T] [OpensMeasurableSpace T]
end Cosets
end GlobalTheory.LinearModelL2
namespace GlobalTheory.LinearModelL2
open GlobalTheory.LinSchur
end GlobalTheory.LinearModelL2
namespace GlobalTheory.LinearModelL2
open GlobalTheory.LinSchur
open scoped GlobalTheory.VacAny GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
end GlobalTheory.LinearModelL2


