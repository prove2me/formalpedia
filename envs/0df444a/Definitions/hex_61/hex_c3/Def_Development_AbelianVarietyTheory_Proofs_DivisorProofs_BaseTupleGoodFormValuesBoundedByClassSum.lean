-- Prove2me | Definitions.hex_61.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseTupleGoodFormValuesBoundedByClassSum
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseTupleGoodFormValuesBoundedByClassSum
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T01:01:29.723827+00:00
-- url     : https://prove2.me/theorems/61c3f0c3-65b9-5dc3-81c3-d521c1eea79f
-- title:
--   Base Tuple Good Form Values Bounded By Class Sum
-- statement:
--   Definitions and structural lemmas for Base Tuple Good Form Values Bounded By Class Sum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BaseTupleGoodFormValuesBoundedByClassSum.lean

import Mathlib
import Definitions.hex_07.hex_2d.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_InfClassAt
import Definitions.hex_f1.hex_51.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DictAt
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_14.hex_6a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_FrameSignSimple
import Definitions.hex_77.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteInfinitePsiBounds
import Definitions.hex_e0.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCoefAtOfPosDef
import Definitions.hex_8f.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AuxiliaryVectorDecompositionEqZero
import Definitions.hex_00.hex_34.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RationalFormCoordinatesCoeffMemCoefficientField
import Definitions.hex_81.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_BranchingPairingMemCoefficientField
import Definitions.hex_e6.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteGroupActsUnitarily
import Definitions.hex_b0.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqBotOrTopOfTensor
import Definitions.hex_63.hex_24.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HcParameterEAddHalfShiftLeBSucc
import Definitions.hex_04.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_StandardWeylLatticesFockDual
import Definitions.hex_c2.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsIsConjAtOfEmbedding
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_d3.hex_20.Def_Formalism_LocalRingCardinality_SpanPowerMembership_NZTypeE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField Matrix GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.RowClaim GlobalTheory.TestLat GlobalTheory.SumSize
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FormNorm
open GlobalTheory.CoefModel
open scoped ComplexOrder
variable {ι : Type} [Fintype ι] {n : ℕ}
section Idem
variable {G : Type} [Group G] [Fintype G]
end Idem
section ClassSum
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces Formalism.DivisionValues
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : CSD K) (σ : K →+* ℂ)
end ClassSum
section Comparison₂
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces Formalism.DivisionValues Formalism.IndefR.Bridge
variable {G Γ W K : Type} [Group G] [Group Γ] [NormedAddCommGroup W] [InnerProductSpace ℂ W] [Field K]
  [NumberField K] [StarRing K] {ι : Γ →* G} {S : CSD K} {σ₀ : K →+* ℂ} {ρ : Γ →* Module.End ℂ W}
end Comparison₂
section Value
variable {D : D7}
end Value
section Main
open GlobalTheory.IndefiniteRowSideFullHecke.UnitaryAtAllPlaces Formalism.DivisionValues Formalism.IndefR.Bridge
variable {D : D7} {Γ : Type} [Group Γ] [Fintype Γ] {Pl0 T : Type} {A : FamIn D.what₂.LL Γ Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL] {R : RealDat D A Ks}
end Main
end GlobalTheory.FormNorm


