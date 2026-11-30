-- Prove2me | Definitions.hex_79.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKTranslate
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsKTranslate
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T05:55:31.466137+00:00
-- url     : https://prove2.me/theorems/7927d8cf-2d36-5850-9934-6fba94926955
-- title:
--   Exists KTranslate
-- statement:
--   Definitions and structural lemmas for Exists KTranslate, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsKTranslate.lean

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_7b.hex_e8.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_HeckeCharacterParameters
import Definitions.hex_50.hex_80.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_CartanCoshPower
import Definitions.hex_b8.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TorsionBlocks_FockSingularValues
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_10.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedAdjoint
import Definitions.hex_63.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PairKEquivariantOfLieAlgebraCompat
import Definitions.hex_4d.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DoubleCoverUpqKsetGeneratedByExp
import Definitions.hex_a3.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqOneOfSmulHaarEq
import Definitions.hex_78.hex_35.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_SchurOrthogonalitySquareIntegrable
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_c2.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HighestWeightTensor
import Definitions.hex_ff.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMatrixUnitStableSubspaceOfExtremalStatement
import Definitions.hex_8b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemISupInfWeightSubmoduleOfDiagonalStableStatement
import Definitions.hex_30.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsKilledByLowerNilradicalActBlockDiagonalStatement
import Definitions.hex_cd.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CasimirScalarOnModuleGeneratedKilledByLowerStatement
import Definitions.hex_68.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CentredHarishChandraParameterIsParamBlattnerStatement
import Definitions.hex_3d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NormSqCentredHarishChandraParameterSubRhoSqStatement
import Definitions.hex_8b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicMinorProductDeltaExtremalFirstMemberStatement
import Definitions.hex_b5.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicMinorProductDeltaMemHighestWeightSecondStatement
import Definitions.hex_d0.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HarmonicHighestWeightEqLowestKTypeHighestWeightStatement
import Definitions.hex_22.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubrepClosureAnalyticVectorsStatement
import Definitions.hex_4c.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCentralCircleDistinctGradedEigenStatement
import Definitions.hex_91.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsHCModuleOfGradedDenseGKStatement
import Definitions.hex_94.hex_44.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleCompletionOfGradedIrreducibleGKStatement
import Definitions.hex_5b.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MemLpTwoOfCoshDecayUnitaryPQCoverStatement
import Definitions.hex_97.hex_07.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEquivariantTensorMapOfCyclicCommutingStatement
import Definitions.hex_e9.hex_88.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InvariantInnerFormsProportionalWeightLineStatement
import Definitions.hex_d7.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntertwinerMapHighestWeightVectorCompactStatement
import Definitions.hex_5f.hex_02.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CompactCoverUnHcModuleFiniteDimIrreducibleStatement
import Definitions.hex_bf.hex_83.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockTensorIntertwinerUniqueAndRangeStatement
import Definitions.hex_bb.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IrreducibleOfWeightLineStatement
import Definitions.hex_44.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsHighestWeightVectorOfKStableStatement
import Definitions.hex_ce.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSubmoduleStatement
import Definitions.hex_dc.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_KTypesUnitaryLowestWeightInConeStatement
import Definitions.hex_d2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FockIntertwinerCommutesUnitaryAndExtendsStatement
import Definitions.hex_72.hex_50.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LowestKTypeOfIrreducibleGeneratedModuleStatement
import Theorems.hex_f8.hex_c1.Thm_GlobalTheory_FockAnalytic_OneStep_comp
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_38.hex_a0.Thm_GlobalTheory_T_fockOperators_lie_representation_commute
import Theorems.hex_1a.hex_dd.Thm_GlobalTheory_T_fock_derived_actions_tensor_members
import Theorems.hex_38.hex_94.Thm_GlobalTheory_T_fock_polynomials_locallyFinite_rationalWeights

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace GlobalTheory.HarmModule
open Formalism.BasicNotions.TH GlobalTheory.FockAlg GlobalTheory.IndefiniteRowSideFullHecke.MatrixMinorProducts MeasureTheory GlobalTheory.FockTensor
open Formalism.MainNotions.SchurIrreducible (IrrU IrrGK IsHCMod)
open scoped TensorProduct
section Gen
variable {p q : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V}
end Gen
variable {p q : ℕ}
section Fock
variable {r s : ℕ} {T0 : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q} {T2 : GrpData r s}
@[reducible] def repFst (F : FockData T0 T1 T2) : URep T1 where
  H := F.H
  π := F.π.comp (MonoidHom.inl _ _)
  isom _ x := F.isom _ x
  cont x := (F.cont x).comp ((GlobalTheory.T.fock_derived_actions_tensor_members p q r s T0 T1 T2 F).1.comp (continuous_id.prodMk continuous_const))
@[reducible] def repSnd (F : FockData T0 T1 T2) : URep T2 where
  H := F.H
  π := F.π.comp (MonoidHom.inr _ _)
  isom _ x := F.isom _ x
  cont x := (F.cont x).comp ((GlobalTheory.T.fock_derived_actions_tensor_members p q r s T0 T1 T2 F).1.comp (continuous_const.prodMk continuous_id))
@[reducible] def polFst (p q r s : ℕ) : GKMod p q where
  V := Pol p q r s
  act := fockAct1 p q r s
  lie := (GlobalTheory.T.fockOperators_lie_representation_commute p q r s).2.1
  kfin P := ((GlobalTheory.T.fock_polynomials_locallyFinite_rationalWeights p q r s).1 P).1
  wts P := ((GlobalTheory.T.fock_polynomials_locallyFinite_rationalWeights p q r s).1 P).2
@[reducible] def polSnd (p q r s : ℕ) : GKMod r s where
  V := Pol p q r s
  act := fockAct2 p q r s
  lie := (GlobalTheory.T.fockOperators_lie_representation_commute p q r s).2.2.1
  kfin P := ((GlobalTheory.T.fock_polynomials_locallyFinite_rationalWeights p q r s).2 P).1
  wts P := ((GlobalTheory.T.fock_polynomials_locallyFinite_rationalWeights p q r s).2 P).2
end Fock
section Transfer
variable {V : Type} [AddCommGroup V] [Module ℂ V] {act : Mat p q →ₗ[ℂ] Module.End ℂ V} {M : GKMod p q}
  {i : M.V →ₗ[ℂ] V}
end Transfer
section Pair
variable {n : ℕ} {T0 : GrpData (p * n + q * 0) (p * 0 + q * n)} {T1 : GrpData p q} {T2 : GrpData n 0}
def rkCompact (n : ℕ) : Ix n 0 → ℕ := Sum.elim (fun c => c.1) (fun c => c.elim0)
def rkExt (p q : ℕ) : Ix p q → ℕ := Sum.elim (fun i => q + i.1) (fun j => j.rev.1)
end Pair
section Pair
variable {n : ℕ} {T0 : GrpData (p * n + q * 0) (p * 0 + q * n)} {T1 : GrpData p q} {T2 : GrpData n 0}
end Pair
end GlobalTheory.HarmModule
end


