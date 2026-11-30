-- Prove2me | Definitions.hex_04.hex_29.Def_OAI_NumberTheory_DirichletL_Reciprocity_CubeCorrespondence
-- name    : OAI_NumberTheory_DirichletL_Reciprocity_CubeCorrespondence
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-11T03:33:34.21345+00:00
-- url     : https://prove2.me/theorems/04297738-0ecd-4a99-9fca-2ad13ac06336
-- title:
--   Cube Correspondence
-- statement:
--   Definitions and structural lemmas for Cube Correspondence, from LW56e2 and the credited OpenAI and dependency authors's pinned QRH LW56e2 refinement development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/LW56e2/quasi-riemann-improved/blob/b83dbbd914c5751acf9bc3389cde58970437278f/lean/OAI/NumberTheory/DirichletL/Reciprocity/CubeCorrespondence.lean

import Definitions.hex_bd.hex_a6.Def_OAI_NumberTheory_DirichletL_Eisenstein_ReflectedCuspMellin
import Theorems.hex_71.hex_14.Thm_OAI_ActualEisensteinCubic_principalSexticRow_mk
import Theorems.hex_c6.hex_26.Thm_OAI_CanonicalCubeSeparation_cubeFrequencyFactor_norm
import Theorems.hex_41.hex_90.Thm_OAI_CanonicalCubeSeparation_radiusIter_succ
import Theorems.hex_bf.hex_a6.Thm_OAI_CanonicalCubeSeparation_radiusIter_zero
import Theorems.hex_56.hex_a3.Thm_OAI_CanonicalCubeSeparation_sourceLogProfile_apply
import Theorems.hex_58.hex_ec.Thm_OAI_CanonicalRowCompletion_cubeIndex_apply
import Theorems.hex_39.hex_87.Thm_OAI_CompletedHeight_completedT_normHeight_norm
import Theorems.hex_85.hex_a3.Thm_OAI_CompletedHeight_shortCompletedSum_normHeight_norm
import Theorems.hex_5b.hex_48.Thm_OAI_CubicEisenstein_cubicUnitGaussSum_one
import Theorems.hex_6f.hex_4f.Thm_OAI_CubicEisenstein_finiteCubicMultiplier_coe
import Theorems.hex_4b.hex_92.Thm_OAI_CubicEisenstein_finiteCubicMultiplier_eq_one
import Theorems.hex_ea.hex_e6.Thm_OAI_CubicEisenstein_hyperbolicSpatialChart_apply
import Theorems.hex_49.hex_13.Thm_OAI_CubicEisenstein_hyperbolicSpatialChart_source
import Theorems.hex_43.hex_40.Thm_OAI_CubicEisenstein_integralComplexMatrix_apply
import Theorems.hex_17.hex_a3.Thm_OAI_CubicEisenstein_kernelLocalLift_symm
import Theorems.hex_ef.hex_54.Thm_OAI_CubicEisenstein_kernelQuotientChart_symm
import Theorems.hex_dc.hex_3b.Thm_OAI_CubicEisenstein_kernelTruncatedWeight_apply
import Theorems.hex_2f.hex_59.Thm_OAI_CubicEisenstein_spatialTriple_one
import Theorems.hex_ba.hex_0c.Thm_OAI_CubicEisenstein_spatialTriple_two
import Theorems.hex_d3.hex_4a.Thm_OAI_CubicEisenstein_spatialTriple_zero
import Theorems.hex_f3.hex_e5.Thm_OAI_CubicJacobiGlobal_symbol_cube_of_isCoprime
import Theorems.hex_e7.hex_88.Thm_OAI_CubicJacobiGlobal_symbol_mul_numerator
import Theorems.hex_13.hex_82.Thm_OAI_CubicJacobiGlobal_symbol_pow_numerator
import Theorems.hex_21.hex_12.Thm_OAI_CubicReflectionKernel_logSchwartz_apply
import Theorems.hex_fa.hex_0f.Thm_OAI_EisensteinSchwartzPoisson_halfEulerIterateCLM_apply
import Theorems.hex_82.hex_dc.Thm_OAI_EisensteinSchwartzPoisson_paperFourierRayCLM_apply
import Theorems.hex_8e.hex_96.Thm_OAI_EisensteinSchwartzPoisson_paperRealRayCLM_apply
import Theorems.hex_88.hex_ab.Thm_OAI_EisensteinSchwartzPoisson_verticalSlice_apply
import Theorems.hex_fc.hex_60.Thm_OAI_FiniteGaussPhase_productElementCRT_mk
import Theorems.hex_55.hex_4d.Thm_OAI_FiniteRayExpansion_zeroExtendUnits_nonunit
import Theorems.hex_59.hex_50.Thm_OAI_FiniteRayExpansion_zeroExtendUnits_unit
import Theorems.hex_fe.hex_00.Thm_OAI_FirstPassCubeLabels_coreRayTwist_prod
import Theorems.hex_c2.hex_69.Thm_OAI_FirstPassCubeLabels_twisted_core_product
import Theorems.hex_e5.hex_86.Thm_OAI_IdealGaussCRT_quotientProdEquivPi_mk
import Theorems.hex_41.hex_5c.Thm_OAI_IdealGaussCRT_traceProdChar_mk
import Theorems.hex_a4.hex_ad.Thm_OAI_InitialMeanSquare_initialLogProfile_apply
import Theorems.hex_7e.hex_77.Thm_OAI_JointLogSeparation_frequencyTwist_apply
import Theorems.hex_25.hex_53.Thm_OAI_JointLogSeparation_frequencyTwist_norm
import Theorems.hex_05.hex_e5.Thm_OAI_JointLogSeparation_frequencyTwist_twice
import Theorems.hex_21.hex_f9.Thm_OAI_LocalLogFourier_positiveLogProfile_apply
import Theorems.hex_e1.hex_29.Thm_OAI_QuadraticGaussRay_residueQuotientFour_mk
import Theorems.hex_33.hex_58.Thm_OAI_QuadraticInitialBound_annularSieveCutoff_apply
import Theorems.hex_0d.hex_6f.Thm_OAI_QuadraticInitialBound_annularSieveCutoff_zero
import Theorems.hex_c9.hex_cb.Thm_OAI_QuadraticInitialBound_sieveCutoff_apply
import Theorems.hex_79.hex_8b.Thm_OAI_SecondPassArithmetic_GlobalSecondData_append_first
import Theorems.hex_5a.hex_a9.Thm_OAI_SecondPassArithmetic_GlobalSecondData_first_append
import Theorems.hex_0d.hex_5c.Thm_OAI_SecondPassArithmetic_GlobalSecondData_source_append
import Theorems.hex_9d.hex_39.Thm_OAI_SecondPassArithmetic_secondSupportTuple_newLabel
import Theorems.hex_c4.hex_95.Thm_OAI_SecondPassArithmetic_secondSupportTuple_newRow
import Theorems.hex_19.hex_01.Thm_OAI_SecondPassIntegration_conjugateProfile_apply
import Theorems.hex_8e.hex_4d.Thm_OAI_SixthPowerAverage_outsideWeight_zero
import Theorems.hex_81.hex_a4.Thm_OAI_SixthPowerAverage_weightedCoeff_zero
import Theorems.hex_ca.hex_41.Thm_OAI_SixthPowerAverage_weightedMoebius_zero
import Theorems.hex_d6.hex_cc.Thm_OAI_SmoothMobiusCorrection_mem_primeSet
import Theorems.hex_df.hex_56.Thm_RellichKondrachov_Analysis_FunctionalSpaces_Sobolev_Euclidean_L2Compactness_smoothBCF_apply
attribute [local simp] OAI.ActualEisensteinCubic.principalSexticRow_mk
attribute [local simp] OAI.CanonicalCubeSeparation.cubeFrequencyFactor_norm
attribute [local simp] OAI.CanonicalCubeSeparation.radiusIter_succ
attribute [local simp] OAI.CanonicalCubeSeparation.radiusIter_zero
attribute [local simp] OAI.CanonicalCubeSeparation.sourceLogProfile_apply
attribute [local simp] OAI.CanonicalRowCompletion.cubeIndex_apply
attribute [local simp] OAI.CompletedHeight.completedT_normHeight_norm
attribute [local simp] OAI.CompletedHeight.shortCompletedSum_normHeight_norm
attribute [local simp] OAI.CubicEisenstein.cubicUnitGaussSum_one
attribute [local simp] OAI.CubicEisenstein.finiteCubicMultiplier_coe
attribute [local simp] OAI.CubicEisenstein.hyperbolicSpatialChart_apply
attribute [local simp] OAI.CubicEisenstein.hyperbolicSpatialChart_source
attribute [local simp] OAI.CubicEisenstein.integralComplexMatrix_apply
attribute [local simp] OAI.CubicEisenstein.kernelLocalLift_symm
attribute [local simp] OAI.CubicEisenstein.kernelQuotientChart_symm
attribute [local simp] OAI.CubicEisenstein.kernelTruncatedWeight_apply
attribute [local simp] OAI.CubicEisenstein.spatialTriple_one
attribute [local simp] OAI.CubicEisenstein.spatialTriple_two
attribute [local simp] OAI.CubicEisenstein.spatialTriple_zero
attribute [local simp] OAI.CubicReflectionKernel.logSchwartz_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.halfEulerIterateCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.paperFourierRayCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.paperRealRayCLM_apply
attribute [local simp] OAI.EisensteinSchwartzPoisson.verticalSlice_apply
attribute [local simp] OAI.FiniteGaussPhase.productElementCRT_mk
attribute [local simp] OAI.FiniteRayExpansion.zeroExtendUnits_nonunit
attribute [local simp] OAI.FiniteRayExpansion.zeroExtendUnits_unit
attribute [local simp] OAI.FirstPassCubeLabels.coreRayTwist_prod
attribute [local simp] OAI.FirstPassCubeLabels.twisted_core_product
attribute [local simp] OAI.IdealGaussCRT.quotientProdEquivPi_mk
attribute [local simp] OAI.IdealGaussCRT.traceProdChar_mk
attribute [local simp] OAI.InitialMeanSquare.initialLogProfile_apply
attribute [local simp] OAI.JointLogSeparation.frequencyTwist_apply
attribute [local simp] OAI.JointLogSeparation.frequencyTwist_norm
attribute [local simp] OAI.JointLogSeparation.frequencyTwist_twice
attribute [local simp] OAI.LocalLogFourier.positiveLogProfile_apply
attribute [local simp] OAI.QuadraticGaussRay.residueQuotientFour_mk
attribute [local simp] OAI.QuadraticInitialBound.annularSieveCutoff_apply
attribute [local simp] OAI.QuadraticInitialBound.annularSieveCutoff_zero
attribute [local simp] OAI.QuadraticInitialBound.sieveCutoff_apply
attribute [local simp] OAI.SecondPassArithmetic.GlobalSecondData.append_first
attribute [local simp] OAI.SecondPassArithmetic.GlobalSecondData.first_append
attribute [local simp] OAI.SecondPassArithmetic.GlobalSecondData.source_append
attribute [local simp] OAI.SecondPassArithmetic.secondSupportTuple_newLabel
attribute [local simp] OAI.SecondPassArithmetic.secondSupportTuple_newRow
attribute [local simp] OAI.SecondPassIntegration.conjugateProfile_apply
attribute [local simp] OAI.SixthPowerAverage.outsideWeight_zero
attribute [local simp] OAI.SixthPowerAverage.weightedCoeff_zero
attribute [local simp] OAI.SixthPowerAverage.weightedMoebius_zero
attribute [local simp] OAI.SmoothMobiusCorrection.mem_primeSet
attribute [local simp] RellichKondrachov.Analysis.FunctionalSpaces.Sobolev.Euclidean.L2Compactness.smoothBCF_apply


set_option autoImplicit false
namespace OAI
noncomputable section
open scoped BigOperators
open MulChar AddChar
open scoped BigOperators
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped FourierTransform SchwartzMap
open Finset Complex
open scoped Classical
open scoped Classical
open Filter Real Asymptotics
open ActualEisensteinCubic
open Filter
open ActualEisensteinCubic RationalPrimeExtraction ShortDraftLatticeCount
open ActualEisensteinCubic ShortDraftLatticeCount
open Filter
open scoped Topology
open EisensteinEmbedding ConcreteTraceCRT ActualEisensteinCubic
open MulChar AddChar
open Filter Asymptotics
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter
open MulChar AddChar
open MulChar AddChar
open scoped LSeries.notation ArithmeticFunction.Moebius
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Ideal NumberField RingOfIntegers UniqueFactorizationMonoid
open Filter Asymptotics
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics Ideal NumberField
open Filter
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open Filter Asymptotics MeasureTheory
open scoped Topology
open MeasureTheory Real
open scoped ContDiff FourierTransform SchwartzMap
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical SchwartzMap ContDiff
open scoped BigOperators Classical
open scoped BigOperators Classical SchwartzMap ContDiff
open MeasureTheory Set
open scoped BigOperators
open scoped BigOperators Classical
open scoped BigOperators Classical
open ActualEisensteinCubic UniqueFactorizationMonoid
open scoped BigOperators
open scoped BigOperators
open scoped BigOperators Classical SchwartzMap
open scoped BigOperators Classical
namespace CubicKubota
open scoped Classical MatrixGroups
section
open ActualEisensteinCubic CubicJacobiGlobal CubicRamified
local notation "Eis" => ActualEisensteinCubic.O
def cubeDiagonal (p : Eis) : Matrix (Fin 2) (Fin 2) Eis := !![p^3,0;0,1]
def cubeCorrespondence (p : Eis) : Subgroup (levelThree × levelThree) where
  carrier := {MN | cubeDiagonal p * (MN.1 : SL(2,Eis)).val =
    (MN.2 : SL(2,Eis)).val * cubeDiagonal p}
  one_mem' := by simp
  mul_mem' := by
    rintro ⟨M,N⟩ ⟨M',N'⟩ h h'
    change cubeDiagonal p * ((M : SL(2,Eis)).val * (M' : SL(2,Eis)).val) =
      ((N : SL(2,Eis)).val * (N' : SL(2,Eis)).val) * cubeDiagonal p
    calc
      _ = (cubeDiagonal p * (M : SL(2,Eis)).val) * (M' : SL(2,Eis)).val :=
        (Matrix.mul_assoc _ _ _).symm
      _ = ((N : SL(2,Eis)).val * cubeDiagonal p) * (M' : SL(2,Eis)).val := by rw [h]
      _ = (N : SL(2,Eis)).val * (cubeDiagonal p * (M' : SL(2,Eis)).val) := Matrix.mul_assoc _ _ _
      _ = (N : SL(2,Eis)).val * ((N' : SL(2,Eis)).val * cubeDiagonal p) := by rw [h']
      _ = _ := (Matrix.mul_assoc _ _ _).symm
  inv_mem' := by
    rintro ⟨M,N⟩ h
    change cubeDiagonal p * ((M : SL(2,Eis))⁻¹).val =
      ((N : SL(2,Eis))⁻¹).val * cubeDiagonal p
    calc
      _ = (((N : SL(2,Eis))⁻¹).val * ((N : SL(2,Eis)).val * cubeDiagonal p)) *
          ((M : SL(2,Eis))⁻¹).val := by
        simp only [← Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.one_mul]
      _ = (((N : SL(2,Eis))⁻¹).val * (cubeDiagonal p * (M : SL(2,Eis)).val)) *
          ((M : SL(2,Eis))⁻¹).val := by rw [h]
      _ = _ := by
        simp only [Matrix.mul_assoc, ← Matrix.SpecialLinearGroup.coe_mul,
          mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
def cubeCorrespondenceLeft (p : Eis) : cubeCorrespondence p →* levelThree :=
  (MonoidHom.fst levelThree levelThree).comp (cubeCorrespondence p).subtype
def cubeCorrespondenceRight (p : Eis) : cubeCorrespondence p →* levelThree :=
  (MonoidHom.snd levelThree levelThree).comp (cubeCorrespondence p).subtype
lemma cubeCorrespondence_entries (p : Eis) (MN : cubeCorrespondence p) :
    p^3 * ((MN.1.1 : levelThree) : SL(2,Eis)) 0 0 =
      (((MN.1.2 : levelThree) : SL(2,Eis)) 0 0) * p^3 ∧
    p^3 * ((MN.1.1 : levelThree) : SL(2,Eis)) 0 1 =
      (((MN.1.2 : levelThree) : SL(2,Eis)) 0 1) ∧
    (((MN.1.1 : levelThree) : SL(2,Eis)) 1 0) =
      (((MN.1.2 : levelThree) : SL(2,Eis)) 1 0) * p^3 ∧
    (((MN.1.1 : levelThree) : SL(2,Eis)) 1 1) =
      (((MN.1.2 : levelThree) : SL(2,Eis)) 1 1) := by
  have h := MN.property
  have h00 := congrArg (fun A : Matrix (Fin 2) (Fin 2) Eis => A 0 0) h
  have h01 := congrArg (fun A : Matrix (Fin 2) (Fin 2) Eis => A 0 1) h
  have h10 := congrArg (fun A : Matrix (Fin 2) (Fin 2) Eis => A 1 0) h
  have h11 := congrArg (fun A : Matrix (Fin 2) (Fin 2) Eis => A 1 1) h
  norm_num [cubeDiagonal, Matrix.mul_apply, Fin.sum_univ_two] at h00 h01 h10 h11
  exact ⟨h00,h01,h10,h11⟩
lemma cubeCorrespondence_value (p : Eis) (hp : p ≠ 0) (MN : cubeCorrespondence p) :
    value (cubeCorrespondenceLeft p MN) = value (cubeCorrespondenceRight p MN) := by
  have he := cubeCorrespondence_entries p MN
  let M : levelThree := MN.1.1
  let N : levelThree := MN.1.2
  have ha : (M : SL(2,Eis)) 0 0 = (N : SL(2,Eis)) 0 0 :=
    mul_left_cancel₀ (pow_ne_zero 3 hp) (he.1.trans (mul_comm _ _))
  have hc : (M : SL(2,Eis)) 1 0 = p^3 * (N : SL(2,Eis)) 1 0 :=
    he.2.2.1.trans (mul_comm _ _)
  have hd : (M : SL(2,Eis)) 0 0 * (M : SL(2,Eis)) 1 1 -
      (M : SL(2,Eis)) 0 1 * (M : SL(2,Eis)) 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using (M : SL(2,Eis)).property
  have hcop : IsCoprime p ((N : SL(2,Eis)) 0 0) := by
    refine ⟨-(M : SL(2,Eis)) 0 1 * p^2 * (N : SL(2,Eis)) 1 0,
      (M : SL(2,Eis)) 1 1,?_⟩
    rw [ha,hc] at hd
    linear_combination hd
  change symbol ((M : SL(2,Eis)) 1 0) ((M : SL(2,Eis)) 0 0) =
    symbol ((N : SL(2,Eis)) 1 0) ((N : SL(2,Eis)) 0 0)
  rw [ha,hc,symbol_mul_numerator _ _ _ (levelThree_primary N),
    symbol_pow_numerator _ _ (levelThree_primary N),
    symbol_cube_of_isCoprime _ _ (levelThree_primary N) hcop,one_mul]
lemma cubeCorrespondence_character (p : Eis) (hp : p ≠ 0) (MN : cubeCorrespondence p) :
    complexCharacter (cubeCorrespondenceLeft p MN) =
      complexCharacter (cubeCorrespondenceRight p MN) := by
  exact congrArg ConcreteTraceCRT.eisEmbedding (cubeCorrespondence_value p hp MN)
end
section
open ActualEisensteinCubic ConcreteTraceCRT
local notation "Eis" => ActualEisensteinCubic.O
def cubePrincipalLevel (p : Eis) : Subgroup levelThree :=
  ((Matrix.SpecialLinearGroup.map (n:=Fin 2)
    (Ideal.Quotient.mk (Ideal.span {(3:Eis)*p^3}))).comp levelThree.subtype).ker
end
section
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein
local notation "Eis" => ActualEisensteinCubic.O
def cubeKernelCorrespondence (p : Eis) : Subgroup (cubeCorrespondence p) :=
  (finiteCubicMultiplier.comp (cubeCorrespondenceLeft p)).ker
def cubeKernelLeft (p : Eis) : cubeKernelCorrespondence p →* finiteCubicMultiplier.ker where
  toFun x := ⟨cubeCorrespondenceLeft p x.1,x.property⟩
  map_one' := by apply Subtype.ext; exact map_one (cubeCorrespondenceLeft p)
  map_mul' x y := by apply Subtype.ext; exact map_mul (cubeCorrespondenceLeft p) x.1 y.1
lemma cubeKernel_right_mem (p : Eis) (hp : p ≠ 0) (x : cubeKernelCorrespondence p) :
    cubeCorrespondenceRight p x.1 ∈ finiteCubicMultiplier.ker := by
  apply (finiteCubicMultiplier_eq_one _).mpr
  rw [←cubeCorrespondence_character p hp x.1]
  exact (finiteCubicMultiplier_eq_one _).mp x.property
def cubeKernelRight (p : Eis) (hp : p ≠ 0) :
    cubeKernelCorrespondence p →* finiteCubicMultiplier.ker where
  toFun x := ⟨cubeCorrespondenceRight p x.1,cubeKernel_right_mem p hp x⟩
  map_one' := by apply Subtype.ext; exact map_one (cubeCorrespondenceRight p)
  map_mul' x y := by apply Subtype.ext; exact map_mul (cubeCorrespondenceRight p) x.1 y.1
def cubeKernelLeftGlobal (p : Eis) : cubeKernelCorrespondence p →* SL(2,Eis) :=
  levelThree.subtype.comp (finiteCubicMultiplier.ker.subtype.comp (cubeKernelLeft p))
def cubeKernelRightGlobal (p : Eis) (hp : p ≠ 0) :
    cubeKernelCorrespondence p →* SL(2,Eis) :=
  levelThree.subtype.comp (finiteCubicMultiplier.ker.subtype.comp (cubeKernelRight p hp))
end
open ActualEisensteinCubic ConcreteTraceCRT CubicEisenstein
local notation "Eis" => ActualEisensteinCubic.O
end CubicKubota
open Filter MeasureTheory Asymptotics
open scoped BigOperators Classical Topology
open Finset AddChar MulChar EisensteinEmbedding
namespace CubicEisenstein
local notation "O" => ActualEisensteinCubic.O
def cuspBarProfile (f : HyperbolicSpace→ℂ) (z : ℂ) (v : ℝ) : ℂ :=
  horizontalWirtingerBar (fun w=>f (cuspCoordinateLift (v,w))) z
def cuspZProfile (f : HyperbolicSpace→ℂ) (z : ℂ) (v : ℝ) : ℂ :=
  horizontalWirtingerZ (fun w=>f (cuspCoordinateLift (v,w))) z
namespace SubexponentialBesselCoefficients
variable (coeff : SubexponentialBesselCoefficients)
def directionalSeries (direction : ℂ) (p : ℝ × ℂ) : ℂ :=
  ∑'h : ActualEisensteinCubic.O,coeff.directionalTerm h p.1 p.2 direction
end SubexponentialBesselCoefficients
end CubicEisenstein
end
end OAI


