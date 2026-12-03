-- Prove2me | solution 1 for GlobalTheory.ThetaVeryAmple.lefschetz_char
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T05:29:26.853793+00:00
-- url     : https://prove2.me/submissions/ec4a0ecf-c798-4ff7-bf37-d89e4ac430c8

import Mathlib
import Definitions.hex_d5.hex_66.Def_ReciprocityTheory_ThetaQuasiPeriods_ThetaQuasiPeriodStatement
import Definitions.hex_78.hex_8f.Def_ReciprocityTheory_ThetaQuasiPeriods_Transl
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_e7.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_EqZeroOfSemicharacterMultiplier
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_99.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemThetaDomainIffIsSiegelAddTranspose
import Definitions.hex_98.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsMulDotProductLeOfIsCompactThetaDomain
import Definitions.hex_33.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_DifferentiableOnThetaProdOfNormal
import Definitions.hex_89.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ClassicalThetaLevelAndLinearIndependent
import Definitions.hex_14.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannThetaLevelOneNeZero
import Definitions.hex_39.hex_31.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsApplySubSmulNeZeroAndApplyAddNeZero
import Definitions.hex_b6.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MulVecOfRealVecAddMemSpanPeriodLattice
import Definitions.hex_fd.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfThetaTranslateEqUnitMul
import Definitions.hex_6b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesPoints
import Definitions.hex_36.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_LevelThreeSeparatesTangentVectors
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_0b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsUniquePointOfRingHom
import Definitions.hex_c7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsTestFunctionsSubsetOfMemNhds
import Definitions.hex_ea.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_ExistsEtaleCoordsVanishing
import Definitions.hex_6e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TangentBijectionOfValues
import Definitions.hex_8f.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FderivEqMulOfMemSpan
import Definitions.hex_19.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RelAmpleThetaBundleProjectiveModel
import Definitions.hex_77.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_MemPeriodLatticeOfExpThetaLinForm
import Definitions.hex_bd.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_FormallyUnramifiedOfDerivations
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_e2.hex_a9.Thm_GlobalTheory_ThetaSeparation_level_three_separates_points
import Theorems.hex_0f.hex_82.Thm_GlobalTheory_ThetaTangent_level_three_separates_tangent_vectors
import Theorems.hex_32.hex_17.Thm_GlobalTheory_classicalTheta_level_and_linearIndependent
import Theorems.hex_e7.hex_c6.Thm_GlobalTheory_exists_level_apply_ne_zero_of_two_le
import Theorems.hex_8b.hex_ae.Thm_GlobalTheory_mem_periodLattice_of_theta_translate_eq_unit_mul
import Theorems.hex_15.hex_84.Thm_GlobalTheory_periodLattice_isLattice_of_mem_siegelH
import Theorems.hex_fb.hex_e4.Thm_GlobalTheory_riemannTheta_level_one_ne_zero
import Theorems.hex_c8.hex_30.Thm_GlobalTheory_siegelSubDomain_and_domainOpen
import Theorems.hex_d1.hex_3f.Thm_GlobalTheory_thetaHolo_of_domainOpen_of_mTest
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_ce.hex_ae.Thm_GlobalTheory_thetaMTest_and_thetaSummable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj Complex Matrix Filter Topology
open ReciprocityTheory.PTheta ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory
open scoped BigOperators Real
open GlobalTheory GlobalTheory.ThetaVeryAmple
open ProjModelDim TangentOrigin
variable {g : ℕ} {τ : Matrix (Fin g) (Fin g) ℂ} (hτ : τ ∈ SiegelH (Fin g)) (a b : Fin g → ℝ) {M : ℕ} (hM : 3 ≤ M)
include hτ hM
namespace GlobalTheory.ThetaVeryAmple
theorem _root_.solution :
    (∀ z, ∃ f ∈ thetaLevelChar a b M τ, f z ≠ 0) ∧
    (∀ z z' κ, (∀ f ∈ thetaLevelChar a b M τ, f z = κ * f z') → z - z' ∈ periodLattice τ) ∧
    (∀ z ξ κ, (∀ f ∈ thetaLevelChar a b M τ, fderiv ℂ f z ξ = κ * f z) → ξ = 0) := by
  have f0 := @GlobalTheory.siegelSubDomain_and_domainOpen
  have f1 := @GlobalTheory.thetaMTest_and_thetaSummable
  have f2 := @GlobalTheory.thetaHolo_of_domainOpen_of_mTest f0.2 f1.1
  have f3 := @GlobalTheory.classicalTheta_level_and_linearIndependent f0.1 f2 f1.1
  have f8 := @GlobalTheory.riemannTheta_level_one_ne_zero f3
  have f9 := @GlobalTheory.exists_level_apply_ne_zero_of_two_le f8
  have f10 := @GlobalTheory.periodLattice_isLattice_of_mem_siegelH
  have f11 := @GlobalTheory.mem_periodLattice_of_theta_translate_eq_unit_mul f8 f10
  have f12 := @GlobalTheory.ThetaSeparation.level_three_separates_points f8 f11
  have f13 := @GlobalTheory.ThetaTangent.level_three_separates_tangent_vectors f8 f11 f10
  let v := τ *ᵥ ofRealVec a + ofRealVec b
  let E : (Fin g → ℂ) → ℂ := fun z =>
    eC (M * (ofRealVec a ⬝ᵥ (τ *ᵥ ofRealVec a) / 2 + ofRealVec a ⬝ᵥ (z + ofRealVec b)))
  have hE : Differentiable ℂ E := by
    simp only [E, eC, dotProduct]
    fun_prop
  have hE0 : ∀ z, E z ≠ 0 := fun z => GlobalTheory.eC_ne_zero _
  have hs : ∀ f ∈ thetaLevel M τ, (fun z => E z * f (z + v)) ∈ thetaLevelChar a b M τ := fun f hf => by
    have := (thetaLevelEquivChar a b M hτ.1 ⟨f, hf⟩).2
    rw [thetaLevelEquivChar_apply] at this
    convert this using 1
    funext z
    rw [thetaShift_apply, add_assoc z]
  refine ⟨fun z => ?_, fun z z' κ h => ?_, fun z ξ κ h => ?_⟩
  · obtain ⟨f, hf, h0⟩ := f9 g τ hτ M (by omega) (z + v)
    exact ⟨_, hs f hf, mul_ne_zero (hE0 z) h0⟩
  · have := f12 g τ hτ M hM (z + v) (z' + v) (κ * E z' / E z) fun f hf => by
      have h1 : E z * f (z + v) = κ * (E z' * f (z' + v)) := h _ (hs f hf)
      have := hE0 z
      field_simp
      linear_combination h1
    rwa [add_sub_add_right_eq_sub] at this
  · refine f13 g τ hτ M hM (z + v) ξ (κ - fderiv ℂ E z ξ / E z) fun f hf => ?_
    have h1 := h _ (hs f hf)
    have h2 : HasFDerivAt (fun z => f (z + v)) (fderiv ℂ f (z + v)) z :=
      (hasFDerivAt_comp_add_right v).2 (hf.1 (z + v)).hasFDerivAt
    rw [((hE z).hasFDerivAt.fun_mul h2).fderiv] at h1
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul] at h1
    have := hE0 z
    field_simp
    linear_combination h1
end GlobalTheory.ThetaVeryAmple
