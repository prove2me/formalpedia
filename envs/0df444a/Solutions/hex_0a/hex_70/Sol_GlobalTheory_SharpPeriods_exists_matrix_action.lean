-- Prove2me | solution 1 for GlobalTheory.SharpPeriods.exists_matrix_action
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T07:22:55.645856+00:00
-- url     : https://prove2.me/submissions/26d2e91f-a368-4f16-840e-339f3d213d56

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_19.hex_12.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CubeLineBundleAdjointIffHermFormAdjointStatement
import Definitions.hex_80.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_TransportThetaLevelUniformisationCoordinates
import Definitions.hex_df.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLatticeUniformisationOfPrimTheta
import Definitions.hex_a2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EighthPowerIntegerMatrixPrimitiveAdjointStatement
import Definitions.hex_ef.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BijectiveTensorOmegaStd
import Definitions.hex_a3.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_E8SharpClassPrimitiveIsoClosed
import Definitions.hex_8e.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsEquivPiRangeOfMatrixUnits
import Definitions.hex_9e.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearLiftOfIsMonHomPolAV
import Definitions.hex_24.hex_73.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_RiemannFormBijectiveOfWeilNondeg
import Definitions.hex_e5.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPeriodsEighthPowerEvenUnimodularBundle
import Theorems.hex_3e.hex_3c.Thm_P2M_GlobalTheory_SharpPeriods_zpow_finsum__be20bdb757ac
import Theorems.hex_7a.hex_72.Thm_GlobalTheory_SharpPeriods_comp_finprod
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_10.hex_f8.Thm_GlobalTheory_thetaLevelBasis_apply
import Theorems.hex_f7.hex_04.Thm_GlobalTheory_thetaLevelCharBasis_apply
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.thetaLevelBasis_apply
attribute [local simp] GlobalTheory.thetaLevelCharBasis_apply



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
open GlobalTheory GlobalTheory.SharpPeriods
variable {S : Scheme.{0}} {A B : Over S} [GrpObj A] [GrpObj B] [IsCommMonObj B]
namespace GlobalTheory.SharpPeriods
theorem _root_.solution {n : ℕ} (pr : Fin n → (A ⟶ B)) (hpr : ∀ u, IsMonHom (pr u))
    (hu : ∀ (T : Over S) (y : Fin n → (T ⟶ B)), ∃! x : T ⟶ A, ∀ u, x ≫ pr u = y u) :
    ∃ α : Matrix (Fin n) (Fin n) ℤ → (A ⟶ A), (∀ m u, α m ≫ pr u = ∏ v, pr v ^ m u v) ∧
      (∀ m, IsMonHom (α m)) ∧ α 1 = 𝟙 A ∧ (∀ m m', α (m * m') = α m' ≫ α m) ∧
      ∀ m m', α (m + m') = α m * α m' := by
  classical
  have hext : ∀ (T : Over S) (x x' : T ⟶ A), (∀ u, x ≫ pr u = x' ≫ pr u) → x = x' :=
    fun T x x' h => (hu T (fun u => x' ≫ pr u)).unique h (fun _ => rfl)
  choose α hα _ using fun m : Matrix (Fin n) (Fin n) ℤ => hu A (fun u => ∏ v, pr v ^ m u v)
  have hα' : ∀ m u (T : Over S) (x : T ⟶ A), x ≫ α m ≫ pr u = ∏ v, (x ≫ pr v) ^ m u v := by
    intro m u T x
    rw [hα, comp_finprod]
    simp only [GrpObj.comp_zpow]
  refine ⟨α, hα, fun m => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine hext _ _ _ fun u => ?_
    haveI := hpr
    rw [Category.assoc, hα', MonObj.one_eq_one]
    simp [MonObj.one_comp]
  · refine hext _ _ _ fun u => ?_
    haveI := hpr
    rw [Category.assoc, hα', MonObj.mul_eq_mul]
    simp only [MonObj.comp_mul, MonObj.mul_comp, tensorHom_fst, tensorHom_snd, Category.assoc, hα', mul_zpow,
      Finset.prod_mul_distrib]
  · refine hext _ _ _ fun u => ?_
    rw [hα, Category.id_comp, Finset.prod_eq_single u]
    · simp
    · intro v _ hv
      simp [Matrix.one_apply_ne hv.symm]
    · simp
  · intro m m'
    refine hext _ _ _ fun u => ?_
    rw [Category.assoc, hα', hα]
    simp only [hα, ← Finset.prod_zpow, ← zpow_mul, Matrix.mul_apply]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl fun w _ => ?_
    rw [zpow_finsum']
    exact Finset.prod_congr rfl fun v _ => by rw [mul_comm]
  · intro m m'
    refine hext _ _ _ fun u => ?_
    haveI := hpr
    rw [MonObj.mul_comp, hα, hα, hα, ← Finset.prod_mul_distrib]
    simp only [Matrix.add_apply, zpow_add]
end GlobalTheory.SharpPeriods
