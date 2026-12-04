-- Prove2me | solution 1 for GlobalTheory.UT.PrimPull.exists_cmp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:29:25.476755+00:00
-- url     : https://prove2.me/submissions/0a3b3d8d-35c4-4695-8a13-9d1a423c76de

import Mathlib
import Definitions.hex_ef.hex_c2.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ExistsZeroGt
import Definitions.hex_3d.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidSt
import Definitions.hex_87.hex_44.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DvrLem
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_30.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ThetaVV
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_5e.hex_b4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_VRatioGtStatement
import Definitions.hex_0c.hex_1a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ValuationMultiplicationInvariance
import Definitions.hex_5e.hex_7e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PeriodicValuation
import Definitions.hex_9e.hex_9f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullbackValuationInvarianceOf
import Definitions.hex_d9.hex_85.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PullGenPf
import Definitions.hex_17.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBC
import Definitions.hex_9c.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_TXFrame
import Definitions.hex_ae.hex_13.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_AllDV
import Definitions.hex_ce.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_NuGeIffOfIsActOfOfQkToAkU
import Definitions.hex_66.hex_78.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_FamEqOfCoefEq
import Definitions.hex_09.hex_88.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpBijFAndExpandsFLin
import Definitions.hex_68.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsNsmulAndNeg
import Definitions.hex_7f.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationTorsionIdentificationWithPairing
import Definitions.hex_82.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsTorusPointsFramesFamilyTerms
import Definitions.hex_b9.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpansionPullbackSectionEndomorphism
import Definitions.hex_48.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueThetaConst
import Definitions.hex_de.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantEqSumThetaTermsOddMultiple
import Definitions.hex_6b.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ValuationsSymmetricFrameAndTerms
import Definitions.hex_93.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExactTermAfterTorsion
import Definitions.hex_52.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaConstantValuationsUnitsEveryCoset
import Definitions.hex_e3.hex_46.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PrimitiveExpansionThetaPullbackHeisenbergTransla
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_e2.hex_eb.Thm_GlobalTheory_IntEnd_charVal_zsmul
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_11.hex_f8.Thm_GlobalTheory_MulPullSec_powGen_isGen
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_03.hex_00.Thm_GlobalTheory_UT_ProdConv_prod_famB
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_dc.hex_75.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_apply
import Theorems.hex_e2.hex_74.Thm_GlobalTheory_WeierstrassCurve_affinePointEquiv_symm_zeroOver
import Theorems.hex_4f.hex_1f.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_some
import Theorems.hex_cf.hex_a0.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_toAffineLift
import Theorems.hex_68.hex_1c.Thm_GlobalTheory_WeierstrassCurve_ofAffinePoint_zero
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_75.hex_29.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_apply
import Theorems.hex_cc.hex_23.Thm_GlobalTheory_WeierstrassCurve_projectivePointEquiv_symm_zeroOver
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_2c.hex_ca.Thm_P2M_ReciprocityTheory_ChartRestriction_G_DVR_prod_sum__19c72914c5cb
import Theorems.hex_cb.hex_64.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_cQ_nsmul
import Theorems.hex_af.hex_e2.Thm_ReciprocityTheory_ChartRestriction_G_DVR_SectionScalarValuation_prod_famB
import Theorems.hex_e6.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_DVR_mulGen_isGen
import Theorems.hex_ad.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_powGen_isGen
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_3c.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_DVR_val_pow
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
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
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.affinePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_some
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_toAffineLift
attribute [local simp] GlobalTheory.WeierstrassCurve.ofAffinePoint_zero
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_apply
attribute [local simp] GlobalTheory.WeierstrassCurve.projectivePointEquiv_symm_zeroOver
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UT
noncomputable section
open GlobalTheory GlobalTheory.UT GlobalTheory.UT.PrimPull
open GlobalTheory.TorusExt
attribute [local instance] gtGroup
namespace GlobalTheory.UT.PrimPull
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (D : DegPre R) (m : ℕ) (hm : 1 ≤ m) (χ : D.X)
    (κ : LB.Gen (kapLB D (𝟙 D.P.A ^ m) (m ^ 2) 1)) (hκ : κ.IsGen) :
    ∃ (K : Type) (_ : Fintype K) (ψ : K → (D.P.A.left ⟶ D.P.A.left)) (δ : K → ℤ) (e : LB.Gen (LB.LinComb D.P.L ψ δ)),
      e.IsGen ∧ FormEq (Sum.elim (fun i => (𝟙 D.P.A ^ m).left ≫ D.famφB χ i) ψ) (Sum.elim (DegPre.famε 1) δ)
        (D.famφB (m • χ)) (DegPre.famε (m ^ 2)) ∧
      ∀ (F : Type) [Field F] [Algebra (FractionRing R) F] (g : GtPtF D F) z J, Good D.P.L z J →
        val e g.b.left z J * val (g.s (m • χ)) (𝟙 _) z J * rigV D (TF (R := R) F).hom z J =
          val ((m • g).s χ) (𝟙 _) z J * val κ g.b.left z J * rigV D (TF (R := R) F).hom z J ^ (m ^ 2) := by
  obtain ⟨u, hu⟩ := IntEnd.exists_isCmp D (m : ℤ) χ
  obtain ⟨N, hN⟩ : ∃ N, m ^ 2 = N + 1 := ⟨m ^ 2 - 1, by have := Nat.one_le_pow 2 m hm; omega⟩
  let ρ := LB.pullGen D.P.L (fun _ : PUnit => eSec D.P.A) (fun _ => 1) D.rig D.P.A.hom
  have hρ : ρ.IsGen := pullGen_isGen _ _ _ _ D.rig_gen _
  refine ⟨_, _, _, _, LB.mulGen D.P.L _ _ _ _ (LB.mulGen D.P.L _ _ _ _ u κ) (GeneratorPullback.powGen D.P.L _ _ ρ N),
    mulGen_isGen _ _ _ _ _ _ _ (mulGen_isGen _ _ _ _ _ _ _ hu.1 hκ) (powGen_isGen _ _ _ _ hρ N),
    fun U _ h => ?_, fun F _ _ g z J hJ => ?_⟩
  · have p₁ := SectionScalarValuation.prod_famB D (𝟙 D.P.A ^ m) χ 1 h
    have p₂ := IntEnd.prod_end D (m : ℤ) χ h
    have p₃ := SectionScalarValuation.prod_famB D (𝟙 D.P.A) (m • χ) (m ^ 2) h
    have e₃ : ∀ i, Over.Hom.left (𝟙 D.P.A) ≫ D.famφB (m • χ) i = D.famφB (m • χ) i := fun i => by simp
    simp only [e₃] at p₃
    have p₄ : ∏ i : Fin 3, h ((![𝟙 _, (𝟙 D.P.A ^ m).left, (1 : D.P.A ⟶ D.P.A).left] : Fin 3 → _) i) ^
        (![((m ^ 2 : ℕ) : ℤ), -((1 : ℕ) : ℤ), ((1 : ℕ) : ℤ) - (m ^ 2 : ℕ)] : Fin 3 → ℤ) i =
        h (𝟙 D.P.A : D.P.A ⟶ D.P.A).left ^ ((m ^ 2 : ℕ) : ℤ) * h (𝟙 D.P.A ^ m).left ^ (-((1 : ℕ) : ℤ)) *
          h (1 : D.P.A ⟶ D.P.A).left ^ (((1 : ℕ) : ℤ) - (m ^ 2 : ℕ)) := by
      rw [Fin.prod_univ_three]; rfl
    have p₅ : ∏ _i : PUnit.{1}, h (D.P.A.hom ≫ eSec D.P.A) ^ ((N : ℤ) * 1) = h (1 : D.P.A ⟶ D.P.A).left ^ (N : ℤ) := by
      rw [Fintype.prod_unique, _root_.mul_one]; rfl
    refine (prod_sum₂ (U := U) _ p₁ (prod_sum₂ (U := U) _ (prod_sum₂ (U := U) _ p₂ p₄) p₅)).trans (Eq.trans ?_ p₃.symm)
    have c : ∀ a, SectionScalarValuation.cQ D D.P.A a = cP D D.P.A a := fun _ => rfl
    rw [SectionScalarValuation.cQ_nsmul, c, zpow_natCast, zpow_natCast, mul_comm (𝟙 D.P.A ^ m), mul_comm (𝟙 D.P.A), hN]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv, ofMul_zpow]
    push_cast
    module
  · have a := IntEnd.charVal_zsmul hu g hJ
    rw [natCast_zsmul g] at a
    have a' : val ((m • g).s χ) (𝟙 _) z J = val (g.s (m • χ)) (𝟙 _) z J * val u g.b.left z J :=
      a.trans (congrArg (fun w => charVal g w z J * val u g.b.left z J) (natCast_zsmul χ m))
    have b : val ρ g.b.left z J = rigV D (TF (R := R) F).hom z J := by
      refine (val_pull hJ _ _ _).trans ?_
      rw [Over.w g.b]; rfl
    have pw : rigV D (TF (R := R) F).hom z J ^ (m ^ 2) = rigV D (TF (R := R) F).hom z J ^ (N + 1) := by rw [hN]
    rw [val_mul hJ, val_mul hJ, val_pow, b, a', pw]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_pow]
    module
end GlobalTheory.UT.PrimPull
