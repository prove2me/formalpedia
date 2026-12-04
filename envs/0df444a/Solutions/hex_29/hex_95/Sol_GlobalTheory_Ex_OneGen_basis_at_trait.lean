-- Prove2me | solution 1 for GlobalTheory.Ex.OneGen.basis_at_trait
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T11:51:10.249515+00:00
-- url     : https://prove2.me/submissions/d5085847-f9a4-4861-984d-a456155882d1

import Mathlib
import Definitions.hex_dc.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsRigidificationPullbackCompatibleIso
import Definitions.hex_9b.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsLocalBasisAlong
import Definitions.hex_70.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExtendedArcUAdicUniformisationOfArcData
import Definitions.hex_2d.hex_05.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AdicBaseEmbedsValuationAlgebraicClosure
import Definitions.hex_91.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsUniversalSectionBasisPolarisedFibreStatement
import Definitions.hex_4a.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsNzOfPolAtStatement
import Definitions.hex_ed.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_NonemptyUniformisationTraitInAbelianLocusStatement
import Definitions.hex_20.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeneratingSectionFiniteExtNormalDomainIsBasisStatement
import Definitions.hex_42.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsFiniteNormalAdjoinAlgebraicStatement
import Definitions.hex_37.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ValuationOverFiniteDvrExtensionStatement
import Definitions.hex_78.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsGeneratorThetaConstantsOverAlgClosedExtensStatement
import Definitions.hex_59.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ThetaConstantsAtUniformisedTraitStatement
import Definitions.hex_ad.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSinglePolarisationGeneratorAllTraits
import Theorems.hex_59.hex_11.Thm_GlobalTheory_Ex_OneGen_sp_comp
import Theorems.hex_27.hex_15.Thm_GlobalTheory_Ex_OneGen_pl_smul
import Theorems.hex_71.hex_ec.Thm_GlobalTheory_Ex_OneGen_pl_ofSec
import Theorems.hex_52.hex_40.Thm_GlobalTheory_Ex_OneGen_pl_comp
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_67.hex_e2.Thm_GlobalTheory_Ex_OneGen_UnivBasis_smul_pull
import Theorems.hex_8a.hex_c9.Thm_GlobalTheory_Ex_OneGen_UnivBasis_pl_ne_zero
import Theorems.hex_33.hex_d8.Thm_GlobalTheory_Ex_OneGen_isGenSec_unit
import Theorems.hex_b9.hex_3d.Thm_GlobalTheory_Ex_OneGen_val_eq_zero
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_5a.hex_ea.Thm_GlobalTheory_T_generatingSection_finite_ext_normal_domain_isBasis
import Theorems.hex_8e.hex_a2.Thm_GlobalTheory_T_theta_constants_at_uniformised_trait
import Theorems.hex_09.hex_fd.Thm_GlobalTheory_T_valuation_over_finite_dvr_extension
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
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
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_ad.hex_ef.Thm_GlobalTheory_adic_base_embeds_valuation_algebraic_closure
import Theorems.hex_93.hex_1b.Thm_GlobalTheory_coe_unitsAddMonoidAlgebraEquiv
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_7b.hex_50.Thm_GlobalTheory_mem_coactionWeightSpace
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_7b.hex_27.Thm_GlobalTheory_trivialCoaction_apply
import Theorems.hex_bc.hex_c4.Thm_GlobalTheory_tupleCoface_last
import Theorems.hex_9d.hex_a0.Thm_GlobalTheory_tupleCoface_zero
import Theorems.hex_43.hex_26.Thm_GlobalTheory_tupleContraction_apply
import Theorems.hex_83.hex_74.Thm_P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
import Theorems.hex_67.hex_c2.Thm_P2M_GlobalTheory_T_exists_nz_of_polAt__c8a64dee94cf
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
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
attribute [local simp] GlobalTheory.ChartRing.evalAdic_C
attribute [local simp] GlobalTheory.ChartRing.evalAdic_X
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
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
attribute [local simp] GlobalTheory.coe_unitsAddMonoidAlgebraEquiv
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.mem_coactionWeightSpace
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] GlobalTheory.trivialCoaction_apply
attribute [local simp] GlobalTheory.tupleCoface_last
attribute [local simp] GlobalTheory.tupleCoface_zero
attribute [local simp] GlobalTheory.tupleContraction_apply
attribute [local simp] P2M_GlobalTheory_ChartRing_evFrac__apply_1d354619b41f
attribute [local simp] P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0



set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField IsLocalRing
open scoped CategoryTheory.Obj BigOperators
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.Ex GlobalTheory.ThetaPtMove GlobalTheory.ConstFam
noncomputable section
open GlobalTheory GlobalTheory.Ex GlobalTheory.Ex.OneGen
set_option maxHeartbeats 800000
namespace GlobalTheory.Ex.OneGen
theorem _root_.solution (hV : HV) {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {S : Scheme.{0}}
    (t : SAB H S) {K₂ K : Type} [Field K₂] [Field K] (e : K₂ →+* K) {x₂ : Sp K₂ ⟶ S} {x₀ : Sp K ⟶ S}
    (he : spMap e ≫ x₂ = x₀) {θ : LB.Sec (LPow t.G t.PP.L ((1 : ℕ) : ℤ) (Over.mk x₂))} (hθ : UnivBasis t.G t.PP.L x₂ θ)
    (hext : ∀ (F : Type) [Field F] [IsAlgClosed F] (g : K₂ →+* F), ∃ g' : K →+* F, g'.comp e = g)
    {th : LB.Sec (LPow t.G t.PP.L ((1 : ℕ) : ℤ) (Over.mk x₀))} (eth : pl e he (SecM.ofSec t.G θ) = SecM.ofSec t.G th)
    {m : ℕ} (hm : Odd m) (h3 : 3 ≤ m) {I : Type} (y : I → K)
    (hy : ∀ (F : Type) [Field F] [IsAlgClosed F] (g : K →+* F) (x' : Sp F ⟶ S) (h : spMap g ≫ x₀ = x') (a : F)
      (th' : LB.Sec (LPow t.G t.PP.L ((1 : ℕ) : ℤ) (Over.mk x'))),
      SecM.ofSec t.G th' = @id Γ((Over.mk x').left, ⊤) (fnOf a) •
        SecM.ofSec t.G (VVRank.pullS t.G _ (Over.homMk (spMap g) h : Over.mk x' ⟶ Over.mk x₀) th) →
      (∀ i, ∃ z, ThG t.G t.PP.L t.PP.rig m th' z (fnOf (a * g (y i)))) ∧
        ∀ z (c : F), ThG t.G t.PP.L t.PP.rig m th' z (fnOf c) → ∃ i, c = a * g (y i))
    {R : Type} (a₂ : R → K₂) (hint : ∀ A : ValuationSubring K, (∀ r, e (a₂ r) ∈ A) → (∀ i, y i ∈ A) ∧ ∃ i, A.valuation (y i) = 1)
    {W W' : Type} [CommRing W] [IsDomain W] [IsLocalRing W] [CommRing W'] [IsDomain W'] [IsLocalRing W']
    (hW : GlobalTheory.LN.CDvr W) (hW' : GlobalTheory.LN.CDvr W') (io : W →+* W') (hi : Function.Injective io) (hf : io.Finite)
    (hu : IsUnit (m : W)) (gam : K₂ →+* FractionRing W) (hg : ∀ r, ∃ w, gam (a₂ r) = algebraMap W _ w) (χ : Sp W ⟶ S)
    (hχ : spMap gam ≫ x₂ = jK W ≫ χ) {t₁ : SAB H (Sp W)} (m₁ : SABMap t₁ t χ) (hp : GlobalTheory.LN.PolAt t₁ (jK W))
    {t' : SAB H (Sp W')} (m' : SABMap t' t (spMap io ≫ χ)) (P : PELUnif (maximalIdeal W') t') :
    ∃ b : LB.Sec (LPow t.G t.PP.L ((1 : ℕ) : ℤ) (Over.mk χ)),
      GlobalTheory.LN.BasisAlong t.G t.PP.L 1 (𝟙 (Over.mk χ)) (fun _ : Fin 1 => b) ∧
      pl (algebraMap W (FractionRing W)) (x' := jK W ≫ χ) rfl (SecM.ofSec t.G b) = pl gam hχ (SecM.ofSec t.G θ) := by
  have hL := t.PP.isLB
  have := hW.1
  have := hW'.1
  have := t.semi.smooth
  obtain ⟨σ, hσ⟩ := GlobalTheory.T.exists_nz_of_polAt' hV.1.1 hV.1.2.1 E H S t W χ t₁ m₁ hp
  obtain ⟨hgen, hval⟩ := GlobalTheory.T.theta_constants_at_uniformised_trait hV E H S t W' hW' _ t' m' P _ (hσ W' io _ rfl)
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible W'
  let F := AlgebraicClosure (FractionRing W')
  obtain ⟨v, hv⟩ := GlobalTheory.adic_base_embeds_valuation_algebraic_closure.2 W' ϖ hϖ
  obtain ⟨hpos, ⟨io', hio', hun⟩, hA⟩ := GlobalTheory.T.valuation_over_finite_dvr_extension W W' io hi hf ϖ hϖ F v hv
  let j : FractionRing W →+* F := (algebraMap (FractionRing W') F).comp io'
  let k : W' →+* F := (algebraMap (FractionRing W') F).comp (algebraMap W' _)
  obtain ⟨g, hge⟩ := hext F (j.comp gam)
  obtain ⟨A, hA⟩ := hA K g
  obtain ⟨hy₁, hy₂⟩ := hint A fun r => (hA _).1.2 (by
    obtain ⟨w, hw⟩ := hg r
    rw [← RingHom.comp_apply, hge, RingHom.comp_apply, hw]
    exact (congrArg (fun q => 0 ≤ v (algebraMap _ F q)) (hio' w)).mpr (hpos _))
  have ejk : j.comp (algebraMap W _) = k.comp io := RingHom.ext fun w => congrArg (algebraMap _ F) (hio' w)
  have h₁ : spMap j ≫ jK W ≫ χ = spMap g ≫ x₀ := by
    rw [← hχ, ← he, ← Category.assoc, ← Category.assoc, ← sp_comp, ← sp_comp, hge]
  have h₂ : spMap (k.comp io) ≫ χ = spMap g ≫ x₀ := by rw [← ejk, sp_comp, Category.assoc]; exact h₁
  have h₃ : spMap k ≫ spMap io ≫ χ = spMap g ≫ x₀ := by rw [← Category.assoc, ← sp_comp, h₂]
  have h₄ : spMap (j.comp gam) ≫ x₂ = spMap g ≫ x₀ := by rw [sp_comp, Category.assoc, hχ, h₁]
  obtain ⟨a, ha⟩ := hθ.ex gam hχ (pl (algebraMap W (FractionRing W)) (x' := jK W ≫ χ) rfl (SecM.ofSec t.G σ))
  have hF : pl k h₃ (pl io rfl (SecM.ofSec t.G σ)) = fnR (spMap g ≫ x₀) (j a) • pl g rfl (pl e he (SecM.ofSec t.G θ)) := by
    rw [pl_comp hL io k _ rfl rfl h₃ h₂, ← pl_comp hL _ j _ ejk (x' := jK W ≫ χ) rfl h₁ h₂, ha, pl_smul,
      pl_comp hL gam j _ rfl hχ h₁ h₄, pl_comp hL e g _ hge he rfl h₄]
  rw [pl_ofSec io, pl_ofSec k, eth, pl_ofSec g] at hF
  obtain ⟨q₁, q₂⟩ := hy F g _ rfl (j a) _ hF
  obtain ⟨p₁, z, c, p₂, p₃⟩ := hval ϖ hϖ F v hv m hm (by simpa using hu.map io) h3 _
    (Over.homMk (spMap k) h₃ : Over.mk (spMap g ≫ x₀) ⟶ Over.mk (spMap io ≫ χ)) (sp_comp _ _)
  obtain ⟨u, hu'⟩ := hun a (val_eq_zero v (j a) (fun i => g (y i)) (fun i => (hA _).1.1 (hy₁ i))
    (hy₂.imp fun i hi => (hA _).2 hi) (fun i => (q₁ i).elim fun z hz => p₁ z _ hz)
    ((q₂ z c p₂).elim fun i hi => ⟨i, (congrArg v hi).symm.trans p₃⟩))
  have hb : pl (algebraMap W (FractionRing W)) (x' := jK W ≫ χ) rfl (fnR χ u⁻¹.val • SecM.ofSec t.G σ) =
      pl gam hχ (SecM.ofSec t.G θ) := by
    rw [pl_smul, ha, smul_smul, ← map_mul, ← hu', ← map_mul, u.inv_mul, map_one, map_one, one_smul]
  exact ⟨SecM.toSec _ (fnR χ u⁻¹.val • SecM.ofSec t.G σ), GlobalTheory.T.generatingSection_finite_ext_normal_domain_isBasis S t.G t.PP.L hL W W' io hi hf χ _
    (isGenSec_unit io rfl u hgen) ⟨_, hθ.smul_pull hL gam hχ isUnit_one⟩
    (fun h0 => hθ.pl_ne_zero gam hχ (hb.symm.trans h0)), hb⟩
end GlobalTheory.Ex.OneGen
