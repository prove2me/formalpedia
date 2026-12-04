-- Prove2me | solution 1 for GlobalTheory.Ex.OneGen.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:07:49.233382+00:00
-- url     : https://prove2.me/submissions/50367b36-14a4-4dbe-b40b-ef8569a830c5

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
import Theorems.hex_c4.hex_a5.Thm_GlobalTheory_Ex_OneGen_ofSec_toSec
import Theorems.hex_52.hex_40.Thm_GlobalTheory_Ex_OneGen_pl_comp
import Theorems.hex_e0.hex_ba.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ex
import Theorems.hex_67.hex_e2.Thm_GlobalTheory_Ex_OneGen_UnivBasis_smul_pull
import Theorems.hex_f2.hex_99.Thm_GlobalTheory_Ex_OneGen_UnivBasis_ne_zero
import Theorems.hex_af.hex_ca.Thm_GlobalTheory_Ex_OneGen_lin_of_pl
import Theorems.hex_6b.hex_90.Thm_GlobalTheory_Ex_OneGen_exists_prime
import Theorems.hex_29.hex_95.Thm_GlobalTheory_Ex_OneGen_basis_at_trait
import Theorems.hex_33.hex_92.Thm_GlobalTheory_Ex_OneGen_exists_unif
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_89.Thm_GlobalTheory_AddLaw_Represents_ne_zero
import Theorems.hex_d3.hex_6d.Thm_GlobalTheory_AffineThickening_Lifts_pow
import Theorems.hex_d5.hex_a4.Thm_GlobalTheory_AmpleLocal_Sc_pow
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_65.hex_5f.Thm_GlobalTheory_Cartier_IsRegularFn_ne_zero
import Theorems.hex_93.hex_91.Thm_GlobalTheory_Cartier_IsRegularFn_pow
import Theorems.hex_7e.hex_94.Thm_GlobalTheory_ChartRing_evalAdic_C
import Theorems.hex_36.hex_e8.Thm_GlobalTheory_ChartRing_evalAdic_X
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_b7.hex_10.Thm_GlobalTheory_Ex_ArcF_charZero
import Theorems.hex_6e.hex_e3.Thm_GlobalTheory_Ex_Full_charZero
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_de.hex_32.Thm_GlobalTheory_Ex_Roots_pow
import Theorems.hex_17.hex_3f.Thm_GlobalTheory_FamFree_IsSecBasis_ne_zero
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_ca.hex_b9.Thm_GlobalTheory_HasQExpansion_pow
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_32.hex_27.Thm_GlobalTheory_IsGenerated_pow
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_11.hex_75.Thm_GlobalTheory_PairingLevels_Rep_pow
import Theorems.hex_9d.hex_8b.Thm_GlobalTheory_PrimeUnif_exists_unif
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_49.hex_bb.Thm_GlobalTheory_T_exists_generator_thetaConstants_over_algClosedExtensions
import Theorems.hex_6d.hex_bc.Thm_GlobalTheory_T_exists_integrally_closed_extension_of_adjoin
import Theorems.hex_22.hex_50.Thm_GlobalTheory_T_exists_universal_section_basis_polarised_fibre
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_a2.hex_5e.Thm_GlobalTheory_UT_CoefVal_HV_pow
import Theorems.hex_29.hex_86.Thm_GlobalTheory_UT_PhiOrder_Rep_pow
import Theorems.hex_02.hex_ef.Thm_GlobalTheory_UT_SymFrame_GRep_pow
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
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
import Theorems.hex_8d.hex_f4.Thm_P2M_GlobalTheory_hochschildD__trivialCoaction_d0af9f793cf0
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_ca.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_chartPull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull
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
theorem _root_.solution : HV → Laws6 → GlobalTheory.LN.UDvrSt → GlobalTheory.LN.HomExtSt → ThetaPtDeterminesSt → EndDeterminedOnTorsionSt → ThetaUnifAV → AllA fun {E} _ _ _ {H} {D} {l} {Xo} {c} {W₀} Y {O'} _ _ {b} a => ∀ (R₁ : Type) [CommRing R₁] [IsDomain R₁] (g : PowerSeries O' →+* R₁) (y₁ : Sp (FractionRing R₁) ⟶ Xo.XF c), Function.Injective g → g.Finite → IsIntegrallyClosed R₁ → GlobalTheory.LN.TraitData Y a g y₁ → ThetaInt Y g y₁ → ∃ (R₂ : Type) (_ : CommRing R₂) (_ : IsDomain R₂) (h : R₁ →+* R₂) (h' : FractionRing R₁ →+* FractionRing R₂), Function.Injective h ∧ h.Finite ∧ IsIntegrallyClosed R₂ ∧ (∀ r, h' (algebraMap R₁ _ r) = algebraMap R₂ _ (h r)) ∧ ∃ θ, GlobalTheory.LN.IsFrame Y.t.G Y.t.PP.L 1 ((spMap h' ≫ y₁) ≫ Y.j) (fun _ : Fin 1 => θ) := by
  intro hV _ hU _ _ _ _ E _ _ _ H D l Xo c W₀ Y O' _ _ _ b ϖ a hϖ R₁ _ _ g y₁ hg hfin hn hT ⟨o, ⟨φ, hp, hw, _⟩, hθ⟩
  have hL := Y.t.PP.isLB
  obtain ⟨n, hn₁, hn₂, hn₃⟩ := exists_prime hϖ
  have h3 : 3 ≤ n ^ 1 := by
    have := hn₁.two_le
    obtain ⟨k, rfl⟩ := hn₂
    rw [pow_one]
    omega
  obtain ⟨v, hv, hint⟩ := hθ n 1 hn₁ hn₂ hn₃ le_rfl
  have : IsNoetherianRing O' := by
    rcases hϖ with h | h
    · letI := h.1.toField; infer_instance
    · have := h.1; infer_instance
  have : IsNoetherianRing R₁ := by
    letI := g.toAlgebra
    have : Module.Finite (PowerSeries O') R₁ := hfin
    exact IsNoetherianRing.of_finite (PowerSeries O') R₁
  have : CharZero (PowerSeries O') := (RingHom.charZero_iff (PowerSeries.C_injective (R := O'))).1 ‹_›
  have : CharZero R₁ := (RingHom.charZero_iff hg).1 ‹_›
  have := o.charZero
  have hw₀ : LBIso Y.oF.t.PP.L (Y.t.PP.L.pull Y.m.φ) := Y.m.lin.imp fun _ h => h.1
  have hw' : LBIso o.P.L (Y.t.PP.L.pull (φ ≫ Y.m.φ)) :=
    LBIso.trans o.P.isLB (LB.isLB_pull Y.oF.t.PP.isLB _) (LB.isLB_pull hL _) hw
      (LBIso.chartPull (Geo.Tor.chartPullPull _ φ φ rfl) (chartPullSame _ _ _ _ φ fun _ => rfl) hw₀)
  obtain ⟨th, hth, hy⟩ := GlobalTheory.T.exists_generator_thetaConstants_over_algClosedExtensions hV.1.1 hV.1.2.1 _ Y.t.G Y.t.PP.L Y.t.PP.rig hL Y.t.PP.rigGen _ _ o.P _
    (hp.comp Y.m.cart) hw' (n ^ 1) hn₂.pow _ _ v (o.I.onto _ (by positivity)) hv
  obtain ⟨e₁, he₁⟩ := GlobalTheory.T.exists_universal_section_basis_polarised_fibre hV.1.2.1 _ _ Y.t.G Y.t.PP.L hL (objPolAV Y.oF) Y.j Y.m.φ Y.m.cart hw₀ _ y₁ _ rfl
  have hx₀ : spMap (algebraMap (FractionRing R₁) (AlgebraicClosure (FractionRing R₁))) ≫ y₁ ≫ Y.j =
      (spMap (algebraMap _ _) ≫ y₁) ≫ Y.j := (Category.assoc _ _ _).symm
  obtain ⟨s, hs⟩ := he₁.ex _ hx₀ (SecM.ofSec _ th)
  have hs₀ : s ≠ 0 := he₁.ne_zero _ hx₀ hth hs
  obtain ⟨R₂, _, _, h, h', e, i₁, i₂, i₃, hh, heh, ⟨s₂, rfl⟩, hext⟩ := GlobalTheory.T.exists_integrally_closed_extension_of_adjoin R₁ s
  have hx₂ : spMap h' ≫ y₁ ≫ Y.j = (spMap h' ≫ y₁) ≫ Y.j := (Category.assoc _ _ _).symm
  have he : spMap e ≫ (spMap h' ≫ y₁) ≫ Y.j = (spMap (algebraMap (FractionRing R₁) _) ≫ y₁) ≫ Y.j := by
    rw [← heh, sp_comp]; simp only [Category.assoc]
  have hb := he₁.smul_pull hL h' hx₂ (a := s₂) (IsUnit.mk0 _ fun h0 => hs₀ (by rw [h0, map_zero]))
  have eth : pl e he (fnR ((spMap h' ≫ y₁) ≫ Y.j) s₂ • pl h' hx₂ (SecM.ofSec _ e₁)) = SecM.ofSec _ th := by
    rw [pl_smul, pl_comp hL h' e _ heh hx₂ he hx₀]
    exact hs.symm
  obtain ⟨θ, hb, eth⟩ : ∃ θ, UnivBasis Y.t.G Y.t.PP.L ((spMap h' ≫ y₁) ≫ Y.j) θ ∧
      pl e he (SecM.ofSec _ θ) = SecM.ofSec _ th := ⟨_, hb, (congrArg (pl e he) (ofSec_toSec _)).trans eth⟩
  refine ⟨R₂, inferInstance, inferInstance, h, h', i₁, i₂, i₃, hh, θ, fun W _ _ _ hW ψ gam hgam χ hχ => ?_⟩
  have hχ' : spMap (gam.comp h') ≫ y₁ ≫ Y.j = jK W ≫ χ := by rw [sp_comp, Category.assoc, hx₂, hχ]
  obtain ⟨⟨t₁, m₁, hp₁⟩, W', _, _, _, io, hW', hi, hf, t', m', ⟨P⟩⟩ := exists_unif hU Y hT hW (ψ.comp h) (gam.comp h')
    (fun r => (congrArg gam (hh r)).trans (hgam _)) χ hχ'
  have hint' : ∀ A : ValuationSubring (AlgebraicClosure (FractionRing R₁)), (∀ r : R₁, e (h' (algebraMap R₁ _ r)) ∈ A) →
      (∀ i, v i ∈ A) ∧ ∃ i, A.valuation (v i) = 1 := fun A hA =>
    (hint A fun r => (congrArg (· ∈ A) (RingHom.congr_fun heh (algebraMap R₁ _ r))).mp (hA r)).imp_right fun h => h.1
  have hu : IsUnit ((n ^ 1 : ℕ) : W) := by
    have := hn₃.map (ψ.comp (h.comp (g.comp (PowerSeries.C (R := O')))))
    rwa [map_natCast, ← pow_one n] at this
  have hg' : ∀ r : R₁, ∃ w, gam (h' (algebraMap R₁ _ r)) = algebraMap W _ w :=
    fun r => ⟨_, (congrArg gam (hh r)).trans (hgam _)⟩
  obtain ⟨b', hb₁, hb₂⟩ := basis_at_trait hV Y.t e he hb hext eth hn₂.pow h3 v hy
    (fun r : R₁ => h' (algebraMap R₁ _ r)) hint' hW hW' io hi hf hu gam hg' χ hχ m₁ hp₁ m' P
  exact ⟨fun _ => b', hb₁, fun _ => ⟨SecM.toSec _ (pl gam hχ (SecM.ofSec _ θ)), lin_of_pl hL gam hχ _ (ofSec_toSec _).symm,
    lin_of_pl hL (algebraMap W _) rfl _ (hb₂.trans (ofSec_toSec _).symm)⟩⟩
end GlobalTheory.Ex.OneGen
