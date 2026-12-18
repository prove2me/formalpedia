-- Prove2me | solution 1 for GlobalTheory.ConjSeq.hodge_quot_iso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T21:49:34.533587+00:00
-- url     : https://prove2.me/submissions/ed1b756f-a991-41aa-aa6f-9afd64fd721c

import Mathlib
import Definitions.hex_97.hex_5b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CubeTheorem_0981a103bc2b86e9
import Definitions.hex_16.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ConjugateFiltration_730f943eeb300716
import Definitions.hex_3d.hex_64.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ExistsCrystalPairing_2ad229ba9dec169c
import Definitions.hex_57.hex_6a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__PoincareDeRhamDuality_77844eca5689d026
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_a1.hex_0c.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ZeroSectionBase
import Definitions.hex_22.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheaf
import Definitions.hex_e0.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDeRhamSheafIffAlt
import Definitions.hex_17.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSubOfAffine
import Definitions.hex_09.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamFiltrationIsoStatement
import Definitions.hex_e6.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeSubbundleExistsStatement
import Definitions.hex_c3.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamSubbundleAffineSectionCriterionStatement
import Definitions.hex_fa.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComplOfIff
import Definitions.hex_aa.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LagrangianShortExact
import Definitions.hex_9a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsoDualOfAffinePairing
import Definitions.hex_ab.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAbelianSchemeOnAff
import Definitions.hex_59.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PerfectPairingDualSymplecticStatement
import Definitions.hex_d8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalPolarizationDeRhamPairingStatement
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamHodgeFiltrationExists
import Theorems.hex_c9.hex_40.Thm_Formalism_MainNotions_Lnk_Mod_hAD
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_fe.hex_c6.Thm_GlobalTheory_AdicColimit_IsAdicColimit_of_iso
import Theorems.hex_38.hex_41.Thm_GlobalTheory_AffinePairingGlue_comp_toDual_comp_dualMap
import Theorems.hex_42.hex_01.Thm_GlobalTheory_AffinePairingGlue_isIso_toDual
import Theorems.hex_cc.hex_8e.Thm_GlobalTheory_ConjQuot_compl_of_iff
import Theorems.hex_76.hex_ed.Thm_GlobalTheory_DeRhamSheaf_VB_isAbelianScheme_onAff
import Theorems.hex_f4.hex_b4.Thm_GlobalTheory_DeRhamSheaf_VB_isVB_of_isDeRhamSheaf
import Theorems.hex_e9.hex_09.Thm_GlobalTheory_DeRhamSheaf_VB_smooth_onAff
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_3d.hex_01.Thm_GlobalTheory_GenericSectionBasis_HasBasis_of_iso
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_d1.hex_e0.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ZeroSectionBase_isVB_hodge
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_48.hex_84.Thm_GlobalTheory_MulSplit_Descends_of_iso
import Theorems.hex_e2.hex_dd.Thm_GlobalTheory_PrimitiveOverField_Ac_of_iso
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_34.hex_70.Thm_GlobalTheory_QCoh_IsFiniteQC_of_iso
import Theorems.hex_fc.hex_8b.Thm_GlobalTheory_QCoh_IsFlatOver_of_iso
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_ac.hex_42.Thm_GlobalTheory_SecTwist_Bas_of_iso
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d8.hex_da.Thm_GlobalTheory_Serre_IsLinearPullback_of_iso
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_ab.Thm_GlobalTheory_T_de_rham_filtration_iso
import Theorems.hex_b9.hex_14.Thm_GlobalTheory_T_perfect_pairing_dual_symplectic
import Theorems.hex_51.hex_89.Thm_GlobalTheory_T_principal_polarization_de_rham_pairing
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_d6.hex_b1.Thm_GlobalTheory_VB_IsMaxSubDeg_of_iso
import Theorems.hex_d8.hex_45.Thm_GlobalTheory_VB_IsVB_of_iso
import Theorems.hex_2a.hex_80.Thm_GlobalTheory_VB_Sub_incl_app_mem
import Theorems.hex_b2.hex_3f.Thm_GlobalTheory_VB_lagrangian_shortExact
import Theorems.hex_6b.hex_7f.Thm_GlobalTheory_Vert_FiniteLenCoh_of_iso
import Theorems.hex_83.hex_04.Thm_GlobalTheory_Vert_FiniteLenTwists_of_iso
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_cf.hex_29.Thm_P2M_GlobalTheory_exists_algEquiv_pi_henselianLocalRing__cbd881570b99
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_ee.hex_18.Thm_P2M_GlobalTheory_exists_etale_lift_of_etale__a24e3223580a
import Theorems.hex_25.hex_b4.Thm_P2M_GlobalTheory_exists_etale_lift_of_isSeparable__dcb8f7dde308
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_e9.hex_d1.Thm_P2M_GlobalTheory_flat_spanBaseChange_inf_subspace__a8d93c9fa254
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_8b.hex_1d.Thm_P2M_GlobalTheory_pic_groupAlgebra_of_isIntegrallyClosed__4f9bdb8fe068
import Theorems.hex_6d.hex_36.Thm_P2M_ReciprocityTheory_L2DbarEstimates_Y_grow__0127ce8a0150
import Theorems.hex_33.hex_45.Thm_P2M_UpperTheory_Reformulated_B_CommonMajorizingLattice_majLattice_common__06b6d465f20d
import Theorems.hex_c7.hex_43.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_algebra_smulCommClass_complex__5a4bc5fe7431
import Theorems.hex_b0.hex_57.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_complex_normed_instance_compat__9bf716f68154
import Theorems.hex_af.hex_80.Thm_P2M_UpperTheory_Reformulated_B_JumpSetsAlt_sign_action_map_comm__d7dbb2638972
import Theorems.hex_e7.hex_d0.Thm_P2M_UpperTheory_Reformulated_B_Qe3b_measurePreserving_swapPi__572dad87e320
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019
import Theorems.hex_74.hex_a5.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux11__5b656cfe231c
import Theorems.hex_41.hex_2a.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux12__47cd1097fb73
import Theorems.hex_77.hex_58.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux1__46bcffb5dcdc
import Theorems.hex_d7.hex_9d.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux2__390a7bbeff16
import Theorems.hex_ef.hex_74.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_aux3__73b85d5b6fef
import Theorems.hex_5a.hex_a6.Thm_P2M_UpperTheory_Reformulated_B_SelectionLemmas_laurent_T_neg_one_mul_T_one__cb89f582ff5e
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.DeRham GlobalTheory.DeRhamSheaf
attribute [local instance] Over.cartesianMonoidalCategory
open MonoidalCategory
open GlobalTheory GlobalTheory.ConjSeq
namespace GlobalTheory.ConjSeq
theorem _root_.solution (hDual : GlobalTheory.Published.DualAbelianScheme) (hCube : GlobalTheory.Published.CubeTheorem)
    (hP2 : GlobalTheory.CovTop.Hypotheses2) (hPD : GlobalTheory.Published.PoincareDeRhamDuality) {T : Scheme.{0}} (A : Over T)
    [GrpObj A] (g : ℕ) (hA : IsAbelianScheme A) (hg : SmoothOfRelativeDimension g A.hom)
    (hpol : ∃ c, GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.IsPrincipalPol A c) (H : T.Modules)
    (e : ∀ (V : T.Opens) (hV : IsAffineOpen V), Γ(H, V) ≃ₗ[Γ(T, V)] primDR (onAff A hV))
    (he : IsDRIso A H e) (F : GlobalTheory.VB.Sub H)
    (hF : ∀ (V : T.Opens) (hV : IsAffineOpen V) (s : Γ(H, V)),
      s ∈ F.sec V ↔ e V hV s ∈ PrimitiveSubmodule (onAff A hV)) :
    Nonempty (cokernel F.incl ≅ GlobalTheory.VB.dual (GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.hodge A)) := by
  have hAD := hP2.p5
  have hH : GlobalTheory.VB.IsVB H (2 * g) := GlobalTheory.DeRhamSheaf.VB.isVB_of_isDeRhamSheaf hAD T A g hA hg H ⟨e, he⟩
  obtain ⟨iF⟩ := GlobalTheory.T.de_rham_filtration_iso hP2 A g hA hg H e he F hF
  have : SmoothOfRelativeDimension g A.hom := hg
  have hFv : GlobalTheory.VB.IsVB F.toMod g := (GlobalTheory.IndefiniteRowSideFullHecke.ZeroSectionBase.isVB_hodge A hA g).of_iso iF.symm
  obtain ⟨b, hb, hperf, hrel⟩ := GlobalTheory.T.principal_polarization_de_rham_pairing hDual hCube hP2 hPD A g hA hg hpol H e he
  have hAV : ∀ (V : T.Opens) (hV : IsAffineOpen V), IsAbelianScheme (onAff A hV) := fun V hV =>
    GlobalTheory.DeRhamSheaf.VB.isAbelianScheme_onAff A hA hV
  have hgV : ∀ (V : T.Opens) (hV : IsAffineOpen V), SmoothOfRelativeDimension g (onAff A hV).hom :=
    fun V hV => GlobalTheory.DeRhamSheaf.VB.smooth_onAff A hg hV
  have isoF : ∀ (V : T.Opens) (hV : IsAffineOpen V) (x y : Γ(F.toMod, V)),
      b V hV (F.incl.app V x) (F.incl.app V y) = 0 := by
    intro V hV x y
    obtain ⟨-, hcomp, -, -, hrk⟩ := hAD.2.1 Γ(T, V) (onAff A hV) g (hAV V hV) (hgV V hV)
    obtain ⟨hfin, hproj, hrank⟩ := GlobalTheory.Published.AbelianDeRham.Free.prim hAD.1 (hAV V hV) (hgV V hV)
    obtain ⟨P, hP, φ, hφ, hr⟩ := hrel V hV
    refine GlobalTheory.T.perfect_pairing_dual_symplectic Γ(T, V) Γ(H, V) (primDR (onAff A hV)) (e V hV) g hfin hproj hrank (b V hV)
      (hperf V hV) φ hr (PrimitiveSubmodule (onAff A hV)) hcomp hrk ?_ _ _ ((hF V hV _).1 (F.incl_app_mem x))
      ((hF V hV _).1 (F.incl_app_mem y))
    intro x' y' hx hy
    exact (hPD Γ(T, V) (onAff A hV) (onAff A hV) g (hAV V hV) (hAV V hV) (hgV V hV) (hgV V hV) P hP φ
      hφ).2 x' (show x' ∈ (PrimitiveSubmodule _).dualAnnihilator from (Submodule.mem_dualAnnihilator _).2 hx) y'
      (show y' ∈ (PrimitiveSubmodule _).dualAnnihilator from (Submodule.mem_dualAnnihilator _).2 hy)
  let β := GlobalTheory.AffinePairingGlue.toDual b hb
  haveI : IsIso β := GlobalTheory.AffinePairingGlue.isIso_toDual b hb hH hperf
  have wF := GlobalTheory.AffinePairingGlue.comp_toDual_comp_dualMap b hb F.incl isoF
  have sF := GlobalTheory.VB.lagrangian_shortExact T g F.toMod H hFv hH F.incl β inferInstance
    (fun V hV => GlobalTheory.ConjQuot.compl_of_iff F (e V hV) _ (hF V hV)
      (hAD.2.1 Γ(T, V) (onAff A hV) g (hAV V hV) (hgV V hV)).2.1) wF
  let kF : cokernel F.incl ≅ GlobalTheory.VB.dual F.toMod :=
    (colimit.isColimit _).coconePointUniqueUpToIso sF.gIsCokernel
  exact ⟨kF ≪≫ GlobalTheory.VB.dualIso iF.symm⟩
end GlobalTheory.ConjSeq
