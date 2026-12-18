-- Prove2me | solution 1 for GlobalTheory.Mum.InvTheta.exists_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-18T00:12:20.498065+00:00
-- url     : https://prove2.me/submissions/cc232a36-94f7-46a4-8d02-34d3440baee1

import Mathlib
import Definitions.hex_44.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecCarried
import Definitions.hex_81.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppEqZeroOfSval
import Definitions.hex_59.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SectionNonzeroOfExpansionModMaximalIdeal
import Definitions.hex_3a.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExpandsAtOfAdmissibleBase
import Definitions.hex_df.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteExtensionUniformisationOfTraitUnif
import Definitions.hex_19.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_GmMulEqOfResMulEq
import Definitions.hex_d1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpandsGTransport
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_71.hex_ed.Def_Development_AbelianVarietyTheory_Counterexamples_JetSurvey_NotIsThetaOfNonunit
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_13.hex_90.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ThetaArc
import Definitions.hex_13.hex_47.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsoUniqueOfRig
import Definitions.hex_91.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCarriedSectionNonzeroClosedFibre
import Theorems.hex_7d.hex_61.Thm_GlobalTheory_Mum_InvTheta_mem_basicOpen_app
import Theorems.hex_8b.hex_89.Thm_GlobalTheory_Mum_InvTheta_app_eq_zero_of_isSecPull
import Theorems.hex_5e.hex_44.Thm_GlobalTheory_Mum_InvTheta_mem_basicOpen_of_isSecPull
import Theorems.hex_62.hex_e8.Thm_GlobalTheory_Mum_InvTheta_thick_zero_apply
import Theorems.hex_b9.hex_84.Thm_Formalism_L2_Host_HChar_IsUnitary_inv
import Theorems.hex_6d.hex_1a.Thm_Formalism_L2_Host_HChar_LevelLe_inv
import Theorems.hex_9d.hex_77.Thm_Formalism_L2_Host_HChar_TrivOn_inv
import Theorems.hex_e5.hex_e8.Thm_Formalism_L2_Host_HChar_UnrAt_inv
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_35.hex_9f.Thm_GlobalTheory_AmpleSpan_IsRatio_basicOpen
import Theorems.hex_06.hex_be.Thm_GlobalTheory_ArcConst_AlgZ_map
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_c3.hex_5d.Thm_GlobalTheory_DiffVanish_comap
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_4d.hex_69.Thm_GlobalTheory_DominatesStalk_comap
import Theorems.hex_d0.hex_83.Thm_GlobalTheory_FlagEmb_LeftInv_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_17.hex_9b.Thm_GlobalTheory_GeneratorLaw_Rep_inv
import Theorems.hex_6e.hex_97.Thm_GlobalTheory_GenericFreeness_HasBasisAway_comap
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_57.hex_ab.Thm_GlobalTheory_GroupGlue_MulCompat_inv
import Theorems.hex_86.hex_2e.Thm_GlobalTheory_HermLB_IsArithHeight_closedPoint
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_cd.hex_46.Thm_GlobalTheory_IsInvariantSection_basicOpen_le
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_b5.hex_44.Thm_GlobalTheory_MulPull_HasGen_inv
import Theorems.hex_14.hex_e8.Thm_GlobalTheory_Mum_ExpandNonzero_nonzero_of_expandsAt_zero
import Theorems.hex_88.hex_17.Thm_GlobalTheory_PairingLevels_Rep_inv
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_ac.hex_5b.Thm_GlobalTheory_RelExp_HolAt_inv
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_73.hex_b9.Thm_GlobalTheory_Retract_surjective
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_35.hex_07.Thm_GlobalTheory_SS_ArcInf_Red_inv
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_94.hex_df.Thm_GlobalTheory_Specialise_Specializes_inv
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_c7.hex_97.Thm_GlobalTheory_SymFrame_HasGen_inv
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ec.hex_e8.Thm_GlobalTheory_ThetaCompare_Reg_inv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_TorusCube_HasVal_inv
import Theorems.hex_8b.hex_48.Thm_GlobalTheory_TwistZero_Triv_inv
import Theorems.hex_9e.hex_35.Thm_GlobalTheory_UT_PhiOrder_Rep_inv
import Theorems.hex_7d.hex_b1.Thm_GlobalTheory_UT_SymFrame_GRep_inv
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_c4.hex_ff.Thm_GlobalTheory_VolBasic_h0_le
import Theorems.hex_22.hex_34.Thm_GlobalTheory_WeightPoint_HasWtGen_inv
import Theorems.hex_58.hex_66.Thm_GlobalTheory_ZH_PowSec_Reg_inv
import Theorems.hex_e1.hex_6b.Thm_GlobalTheory_ZH_TorusVal_NormIs_inv
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_04.hex_59.Thm_P2M_GlobalTheory_ExpGTrans_fam_B_pull_88ae84d64707
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_75.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_LUPf_LowU_inv
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
noncomputable section
open GlobalTheory GlobalTheory.Mum GlobalTheory.Mum.InvTheta
open GlobalTheory.FamFieldPull
namespace GlobalTheory.Mum.InvTheta
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] {R' : Type} [CommRing R'] [IsDomain R']
    [IsLocalRing R'] {ρ : R →+* R'} [IsLocalHom ρ] {D : DegData R (maximalIdeal R)} {D' : DegData R' (maximalIdeal R')}
    (hD : IsPullDeg ρ D.toPre D'.toPre) {A' : PolAV (Sp (FractionRing R'))} {G' : Over (Sp R')} [GrpObj G']
    [IsCommMonObj G'] (U' : UnifPre (maximalIdeal R') D' A' G') {f : ∀ α, D.toPre.SecB 1 α}
    {f' : ∀ α, D'.toPre.SecB 1 α}
    (hf : ∀ x, IsSecPull hD.w (D'.toPre.famφB x) (D.toPre.famφB (hD.xe x)) (DegPre.famε 1) (prA hD) (f' x) (f (hD.xe x)))
    (hvan : ∀ α, α ≠ 0 → ∀ j, ((D.toPre.prBe (maximalIdeal R) 0).left.app _).hom ((f α).f j) = 0)
    {x : D.toPre.P.A.left} (hx : D.toPre.P.A.hom x = closedPoint R) (hn : x ∈ nonzeroLocus (f 0))
    {σ : H0 U'.LG.L 1} (hσ : U'.ExpandsAt 0 1 σ f') :
    ∃ g' : G'.left, G'.hom g' = closedPoint R' ∧ g' ∈ secNz (DVR.secOfH0 σ) := by
  have hover : prA hD ≫ D.toPre.P.A.hom = D'.toPre.P.A.hom ≫ specOf ρ := by
    rw [Category.assoc, pullback.condition, ← Category.assoc]
    exact congrArg (· ≫ _) (Over.w hD.e.hom)
  have hle : maximalIdeal R ^ (0 + 1) ≤ (maximalIdeal R' ^ (0 + 1)).comap ρ := by
    rw [zero_add, pow_one, pow_one]
    exact fun a ha => map_nonunit ρ a ha
  have hsq : thick R' (maximalIdeal R') 0 ≫ specOf ρ =
      spMap (Ideal.quotientMap _ ρ hle) ≫ thick R (maximalIdeal R) 0 := by
    rw [← Spec.map_comp, ← Spec.map_comp]; rfl
  have hpG : (U'.gt 0).pG.left ≫ D'.toPre.P.A.hom =
      (thickObj R' (maximalIdeal R') 0 G').hom ≫ thick R' (maximalIdeal R') 0 := Over.w (U'.gt 0).pG
  let t : (thickObj R' (maximalIdeal R') 0 G').left ⟶ pullback D.toPre.P.A.hom (thick R (maximalIdeal R) 0) :=
    pullback.lift ((U'.gt 0).pG.left ≫ prA hD)
      ((thickObj R' (maximalIdeal R') 0 G').hom ≫ spMap (Ideal.quotientMap _ ρ hle)) (by
        rw [Category.assoc, hover, ← Category.assoc]
        erw [hpG]
        rw [Category.assoc, hsq, Category.assoc])
  have hvan' : ∀ α, α ≠ 0 → ∀ j, ((U'.gt 0).pG.left.app _).hom ((f' α).f j) = 0 := fun α hα j =>
    app_eq_zero_of_isSecPull D.toPre.P.isLB (GlobalTheory.ExpGTrans.famφB_pull hD α) (hf α)
      (t := t) (u := (D.toPre.prBe (maximalIdeal R) 0).left) (pullback.lift_fst _ _ _).symm
      (hvan _ (fun h => hα (hD.xe.map_eq_zero_iff.1 h))) j
  obtain ⟨x₁, hx₁, hx₂⟩ := Scheme.Pullback.exists_preimage_pullback (f := D.toPre.P.A.hom) (g := specOf ρ) x
    (closedPoint R') (hx.trans (comap_closedPoint ρ).symm)
  have hnt : Nontrivial (R' ⧸ maximalIdeal R' ^ (0 + 1)) := Ideal.Quotient.nontrivial_iff.2 (by
    rw [zero_add, pow_one]; exact (maximalIdeal.isMaximal R').ne_top)
  obtain ⟨p⟩ : Nonempty (Spec (CommRingCat.of (R' ⧸ maximalIdeal R' ^ (0 + 1)))) := inferInstance
  have hx₃ : D'.toPre.P.A.hom (hD.e.inv.left x₁) = closedPoint R' :=
    (congrArg (fun g => g x₁) (Over.w hD.e.inv)).trans hx₂
  have hx₄ : prA hD (hD.e.inv.left x₁) = x := by
    have e : hD.e.inv.left ≫ prA hD = pullback.fst _ _ := by
      rw [← Category.assoc, ← Over.comp_left, Iso.inv_hom_id, Over.id_left, Category.id_comp]
    exact (congrArg (fun g => g x₁) e).trans hx₁
  obtain ⟨x₂, hx₅, -⟩ := Scheme.Pullback.exists_preimage_pullback (f := D'.toPre.P.A.hom)
    (g := thick R' (maximalIdeal R') 0) (hD.e.inv.left x₁) p (hx₃.trans (thick_zero_apply p).symm)
  have := (U'.gt 0).q_surj
  obtain ⟨y, hy⟩ := (U'.gt 0).q.left.surjective x₂
  have hy' : (U'.gt 0).pG.left y = hD.e.inv.left x₁ := by
    rw [← hx₅, ← hy]; rfl
  have hn' : ∀ α, α = 0 → ∃ j, x ∈ D.toPre.P.A.left.basicOpen ((f α).f j) := by
    rintro _ rfl
    exact TopologicalSpace.Opens.mem_iSup.1 hn
  obtain ⟨j, hj⟩ := hn' (hD.xe 0) (map_zero _)
  obtain ⟨q, hq⟩ := mem_basicOpen_of_isSecPull D'.toPre.P.isLB (GlobalTheory.ExpGTrans.famφB_pull hD 0) (hf 0)
    (y := hD.e.inv.left x₁) (p := j) (by rw [hx₄]; exact hj)
  obtain ⟨i, hi⟩ := ExpandNonzero.nonzero_of_expandsAt_zero R' D' A' G' U' 1 σ f' hσ hvan' y
    ⟨q, (mem_basicOpen_app (U'.gt 0).pG.left y _ _).2 (hy' ▸ hq)⟩
  refine ⟨(fstG (maximalIdeal R') 0 G').left y, ?_, TopologicalSpace.Opens.mem_iSup.2 ⟨i 0, ?_⟩⟩
  · exact (congrArg (fun g => g y) (Over.w (fstG (maximalIdeal R') 0 G'))).trans (thick_zero_apply _)
  · obtain ⟨i₀, rfl⟩ : ∃ i₀, i = fun _ => i₀ := ⟨i 0, funext fun a => by rw [Subsingleton.elim a 0]⟩
    have hi' : (fstG (maximalIdeal R') 0 G').left y ∈ G'.left.basicOpen (σ.f fun _ => i₀) :=
      (mem_basicOpen_app (fstG (maximalIdeal R') 0 G').left y _ _).1 hi
    change _ ∈ G'.left.basicOpen ((G'.left.presheaf.map (homOfLE (DVR.chart_le_weighted_chart_single i₀)).op).hom (σ.f fun _ => i₀))
    exact (Scheme.basicOpen_res _ (σ.f fun _ => i₀) (homOfLE (DVR.chart_le_weighted_chart_single i₀)).op).ge
      ⟨DVR.h0_le _ (G'.left.basicOpen_le _ hi'), hi'⟩
end GlobalTheory.Mum.InvTheta
