-- Prove2me | solution 1 for GlobalTheory.Mum.nonempty_isPullDeg_of_galAct
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T18:50:06.57891+00:00
-- url     : https://prove2.me/submissions/c5954f31-0acf-4c80-8792-6df1bc995af4

import Mathlib
import Definitions.hex_eb.hex_03.Def_Development_AbelianVarietyTheory_Definitions_Divisors_QuasiCompact
import Definitions.hex_82.hex_64.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisInvariantFunctionsFlatBaseChange
import Definitions.hex_b6.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GaloisDescentInvariantMorphismFlatExistsUniqueStatement
import Definitions.hex_15.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullbackUniformisationOfLineBundleIsoStatement
import Definitions.hex_ed.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_UniformisationDegenerationDataUnique
import Definitions.hex_5f.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsIsoOfIsClosedImmersionOfThickeningsOfIsProper
import Definitions.hex_d6.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IsPullFOfGenRel
import Definitions.hex_46.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsIsPullDegOfVal
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_f2.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyDegDataIsoOfGaloisDescendedGroup
import Theorems.hex_42.hex_18.Thm_GlobalTheory_Mum_DataDescent_spMap_gal
import Theorems.hex_73.hex_b2.Thm_GlobalTheory_Mum_DataDescent_nonempty_isPullDeg
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_3a.hex_bd.Thm_GlobalTheory_LaurentConst_hom_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_58.hex_86.Thm_GlobalTheory_PolDeg_IsMumfordOf_unif
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_45.hex_d6.Thm_GlobalTheory_T_isPullbackUniformisation_of_lineBundle_iso
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_fa.hex_8e.Thm_GlobalTheory_hom_eq_of_thickenings_of_isProper
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_92.hex_b5.Thm_Reformulated_AutPerF_Acris_hom_ext
import Theorems.hex_2e.hex_d8.Thm_Reformulated_AutPerF_BdR_hom_ext
import Theorems.hex_f9.hex_59.Thm_Reformulated_AutPerF_Bst_hom_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Mum
open GlobalTheory GlobalTheory.Mum
open GlobalTheory.PsiEvenPull (proj)
namespace GlobalTheory.Mum
theorem _root_.solution : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], Base R → ∀ (R' : Type) [CommRing R'] [IsDomain R'] [IsLocalRing R'] (ρ : R →+* R'), FinExt ρ → IsGal ρ → ∀ (D : DegData R (maximalIdeal R)) (D' : DegData R' (maximalIdeal R')) (hD : IsPullDeg ρ D.toPre D'.toPre) (A' : PolAV (Sp (FractionRing R'))) (G' : Over (Sp R')) [GrpObj G'] [IsCommMonObj G'], IsSemiAbelian G' → ∀ (U' : Unif (maximalIdeal R') D' A' G'), ∀ (a : GalAct ρ hD U') (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G] (β : G'.left ⟶ G.left), IsSemiAbelian G → IsGrpPullback G' G (spMap ρ) β → (∀ σ, a.act σ ≫ β = β) → ∀ (A : PolAV (Sp (FractionRing R))) (D₁ : DegData R (maximalIdeal R)) (U₁ : Unif (maximalIdeal R) D₁ A G), LBIso U'.LG.L (U₁.LG.L.pull β) → Nonempty (IsPullDeg (RingHom.id R) D₁.toPre D.toPre) := by
  intro R _ _ _ hR R' _ _ _ ρ hρ hG D D' hD A' G' _ _ hs' U' a G _ _ β hs gp ha A D₁ U₁ hL
  obtain ⟨h₁, bc, hbc, ⟨_, -, _, -, K⟩⟩ := GlobalTheory.T.isPullbackUniformisation_of_lineBundle_iso R hR R' ρ hρ D' A' G' hs' U' G β hs gp A D₁ U₁ hL
  choose h b hb H P using a.unif
  have a₀ : ∀ σ, proj (h σ) ≫ D'.toPre.P.A.hom = D'.toPre.P.A.hom ≫ spMap (Gal.hom σ) := fun σ => (pull_grp (h σ)).1.w
  refine DataDescent.nonempty_isPullDeg hρ hG D₁.tau_bimult hD h₁ (fun σ => proj (h σ)) a₀
    (fun σ => (P σ).2 _ _ rfl rfl) fun σ => ?_
  have pb : IsPullback (proj h₁) D'.toPre.P.A.hom D₁.toPre.P.A.hom (spMap ρ) := (pull_grp h₁).1
  have w : (proj (h σ) ≫ proj h₁) ≫ D₁.toPre.P.A.hom = D'.toPre.P.A.hom ≫ spMap ρ := by
    rw [Category.assoc, pb.w, ← Category.assoc, a₀, Category.assoc, DataDescent.spMap_gal]
  let u : D'.toPre.P.A ⟶ D'.toPre.P.A := Over.homMk (pb.lift _ _ w) (pb.lift_snd _ _ _)
  have u₁ : u.left ≫ proj h₁ = proj (h σ) ≫ proj h₁ := pb.lift_fst _ _ _
  have := hρ.1.1
  have := D'.toPre.P.isAb.proper
  have hu : u = 𝟙 _ := GlobalTheory.hom_eq_of_thickenings_of_isProper R' (maximalIdeal R')
    (by rw [jacobson_eq_maximalIdeal ⊥ bot_ne_top]) _ _ u (𝟙 _) fun e => by
      obtain ⟨k, k₁, k₂, -⟩ := K e
      obtain ⟨_, -, _, -, K'⟩ := (H σ).lg
      obtain ⟨m, m₁, m₂, -⟩ := K' e
      rw [hbc] at k₁
      rw [hb] at m₁
      have : IsClosedImmersion (thick R (maximalIdeal R) e) :=
        IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective
      have : Mono (fstG (maximalIdeal R) e G).left :=
        inferInstanceAs (Mono (pullback.fst G.hom (thick R (maximalIdeal R) e)))
      have mk : m ≫ k = k := by
        rw [← cancel_mono (fstG (maximalIdeal R) e G).left, Category.assoc, k₁, ← Category.assoc, m₁, Category.assoc, ha]
      have := (U'.gt e).q_flat
      have := (U'.gt e).q_surj
      have := Flat.epi_of_flat_of_surjective (U'.gt e).q.left
      refine pb.hom_ext ?_ ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Over.w u).trans (Over.w (𝟙 D'.toPre.P.A)).symm)).trans
        (Category.assoc _ _ _).symm))
      rw [Category.assoc, u₁, Over.id_left, Category.comp_id]
      refine (cancel_epi (U'.gt e).q.left).1 ?_
      have q : (U'.gt e).q.left ≫ (fstG (maximalIdeal R') e D'.toPre.P.A).left = (U'.gt e).pG.left := rfl
      refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _))
      refine (congrArg (· ≫ _) q).trans (Eq.trans ?_ (congrArg (· ≫ _) q).symm)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ proj h₁) m₂).trans ((Category.assoc _ _ _).trans
        ((congrArg (m ≫ ·) k₂).trans ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) mk).trans k₂.symm)))))
  rw [hu] at u₁
  exact u₁.symm.trans (Category.id_comp _)
end GlobalTheory.Mum
