-- Prove2me | solution 1 for GlobalTheory.ProdUnifExists.expands_box
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:00:26.057489+00:00
-- url     : https://prove2.me/submissions/997c0550-4e9f-49ba-8aa2-1551adc324d3

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrBoxOfIsSumDeg
import Definitions.hex_5e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExternalTensorRigidifiedCubicalProductStatement
import Definitions.hex_d0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibreProductSumPolarisedAbelianVariStatement
import Definitions.hex_a9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionProductOverThickeningOfSumDataStatement
import Definitions.hex_36.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TMulOfBox
import Definitions.hex_16.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdUnit
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmCharHom
import Definitions.hex_cc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratingBoxProductOfRestrictedIsosStatement
import Definitions.hex_9d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigAlongBox
import Definitions.hex_cb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastLast
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatBox
import Definitions.hex_40.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningProductIsoPreservesCubicalStructureStatement
import Definitions.hex_0a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxFamilyProductDegenerationStatement
import Definitions.hex_33.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFamilyLinearIndependentProductDegenerationStatement
import Definitions.hex_af.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionModIdealPowBoxProductEqBoxProductStatement
import Definitions.hex_a8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDimTensor
import Definitions.hex_09.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamDimOfExpBij
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpBijOfBasisCard
import Definitions.hex_5f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationProductOfUniformisedGroups
import Theorems.hex_0e.hex_51.Thm_GlobalTheory_ProdUnifExists_secScal_box
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_6c.hex_17.Thm_GlobalTheory_BoxFamScalar_secScal_box
import Theorems.hex_d9.hex_98.Thm_GlobalTheory_BoxSection_exists_boxSec
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f0.hex_b1.Thm_GlobalTheory_ProdUnif_exists_boxSec
import Theorems.hex_f8.hex_4f.Thm_GlobalTheory_ProdUnif_pG_pr
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_63.hex_0f.Thm_GlobalTheory_Segre_exists_boxSec
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_69.hex_63.Thm_GlobalTheory_T_expansionModIdealPow_boxProduct_eq_boxProduct
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_0b.hex_09.Thm_GlobalTheory_UnifPowAdm_IsComb_trans
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_5c.hex_8c.Thm_P2M_GlobalTheory_ProdUnif_fam_B_pr_ca655378c499
import Theorems.hex_10.hex_cc.Thm_P2M_GlobalTheory_RigidSections_fam_B_pr_7896a362c913
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_ab.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_DVR_comp_cP
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
open GlobalTheory GlobalTheory.ProdUnifExists
open GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ D : DegData R I}
  {A₁ A₂ A : PolAV (Sp (FractionRing R))} {G₁ G₂ : Over (Sp R)}
  [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂]
  {p₁ : D.toPre.P.A ⟶ D₁.toPre.P.A} {p₂ : D.toPre.P.A ⟶ D₂.toPre.P.A} {q₁ : D.toPre.X →+ D₁.toPre.X}
  {q₂ : D.toPre.X →+ D₂.toPre.X} {a₁ : A.A ⟶ A₁.A} {a₂ : A.A ⟶ A₂.A}
set_option maxHeartbeats 1600000
namespace GlobalTheory.ProdUnifExists
theorem _root_.solution (hD : IsSumDeg D.toPre D₁.toPre D₂.toPre p₁ p₂ q₁ q₂)
    {U₁ : UnifPre I D₁ A₁ G₁} {U₂ : UnifPre I D₂ A₂ G₂} {U : UnifPre I D A (G₁ ⊗ G₂)}
    {wM : LB.Iso D.toPre.P.L (extLB D₁.toPre.P.L D₂.toPre.P.L p₁.left p₂.left)} (hwM : wM.IsGen)
    {wL : LB.Iso U.LG.L (extLB U₁.LG.L U₂.LG.L (fst G₁ G₂).left (snd G₁ G₂).left)} (hwL : wL.IsGen)
    (hU : IsProdUnif U₁ U₂ U p₁ p₂ q₁ q₂ a₁ a₂)
    (ht : ∀ e x, IsBoxGen (Y := (thickObj R I e (G₁ ⊗ G₂)).left) (Y₁ := (thickObj R I e G₁).left)
        (Y₂ := (thickObj R I e G₂).left) wM ((Over.pullback (thick R I e)).map (fst G₁ G₂)).left
        ((Over.pullback (thick R I e)).map (snd G₁ G₂)).left ((U.gt e).t x) ((U₁.gt e).t (q₁ x)) ((U₂.gt e).t (q₂ x)))
    (Q : ∀ e, BoxSq (T := (thickObj R I e (G₁ ⊗ G₂)).left) (T₁ := (thickObj R I e G₁).left)
        (T₂ := (thickObj R I e G₂).left) wM wL (U.w e) (U₁.w e) (U₂.w e) ((Over.pullback (thick R I e)).map (fst G₁ G₂)).left
        ((Over.pullback (thick R I e)).map (snd G₁ G₂)).left) {k : ℕ} {s : U.SecK k} {s₁ : U₁.SecK k} {s₂ : U₂.SecK k}
    (hs : IsBoxSec (Y := pullback (G₁ ⊗ G₂).hom (jK R)) (Y₁ := pullback G₁.hom (jK R)) (Y₂ := pullback G₂.hom (jK R))
      wL ((Over.pullback (jK R)).map (fst G₁ G₂)).left ((Over.pullback (jK R)).map (snd G₁ G₂)).left s s₁ s₂)
    {E : Fam D.toPre (FractionRing R) k} {E₁ : Fam D₁.toPre (FractionRing R) k} {E₂ : Fam D₂.toPre (FractionRing R) k}
    (hE : IsBoxFam₂ p₁ p₂ q₁ q₂ wM (FractionRing R) k E E₁ E₂) (H₁ : U₁.Expands k s₁ E₁) (H₂ : U₂.Expands k s₂ E₂) :
    U.Expands k s E := by
  obtain ⟨r₁, hr₁, σ₁, f₁, a₁, b₁, c₁⟩ := H₁
  obtain ⟨r₂, hr₂, σ₂, f₂, a₂, b₂, c₂⟩ := H₂
  have := hD.hom₁
  have := hD.hom₂
  obtain ⟨σ, hσ⟩ := exists_boxSec (φ := fun _ : Fin 1 => 𝟙 (G₁ ⊗ G₂).left) (h₁ := (fst G₁ G₂).left)
    (h₂ := (snd G₁ G₂).left) wL hwL U₁.LG.isLB U₂.LG.isLB U.LG.isLB
    (fun _ => (Category.id_comp _).trans (Category.comp_id _).symm)
    (fun _ => (Category.id_comp _).trans (Category.comp_id _).symm) σ₁ σ₂
  choose f hf using fun α => exists_boxSec wM hwM D₁.toPre.P.isLB D₂.toPre.P.isLB D.toPre.P.isLB
    (famφB_pr hD.c_pr₁ α) (famφB_pr hD.c_pr₂ α) (f₁ (q₁ α)) (f₂ (q₂ α))
  refine ⟨r₁ * r₂, mul_ne_zero hr₁ hr₂, σ, f, ?_, fun α => ?_, fun e => ?_⟩
  · refine secScal_box U.LG.isLB U₁.LG.isLB U₂.LG.isLB (fun _ => Category.comp_id _)
      (pullback.lift_fst _ _ _).symm (pullback.lift_fst _ _ _).symm hs hσ ?_ ?_ a₁ a₂
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ jK R) (Over.w ((Over.pullback (jK R)).map (fst G₁ G₂))))
    · exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ jK R) (Over.w ((Over.pullback (jK R)).map (snd G₁ G₂))))
  · refine secScal_box D.toPre.P.isLB D₁.toPre.P.isLB D₂.toPre.P.isLB (fun a => ?_)
      (congrArg (fun m => m.left) (whiskerLeft_snd (TF (R := R) (FractionRing R)) p₁).symm)
      (congrArg (fun m => m.left) (whiskerLeft_snd (TF (R := R) (FractionRing R)) p₂).symm) (hE α) (hf α)
      (Over.w _) (Over.w _) (b₁ _) (b₂ _)
    fin_cases a
    · exact Category.comp_id _
    · refine congrArg (fun m : DegPre.BF D.toPre (FractionRing R) ⟶ D.toPre.P.A => m.left)
        (?_ : DegPre.prB D.toPre (FractionRing R) ≫ (𝟙 _ * cP D.toPre _ α) =
          DegPre.prB D.toPre (FractionRing R) * cP D.toPre _ α)
      rw [MonObj.comp_mul, Category.comp_id, comp_cP]
    · exact congrArg (fun m => m.left) (comp_cP D.toPre (DegPre.prB D.toPre (FractionRing R)) α)
    · exact congrArg (fun m : DegPre.BF D.toPre (FractionRing R) ⟶ D.toPre.P.A => m.left)
        (MonObj.comp_one (M := D.toPre.P.A) (DegPre.prB D.toPre (FractionRing R)))
  · exact GlobalTheory.T.expansionModIdealPow_boxProduct_eq_boxProduct R I D₁ A₁ G₁ U₁ D₂ A₂ G₂ U₂ D p₁ p₂ q₁ q₂ A U hD.xsum wM wL e k
      (congrArg (fun z => z.left) (pG_pr (hU.q_pr₁ e))) (congrArg (fun z => z.left) (pG_pr (hU.q_pr₂ e))) (ht e) (Q e)
      σ σ₁ σ₂ f f₁ f₂ hσ hf (c₁ e) (c₂ e)
end GlobalTheory.ProdUnifExists
