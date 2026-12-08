-- Prove2me | solution 1 for GlobalTheory.TrueCx.TorHolo.exists_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-08T02:38:21.85155+00:00
-- url     : https://prove2.me/submissions/c80b21bb-061f-4814-b201-d8bcd642328e

import Mathlib
import Definitions.hex_cf.hex_91.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LinearIndependentVecC
import Definitions.hex_c1.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsFramesOfHolPeriods
import Definitions.hex_f7.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenAndFderivMoebI
import Definitions.hex_e7.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearEquivLift
import Definitions.hex_66.hex_1f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_HolPair
import Definitions.hex_13.hex_17.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_ConjugateConjugate
import Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsHolToOfOpenImmersion
import Theorems.hex_0a.hex_21.Thm_GlobalTheory_TrueCx_TorHolo_isHolTo_of_openImmersion
import Theorems.hex_6d.hex_95.Thm_GlobalTheory_TrueCx_TorHolo_snd_eq_of_comp_j
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_34.hex_56.Thm_GlobalTheory_AdicColimit_IsAdicColimit_hom_ext
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_5a.hex_ee.Thm_GlobalTheory_CoverGlue_hom_ext
import Theorems.hex_89.hex_37.Thm_GlobalTheory_FlatLine_ConstSec_ext
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_50.hex_39.Thm_GlobalTheory_FrameSign_im_neg_of_isPeriod
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_aa.hex_01.Thm_GlobalTheory_FunDescent_hom_ext
import Theorems.hex_38.hex_0f.Thm_GlobalTheory_GenScheme_hom_ext
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_09.hex_e4.Thm_GlobalTheory_HolChartLift_exists_frames_of_holPeriods
import Theorems.hex_94.hex_04.Thm_GlobalTheory_HolChart_isHolTo_congr
import Theorems.hex_d0.hex_29.Thm_GlobalTheory_HolFibre_isHolTo_comp
import Theorems.hex_e4.hex_62.Thm_GlobalTheory_HolPeriods_isHolTo_comp
import Theorems.hex_12.hex_68.Thm_GlobalTheory_HolPeriods_isHolTo_congr
import Theorems.hex_aa.hex_69.Thm_GlobalTheory_HolTorsion_isHolTo_comp
import Theorems.hex_f2.hex_f1.Thm_GlobalTheory_HolTorsion_isHolTo_congr
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_56.hex_53.Thm_GlobalTheory_KernelYoneda_hom_ext
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_ce.hex_6f.Thm_GlobalTheory_LocLift_isHolTo_comp
import Theorems.hex_cd.hex_81.Thm_GlobalTheory_LocLift_isHolTo_congr
import Theorems.hex_1e.hex_08.Thm_GlobalTheory_LocLift_isHolTo_mono
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_6d.hex_a3.Thm_GlobalTheory_MatchCoord_MeetsOpens_hom_ext
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_ab.hex_86.Thm_GlobalTheory_PointOfFrames_rmul_mem_dom
import Theorems.hex_9e.hex_ec.Thm_GlobalTheory_PointUnif_isHolTo_comp
import Theorems.hex_3b.hex_89.Thm_GlobalTheory_PointwiseRegular_hom_ext
import Theorems.hex_dc.hex_ad.Thm_GlobalTheory_ProjPoint_hom_ext
import Theorems.hex_8c.hex_0f.Thm_GlobalTheory_ProperDiscontinuity_lact_one
import Theorems.hex_07.hex_d9.Thm_GlobalTheory_QuotientDescent_hom_ext
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_eb.hex_4c.Thm_GlobalTheory_RelExp_isHolTo_mono
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ef.hex_96.Thm_GlobalTheory_SS_ArcInf_IsChart_hom_ext
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_fd.hex_0a.Thm_GlobalTheory_Specialise_LocAt_hom_ext
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_1a.hex_2b.Thm_GlobalTheory_ZH_TestMap_ptC_snd
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_ce.hex_f3.Thm_GlobalTheory_ZJ_GenericInv_one_mem
import Theorems.hex_39.hex_d0.Thm_GlobalTheory_ZM_SFam_hom_ext
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_d3.hex_58.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FundSetPf_lact_one
import Theorems.hex_9a.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_KU_lact_one
import Theorems.hex_b2.hex_40.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_PairUnfoldPf_lact_one
import Theorems.hex_b1.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_FD_OrthogonalFrameDomain_rmul_mem_dom
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_1e.hex_be.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_isHolTo_comp
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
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
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix
open Formalism.DegreeFormula Formalism.MJ Formalism.UG Formalism.L2.Geo Formalism.L2.PjFree
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.PullbackSections
open GlobalTheory GlobalTheory.HodgeDomain GlobalTheory.LieMet GlobalTheory.CxPts GlobalTheory.TrueCx
open GlobalTheory.AllWt (Psi)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.TrueCx GlobalTheory.TrueCx.TorHolo
open GlobalTheory.TorsionHolomorphic ReciprocityTheory.ChartRestriction.G.AR.Up
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r j : ℕ} {Tau : Type}
  {W : Type} [NormedAddCommGroup W] [NormedSpace ℂ W] (X : Data E r) {B : Set W}
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l}
  (Y : Model Xo c (RingHom.id c.F)) {σ : c.F →+* ℂ} {U : Unf Xo c σ r}
namespace GlobalTheory.TrueCx.TorHolo
theorem _root_.solution (hU : IsUnf U) (hσ : GoodEmb c σ) (k : U.Comp) {n : ℕ} {B : Set (Fin n → ℂ)}
    {w : (Fin n → ℂ) → TorPts Y σ} (hw : IsHolTo B fun b => (w b).1) {b₀ : Fin n → ℂ} (hb₀ : b₀ ∈ B)
    (x₀ : (U.X k).dom) (h0 : w b₀ = torPt Y (U.un k x₀)) :
    ∃ (B₁ : Set (Fin n → ℂ)) (x : (Fin n → ℂ) → Frame (U.X k).Ψ r), IsOpen B₁ ∧ b₀ ∈ B₁ ∧ DifferentiableOn ℂ x B₁ ∧
      ∀ b ∈ B₁, ∃ h : x b ∈ (U.X k).dom, torPt Y (U.un k ⟨_, h⟩) = w b := by
  obtain ⟨hr, hty, -, hfib, -, g, e, F, ik, ψ, hef, hun⟩ := hU
  have hw' := isHolTo_comp hw (torPr Y σ)
  have hB' := (hw' Y.j.opensRange 0).1
  have hb' : b₀ ∈ {b ∈ B | ⊤ ≤ ((w b).1 ≫ torPr Y σ) ⁻¹ᵁ Y.j.opensRange} := by
    refine ⟨hb₀, fun s _ => ⟨ptC (U.un k x₀) s, ?_⟩⟩
    rw [h0, torPt_pr, Scheme.Hom.comp_apply]
  have : Nonempty (Sp ℂ ⟶ Xo.XF c) := ⟨ptC (U.un k x₀)⟩
  have hy : ∀ b ∈ {b ∈ B | ⊤ ≤ ((w b).1 ≫ torPr Y σ) ⁻¹ᵁ Y.j.opensRange}, ∃ y : Sp ℂ ⟶ Xo.XF c,
      y ≫ Y.j = (w b).1 ≫ torPr Y σ := fun b hb =>
    ⟨IsOpenImmersion.lift Y.j _ (by rintro _ ⟨s, rfl⟩; exact hb.2 (Set.mem_univ s)), IsOpenImmersion.lift_fac _ _ _⟩
  replace hw' := LocLift.isHolTo_mono hw' hB' fun b hb => hb.1
  generalize {b ∈ B | ⊤ ≤ ((w b).1 ≫ torPr Y σ) ⁻¹ᵁ Y.j.opensRange} = B' at hB' hb' hy hw'
  choose! y hy using hy
  have hyh : IsHolTo B' y := isHolTo_of_openImmersion Y.j (LocLift.isHolTo_congr hw' hy)
  have hpt : ∀ b ∈ B', ∀ z : Formalism.L2.Pj.FrPt Xo c (Formalism.L2.Pj.CAt σ), xC z = y b ≫ pullback.fst _ _ →
      torPt Y z = w b := fun b hb z hz => by
    have h1 : ptC z = y b :=
      pullback.hom_ext ((ptC_fst z).trans hz) ((ptC_snd z).trans (snd_eq_of_comp_j Y (hy b hb)).symm)
    exact Subtype.ext (pullback.hom_ext ((torPt_pr Y z).trans (h1 ▸ hy b hb)) ((torPt Y z).2.trans (w b).2.symm))
  obtain ⟨B₁, i, P, hB₁, hb₁, hs₁, hP, hyP⟩ := F.lift n B' (fun b => y b ≫ pullback.fst _ _) hB' (fun b hb => by
    rw [Category.assoc, pullback.condition, ← Category.assoc, snd_eq_of_comp_j Y (hy b hb), ← Spec.map_comp]
    rfl) (isHolTo_comp hyh _) b₀ hb'
  obtain ⟨P₁, hP₁, hP₁', hx₁, -⟩ := hun k x₀
  have h1 : y b₀ = ptC (U.un k x₀) := (cancel_mono Y.j).1 (by rw [hy b₀ hb', h0, torPt_pr])
  obtain rfl : ik k = i := F.disj _ _ _ _ hP₁' (hP.1 b₀ hb₁)
    (hx₁.symm.trans ((ptC_fst _).symm.trans (h1 ▸ (hyP b₀ hb₁).symm)))
  obtain ⟨B₂, x', hB₂, hb₂, hs₂, hx'd, hx'⟩ := HolChartLift.exists_frames_of_holPeriods c σ e _ (U.X k) (ψ k) hσ
    (F.sig _).1 (F.sig _).2 hr (hty k).1 (hty k).2 (hef k)
    (FrameSign.im_neg_of_isPeriod E H Dw l c σ g e _ r (U.X k) (ψ k) hσ hr (hty k).1 (hty k).2 (hef k)
      x₀.1 x₀.2 P₁ hP₁ hP₁') hB₁ P hP hb₁
  refine ⟨B₂, x', hB₂, hb₂, hx'd, fun b hb => ?_⟩
  obtain ⟨x, hx, hper, β, hβ, hxβ⟩ := hx' b hb
  have hd : x' b ∈ (U.X k).dom := hxβ ▸ OrthogonalFrameDomain.rmul_mem_dom _ hx hβ
  obtain ⟨t, ht⟩ := (hfib k k ⟨x, hx⟩ ⟨_, hd⟩).2 ⟨1, one_mem _, β, hβ, by rw [KU.lact_one]; exact congrArg _ hxβ⟩
  obtain ⟨P₀, hP₀, -, hux, -⟩ := hun k ⟨x, hx⟩
  obtain rfl : P₀ = P b := AddMonoidHom.ext fun a => funext fun i => (hP₀ a i).trans (hper a i).symm
  exact ⟨hd, hpt b (hs₁ (hs₂ hb)) _ (ht.1.trans (hux.trans (hyP b (hs₂ hb))))⟩
end GlobalTheory.TrueCx.TorHolo
