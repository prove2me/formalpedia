-- Prove2me | Definitions.hex_1a.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankLineHyperplane
-- name    : Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FinrankLineHyperplane
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T00:13:17.369322+00:00
-- url     : https://prove2.me/theorems/1abeea7e-2ea9-5fa0-aa7d-394d27caba52
-- title:
--   Finrank Line Hyperplane
-- statement:
--   Definitions and structural lemmas for Finrank Line Hyperplane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/FinrankLineHyperplane.lean

import Mathlib
import Definitions.hex_af.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsUnitNatCastOfLeGenO
import Definitions.hex_9d.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsDiagAtOfFlagAt
import Definitions.hex_b6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasLatFlagsOfAllSteps
import Definitions.hex_d3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsLBLatLBAndTrAdd
import Definitions.hex_b7.hex_44.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLatChartTop
import Definitions.hex_fc.hex_81.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FinrankSpanImageOfIsCompl
import Definitions.hex_88.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsFormEqOneAddMul
import Definitions.hex_96.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimFlags
import Definitions.hex_61.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemBigCellIffCellDiscNeZero
import Definitions.hex_74.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenBigCell
import Definitions.hex_3f.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedFrameBigCell
import Definitions.hex_9e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LineHyperplaneCut
import Definitions.hex_47.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SpanRTensorRangeTensorAction
import Definitions.hex_10.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TmulEqZeroOfMemSmulTop
import Definitions.hex_0c.hex_46.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BaseChangeAdjoint
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_49.hex_9a.Thm_GlobalTheory_EigenLine_line_hyperplane_cut
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_39.hex_16.Thm_GlobalTheory_HTLat_AdaptedFrame_finrank_step
import Theorems.hex_10.hex_94.Thm_GlobalTheory_HTLat_OmegaRank_Corr_comp
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_4f.hex_48.Thm_GlobalTheory_KeyFam_LamIs_comp
import Theorems.hex_d0.hex_ee.Thm_GlobalTheory_KeyFam_SameLam_IsProd_comp
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_50.hex_71.Thm_GlobalTheory_LineSummand_sum1_bar_line
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_aa.hex_62.Thm_GlobalTheory_LocM_At_finrank_eigBar
import Theorems.hex_49.hex_34.Thm_GlobalTheory_LocM_Bdy_IsReading_cls
import Theorems.hex_68.hex_8b.Thm_GlobalTheory_LocM_Bdy_cls_eq_iff
import Theorems.hex_9d.hex_79.Thm_GlobalTheory_LocM_Curve_degGr_eq
import Theorems.hex_b9.hex_c7.Thm_GlobalTheory_LocM_FlagFam_lat_full
import Theorems.hex_45.hex_63.Thm_GlobalTheory_LocM_LatChart_existsUnique_isTr
import Theorems.hex_b7.hex_9c.Thm_GlobalTheory_LocM_LatChart_isTr_tr
import Theorems.hex_8c.hex_12.Thm_GlobalTheory_LocM_LatCover_hasLatFlags_of_allSteps
import Theorems.hex_a8.hex_aa.Thm_GlobalTheory_LocM_LatGr_isLB_latLB_and_tr_add
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_0b.hex_da.Thm_GlobalTheory_LocM_StepFrame_Adapted_step
import Theorems.hex_06.hex_2e.Thm_GlobalTheory_LocM_blowUp_spec
import Theorems.hex_78.hex_4f.Thm_GlobalTheory_LocM_nonempty_sum1
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_f3.hex_ce.Thm_GlobalTheory_ProjBlowup_Proportional_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_c2.hex_89.Thm_GlobalTheory_RedEig_exists_eigBar_eq_range
import Theorems.hex_74.hex_3b.Thm_GlobalTheory_RedForm_psiBar_props
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e9.hex_95.Thm_GlobalTheory_ShFam_Descent_BM_comp
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_d2.hex_84.Thm_GlobalTheory_SiegelPointUnique_TriplePB_comp
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_66.hex_3a.Thm_GlobalTheory_VB_IsCohSub_comp
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_32.hex_fb.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_tr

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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts GlobalTheory.ShFam
open GlobalTheory.EigenSplit GlobalTheory.FlagPts GlobalTheory.TotalFrame
open GlobalTheory.CechPic (cls)
namespace GlobalTheory.LocM
section Free
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  {Z B : Mdl Y i₀} {L : Lat B} (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) (hL : HasLatFlags Z L)
include hp hW hL
theorem HasLatFlags.isTr_tr (q q' : LatChart Z L) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) :
    q.IsTr q' e (q.tr q' e).val :=
  LatChart.isTr_tr (LatChart.existsUnique_isTr E H Dw Xo p W hp hW Y i₀ Z B L hL.1 q q' e).exists
theorem HasLatFlags.isLB (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) : (latLB Z L e).IsLB :=
  (LatGr.isLB_latLB_and_tr_add E H Dw Xo p W hp hW Y i₀ Z B L hL fun q q' e => ⟨_, hL.isTr_tr hp hW q q' e⟩).1 e
def HasLatFlags.latCls : (∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) →+ CechPic.Pic Z.X :=
  AddMonoidHom.mk' (fun e => cls _ (hL.isLB hp hW e)) fun e e' => by
    have h := CechPic.isLB_tens (hL.isLB hp hW e) (hL.isLB hp hW e')
    refine (CechPic.cls_eq_iff _ h).2 (CechPic.iso_of_chart h ⟨fun c => (c, c), fun _ _ h => ⟨h, h⟩, fun y c c' hc hc' => ?_⟩)
    refine .trans ?_ (CechPic.gm_tens (latLB Z L e) (latLB Z L e') (𝟙 _) y (c, c) (c', c') ⟨hc, hc⟩ ⟨hc', hc'⟩).symm
    exact (congrArg _ ((LatGr.isLB_latLB_and_tr_add E H Dw Xo p W hp hW Y i₀ Z B L hL
      fun q q' e => ⟨_, hL.isTr_tr hp hW q q' e⟩).2 c c' e e')).trans (map_mul _ _ _)
def HasLatFlags.degHom {k : Type} [Field k] (c : Curve k Z.X) : (∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) →+ ℤ :=
  c.degPic.comp (hL.latCls hp hW)
theorem HasLatFlags.degHom_apply {k : Type} [Field k] (c : Curve k Z.X) (e : ∀ σ : E →+* ℂ, Fin (Dw.mult σ) → ℤ) :
    hL.degHom hp hW c e = c.degLat L e := rfl
omit hL in

theorem IsFlagCl.hasLatFlags {Z' : Mdl Y i₀} {L : Lat Z} (h : IsFlagCl Z (allSteps L) Z') (hty : ∀ σ, Z.ty σ = ∅) :
    HasLatFlags Z' L :=
  LatCover.hasLatFlags_of_allSteps E H Dw Xo p W hp hW Y i₀ Z' Z L
    (fun σ => by rw [h.2.1, hty, stepTy_allSteps, Finset.empty_union]) h.2.2.2.1
end Free
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ} (ct : At S κ p)
def crhTrue : CrHSt ct (flgTrue ct) := crhOf ct (IsHTLatOf (htmTrue ct)) (HTm.htFam ct)
namespace HTm
abbrev flagMdl (Z : ct.Mdl) : ct.Mdl := ct.flagCl Z (htFam ct Z).1
abbrev htLat (Z : ct.Mdl) : Lat Z := FlagFam.lat (htFam ct Z)
variable {ct} {Z : ct.Mdl} {n : ℕ}
theorem IsHTBlowup.ty_eq (H : IsHTBlowup ct Z (ct.Xn n)) (σ : D.host.E →+* ℂ) : Z.ty σ = ∅ := by
  obtain ⟨h, H'⟩ := (isHTBlowup_iff ct).1 H
  have e : Z.ty = (ct.Xn n).ty := by
    rw [H'.2.2]
    by_cases h' : ∃ Z', IsNBlow (ct.Xn n) (htIdl ct h) Z'
    · exact (blowUp_spec h').2.1
    · exact congrArg (·.ty) (dif_neg h' : blowUp (ct.Xn n) (htIdl ct h) = ct.Xn n)
  rw [e]
  exact ct.B.ty (some n) σ
theorem htFam_spec (h : ∃ L : Lat Z, IsHTLatOf (htmTrue ct) Z L) :
    IsHTLatOf (htmTrue ct) Z (htLat ct Z) ∧ (htFam ct Z).1 = allSteps (htLat ct Z) := by
  have e : htFam ct Z = FlagFam.full h.choose (.inr h.choose_spec) := dif_pos h
  rw [htLat, e, FlagFam.lat_full]
  exact ⟨h.choose_spec, rfl⟩
theorem hasLatFlags (h : ∃ L : Lat Z, IsHTLatOf (htmTrue ct) Z L) : HasLatFlags (flagMdl ct Z) (htLat ct Z) := by
  obtain ⟨n, H⟩ := (isHTLatOf_iff.1 h.choose_spec).1
  have h₁ : IsFlagCl Z (htFam ct Z).1 (flagMdl ct Z) := isFlagCl_flgTrue ct Z (htFam ct Z)
  exact IsFlagCl.hasLatFlags ct.hp ct.hW ((htFam_spec h).2 ▸ h₁) H.ty_eq
variable (ct Z) in

def wtLB (l : PsiT D → ℕ → ℤ) : LB (flagMdl ct Z).X := latLB (flagMdl ct Z) (htLat ct Z) (ct.expo l)
theorem degOf_wtLB {k : Type} [Field k] (c : Curve k (flagMdl ct Z).X) (l : PsiT D → ℕ → ℤ) :
    c.degOf (wtLB ct Z l) = c.degLat (htLat ct Z) (ct.expo l) := by rw [wtLB, Curve.degLat]
theorem degGr_eq (c : Curve ct.Fbar (flagMdl ct Z).X) (τ : PsiT D) (i : ℕ) :
    (crhTrue ct).degGr (Z := Z) c τ i = c.degLat (htLat ct Z) (-ct.expo (At.indWt τ i)) := rfl
end HTm
namespace At
theorem finrank_line_hyperplane (l : ct.Sum1) (τ : PsiT D) :
    Module.finrank ct.kbar (l.bar.submoduleOf (ct.eigBar τ)) = 1 ∧
      Module.finrank ct.kbar ((ct.psiBar.orthogonal l.bar).submoduleOf (ct.eigBar τ)) + 1 = N := by
  have k (P : Submodule ct.kbar ct.LaBar) :
      Module.finrank ct.kbar (P.submoduleOf (ct.eigBar τ)) = Module.finrank ct.kbar ↥(P ⊓ ct.eigBar τ) := by
    rw [← Submodule.finrank_map_subtype_eq, Submodule.submoduleOf, Submodule.map_comap_subtype, inf_comm]
  rw [k, k]
  refine And.imp_right (fun h => Eq.trans h (finrank_eigBar D A N j S κ p ct τ)) ?_
  obtain ⟨ε, hε0, hεe, hE⟩ := RedEig.exists_eigBar_eq_range D A N j S κ p ct τ
  obtain ⟨M', n₀, hc, hM, hM', hsp, hinj⟩ := LineSummand.sum1_bar_line D A N j S κ p ct l
  obtain ⟨hbb, hadj, hnd⟩ := RedForm.psiBar_props D A N j S κ p ct
  rw [hE]
  exact @EigenLine.line_hyperplane_cut ct.kbar _ (𝓞 D.host.E) _ ct.LaBar _ _ inferInstance
    (baseChangeAction ct.kbar (Module.toModuleEnd ℤ S.Dw.La : 𝓞 D.host.E →+* Module.End ℤ S.Dw.La))
    (A.H.bar : 𝓞 D.host.E →+* 𝓞 D.host.E) ct.psiBar (ct.ρ₀.comp (embV κ.c ct.W (embOf D τ))) ε l.bar M' n₀
    hbb hadj hnd hεe hε0 hc hM hM' hsp hinj
end At
example (Z : ct.Mdl) : Nonempty ((crhTrue ct).YsP Z) ∧ Nonempty ((crhTrue ct).CrvS Z) ∧ Nonempty (crhTrue ct).FlP ∧
    Nonempty (crhTrue ct).Sum1 :=
  ⟨ct.nonempty_spPt _, ct.nonempty_curve _, inferInstanceAs (Nonempty ct.FlP), nonempty_sum1 D A N j S κ p ct⟩
example : HasLatFlags ct.YY (Lat.top ct.Xm) :=
  IsFlagCl.hasLatFlags ct.hp ct.hW (ct.flagCl_allSteps ▸ isFlagCl_flgTrue ct ct.Xm (flgTrue ct).allFlags) (ct.B.ty none)
example : Nonempty (LatChart ct.YY (Lat.top ct.Xm)) :=
  have ⟨x⟩ := ct.nonempty_spPt ct.YY
  have ⟨q, _⟩ := (IsFlagCl.hasLatFlags ct.hp ct.hW
    (ct.flagCl_allSteps ▸ isFlagCl_flgTrue ct ct.Xm (flgTrue ct).allFlags) (ct.B.ty none)).2 (x.1 (Classical.arbitrary _))
  ⟨q⟩
example (Z : ct.Mdl) (h : ∃ L : Lat Z, IsHTLatOf (htmTrue ct) Z L) (c : Curve ct.Fbar (HTm.flagMdl ct Z).X) (τ : PsiT D)
    (i : ℕ) : c.degOf (HTm.wtLB ct Z (At.indWt τ i)) = -(crhTrue ct).degGr (Z := Z) c τ i := by
  rw [HTm.degOf_wtLB, HTm.degGr_eq, ← (HTm.hasLatFlags h).degHom_apply ct.hp ct.hW c,
    ← (HTm.hasLatFlags h).degHom_apply ct.hp ct.hW c, map_neg, neg_neg]
example (h : j = 0) (l : ct.Sum1) (F : ct.FlP) (τ : PsiT D) : F ∉ ct.locus l := fun hF => by
  have h₁ := Submodule.finrank_mono (show _ ≤ F.step τ j from (hF τ).1)
  have h₂ := h₁.trans_eq (finrank_step F τ j)
  rw [(ct.finrank_line_hyperplane l τ).1] at h₂
  omega
end GlobalTheory.LocM


