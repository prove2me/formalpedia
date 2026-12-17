-- Prove2me | solution 1 for GlobalTheory.ArchLim.CurvFam.exists_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:23.24058+00:00
-- url     : https://prove2.me/submissions/b69f1262-87d9-44e9-91bd-d57d3f803fa9

import Mathlib
import Definitions.hex_51.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondChernDensity
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_5a.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsProperToroidalModelStructureMap
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Definitions.hex_c5.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlag
import Definitions.hex_10.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegrableOnSourceIffOfDensity
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsContinuousOnFrameDirectionsInverse
import Definitions.hex_d5.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAffineEigenframeNearPoint
import Definitions.hex_fe.hex_e2.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_MaMeasureA
import Definitions.hex_31.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundarySettingOfPositivePotential
import Theorems.hex_81.hex_0e.Thm_GlobalTheory_ArchLim_CurvFam_exists_alg_frame
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_ec.hex_07.Thm_GlobalTheory_AlgChart_differentiableAt_ev
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_f3.hex_57.Thm_GlobalTheory_CurveDens_IsDens_congr
import Theorems.hex_a5.hex_d8.Thm_GlobalTheory_CxPts_isOpen_ptsIn
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_98.hex_9b.Thm_GlobalTheory_FamRep_IsTM_congr
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a9.hex_1d.Thm_GlobalTheory_GeneratorFunctor_Pt_congr
import Theorems.hex_5e.hex_a3.Thm_GlobalTheory_GeneratorLaw_Rep_congr
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_62.hex_6b.Thm_GlobalTheory_HolLieFrame_differentiableAt_ev
import Theorems.hex_98.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_FockOrthogonalDecomposition_KfinTied_some
import Theorems.hex_0c.hex_1b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LevelPairAction_LevAct_congr
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_92.hex_eb.Thm_GlobalTheory_LevCover_ClopenCond_congr
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_12.hex_c0.Thm_GlobalTheory_MixDens_IsDens_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_a5.hex_aa.Thm_GlobalTheory_RelExp_HolAt_congr
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_14.hex_04.Thm_GlobalTheory_ShFam_HolFrames_holTan_dualMap
import Theorems.hex_3b.hex_ab.Thm_GlobalTheory_ShFam_Hor_Mark_HolAt_congr
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_11.hex_ca.Thm_GlobalTheory_ThetaCompare_Reg_congr
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_a7.hex_ad.Thm_GlobalTheory_TwistZero_Triv_congr
import Theorems.hex_21.hex_88.Thm_GlobalTheory_UT_CoefField_HE_congr
import Theorems.hex_92.hex_2d.Thm_GlobalTheory_UT_CoefVal_HV_congr
import Theorems.hex_d8.hex_30.Thm_GlobalTheory_UT_SymFrame_GRep_congr
import Theorems.hex_71.hex_08.Thm_GlobalTheory_UU_BoxSec_Rep_congr
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_10.hex_32.Thm_GlobalTheory_ZH_TwSec_Cob_congr
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_e1.hex_c9.Thm_ReciprocityTheory_ChartRestriction_G_I2_dim
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_18.hex_1d.Thm_ReciprocityTheory_PGsh_L2_h3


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
open GlobalTheory GlobalTheory.ArchLim GlobalTheory.ArchLim.CurvFam
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.ShFam.Hor
open ReciprocityTheory.ChartRestriction.G.PullbackSections Filter
open scoped Matrix CategoryTheory.Obj Topology
attribute [local instance] Over.cartesianMonoidalCategory
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E}
variable {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
  {Z : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Model Xo c β} {σ : c.F →+* ℂ}
namespace GlobalTheory.ArchLim.CurvFam
theorem _root_.solution [SmoothOfRelativeDimension Dw.dim (genStr Z)] (y₀ : CxPts (genStr Z) σ) :
    ∃ (W : Set (CxPts (genStr Z) σ)) (g : ∀ y : CxPts (genStr Z) σ, EigFrame Z σ (y.1 ≫ genι Z)), IsOpen W ∧ y₀ ∈ W ∧
      (∀ (V : Type) [NormedAddCommGroup V] [NormedSpace ℂ V] (B : Set V) (y : V → CxPts (genStr Z) σ), IsOpen B →
        IsHolTo B (fun b => (y b).1) → Set.MapsTo y B W → HolFam B fun b => ⟨y b, g (y b)⟩) ∧
      ∀ G : EigMet Z σ, G.SmoothOn (manifold Z σ) Set.univ → ∀ τ k k',
        (manifold Z σ).SmoothOn W (fun y => (G.gram y (g y) τ k k').re) ∧
        (manifold Z σ).SmoothOn W (fun y => (G.gram y (g y) τ k k').im) := by
  classical
  obtain ⟨U, φ, F, hφ, hy₀, hfr⟩ := exists_alg_frame y₀
  choose fr hfr using hfr
  have hne : ∀ y : CxPts (genStr Z) σ, Nonempty (EigFrame Z σ (y.1 ≫ genι Z)) := fun y =>
    have ⟨_, _, _, _, h, h'⟩ := exists_alg_frame y
    ⟨(h' y h).choose⟩
  let g : ∀ y : CxPts (genStr Z) σ, EigFrame Z σ (y.1 ≫ genι Z) := fun y =>
    if h : y ∈ ptsIn (genStr Z) σ U.1 then fr y h else (hne y).some
  have hg : ∀ y (h : y ∈ ptsIn (genStr Z) σ U.1), F.IsMap (evHom h) (g y) := fun y h => by
    rw [show g y = fr y h from dif_pos h]; exact hfr y h
  refine ⟨_, g, isOpen_ptsIn U.1, hy₀, fun V _ _ B y hB hy hm => ⟨hy, fun ρ i => ?_⟩, fun G hG τ k k' => ?_⟩
  · let ev : V → (Γ(gen Z, U.1) →+* ℂ) := fun b =>
      if h : y b ∈ ptsIn (genStr Z) σ U.1 then evHom h else evHom hy₀
    have hev : ∀ b (h : y b ∈ ptsIn (genStr Z) σ U.1), ev b = evHom h := fun b h => dif_pos h
    have : IsOpenImmersion (LogKS.chart U) := IsAffineOpen.isOpenImmersion_fromSpec U.2
    have hd : ∀ r : Γ(gen Z, U.1), DifferentiableOn ℂ (fun b => ev b r) B := fun r b hb =>
      (HolLieFrame.differentiableAt_ev hy (LogKS.chart U) ev
        (fun b' hb' => by rw [hev b' (hm hb')]; exact (spMap_evHom (hm hb')).symm) hb r).differentiableWithinAt
    exact HolFrames.holTan_dualMap hB (F.v ρ i) (fun b hb => evHom (hm hb))
      (fun r => ⟨fun b => ev b r, hd r, fun b hb => (RingHom.congr_fun (hev b (hm hb)) r).symm⟩)
      (fun b hb => hg _ (hm hb) ρ i)
  · obtain ⟨q, h1, h2, h3⟩ := hG U φ F τ k k' hφ
    rw [Set.univ_inter] at h1 h2
    exact ⟨fun j => (h1 j).congr fun v hv => congrArg Complex.re (h3 _ trivial hv.2 _ (hg _ hv.2)),
      fun j => (h2 j).congr fun v hv => congrArg Complex.im (h3 _ trivial hv.2 _ (hg _ hv.2))⟩
end GlobalTheory.ArchLim.CurvFam
