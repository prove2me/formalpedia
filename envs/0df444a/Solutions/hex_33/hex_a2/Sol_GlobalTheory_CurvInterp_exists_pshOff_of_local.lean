-- Prove2me | solution 1 for GlobalTheory.CurvInterp.exists_pshOff_of_local
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:22:29.283252+00:00
-- url     : https://prove2.me/submissions/f888ffbc-525c-4171-af74-a01397be3056

import Mathlib
import Definitions.hex_78.hex_67.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelGramPosSemidef
import Definitions.hex_08.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GoodReductionStatementHoldsStatement
import Definitions.hex_0f.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PoincareFormStatementStatement
import Definitions.hex_34.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InterpolationCurvatureBoundStatement
import Definitions.hex_d2.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightNormSqSmoothPosStatement
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPolydiscExistsAtStatement
import Definitions.hex_b7.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoundaryPotentialSmoothOffDivisorStatement
import Definitions.hex_ea.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagComponentProjectionSmoothStatement
import Definitions.hex_39.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SncComponentsLocalSncStatement
import Definitions.hex_a4.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSncPullbackSmoothStatement
import Definitions.hex_5d.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorNormPullbackComponentStatement
import Definitions.hex_d0.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPotentialSmooth
import Definitions.hex_02.hex_68.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MulPowLeRpow
import Definitions.hex_cd.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FlagRootDivisorRelation
import Definitions.hex_3a.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LetterConjugation
import Definitions.hex_20.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorBoundaryPotentialsExistStatement
import Definitions.hex_7b.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionDifferenceStatement
import Definitions.hex_e5.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneFormBoundConnectionTransferStatement
import Definitions.hex_0e.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToroidalModelChartFlagStatement
import Definitions.hex_95.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalConjOfNotGoodStatement
import Definitions.hex_b3.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RootGeneratorsGenerateAdaptedStatement
import Definitions.hex_4e.hex_52.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DivisorGeneratesChartEstimateStatement
import Definitions.hex_48.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HodgeLocalOfGoodEmbeddingStatement
import Definitions.hex_6f.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BlockModelPosFrameBoundStatement
import Definitions.hex_30.hex_f8.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PshShiftA
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_8e.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TruncatedPlurisubharmonicCorrection
import Theorems.hex_d8.hex_c0.Thm_GlobalTheory_CurvInterp_isCompatChart_chart
import Theorems.hex_d6.hex_b6.Thm_GlobalTheory_CurvInterp_contDiffAt_two_compat
import Theorems.hex_10.hex_86.Thm_GlobalTheory_CurvInterp_levi_chart_eq
import Theorems.hex_24.hex_60.Thm_Formalism_L2_Col_IntAt_add
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_72.hex_44.Thm_GlobalTheory_AdelicU_IsModerate_add
import Theorems.hex_29.hex_10.Thm_GlobalTheory_AdelicU_ModerateGrowth_add
import Theorems.hex_0d.hex_20.Thm_GlobalTheory_AffineThickening_IsCoboundary_add
import Theorems.hex_3e.hex_47.Thm_GlobalTheory_AffineThickening_Lifts_add
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_AmpleBasis_Extends_add
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_42.hex_82.Thm_GlobalTheory_EndOnTorsion_IsLocus_add
import Theorems.hex_5a.hex_05.Thm_GlobalTheory_Ex_Arch_Dict_IsPt_add
import Theorems.hex_c1.hex_21.Thm_GlobalTheory_FibreFlat_FlatOver_source
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_c6.hex_6e.Thm_GlobalTheory_GeomPointSections_PullRel_add
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_07.hex_ad.Thm_GlobalTheory_HasQExpansion_add
import Theorems.hex_25.hex_19.Thm_GlobalTheory_IndefiniteRowSideFullHecke_CovariantSecondFundamentalForm_SameJet_add
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_5d.Thm_GlobalTheory_IsPshC2On_add
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_67.hex_52.Thm_GlobalTheory_KS_IsCob_add
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_99.hex_9c.Thm_GlobalTheory_LogDR_IsNabla_add
import Theorems.hex_37.hex_05.Thm_GlobalTheory_MatchTerm_Cl_add
import Theorems.hex_8b.hex_91.Thm_GlobalTheory_MultiHilbert_EventuallyPoly_add
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_97.hex_31.Thm_GlobalTheory_ProjVar_Var_nef_add
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_39.hex_7d.Thm_GlobalTheory_SecRingIso_FnCorresp_add
import Theorems.hex_02.hex_1d.Thm_GlobalTheory_SecRingIso_IsQuot_add
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_12.hex_17.Thm_GlobalTheory_ThetaFn_IsFnT_add
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_84.hex_5b.Thm_GlobalTheory_UU_IsWt_add
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_3a.hex_52.Thm_GlobalTheory_UnivBasisMove_Rel_add
import Theorems.hex_da.hex_85.Thm_GlobalTheory_VolBasic_Eff_add
import Theorems.hex_88.hex_7d.Thm_GlobalTheory_VolPoly_IsSec_add
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_f5.hex_ff.Thm_GlobalTheory_ZH_PowSec_Reg_add
import Theorems.hex_09.hex_37.Thm_GlobalTheory_ZH_SecValue_ValM_add
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_63.hex_60.Thm_GlobalTheory_ZH_TwSec_IsProd_add
import Theorems.hex_9e.hex_d9.Thm_ReciprocityTheory_AnForm_M_PLAux_isCompatChart_chart
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_04.hex_77.Thm_ReciprocityTheory_AnForm_levi_add_smul
import Theorems.hex_c4.hex_c1.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_add
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_86.hex_db.Thm_ReciprocityTheory_PGsh_Up_MulStable_add


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix ReciprocityTheory.AnForm ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.R.FinalTheorems GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Hor GlobalTheory.CurvInterp
open scoped ComplexOrder
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CurvInterp
open Filter Topology
open scoped ContDiff
open GlobalTheory.IndefiniteRowSideFullHecke.ModelDdcForms
variable {e : ℕ} {X : Type} [TopologicalSpace X] {A : FinHolAtlas e X}
namespace GlobalTheory.CurvInterp
theorem _root_.solution [CompactSpace X] {Z : Set X} (hZ : IsClosed Z) {r : X → ℝ} {b : LocPot X} {p : X → ℝ}
    (hP : IsPoin A Z r b p) {ι : Type} (Θ : ι → LocPot X) (g : ι → X → ℝ) (ν : ι → ℝ) (hν : ∀ i, 0 ≤ ν i)
    (hΘ : ∀ i, IsPotential A (Θ i)) (hg : ∀ i, A.Smooth (g i))
    (hloc : ∀ x₀, ∃ (ψ : OpenPartialHomeomorph X (Fin e → ℂ)) (N : Set X) (C : ℝ), IsCompatChart A ψ ∧ IsOpen N ∧ x₀ ∈ N ∧
      N ⊆ ψ.source ∧ ∀ i, ∀ x ∈ N, x ∉ Z → ∀ w, -(C * ν i) * levi ((b + LocPot.ofFun p).φ x ∘ ψ.symm) (ψ x) w ≤
        levi ((Θ i + LocPot.ofFun (g i)).φ x ∘ ψ.symm) (ψ x) w) :
    ∃ C : ℝ, ∀ C' : ℝ, C ≤ C' → ∀ i, PshOff A Z (Θ i + LocPot.ofFun (g i) + (b + LocPot.ofFun p).rsmul (C' * ν i)) := by
  choose ψ N C hψ hN hx hs hb using hloc
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover N hN fun x _ => Set.mem_iUnion.2 ⟨x, hx x⟩
  refine ⟨∑ x ∈ t, |C x|, fun C' hC' i j y hy hyZ w => ?_⟩
  set x := (A.chart j).symm y with hxdef
  obtain ⟨x₀, hx₀, hxN⟩ := Set.mem_iUnion₂.1 (ht (Set.mem_univ x))
  have hCC : C x₀ ≤ C' := ((le_abs_self _).trans
    (Finset.single_le_sum (f := fun x => |C x|) (fun _ _ => abs_nonneg _) hx₀)).trans hC'
  have d1 : ∀ {φ : OpenPartialHomeomorph X (Fin e → ℂ)}, IsCompatChart A φ → x ∈ φ.source →
      ContDiffAt ℝ 2 ((b + LocPot.ofFun p).φ x ∘ φ.symm) (φ x) := fun {φ} hφ h =>
    (contDiffAt_two_compat hφ (b.isOpen_U x) (hP.1.1 x) (φ.map_source h) (by rw [φ.left_inv h]; exact b.mem_U x)).add
      (contDiffAt_two_compat hφ hZ.isOpen_compl hP.2.1 (φ.map_source h) (by rw [φ.left_inv h]; exact hyZ))
  have d2 : ∀ {φ : OpenPartialHomeomorph X (Fin e → ℂ)}, IsCompatChart A φ → x ∈ φ.source →
      ContDiffAt ℝ 2 ((Θ i + LocPot.ofFun (g i)).φ x ∘ φ.symm) (φ x) := fun {φ} hφ h =>
    (contDiffAt_two_compat hφ ((Θ i).isOpen_U x) ((hΘ i).1 x) (φ.map_source h)
      (by rw [φ.left_inv h]; exact (Θ i).mem_U x)).add
      (contDiffAt_two_compat hφ isOpen_univ (hg i) (φ.map_source h) trivial)
  have hxj : x ∈ (A.chart j).source := (A.chart j).map_target hy
  have hjx : A.chart j x = y := (A.chart j).right_inv hy
  have e1 := levi_add_smul (C' * ν i) (hjx ▸ d2 (isCompatChart_chart A j) hxj) (hjx ▸ d1 (isCompatChart_chart A j) hxj) w
  have h0 : 0 ≤ levi ((b + LocPot.ofFun p).φ x ∘ (A.chart j).symm) y w := hP.2.2.2 j y hy hyZ w
  have h1 := hb x₀ i x hxN hyZ (fderiv ℂ (ψ x₀ ∘ (A.chart j).symm) y w)
  rw [← levi_chart_eq (hψ x₀) j hy (hs x₀ hxN) (d1 (hψ x₀) (hs x₀ hxN)),
    ← levi_chart_eq (hψ x₀) j hy (hs x₀ hxN) (d2 (hψ x₀) (hs x₀ hxN))] at h1
  refine le_of_le_of_eq ?_ e1.symm
  have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCC (hν i)) h0
  linarith
end GlobalTheory.CurvInterp
