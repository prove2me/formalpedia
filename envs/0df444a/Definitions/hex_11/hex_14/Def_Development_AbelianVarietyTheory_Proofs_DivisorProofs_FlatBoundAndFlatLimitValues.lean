-- Prove2me | Definitions.hex_11.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundAndFlatLimitValues
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatBoundAndFlatLimitValues
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-19T08:26:04.998831+00:00
-- url     : https://prove2.me/theorems/111473da-cad9-5ae7-9bee-76ee023b2d71
-- title:
--   Flat Bound And Flat Limit Values
-- statement:
--   Definitions and structural lemmas for Flat Bound And Flat Limit Values, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatBoundAndFlatLimitValues.lean

import Mathlib
import Definitions.hex_52.hex_e7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__ScholzeWeinsteinB_b46feb887be11d09
import Definitions.hex_00.hex_8e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SemiposAtOfPositive
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_44.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsX
import Definitions.hex_b8.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsDegreeFrameLeLogDiscriminant
import Definitions.hex_9a.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsLgOfDetSymSubLe
import Definitions.hex_92.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TendstoArithmeticDegreeFlagHomogeneousStatement
import Theorems.hex_59.hex_bd.Thm_Formalism_DivisionValues_GluingInclusion_lg
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_aa.Thm_Formalism_FrobeniusOrbits_DiscrB_rdE
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_94.hex_b9.Thm_Formalism_L2_NG_AlgWt_Iso_trans
import Theorems.hex_a1.hex_50.Thm_Formalism_L2_NG_IsoRep_trans
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_29.hex_7e.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_a2
import Theorems.hex_9a.hex_14.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b1
import Theorems.hex_17.hex_53.Thm_Formalism_MainNotions_G_ColumnFamilies_Top_b2
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_fa.hex_47.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hX
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_dc.hex_e6.Thm_GlobalTheory_AnValPh1_hX
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_cb.hex_df.Thm_GlobalTheory_CurveRootGeometry_DegRel_trans
import Theorems.hex_53.hex_d2.Thm_GlobalTheory_FlagLocal_Same_trans
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_c4.hex_97.Thm_GlobalTheory_FrameBiextId_hX
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_78.hex_9e.Thm_GlobalTheory_GeoGraft_Keeps_trans
import Theorems.hex_60.hex_ab.Thm_GlobalTheory_GradedLines_hp
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_2a.hex_ed.Thm_GlobalTheory_HTMap_FP_Full_at
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_44.hex_31.Thm_GlobalTheory_KeyLine_IsLinePt_trans
import Theorems.hex_fa.hex_4b.Thm_GlobalTheory_KeyUnitModels_IsMul_trans
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_83.hex_0a.Thm_GlobalTheory_LocM_SameFlag_trans
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_72.hex_fc.Thm_GlobalTheory_PlaceBd_placeBd
import Theorems.hex_b7.hex_a5.Thm_GlobalTheory_PolFan_Subordinate_trans
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_f7.hex_8d.Thm_GlobalTheory_ShFam_Hor_Mark_Marks_trans
import Theorems.hex_ec.hex_d2.Thm_GlobalTheory_ShFam_Pad_Pull_Tri_trans
import Theorems.hex_00.hex_b6.Thm_GlobalTheory_T_abs_degree_frame_le_log_discriminant
import Theorems.hex_ac.hex_1d.Thm_GlobalTheory_T_tendsto_arithmetic_degree_flag_homogeneous
import Theorems.hex_d1.hex_9d.Thm_GlobalTheory_TransUnit_Sm_sub_const
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_2a.hex_32.Thm_ReciprocityTheory_PGsh_L2_h1
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2
import Theorems.hex_06.hex_18.Thm_ReciprocityTheory_PGsh_a1
import Theorems.hex_e1.hex_3f.Thm_Reformulated_AutPerF_BdRPlus_log_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.BasicNotions.TH Formalism.L2.Theta ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.Mean4 GlobalTheory.Mean4O
open scoped ENNReal Classical
namespace GlobalTheory.FlatObj
open Filter Topology in

theorem flat_line_onObj : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → GlobalTheory.Published.ScholzeWeinsteinB → ∃ Cf : ℝ, OnObj fun _ O A _ _ _ =>
    FewBad O.Y → FlatBd O.Y Cf ∧ ∀ Φ : ℝ → Fn O.Y, LimFam Φ → FlatVal A Φ := by
  intro hX h2 hH hSW
  obtain ⟨C₁, h1⟩ := GlobalTheory.T.abs_degree_frame_le_log_discriminant h2 hH hSW
  obtain ⟨C₂, hp⟩ := GlobalTheory.PlaceBd.placeBd h2 hH
  have hl := GlobalTheory.T.tendsto_arithmetic_degree_flag_homogeneous hX h2 hH hSW
  refine ⟨max C₁ 0 + max C₂ 0, fun D O hO hf A T H h hF => ⟨fun B hB c τ => ?_, fun Φ hL => ?_⟩⟩
  · have a1 := h1 D O hO hf A T H h c τ
    have a2 := hp D O hO hf A T H h hF B hB c τ
    have hrd1 : 0 ≤ Real.log D.host.rdE := by
      unfold Formalism.BasicNotions.Host.rdE
      refine Real.log_nonneg (Real.one_le_rpow ?_ (by positivity))
      have h0 : (NumberField.discr D.host.E) ≠ 0 := NumberField.discr_ne_zero _
      have : (1 : ℤ) ≤ |NumberField.discr D.host.E| := Int.one_le_abs h0
      exact_mod_cast this
    have hrd : 0 < D.host.rdE := by
      unfold Formalism.BasicNotions.Host.rdE
      exact Real.rpow_pos_of_pos (abs_pos.2 (by exact_mod_cast NumberField.discr_ne_zero _)) _
    have hlB : 0 ≤ Real.log B := Real.log_nonneg (by linarith)
    have hlg : lg D B = Real.log B + Real.log D.host.rdE + |dlogL D 1| := by
      unfold lg
      rw [Real.log_mul (by linarith) hrd.ne']
    have hN : (0 : ℝ) ≤ O.Y.N := Nat.cast_nonneg _
    have ha := abs_nonneg (dlogL D 1)
    have b1 : |GlobalTheory.ShFam.Pad.degFrame O.s O.Φ O.met.hm c τ| ≤ max C₁ 0 * O.Y.N * lg D B := by
      refine a1.trans ?_
      rw [hlg]
      have e1 : C₁ * O.Y.N ≤ max C₁ 0 * O.Y.N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN
      have e2 : 0 ≤ max C₁ 0 * O.Y.N := mul_nonneg (le_max_right _ _) hN
      nlinarith
    have b2 : |O.Y.htDetT B c τ - GlobalTheory.ShFam.Pad.degFrame O.s O.Φ O.met.hm c τ| ≤ max C₂ 0 * O.Y.N * lg D B := by
      refine a2.trans ?_
      rw [hlg]
      have e1 : C₂ * O.Y.N ≤ max C₂ 0 * O.Y.N := mul_le_mul_of_nonneg_right (le_max_left _ _) hN
      have e2 : 0 ≤ max C₂ 0 * O.Y.N := mul_nonneg (le_max_right _ _) hN
      nlinarith
    have htri := abs_sub_abs_le_abs_sub (O.Y.htDetT B c τ) (GlobalTheory.ShFam.Pad.degFrame O.s O.Φ O.met.hm c τ)
    have : (max C₁ 0 + max C₂ 0) * O.Y.N * lg D B = max C₁ 0 * O.Y.N * lg D B + max C₂ 0 * O.Y.N * lg D B := by ring
    rw [this]
    linarith
  · intro B hB τ Q hQ
    have h1 := (hL B hB (GlobalTheory.FlagPoly.pSum τ 1 * Q)).sub_const
      (∑ c, O.Y.htDetT B c τ * (A.w c * Formalism.DegreeFormula.degFl D.what₂.Tau O.Y.N Q))
    have h2 := tendsto_nhds_unique h1 (hl D O hO hf A T H h B hB τ Q hQ)
    rw [sub_eq_zero] at h2
    rw [h2, Finset.sum_mul]
    exact Finset.sum_congr rfl fun c _ => by ring
example : GlobalTheory.CovTop.HypothesesXH → Hypotheses2 → HypothesesH → GlobalTheory.Published.ScholzeWeinsteinB → ∃ Cf : ℝ, OnObj fun _ O A _ _ _ =>
    FewBad O.Y → FlatBd O.Y Cf ∧ ∀ Φ : ℝ → Fn O.Y, LimFam Φ → FlatVal A Φ := flat_line_onObj
end GlobalTheory.FlatObj


