-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.pageRun_record
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T22:27:10.382054+00:00
-- url     : https://prove2.me/submissions/e4fdceb3-dac7-4351-a5e1-db065ea8e846

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_aa.hex_67.Thm_P2M_GlobalTheory_FinalJoin_RecordRun_k_b__le_3ef85fd7cb4b
import Theorems.hex_9d.hex_eb.Thm_GlobalTheory_FinalJoin_RecordRun_b_le_size
import Theorems.hex_c2.hex_c4.Thm_GlobalTheory_FinalJoin_RecordRun_T_wL_le
import Theorems.hex_33.hex_59.Thm_GlobalTheory_FinalJoin_RecordRun_wF_size_le
import Theorems.hex_fa.hex_0a.Thm_GlobalTheory_FinalJoin_RecordRun_DF_wL_le
import Theorems.hex_30.hex_a0.Thm_GlobalTheory_FinalJoin_RecordRun_setC_of
import Theorems.hex_9d.hex_c8.Thm_Formalism_BasicNotions_D7_NodeGap_mono
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_1a.hex_65.Thm_Formalism_BasicNotions_ParamsT_PP_pos
import Theorems.hex_16.hex_77.Thm_Formalism_HC_D7_d4
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_d9.hex_97.Thm_Formalism_MainNotions_FormalGroupSystem_Pend_LowAt_mono
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_41.hex_ff.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Bs_PP_le_sb
import Theorems.hex_15.hex_87.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Bs_TO_le_sb
import Theorems.hex_fc.hex_ed.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Bs_rd_pow_le
import Theorems.hex_a7.hex_ce.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Bs_sb_le_b
import Theorems.hex_35.hex_6a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_PP_pos
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_01.hex_57.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_h3f
import Theorems.hex_13.hex_12.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_k1
import Theorems.hex_83.hex_e7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_sb_pos
import Theorems.hex_67.hex_e2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_DF_wL_le
import Theorems.hex_c9.hex_8f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_T_wL_le
import Theorems.hex_d9.hex_85.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_wF_size_le
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_18.hex_62.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_eg0
import Theorems.hex_db.hex_58.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_f_le_k
import Theorems.hex_f1.hex_16.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_fourth_hypothesis_of_params
import Theorems.hex_f7.hex_cb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_qq_ge
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_ad.hex_4a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_third_hypothesis_of_params
import Theorems.hex_b1.hex_60.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_ShortG_mono
import Theorems.hex_a7.hex_c5.Thm_Formalism_MainNotions_WeightAlgebra_DomAt_mono
import Theorems.hex_45.hex_bd.Thm_Formalism_MainNotions_WeightFamilies_PPv_rec
import Theorems.hex_f9.hex_da.Thm_Formalism_MainNotions_WeightFamilies_PointsLemma_mono
import Theorems.hex_31.hex_bc.Thm_Formalism_MainNotions_WeightFamilies_QBoundFamilyGivenPolynomials_mono
import Theorems.hex_0a.hex_27.Thm_GlobalTheory_FamGerm_Pt1_Red_mono
import Theorems.hex_48.hex_37.Thm_GlobalTheory_RunDepth_DF_kaR_le
import Theorems.hex_c2.hex_4a.Thm_GlobalTheory_RunJoin_InhAll_DF_wL_le
import Theorems.hex_b7.hex_ae.Thm_GlobalTheory_RunJoin_InhAll_T_wL_le
import Theorems.hex_87.hex_9d.Thm_GlobalTheory_RunJoin_InhAll_dimY_eq_top
import Theorems.hex_06.hex_55.Thm_GlobalTheory_RunJoin_InhAll_domAt_index
import Theorems.hex_79.hex_7f.Thm_GlobalTheory_RunJoin_InhAll_setC_of
import Theorems.hex_6d.hex_11.Thm_GlobalTheory_RunJoin_InhAll_wF_size_le
import Theorems.hex_67.hex_47.Thm_GlobalTheory_RunJoin_Inh_eRR7
import Theorems.hex_61.hex_0d.Thm_GlobalTheory_RunJoin_Inh_nums
import Theorems.hex_7b.hex_d0.Thm_GlobalTheory_RunNuTest_dim_eq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.FinalJoin GlobalTheory.FinalJoin.RecordRun
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj
open Formalism.MainNotions.Gaps.EtaleWeightGaps.Num GlobalTheory.RunJoin GlobalTheory.RunJoin.Inh GlobalTheory.RunJoin.InhAll GlobalTheory.FinalJoin
variable {D : D7} {L : SizeData₂ D} {P : ParameterChoice' D L} {j : ℕ}
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution (T : ParamsT D L P) (hK : DV.KapDef D) (S : SizesAt L) (hCnW : P.CnW = 10)
    (hg : ∀ i, Real.log (D.host.g i) ≤ 9 * L.sc.L + 1) (hx : (10 : ℝ) ^ 60 ≤ L.sc.x)
    (hC : 1000 ≤ T.CP) (hCZ : T.CP ^ 20 ≤ zBase L) (B : WeightFamilies.Prov D) (Q : ModuliIntegralCharts.Prov D) (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
    (X : PJ D B Q j) (hO : OPO L B) :
    PageRun L X ⟨10, 20, T.CP, T.eP, T.CP, T.eP, 7⟩ T.CP T.eP L.Ct (kaR T hK j) (lR T hK j) (fR T hK j)
      T.TO T.nP T.nWn (LevelStarExponents.h0 L - 4) := by
  have hZ : 10 ^ 60 ≤ zBase L := by
    refine le_trans ?_ hCZ
    calc (10 : ℝ) ^ 60 = 1000 ^ 20 := by norm_num
      _ ≤ _ := by gcongr
  have hx3 : 3 ≤ L.sc.x := le_trans (by norm_num) hx
  have hR := rn_of T S hZ
  have hD : DomAt D L j T.nWn T.CP := domAt_index h1 h2 ((domAt_of P T S hCnW hg hx).mono hC hCZ)
  have hset := setC_of T hK S hZ hx3 h1 h2 X hO (A := T.eP) hD
  have hd0 : (0 : ℝ) ≤ (WeightAlgebra.DF (lR T hK j) : ℝ) := Nat.cast_nonneg _
  have hd := DF_wL_le T hK S hZ hx3 h1 h2
  have hq := qq_ge P
  have hq0 : (0 : ℝ) < (qq D : ℝ) := lt_of_lt_of_le (by have := hR.b_pos; have := hR.k1; positivity) hq
  have hfk : (D.R.f : ℝ) ≤ D.R.k := by exact_mod_cast f_le_k D
  have hmk : (D.R.m : ℝ) ≤ D.R.k := by
    have := D.R.m_add_three_le_k
    exact_mod_cast (by omega : D.R.m ≤ D.R.k)
  have hfm : (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 ≤ (D.R.k : ℝ) ^ 4 := by
    calc (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 ≤ (D.R.k : ℝ) * (D.R.k : ℝ) ^ 3 := by gcongr
      _ = (D.R.k : ℝ) ^ 4 := by ring
  obtain ⟨n1, n2, n3⟩ := nums hR.toBs (r := D.R.r) (Nat.cast_nonneg _) (by have := hR.rA; have := hR.r6; linarith) hd0
    hd hq (fm := (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3) (by positivity) hfm
  obtain ⟨-, -, c3, -, -, -⟩ := third_hypothesis_of_params T S hZ
  obtain ⟨-, -, -, d4, -, -⟩ := fourth_hypothesis_of_params T S hZ
  have d1 := b_le_size T hK h1 h2
  refine ⟨⟨parA_of P S hg hx, hset, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨d1, ?_, wF_size_le T hK S hZ h1 h2, d4, ?_, fun i => ?_⟩,
    T.TO_poly⟩, ⟨P, T, S, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl, rfl, T.eP_ge⟩⟩
  · rw [Real.rpow_zero, one_mul, eRR7, WeightFamilies.PPv_rec T]; exact n1
  · rw [Real.rpow_zero, one_mul, eRR7, WeightFamilies.PPv_rec T, eg0]; exact n2
  · rw [dimY_eq_top h1 h2]; exact c3
  · show (T.TO : ℝ) * (WeightFamilies.RRv D 7 * WeightFamilies.PPv D L T.CP T.eP * (WeightAlgebra.DF (lR T hK j) : ℝ) ^ 2 / (qq D : ℝ)) * g0 D ≤ 1
    rw [eRR7, WeightFamilies.PPv_rec T, eg0, ← mul_div_assoc, div_mul_eq_mul_div, div_le_one hq0]
    linarith
  · show (D.R.f : ℝ) * (D.R.m : ℝ) ^ 3 * WeightFamilies.RRv D 7 ^ 2 *
      (WeightFamilies.RRv D 7 * WeightFamilies.PPv D L T.CP T.eP * (WeightAlgebra.DF (lR T hK j) : ℝ) ^ 2 / (qq D : ℝ)) ≤ 1 / 2
    rw [eRR7, WeightFamilies.PPv_rec T, ← mul_div_assoc, div_le_iff₀ hq0]
    linarith
  · rw [GlobalTheory.RunNuTest.dim_eq T h1 h2]
    have := hR.h3f hd0 hd hq
    linarith
  · have a1 := T_wL_le (j := j) T hK
    have a2 : (T.TO : ℝ) ≤ L.sc.b := hR.toBs.TO_le_sb.trans hR.toBs.sb_le_b
    linarith
  · rw [WeightFamilies.PPv_rec T, eRR7, ← hR.sb_sq]
    exact mul_le_mul (hR.toBs.rd_pow_le (by norm_num)) hR.toBs.PP_le_sb hR.PP_pos.le hR.sb_pos.le
  · have a := (GlobalTheory.RunDepth.DF_kaR_le D L P T hK hx3 (k_b'_le P hx3) j ⟨h1, h2⟩).2 i
    have : 2 * (WeightAlgebra.DF (kaR T hK j) : ℝ) + 2 < D.host.g i := by linarith
    exact_mod_cast this
end GlobalTheory.FinalJoin.RecordRun
