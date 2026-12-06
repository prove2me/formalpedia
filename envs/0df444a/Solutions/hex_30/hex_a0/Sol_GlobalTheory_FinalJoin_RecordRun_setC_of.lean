-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.setC_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-05T20:48:18.996237+00:00
-- url     : https://prove2.me/submissions/bc9e24b6-3c6d-4bbe-9b0e-3b2641249ef4

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_37.hex_2e.Thm_GlobalTheory_FinalJoin_RecordRun_gapP
import Theorems.hex_02.hex_84.Thm_GlobalTheory_FinalJoin_RecordRun_gapM
import Theorems.hex_6f.hex_d2.Thm_GlobalTheory_FinalJoin_RecordRun_ka_size_le
import Theorems.hex_c2.hex_c4.Thm_GlobalTheory_FinalJoin_RecordRun_T_wL_le
import Theorems.hex_77.hex_72.Thm_Formalism_BasicNotions_ParamsT_nP_ge
import Theorems.hex_5a.hex_2c.Thm_Formalism_BasicNotions_ParamsT_nW_40
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_c1.hex_cb.Thm_Formalism_MainNotions_DIV_Cons_kaWt_n
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_82.hex_08.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_A_le_kf
import Theorems.hex_15.hex_87.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Bs_TO_le_sb
import Theorems.hex_a7.hex_ce.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Bs_sb_le_b
import Theorems.hex_e5.hex_9e.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_le_Ab
import Theorems.hex_da.hex_5a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_Rn_b_pos
import Theorems.hex_c9.hex_8f.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_T_wL_le
import Theorems.hex_57.hex_3d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_gapM
import Theorems.hex_58.hex_ec.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_gapP
import Theorems.hex_21.hex_41.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_RunN_ka_size_le
import Theorems.hex_d3.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_b_pos
import Theorems.hex_c9.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Num_rn_of
import Theorems.hex_e8.hex_89.Thm_GlobalTheory_RunCounterexample_clauses_at_shifted_gap
import Theorems.hex_b7.hex_ae.Thm_GlobalTheory_RunJoin_InhAll_T_wL_le
import Theorems.hex_f6.hex_62.Thm_GlobalTheory_RunJoin_InhAll_ka_size_le
import Theorems.hex_3b.hex_7c.Thm_GlobalTheory_RunJoin_InhAll_n0_le_Ns
import Theorems.hex_80.hex_9d.Thm_GlobalTheory_RunJoin_InhAll_sig_add
import Theorems.hex_7b.hex_d0.Thm_GlobalTheory_RunNuTest_dim_eq
import Theorems.hex_4c.hex_7a.Thm_GlobalTheory_RunNuTest_weights
import Theorems.hex_42.hex_5c.Thm_P2M_Formalism_BasicNotions_ParamsT_even_nP__d16dd7786498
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
variable (T : ParamsT D L P) (hK : DV.KapDef D) (S : SizesAt L) (hZ : 10 ^ 60 ≤ zBase L) (hx : 3 ≤ L.sc.x)
  (h1 : 1 ≤ j) (h2 : j ≤ D.R.m)
include h1 h2
include S hZ hx
namespace GlobalTheory.FinalJoin.RecordRun
theorem _root_.solution {B : WeightFamilies.Prov D} {Q : ModuliIntegralCharts.Prov D} (X : PJ D B Q j) (hO : OPO L B) {C A : ℝ} (hD : DomAt D L j T.nWn C) :
    SetC L X 10 C A (kaR T hK j) (lR T hK j) (fR T hK j) T.TO T.nP T.nWn (LevelStarExponents.h0 L - 4) := by
  have hR := rn_of T S hZ
  obtain ⟨-, -, hL, hF, -⟩ := GlobalTheory.RunNuTest.weights T hK h1 h2
  obtain ⟨c1, c2, c3⟩ := GlobalTheory.RunCounterexample.clauses_at_shifted_gap T hK h1 h2
  have hd := GlobalTheory.RunNuTest.dim_eq T h1 h2
  have ht0 : (0 : ℝ) ≤ D.R.t := Nat.cast_nonneg _
  have hb := hR.b_pos
  have hTO1 := hR.one_le_order_alt
  have hkfb : 0 ≤ (D.R.k : ℝ) * D.R.f * L.sc.b := by positivity
  have hs := ka_size_le T hK S hZ hx h1 h2
  have hn : (kaR T hK j).n = D.R.nV := kaWt_n _ _ _ _
  refine ⟨hn, gapP T hK h1 h2, gapM T hK h1 h2, c1, fun τ => ?_, c2, c3, by linarith, T.even_nP₂, T.nP_ge, T.nW_lo.2.2, ?_,
    T.nW_lo.1, T.split, hL, hF, ?_, by have := T.TO_40; omega, ?_, ?_, ?_, T.nW_40, ?_, ?_, hO, hD⟩
  · have hp : 0 < (D.R.sigW j).1 := by
      have := D.R.m_add_three_le_k
      show 0 < D.R.k + j - 1
      omega
    have a := c2 τ ⟨(D.R.sigW j).1 - 1, by omega⟩ (by show (D.R.sigW j).1 - 1 + 1 = _; omega)
    have e : (((kaR T hK j).aP τ ⟨(D.R.sigW j).1 - 1, by omega⟩ : ℕ) : ℤ) + D.R.t + 1 ≤ ncAt (kaR T hK j) τ := by
      unfold ncAt
      rw [dif_pos hp, sig_add h1 h2, hn]
      unfold Ranks.nV
      push_cast
      split_ifs
      · have := Int.natCast_nonneg ((kaR T hK j).aM τ ⟨(D.R.sigW j).2 - 1, by omega⟩)
        linarith
      · linarith
    have e' : (((kaR T hK j).aP τ ⟨(D.R.sigW j).1 - 1, by omega⟩ : ℕ) : ℝ) + D.R.t + 1 ≤ (ncAt (kaR T hK j) τ : ℝ) := by
      exact_mod_cast e
    linarith [sq_nonneg (T.TO : ℝ)]
  · unfold sizeConstantAtParamsWeight
    exact le_max_of_le_right (le_max_of_le_right (le_max_of_le_right (le_max_left _ _)))
  · rw [le_div_iff₀ (by linarith)]
    have a1 := T_wL_le (j := j) T hK
    have a2 : (T.TO : ℝ) ≤ L.sc.b := hR.toBs.TO_le_sb.trans hR.toBs.sb_le_b
    have a3 := mul_le_mul_of_nonneg_right (A_le_kf (D := D)) hb.le
    have a4 := hR.b_le_Ab
    linarith
  · rw [hd]; have := T.TO_40; omega
  · rw [hd]; exact T.TO_40
  · rw [hd]; exact T.TO_nW
  · refine (n0_le_Ns h1 h2).trans ?_
    rw [show Dm D = T.Dp from dm_eq T]
    exact T.order_ge_rank_bound
  · rw [hd]; exact T.TO_11D2
end GlobalTheory.FinalJoin.RecordRun
