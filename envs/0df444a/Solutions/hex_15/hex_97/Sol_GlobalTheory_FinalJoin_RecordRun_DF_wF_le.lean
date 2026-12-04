-- Prove2me | solution 1 for GlobalTheory.FinalJoin.RecordRun.DF_wF_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T04:38:18.740864+00:00
-- url     : https://prove2.me/submissions/656f97ba-81c2-4138-9549-88529bbf4b54

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_25.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_N0LeNs
import Definitions.hex_0e.hex_87.Def_Development_AbelianVarietyTheory_Counterexamples_HeightSurvey_NusOffLevel
import Definitions.hex_38.hex_65.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_DegreeWeightKappaLePageBound
import Definitions.hex_18.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MulRowsScaledWeightLeKappaRows
import Definitions.hex_0b.hex_77.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPageRunRecord
import Theorems.hex_a2.hex_83.Thm_GlobalTheory_FinalJoin_RecordRun_le_of_gaps
import Theorems.hex_09.hex_82.Thm_GlobalTheory_FinalJoin_RecordRun_gapZ_sub
import Theorems.hex_32.hex_15.Thm_GlobalTheory_FinalJoin_RecordRun_rem_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_80.hex_9d.Thm_GlobalTheory_RunJoin_InhAll_sig_add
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
theorem _root_.solution {ka wL wF : WeightFamilies.Wt D j} {T nP nW : ℕ} (h1 : 1 ≤ j) (h2 : j ≤ D.R.m) (hL : IsL D ka wL T nW)
    (hF : IsF' ka wL wF T nP) (hT : (WeightFamilies.dimY D j + 2) * nW + 2 * D.R.r ≤ T) (hT' : WeightFamilies.dimY D j + 2 ≤ T) :
    WeightAlgebra.DF wF ≤ (WeightFamilies.dimY D j + 2) * WeightAlgebra.DF wL + D.R.f * (D.R.r ^ 2 * (3 * T)) := by
  have t1 : ((WeightFamilies.dimY D j : ℤ) + 2) * nW + 2 * D.R.r ≤ T := by exact_mod_cast hT
  have t2 : (WeightFamilies.dimY D j : ℤ) + 2 ≤ T := by exact_mod_cast hT'
  have t3 : (0 : ℤ) ≤ T := by positivity
  have hP : ∀ τ i, wF.aP τ i ≤ (WeightFamilies.dimY D j + 2) * wL.aP τ i + (D.R.sigW j).1 * (3 * T) := by
    intro τ i
    have := le_of_gaps (wF.aP τ) (wL.aP τ) ((WeightFamilies.dimY D j : ℤ) + 2) (3 * T) (fun i => by
      rw [gapZ_sub (hF.2.1 τ), hL.2.1 τ i]
      unfold Tp
      split_ifs with hi
      · have := rem_le (gapZ (ka.aP τ) i + 2) T (WeightFamilies.dimY D j)
        linarith
      · have := rem_le ((ka.aP τ i : ℤ) - ((WeightFamilies.dimY D j : ℤ) + 2) * nW - 2 * D.R.r) T (WeightFamilies.dimY D j)
        have e : gapZ (ka.aP τ) i = ka.aP τ i := by unfold gapZ; rw [dif_neg hi]
        rw [e]
        linarith) (by positivity) i
    exact_mod_cast this
  have hM : ∀ τ i, wF.aM τ i ≤ (WeightFamilies.dimY D j + 2) * wL.aM τ i + (D.R.sigW j).2 * (3 * T) := by
    intro τ i
    have := le_of_gaps (wF.aM τ) (wL.aM τ) ((WeightFamilies.dimY D j : ℤ) + 2) (3 * T) (fun i => by
      rw [gapZ_sub (hF.2.2 τ), hL.2.2 τ i]
      unfold Tp
      split_ifs with hi
      · have := rem_le (gapZ (ka.aM τ) i + 2) T (WeightFamilies.dimY D j)
        linarith
      · have := rem_le (ka.aM τ i : ℤ) T (WeightFamilies.dimY D j)
        have e : gapZ (ka.aM τ) i = ka.aM τ i := by unfold gapZ; rw [dif_neg hi]
        rw [e]
        linarith) (by positivity) i
    exact_mod_cast this
  have hs := sig_add h1 h2
  have hτ : ∀ τ, (∑ i, wF.aP τ i) + ∑ i, wF.aM τ i ≤
      (WeightFamilies.dimY D j + 2) * ((∑ i, wL.aP τ i) + ∑ i, wL.aM τ i) + D.R.r ^ 2 * (3 * T) := by
    intro τ
    have b1 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hP τ i
    have b2 := Finset.sum_le_sum (s := Finset.univ) fun i _ => hM τ i
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at b1 b2
    rw [← hs]
    nlinarith [Nat.zero_le ((D.R.sigW j).1 * (D.R.sigW j).2 * T)]
  unfold WeightAlgebra.DF degP
  refine (Finset.sum_le_sum fun τ _ => hτ τ).trans (le_of_eq ?_)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, D.what₂.card_Tau, smul_eq_mul]
end GlobalTheory.FinalJoin.RecordRun
