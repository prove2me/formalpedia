-- Prove2me | Definitions.hex_d7.hex_88.Def_WSubmissionWeightedQueryBudget
-- name    : WSubmissionWeightedQueryBudget
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:32:16.103104+00:00
-- url     : https://prove2.me/theorems/d7884468-059d-5585-9e04-777feb301a10
-- title:
--   W module Submission.Weighted.QueryBudget
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_a5.hex_79.Def_WSubmissionWeightedPreparedWanted
import Definitions.hex_db.hex_2d.Def_WSubmissionWeightedSchedule
import Definitions.hex_28.hex_92.Def_WSubmissionWeightedParameters
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Connect exact integer schedules to physical query time. The 3413539902549447179746663 crossing
units are charged as a fixed factor. This is not a full 3SUM runtime theorem.
-/
noncomputable section
namespace ThreeSum.WeightedQueryBudget
open Real TernaryJointType WeightedSchedule WeightedCacheParameters
open WeightedBankEnumeration (cacheCost)
set_option maxHeartbeats 5000000
set_option maxRecDepth 24000

theorem y_pos : 0<yRoot := root_ranges.1
theorem y_lt_one : yRoot<1 := root_ranges.2.1
theorem z_pos : 0<zRoot := root_ranges.2.2.1
theorem z_lt_one : zRoot<1 := root_ranges.2.2.2

theorem pi1_scale (m : ℕ) : (fixedPi m 1 : ℝ)=(fixedLength m : ℝ)*pi1 := by
  simp [fixedPi,fixedLength,pi1]; ring
theorem pi2_scale (m : ℕ) : (fixedPi m 2 : ℝ)=(fixedLength m : ℝ)*pi2 := by
  simp [fixedPi,fixedLength,pi2]; ring
theorem cut_scale (m : ℕ) : (bankCut m : ℝ)=(fixedLength m : ℝ)*cutSlope := by
  simp [bankCut,fixedLength,cutSlope]; ring
theorem drop_scale (m : ℕ) : (dropBudget m : ℝ)=(fixedLength m : ℝ)*dropSlope := by
  simp [dropBudget,fixedLength,dropSlope]; ring

def envelope (m : ℕ) : ℝ := exp ((fixedLength m : ℝ)*Qn)/zRoot^3413539902549447179746663
theorem envelope_pos (m : ℕ) : 0<envelope m := div_pos (exp_pos _) (pow_pos z_pos _)

theorem gibbs_expression {m : ℕ} (Q : TritWord (fixedLength m))
    (hQ : HasType Q (fixedPi m)) :
    queryArg1^digitCount Q 1*queryArg2^digitCount Q 2/zRoot^treeBudget m=envelope m := by
  have hz := z_pos
  have ha : 0<queryArg1 := by unfold queryArg1; positivity
  have hb : 0<queryArg2 := by unfold queryArg2; positivity
  have he : (fixedLength m : ℝ)*Qn-3413539902549447179746663*log zRoot=
      (fixedPi m 1 : ℝ)*log queryArg1+(fixedPi m 2 : ℝ)*log queryArg2-
        (treeBudget m : ℝ)*log zRoot := by
    rw [pi1_scale,pi2_scale]
    simp only [treeBudget,Nat.cast_add,Nat.cast_ofNat,drop_scale]
    unfold Qn
    ring
  have hp : 0<queryArg1^digitCount Q 1*queryArg2^digitCount Q 2/zRoot^treeBudget m := by positivity
  have hl : log (queryArg1^digitCount Q 1*queryArg2^digitCount Q 2/zRoot^treeBudget m)=
      (fixedLength m : ℝ)*Qn-3413539902549447179746663*log zRoot := by
    rw [log_div (mul_pos (pow_pos ha _) (pow_pos hb _)).ne' (pow_pos z_pos _).ne',
      log_mul (pow_pos ha _).ne' (pow_pos hb _).ne',log_pow,log_pow,log_pow,hQ 1,hQ 2]
    exact he.symm
  calc
    _=exp (log (queryArg1^digitCount Q 1*queryArg2^digitCount Q 2/zRoot^treeBudget m)) := (exp_log hp).symm
    _=envelope m := by
      have hlz : log (zRoot^3413539902549447179746663)=3413539902549447179746663*log zRoot := by rw [log_pow]; norm_num
      rw [hl,exp_sub,←hlz,exp_log (pow_pos z_pos _)]
      rfl

theorem bank_card_bound (m : ℕ) :
    ((WeightedAddresses.codes (fixedLength m) (bankCut m)).length : ℝ)≤
      exp ((fixedLength m : ℝ)*Bn) := by
  have hy := y_pos
  have ha : 0<bankArg := by unfold bankArg; positivity
  have hg := WeightedBankEnumeration.codes_length_gibbs (fixedLength m) (bankCut m) yRoot y_pos.le y_lt_one.le
  have he : bankArg^fixedLength m/yRoot^bankCut m=exp ((fixedLength m : ℝ)*Bn) := by
    have hp : 0<bankArg^fixedLength m/yRoot^bankCut m := by positivity
    rw [←exp_log hp,log_div (pow_pos ha _).ne' (pow_pos y_pos _).ne',log_pow,log_pow,cut_scale]
    unfold Bn
    congr 1
    ring
  change _*yRoot^bankCut m≤bankArg^fixedLength m at hg
  exact ((le_div_iff₀ (pow_pos y_pos _)).mpr hg).trans_eq he

theorem near_card_bound {m : ℕ} (Q : TritWord (fixedLength m))
    (hQ : HasType Q (fixedPi m)) :
    ((WeightedNearBankEnumeration.nearWords Q (treeBudget m)).card : ℝ)≤envelope m := by
  have hg := WeightedNearBankEnumeration.codes_length_gibbs Q (treeBudget m) zRoot z_pos.le z_lt_one.le
  rw [WeightedNearBankEnumeration.codes_length_eq_nearWords_card,
    WeightedFrozenQueryCost.polynomial_product_counts] at hg
  rw [←gibbs_expression Q hQ]
  exact (le_div_iff₀ (pow_pos z_pos _)).mpr hg

theorem envelope_one {m : ℕ} (Q : TritWord (fixedLength m))
    (hQ : HasType Q (fixedPi m)) : 1≤envelope m := by
  have hc : (1 : ℝ)≤(WeightedNearBankEnumeration.nearWords Q (treeBudget m)).card := by
    have hmem : Q∈WeightedNearBankEnumeration.nearWords Q (treeBudget m) := by
      rw [WeightedNearBankEnumeration.mem_nearWords]
      exact ⟨fun _ => le_rfl,by simp [WeightedNearBankEnumeration.deficit,WeightedCache.deficit]⟩
    exact_mod_cast Finset.one_le_card.mpr ⟨Q,hmem⟩
  exact hc.trans (near_card_bound Q hQ)

theorem prepared_rows_bound {m : ℕ} (Q : TritWord (fixedLength m))
    (hQ : HasType Q (fixedPi m)) :
    (LightWeightedPreparedWanted.rows Q (bankCut m) : ℝ)≤envelope m := by
  have hD : LightWeightedPreparedWanted.D Q (bankCut m)≤treeBudget m := by
    have hb := query_boundary hQ
    unfold LightWeightedPreparedWanted.D
    omega
  have hsub : WeightedNearBankEnumeration.nearWords Q (LightWeightedPreparedWanted.D Q (bankCut m))⊆
      WeightedNearBankEnumeration.nearWords Q (treeBudget m) := by
    intro R hR
    rw [WeightedNearBankEnumeration.mem_nearWords] at hR ⊢
    exact ⟨hR.1,hR.2.trans hD⟩
  have hc := Finset.card_le_card hsub
  unfold LightWeightedPreparedWanted.rows
  rw [WeightedNearBankEnumeration.codes_length_eq_nearWords_card]
  have hcR : ((WeightedNearBankEnumeration.nearWords Q (LightWeightedPreparedWanted.D Q (bankCut m))).card : ℝ)≤
      ((WeightedNearBankEnumeration.nearWords Q (treeBudget m)).card : ℝ) := by exact_mod_cast hc
  exact hcR.trans (near_card_bound Q hQ)

theorem actual_query_time_bound {m L : ℕ} (Q : TritWord (fixedLength m))
    (hQ : HasType Q (fixedPi m)) :
    (LightWeightedFrozenQuery.queryTime L (bankCut m) (fixedLength m) Q : ℝ)≤
      10000*((fixedLength m : ℝ)+L+1)*((fixedLength m : ℝ)+1)*envelope m := by
  have hg := LightWeightedFrozenQuery.queryTime_gibbs L (bankCut m) Q zRoot z_pos.le z_lt_one.le
  change _*zRoot^(cacheCost Q+3413539902549447179746663-bankCut m)≤_ at hg
  rw [query_boundary hQ] at hg
  have hh := (le_div_iff₀ (pow_pos z_pos (treeBudget m))).mpr hg
  calc
    _≤_ := hh
    _=10000*((fixedLength m : ℝ)+L+1)*((fixedLength m : ℝ)+1)*envelope m := by
      rw [←gibbs_expression Q hQ]
      unfold queryArg1 queryArg2
      ring

end ThreeSum.WeightedQueryBudget
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


