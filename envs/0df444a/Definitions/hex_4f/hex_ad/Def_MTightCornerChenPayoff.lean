-- Prove2me | Definitions.hex_4f.hex_ad.Def_MTightCornerChenPayoff
-- name    : MTightCornerChenPayoff
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:39:20.897598+00:00
-- url     : https://prove2.me/theorems/4faddb81-aa2b-5878-bab8-45e813b71694
-- title:
--   Matroid prophet module Submission.TightCorner.ChenPayoff
-- statement:
--   Module `Submission.TightCorner.ChenPayoff` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenPayoff.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_38.hex_db.Def_MTightCornerBranchRetune
import Definitions.hex_87.hex_a8.Def_MTightCornerPhaseRounding

/-! The scalar and phase part of Chen (29)–(30), at the exact-record parameters.
The hypotheses retain the main-branch maximum-label deficit and the fallback
branch recovery separately; no lower bound on the main branch alone is assumed. -/

namespace TightCorner
open scoped BigOperators
open OAI.MatroidProphet

noncomputable def chenBeta : ℝ := ((B : ℝ) - 1) / (B : ℝ)
noncomputable def chenMainCoeff : ℝ := chenBeta * (boost : ℝ) * (slack B : ℝ) / (K : ℝ)
noncomputable def chenMaxDeficit : ℝ := (boost : ℝ) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ)
noncomputable def chenPhaseCoeff : ℝ := (1 - (boost : ℝ)) * chenMainCoeff

private theorem realB_pos : 0 < (B : ℝ) := by
  exact_mod_cast ((by norm_num : (0 : ℚ) < 139).trans base_gt)

private theorem realB_one_lt : 1 < (B : ℝ) := by
  exact_mod_cast ((by norm_num : (1 : ℚ) < 139).trans base_gt)

private theorem realK_pos : 0 < (K : ℝ) := by
  norm_num [K, kappa, nu]

private theorem realT_pos : 0 < (boost : ℝ) := by norm_num [boost]
private theorem realT_lt_one : (boost : ℝ) < 1 := by norm_num [boost]

private theorem chenBeta_eq : chenBeta = 1 - ((theta : ℝ) ^ phases)⁻¹ := by
  have hb : (B : ℝ) = (theta : ℝ) ^ phases := by simp only [B, Rat.cast_pow]
  rw [chenBeta, sub_div, div_self realB_pos.ne', one_div, hb]

private theorem chenPhaseCoeff_nonneg : 0 ≤ chenPhaseCoeff := by
  have hs : 0 < (slack B : ℝ) := by exact_mod_cast slack_B_pos
  have hb : 0 ≤ chenBeta := div_nonneg (sub_nonneg.mpr realB_one_lt.le) realB_pos.le
  exact mul_nonneg (sub_nonneg.mpr realT_lt_one.le)
    (div_nonneg (mul_nonneg (mul_nonneg hb realT_pos.le) hs.le) realK_pos.le)

/-- Pointwise in the phase, the maximum branch cancels the entire maximum-label deficit. -/
theorem chen_branch_cancel {W m main maximum : ℝ} (hm : 0 ≤ m)
    (hmain : chenMainCoeff * W - chenMaxDeficit * m ≤ main) (hmax : m / 4 ≤ maximum) :
    chenPhaseCoeff * W ≤ (1 - (boost : ℝ)) * main + (boost : ℝ) * maximum := by
  have hc : (1 - (boost : ℝ)) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ) ≤ 1 / 4 := by
    have hq : (((1 - boost) * (gamma * (kappa : ℚ) + a0) / K : ℚ) : ℝ) ≤
        (((1 : ℚ) / 4 : ℚ) : ℝ) := Rat.cast_le.mpr cancel_max_branch
    simpa only [Rat.cast_div, Rat.cast_sub, Rat.cast_one, Rat.cast_mul, Rat.cast_add,
      Rat.cast_natCast, Rat.cast_ofNat] using hq
  have hd : (1 - (boost : ℝ)) * chenMaxDeficit ≤ (boost : ℝ) / 4 := by
    calc
      _ = (boost : ℝ) * ((1 - (boost : ℝ)) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ)) := by
        unfold chenMaxDeficit
        ring
      _ ≤ _ := by simpa only [← mul_div_assoc, mul_one] using
        (mul_le_mul_of_nonneg_left hc realT_pos.le)
  have hdm := mul_le_mul_of_nonneg_right hd hm
  have hmain' := mul_le_mul_of_nonneg_left hmain (sub_nonneg.mpr realT_lt_one.le)
  have hmax' := mul_le_mul_of_nonneg_left hmax realT_pos.le
  unfold chenPhaseCoeff
  nlinarith only [hmain', hmax', hdm]

private theorem chen_phase_average_coeff_eq :
    chenPhaseCoeff * (1 - ((theta : ℝ) ^ phases)⁻¹) / ((phases : ℝ) * ((theta : ℝ) - 1)) =
      (recordRatio : ℝ) := by
  rw [← chenBeta_eq, ← coeff_eq_recordRatio]
  simp only [chenPhaseCoeff, chenMainCoeff, chenBeta, coeff, Rat.cast_div, Rat.cast_mul,
    Rat.cast_sub, Rat.cast_one, Rat.cast_pow, Rat.cast_natCast, Rat.cast_inv, div_eq_mul_inv, mul_inv_rev]
  ring

/-- The exact real coefficient follows from per-phase certified branch payoffs.
This analytic lemma makes no assertion that the branch inequalities hold for the policy. -/
theorem chen_exact_average_lower {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) (m main maximum : Fin phases → ℝ)
    (hm : ∀ q, 0 ≤ m q)
    (hmain : ∀ q : Fin phases,
      chenMainCoeff * optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)) -
        chenMaxDeficit * m q ≤ main q)
    (hmax : ∀ q, m q / 4 ≤ maximum q) :
    (recordRatio : ℝ) * optimum M w ≤
      (∑ q : Fin phases, ((1 - (boost : ℝ)) * main q + (boost : ℝ) * maximum q)) / (phases : ℝ) := by
  have hθ : 1 < (theta : ℝ) := by norm_num [theta]
  have hL : 0 < phases := by norm_num [phases]
  rw [← chen_phase_average_coeff_eq]
  exact phasePayoff_average_lower M w hw hθ hL chenPhaseCoeff_nonneg _
    (fun q => chen_branch_cancel (hm q) (hmain q) (hmax q))

private theorem pbR_nonneg (q : Fin phases) :
    (0 : ℝ) ≤ (pbQ branchPhaseCut improvedBranchProb q : ℝ) := by
  exact_mod_cast pbQ_nonneg (by norm_num [improvedBranchProb, improvedBranchCut]) q

private theorem pbR_le_one (q : Fin phases) :
    (pbQ branchPhaseCut improvedBranchProb q : ℝ) ≤ 1 := by
  exact_mod_cast pbQ_le_one (by norm_num [improvedBranchProb, improvedBranchCut]) q

private theorem sum_pbQ_real :
    (∑ q : Fin phases, (pbQ branchPhaseCut improvedBranchProb q : ℝ)) =
      (branchProbTotal : ℝ) := by
  have h := sum_pbQ_eq (show branchPhaseCut ≤ phases by norm_num [branchPhaseCut, phases])
    improvedBranchProb
  unfold branchProbTotal at *
  exact_mod_cast h

private theorem improved_average_cancels_weighted :
    chenMaxDeficit * ((theta : ℝ) / ((theta : ℝ) - 1)) ≤
      (branchProbTotal : ℝ) / 4 := by
  have hq : (((boost * (gamma * (kappa : ℚ) + a0) / K) * (theta / (theta - 1)) : ℚ) : ℝ) ≤
      ((branchProbTotal / 4 : ℚ) : ℝ) :=
    Rat.cast_le.mpr weighted_branch_cancels_rat
  simpa only [chenMaxDeficit, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
    Rat.cast_add, Rat.cast_natCast, Rat.cast_ofNat] using hq

private theorem weighted_phase_average_coeff_eq :
    chenMainCoeff * (((1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1)) -
      (branchProbTotal : ℝ)) / (phases : ℝ) = (exactImprovedRatio : ℝ) := by
  have hrec := chen_phase_average_coeff_eq
  have hθ : ((theta : ℝ) - 1) ≠ 0 := by norm_num [theta]
  have ht1 : ((1 : ℚ) - boost : ℝ) ≠ 0 := by
    have h : (0 : ℚ) < 1 - boost := by norm_num [boost]
    exact_mod_cast ne_of_gt h
  have hph : ((phases : ℝ)) ≠ 0 := by norm_num [phases]
  have htheta_pos : (0 : ℝ) < (theta : ℝ) := by norm_num [theta]
  set pf : ℝ := (1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1) with hpf_def
  have hpfne : pf ≠ 0 := by
    rw [hpf_def]
    apply div_ne_zero _ hθ
    rw [sub_ne_zero]
    have hB1 : (1 : ℝ) < (theta : ℝ) ^ phases := one_lt_pow₀ (by norm_num [theta]) (by norm_num [phases])
    exact ne_of_gt (inv_lt_one_of_one_lt₀ hB1)
  have hpfB : (1 - ((theta : ℝ) ^ phases)⁻¹) = pf * ((theta : ℝ) - 1) := by
    rw [hpf_def, div_mul_cancel₀ _ hθ]
  have hrec' : (1 - (boost : ℝ)) * chenMainCoeff * (1 - ((theta : ℝ) ^ phases)⁻¹) /
      ((phases : ℝ) * ((theta : ℝ) - 1)) = (recordRatio : ℝ) := by
    have h := hrec
    unfold chenPhaseCoeff at h
    rwa [mul_div_assoc] at h
  unfold exactImprovedRatio
  push_cast
  rw [show ((1 - (B : ℝ)⁻¹) / ((theta : ℝ) - 1)) = pf by
    rw [hpf_def]; simp only [B, Rat.cast_pow]]
  rw [← hrec']
  have h1t : ((1 : ℝ) - (boost : ℝ)) ≠ 0 := by
    have h : ((1 : ℚ) - boost : ℝ) = (1 : ℝ) - (boost : ℝ) := by push_cast; ring
    rwa [h] at ht1
  field_simp
  have hkey : pf * ((theta : ℝ) - 1) * (theta : ℝ) ^ phases =
      (theta : ℝ) ^ phases - 1 := by
    have h1 : pf * ((theta : ℝ) - 1) = 1 - ((theta : ℝ) ^ phases)⁻¹ := hpfB.symm
    rw [h1]
    have hne : ((theta : ℝ) ^ phases) ≠ 0 := pow_ne_zero _ (ne_of_gt htheta_pos)
    field_simp
  calc chenMainCoeff * pf * (pf - (branchProbTotal : ℝ)) * (theta : ℝ) ^ phases * ((theta : ℝ) - 1)
      = chenMainCoeff * (pf - (branchProbTotal : ℝ)) *
          (pf * ((theta : ℝ) - 1) * (theta : ℝ) ^ phases) := by ring
    _ = chenMainCoeff * (pf - (branchProbTotal : ℝ)) * ((theta : ℝ) ^ phases - 1) := by rw [hkey]
    _ = chenMainCoeff * (pf - (branchProbTotal : ℝ)) * ((theta : ℝ) ^ phases - 1) := rfl

/-- The fine-grid maximum branch pays the coarse-grid deficit in aggregate,
with phase-dependent branch probabilities. The weighted phase-sum lemma
charges the total branch probability `branchProbTotal` against the phase
factor, and weighted cancellation pays the deficit. -/
private theorem chen_improved_average_lower_exact {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) (m : Fin phases → ℝ) (fine : ℝ) (main : Fin phases → ℝ)
    (maximum : ℝ) (hfine : 0 ≤ fine)
    (hm : (∑ q, m q) ≤ ((theta : ℝ) / ((theta : ℝ) - 1)) * fine)
    (hmnn : ∀ q, 0 ≤ m q)
    (hmain : ∀ q : Fin phases,
      chenMainCoeff * optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)) -
        chenMaxDeficit * m q ≤ main q)
    (hmax : fine / 4 ≤ maximum) :
    (exactImprovedRatio : ℝ) * optimum M w ≤
      (∑ q : Fin phases, ((1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ)) * main q +
        (pbQ branchPhaseCut improvedBranchProb q : ℝ) * maximum)) / (phases : ℝ) := by
  have hθ : 1 < (theta : ℝ) := by norm_num [theta]
  have hL : 0 < phases := by norm_num [phases]
  have hLr : 0 < (phases : ℝ) := by exact_mod_cast hL
  have hs : 0 < (slack B : ℝ) := by exact_mod_cast slack_B_pos
  have hb : 0 ≤ chenBeta := div_nonneg (sub_nonneg.mpr realB_one_lt.le) realB_pos.le
  have ha : 0 ≤ chenMainCoeff :=
    div_nonneg (mul_nonneg (mul_nonneg hb realT_pos.le) hs.le) realK_pos.le
  have hd : 0 ≤ chenMaxDeficit := by
    unfold chenMaxDeficit
    have hg : 0 ≤ (gamma : ℝ) := by exact_mod_cast gamma_pos.le
    have h0 : 0 ≤ (a0 : ℝ) := by
      have hq : 0 ≤ a0 := by norm_num [a0, d]
      exact_mod_cast hq
    exact div_nonneg (mul_nonneg realT_pos.le (add_nonneg (mul_nonneg hg (Nat.cast_nonneg _)) h0))
      realK_pos.le
  set a : Fin phases → ℝ := fun q => 1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ) with ha_def
  have ha0 : ∀ q, 0 ≤ a q := fun q => sub_nonneg.mpr (pbR_le_one q)
  have ha1 : ∀ q, a q ≤ 1 := fun q => by
    have h1 := pbR_nonneg q
    simp only [ha_def]
    linarith
  have hEsum : (∑ q, (1 - a q)) ≤ (branchProbTotal : ℝ) := by
    have h1 : (∑ q, (1 - a q)) = ∑ q : Fin phases, (pbQ branchPhaseCut improvedBranchProb q : ℝ) := by
      apply Finset.sum_congr rfl
      intro q _
      simp [ha_def]
    rw [h1, sum_pbQ_real]
  have hp := mul_le_mul_of_nonneg_left
    (phaseOptimum_weighted_sum_lower M w hw hθ hL a ha0 ha1 (branchProbTotal : ℝ) hEsum) ha
  have hmainw : ∀ q : Fin phases, a q * (chenMainCoeff *
        optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)) -
        chenMaxDeficit * m q) ≤ a q * main q :=
    fun q => mul_le_mul_of_nonneg_left (hmain q) (ha0 q)
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hmainw q)
  -- deficit: ∑ a_q * (delta * m_q) ≤ delta * ∑ m_q ≤ delta * S * fine
  have hdef1 : (∑ q : Fin phases, a q * (chenMaxDeficit * m q)) ≤
      ∑ q : Fin phases, chenMaxDeficit * m q := by
    apply Finset.sum_le_sum
    intro q _
    have h1 : a q * (chenMaxDeficit * m q) ≤ 1 * (chenMaxDeficit * m q) :=
      mul_le_mul_of_nonneg_right (ha1 q) (mul_nonneg hd (hmnn q))
    simpa using h1
  have hdef2 : (∑ q : Fin phases, chenMaxDeficit * m q) =
      chenMaxDeficit * (∑ q, m q) := by rw [Finset.mul_sum]
  have hdef : (∑ q : Fin phases, a q * (chenMaxDeficit * m q)) ≤
      chenMaxDeficit * (((theta : ℝ) / ((theta : ℝ) - 1)) * fine) := by
    refine hdef1.trans ?_
    rw [hdef2]
    exact mul_le_mul_of_nonneg_left hm hd
  -- recovery: (branchProbTotal/4) * fine ≤ ∑ pb_q * maximum
  have hrec : (branchProbTotal : ℝ) / 4 * fine ≤
      ∑ q : Fin phases, (pbQ branchPhaseCut improvedBranchProb q : ℝ) * maximum := by
    have hnn : (0 : ℝ) ≤ ∑ q : Fin phases, (pbQ branchPhaseCut improvedBranchProb q : ℝ) :=
      Finset.sum_nonneg (fun q _ => pbR_nonneg q)
    calc (branchProbTotal : ℝ) / 4 * fine
        = (∑ q : Fin phases, (pbQ branchPhaseCut improvedBranchProb q : ℝ)) * (fine / 4) := by
          rw [sum_pbQ_real]; ring
      _ ≤ (∑ q : Fin phases, (pbQ branchPhaseCut improvedBranchProb q : ℝ)) * maximum :=
          mul_le_mul_of_nonneg_left hmax hnn
      _ = ∑ q : Fin phases, (pbQ branchPhaseCut improvedBranchProb q : ℝ) * maximum := by
          rw [Finset.sum_mul]
  have hcash : chenMaxDeficit * (((theta : ℝ) / ((theta : ℝ) - 1)) * fine) ≤
      (branchProbTotal : ℝ) / 4 * fine := by
    have h := mul_le_mul_of_nonneg_right improved_average_cancels_weighted hfine
    calc chenMaxDeficit * (((theta : ℝ) / ((theta : ℝ) - 1)) * fine)
        = (chenMaxDeficit * ((theta : ℝ) / ((theta : ℝ) - 1))) * fine := by ring
      _ ≤ ((branchProbTotal : ℝ) / 4) * fine := by
          simpa [mul_assoc] using h
      _ = (branchProbTotal : ℝ) / 4 * fine := by ring
  rw [← weighted_phase_average_coeff_eq]
  apply (le_div_iff₀ hLr).2
  have hpf_le : chenMainCoeff * ((((1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1)) -
        (branchProbTotal : ℝ)) * optimum M w) ≤
      ∑ q, a q * (chenMainCoeff *
        optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e))) := by
    have h2 : (∑ q, a q * (chenMainCoeff *
        optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)))) =
        chenMainCoeff * (∑ q, a q *
          optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e))) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [h2]
    exact hp
  have hsum_split : (∑ q : Fin phases, ((1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ)) * main q +
        (pbQ branchPhaseCut improvedBranchProb q : ℝ) * maximum)) =
      (∑ q, a q * main q) + ∑ q : Fin phases, (pbQ branchPhaseCut improvedBranchProb q : ℝ) * maximum := by
    rw [← Finset.sum_add_distrib]
  rw [hsum_split]
  have hph2 : ((phases : ℝ)) ≠ 0 := by norm_num [phases]
  have hgoal : (chenMainCoeff * (((1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1)) -
        (branchProbTotal : ℝ)) / (phases : ℝ) * optimum M w) * (phases : ℝ) =
      chenMainCoeff * ((((1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1)) -
        (branchProbTotal : ℝ)) * optimum M w) := by
    set X : ℝ := chenMainCoeff * (((1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1)) -
      (branchProbTotal : ℝ)) with hX
    have h2 : X / (phases : ℝ) * optimum M w * (phases : ℝ) = X * optimum M w := by
      rw [div_mul_eq_mul_div, mul_div_assoc, mul_assoc, div_mul_cancel₀ _ hph2]
    calc (chenMainCoeff * (((1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1)) -
          (branchProbTotal : ℝ)) / (phases : ℝ) * optimum M w) * (phases : ℝ)
        = X / (phases : ℝ) * optimum M w * (phases : ℝ) := rfl
      _ = X * optimum M w := h2
      _ = chenMainCoeff * ((((1 - ((theta : ℝ) ^ phases)⁻¹) / ((theta : ℝ) - 1)) -
          (branchProbTotal : ℝ)) * optimum M w) := by rw [hX]; ring
  rw [hgoal]
  -- combine: hp' + hmain_sum - deficit + recovery
  have hmain_sum : (∑ q, a q * (chenMainCoeff *
        optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)))) -
      (∑ q : Fin phases, a q * (chenMaxDeficit * m q)) ≤ ∑ q, a q * main q := by
    have h := hsum
    rw [Finset.sum_congr rfl (fun q _ => mul_sub (a q) (chenMainCoeff *
        optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e))) (chenMaxDeficit * m q))] at h
    rw [Finset.sum_sub_distrib] at h
    exact h
  linarith [hpf_le, hmain_sum, hdef, hcash, hrec]

/-- The stated bound at the short coefficient, by monotonicity from the exact coefficient. -/
theorem chen_improved_average_lower {n : ℕ} (M : Matroid (Fin n)) (w : Weights n)
    (hw : ∀ e, 0 ≤ w e) (m : Fin phases → ℝ) (fine : ℝ) (main : Fin phases → ℝ)
    (maximum : ℝ) (hfine : 0 ≤ fine)
    (hm : (∑ q, m q) ≤ ((theta : ℝ) / ((theta : ℝ) - 1)) * fine)
    (hmnn : ∀ q, 0 ≤ m q)
    (hmain : ∀ q : Fin phases,
      chenMainCoeff * optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)) -
        chenMaxDeficit * m q ≤ main q)
    (hmax : fine / 4 ≤ maximum) :
    (improvedRatio : ℝ) * optimum M w ≤
      (∑ q : Fin phases, ((1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ)) * main q +
        (pbQ branchPhaseCut improvedBranchProb q : ℝ) * maximum)) / (phases : ℝ) := by
  have hexact := chen_improved_average_lower_exact M w hw m fine main maximum hfine hm hmnn hmain hmax
  have hle : (improvedRatio : ℝ) ≤ (exactImprovedRatio : ℝ) :=
    Rat.cast_le.mpr improvedRatio_le_exactImprovedRatio
  have hnn : 0 ≤ optimum M w := optimum_nonneg M w
  exact (mul_le_mul_of_nonneg_right hle hnn).trans hexact

end TightCorner


