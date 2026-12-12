-- Prove2me | Definitions.hex_15.hex_43.Def_MTightCornerChenFixedVector
-- name    : MTightCornerChenFixedVector
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:40:56.260724+00:00
-- url     : https://prove2.me/theorems/1543fda8-cb4b-5907-b1c2-37976e29dcf9
-- title:
--   Matroid prophet module Submission.TightCorner.ChenFixedVector
-- statement:
--   Module `Submission.TightCorner.ChenFixedVector` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenFixedVector.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_5a.hex_dc.Def_MTightCornerChenMainMean
import Definitions.hex_67.hex_ab.Def_MTightCornerChenBranchLaw
import Definitions.hex_4f.hex_ad.Def_MTightCornerChenPayoff
import Definitions.hex_c5.hex_4e.Def_MTightCornerTargetBridge

/-! Final fixed-vector argument. Each pointwise lower bound is on the minimum
  over permutations at the original (unprojected) seed. -/
namespace TightCorner.ChenPolicy
open Finset MeasureTheory OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm

private theorem uniformAverage_fair (n : ℕ) (f : Seed n → ℝ) :
    uniformAverage f = ∫ r, f r ∂bernoulliSeedLaw (fun _ => (1 / 2 : ℝ))
      (by intro; norm_num) (by intro; norm_num) := by
  classical
  rw [integral_bernoulliSeedLaw]
  have hc (S : Finset (Fin n)) : bitsWeight (fun _ => (1 / 2 : ℝ)) univ S = (1 / 2 : ℝ) ^ n := by
    unfold bitsWeight
    calc
      _ = ∏ _i : Fin n, (1 / 2 : ℝ) := by
        apply prod_congr rfl
        intro i _
        split_ifs <;> norm_num
      _ = _ := by simp
  rw [bitsExpectation, powerset_univ]
  simp_rw [hc, ← mul_sum]
  have he := (seedFinsetEquiv n).symm.sum_comp f
  change (∑ S : Finset (Fin n), f (setSeed S)) = ∑ r : Seed n, f r at he
  rw [he, uniformAverage]
  simp [Seed, Fintype.card_fun, div_eq_mul_inv, one_div, inv_pow, mul_comm]

private theorem optimum_scale {n : ℕ} (M : Matroid (Fin n)) (x : Weights n)
    (a : ℝ) (ha : 0 ≤ a) : optimum M (fun e => a * x e) = a * optimum M x := by
  apply le_antisymm
  · apply optimum_le_of_independent_bound M _ _ (mul_nonneg ha (optimum_nonneg _ _))
    intro I hI
    rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_le_optimum M x I hI) ha
  · classical
    obtain ⟨I, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun I : Finset (Fin n) => if M.Indep (I : Set (Fin n)) then ∑ e ∈ I, x e else 0)
    by_cases hI : M.Indep (I : Set (Fin n))
    · have hopt : optimum M x = ∑ e ∈ I, x e := by simpa only [optimum, if_pos hI] using hi
      rw [hopt, mul_sum]
      exact sum_le_optimum M _ I hI
    · have hopt : optimum M x = 0 := by simpa only [optimum, if_neg hI] using hi
      rw [hopt, mul_zero]
      exact optimum_nonneg M _

private theorem scaled_round_eq_phase (q : ℕ) (x : ℝ) :
    rounded q x = phaseRound (theta : ℝ) phases q x := by
  have he : (B : ℝ) = (theta : ℝ) ^ phases := by simp [B]
  simp only [rounded, phaseRound, roundedWeight, level, he]

private noncomputable def decodeMain {n : ℕ} (x : ChenMainDraw n) : MainMasks n :=
  ⟨localMask (fun _ b => recordBitCode b < 33) x.1,
    localMask (fun _ b => recordBitCode b < 131) x.2.1,
    localMask (fun _ b => recordBitCode b < 1080) x.2.2.1 \
      localMask (fun _ b => recordBitCode b < 131) x.2.1,
    localMask (fun _ b => recordBitCode b < 1080) x.2.2.2.1 \
      localMask (fun _ b => recordBitCode b < 131) x.2.1, x.2.2.2.2⟩

private theorem masks_mainDraw {n : ℕ} (r : RecordSeed n) : masks r = decodeMain (mainDraw r) := by
  simp only [masks, decodeMain, mainDraw, recordHMask_local, recordDMask_local,
    liveC_local, liveT_local]

private noncomputable def mainLower {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (w : Weights n) (q : Fin phases) (x : ChenMainDraw n) : ℝ :=
  (theta : ℝ) ^ q.val * rankPayoff M hE (fun e => level q.val (w e)) (decodeMain x)

private noncomputable def maxActual {n : ℕ} (M : Matroid (Fin n))
    (w : Weights n) (x : Seed n) : ℝ :=
  hiddenWorstReward (phaseMaximumRule M (theta : ℝ) 1 seedSet) w x

private theorem phaseMaximum_nonneg {n : ℕ} (M : Matroid (Fin n)) {b : ℝ} (s : ℝ) (w : Weights n) :
    0 ≤ phaseMaximumWeight M b s w := by
  classical
  unfold phaseMaximumWeight
  exact le_sup' (f := fun o : Option (Fin n) => match o with
    | none => 0
    | some e => if M.Indep ({e} : Set (Fin n)) then s * roundedWeight b (w e / s) else 0)
    (mem_univ (none : Option (Fin n)))

private theorem phaseMaximum_bounds_level {n : ℕ} (M : Matroid (Fin n)) {b : ℝ} (s : ℝ)
    (w : Weights n) (e : Fin n) (he : M.Indep ({e} : Set (Fin n))) :
    s * roundedWeight b (w e / s) ≤ phaseMaximumWeight M b s w := by
  classical
  unfold phaseMaximumWeight
  have hp := le_sup' (f := fun o : Option (Fin n) => match o with
    | none => 0
    | some f => if M.Indep ({f} : Set (Fin n)) then s * roundedWeight b (w f / s) else 0)
    (mem_univ (some e))
  change (if M.Indep ({e} : Set (Fin n)) then s * roundedWeight b (w e / s) else 0) ≤ _ at hp
  rwa [if_pos he] at hp

/-- Rounding is monotone, so a single raw maximum bounds every phase maximum. -/
private theorem coarseMaximum_sum_le {n : ℕ} (M : Matroid (Fin n))
    (w : Weights n) (hw : ∀ e, 0 ≤ w e) :
    (∑ q : Fin phases, phaseMaximumWeight M (B : ℝ) ((theta : ℝ) ^ q.val) w) ≤
      ((theta : ℝ) / ((theta : ℝ) - 1)) * phaseMaximumWeight M (theta : ℝ) 1 w := by
  classical
  let raw (o : Option (Fin n)) : ℝ := match o with
    | none => 0
    | some e => if M.Indep ({e} : Set (Fin n)) then w e else 0
  obtain ⟨o, _, ho⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty raw
  have hθ : 1 < (theta : ℝ) := by norm_num [theta]
  have hθ0 := zero_lt_one.trans hθ
  have hL : 0 < phases := by norm_num [phases]
  have hraw : 0 ≤ raw o := by
    cases o with
    | none => exact le_rfl
    | some e => exact ite_nonneg (hw e) le_rfl
  have htop (e : Fin n) (he : M.Indep ({e} : Set (Fin n))) : w e ≤ raw o := by
    have hle := Finset.le_sup' (f := raw) (Finset.mem_univ (some e))
    rw [ho] at hle
    simpa only [raw, if_pos he] using hle
  have hphase (q : Fin phases) : phaseMaximumWeight M (B : ℝ) ((theta : ℝ) ^ q.val) w ≤
      phaseRound (theta : ℝ) phases q.val (raw o) := by
    unfold phaseMaximumWeight
    apply Finset.sup'_le
    intro x _
    cases x with
    | none => exact phaseRound_nonneg hθ0 _ _ _
    | some e =>
      change (if M.Indep ({e} : Set (Fin n)) then (theta : ℝ) ^ q.val *
        roundedWeight (B : ℝ) (w e / (theta : ℝ) ^ q.val) else 0) ≤ _
      split_ifs with he
      · rw [show (B : ℝ) = (theta : ℝ) ^ phases by simp [B]]
        exact phaseRound_mono hθ hL q.val (htop e he)
      · exact phaseRound_nonneg hθ0 _ _ _
  have hfine : roundedWeight (theta : ℝ) (raw o) ≤ phaseMaximumWeight M (theta : ℝ) 1 w := by
    cases o with
    | none => simpa [raw, roundedWeight, roundedLevel, levelWeight] using
        (phaseMaximum_nonneg (b := (theta : ℝ)) M 1 w)
    | some e =>
      by_cases he : M.Indep ({e} : Set (Fin n))
      · simpa only [raw, if_pos he, one_mul, div_one] using
          (phaseMaximum_bounds_level (b := (theta : ℝ)) M 1 w e he)
      · rw [show raw (some e) = 0 from if_neg he]
        simpa [roundedWeight, roundedLevel, levelWeight] using
          (phaseMaximum_nonneg (b := (theta : ℝ)) M 1 w)
  exact (Finset.sum_le_sum (fun q _ => hphase q)).trans <|
    (phaseRound_sum_upper_fine hθ hL hraw).trans <|
      mul_le_mul_of_nonneg_left hfine (div_nonneg hθ0.le (sub_nonneg.mpr hθ.le))

private theorem scaled_main_mean {n : ℕ} (hn : Nonempty (Fin n)) (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (w : Weights n) (q : Fin phases) :
    chenMainCoeff * optimum M (fun e => phaseRound (theta : ℝ) phases q.val (w e)) -
      chenMaxDeficit * phaseMaximumWeight M (B : ℝ) ((theta : ℝ) ^ q.val) w ≤
      uniformAverage (mainLower M hE w q) := by
  let s := (theta : ℝ) ^ q.val
  let m := phaseMaximumWeight M (B : ℝ) s w
  have hs : 0 < s := pow_pos (by norm_num [theta]) _
  have hmx (e : Fin n) (i : ℤ) (he : M.Indep ({e} : Set (Fin n)))
      (hi : roundedLevel (B : ℝ) (w e / s) = some i) : (B : ℝ)^i ≤ m / s := by
    apply (le_div_iff₀ hs).mpr
    have hp := phaseMaximum_bounds_level (b := (B : ℝ)) M s w e he
    rw [roundedWeight, hi] at hp
    simpa only [levelWeight, mul_comm] using hp
  have hu := unscaled_main_mean hn M hE (fun e => w e / s) (m / s)
    (div_nonneg (phaseMaximum_nonneg (b := (B : ℝ)) M s w) hs.le) hmx
  have hscaled := mul_le_mul_of_nonneg_left hu hs.le
  have hfactor : uniformAverage (mainLower M hE w q) = s * bitsExpectation
      (fun _ : Fin n => (h : ℝ)) univ (fun H => chenMainAverage H
        (rankPayoff M hE (fun e => roundedLevel (B : ℝ) (w e / s)))) := by
    rw [← uniformAverage_mainDraw (mainLower M hE w q)]
    unfold mainLower
    rw [uniformAverage_mul_left]
    simp_rw [← masks_mainDraw]
    have hf := record_mask_average (fun H D C T p =>
      rankPayoff M hE (fun e => roundedLevel (B : ℝ) (w e / s)) ⟨H,D,C \ D,T \ D,p⟩)
    exact congrArg (fun x => s * x) (by simpa only [level, masks, chenMainAverage,
      fairParityExpectation, h, Rat.cast_div, Rat.cast_ofNat] using hf)
  rw [hfactor]
  simp_rw [← scaled_round_eq_phase]
  change chenMainCoeff * optimum M (fun e => s * roundedWeight (B : ℝ) (w e / s)) -
    chenMaxDeficit * m ≤ _
  rw [optimum_scale _ _ s hs.le]
  let W := optimum M (fun e => roundedWeight (B : ℝ) (w e / s))
  change chenMainCoeff * (s * W) - chenMaxDeficit * m ≤ _
  change s * (chenMainCoeff * W - chenMaxDeficit * (m / s)) ≤ _ at hscaled
  have hmass : s * (chenMainCoeff * W) = chenMainCoeff * (s * W) := by ring
  have hcancel : s * (chenMaxDeficit * (m / s)) = chenMaxDeficit * m := by
    rw [mul_comm s, mul_assoc, div_mul_cancel₀ _ hs.ne']
  rw [mul_sub, hmass, hcancel] at hscaled
  exact hscaled

private theorem worst_ge_branch {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (w : Weights n) (hw : ∀ e, 0 ≤ w e) (r : RecordSeed n) :
    (if improvedBranch r then maxActual M w (recordMaxBit r)
      else mainLower M hE w (phaseIndex r) (mainDraw r)) ≤
      hiddenWorstReward (hidden M hE) w ((recordSeedEquiv n).symm r) := by
  let z := (recordSeedEquiv n).symm r
  have hz : recordSeedEquiv n z = r := (recordSeedEquiv n).apply_symm_apply _
  have he : hiddenWorstReward (hidden M hE) w z =
      hiddenWorstReward (phaseHidden M hE (phaseIndex r).val) w z := by
    rw [hidden_worstReward, hz]
    rfl
  rw [he, phaseHidden, branchHiddenRule_worst, hz]
  split_ifs with hb
  · unfold maxActual maxHidden phaseMaximumRule
    exact le_of_eq (Maximum.maximumHidden_worst_mask_congr M _ _ _ _ _ _ _
      (by simp only [maxMask, seedSet, hz]) w).symm
  · have hp := weighted_trueLambda_le_mainWorstReward M hE (phaseIndex r).val z w hw
      (chenLargeLevels (MainAlgorithm.trueLevels M (fun e => level (phaseIndex r).val (w e))
        (masks r).H) (fun j => (MainAlgorithm.trueGroup M (masks r)
          (fun e => level (phaseIndex r).val (w e)) j).card))
    simpa only [mainLower, rankPayoff, hz, masks_mainDraw] using hp

/-- Improved fixed-vector inequality for the rebalanced policy and full fair seed. -/
theorem improved_fixed_vector_reward {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (w : Weights n) (hw : ∀ e, 0 ≤ w e) :
    (improvedRatio : ℝ) * optimum M w ≤ ∫ r, hiddenWorstReward (hidden M hE) w r ∂recordFairSeedMeasure n := by
  cases isEmpty_or_nonempty (Fin n) with
  | inl hi =>
    have hzero : optimum M w = 0 := le_antisymm (optimum_le_of_independent_bound M w 0 le_rfl (by
      intro I _
      have he : I = ∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e _ => isEmptyElim e)
      simp [he])) (optimum_nonneg M w)
    rw [hzero, mul_zero]
    exact integral_nonneg (fun r => hiddenWorstReward_nonneg _ w hw r)
  | inr hn =>
    let m := fun q : Fin phases => phaseMaximumWeight M (B : ℝ) ((theta : ℝ) ^ q.val) w
    let fine := phaseMaximumWeight M (theta : ℝ) 1 w
    have hmax : fine / 4 ≤ uniformAverage (maxActual M w) := by
      rw [uniformAverage_fair]
      exact phaseMaximumWeight_quarter M (by norm_num [theta]) zero_lt_one w hw
    have hp := chen_improved_average_lower M w hw m fine
      (fun q => uniformAverage (mainLower M hE w q)) (uniformAverage (maxActual M w))
      (phaseMaximum_nonneg (b := (theta : ℝ)) M 1 w)
      (coarseMaximum_sum_le M w hw)
      (fun q => phaseMaximum_nonneg (b := (B : ℝ)) M ((theta : ℝ) ^ q.val) w)
      (scaled_main_mean hn M hE w) hmax
    have hswap : (∑ q : Fin phases, ((1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ)) * uniformAverage (mainLower M hE w q) +
          (pbQ branchPhaseCut improvedBranchProb q : ℝ) * uniformAverage (maxActual M w))) =
        (∑ q : Fin phases, ((pbQ branchPhaseCut improvedBranchProb q : ℝ) * uniformAverage (maxActual M w) +
          (1 - (pbQ branchPhaseCut improvedBranchProb q : ℝ)) * uniformAverage (mainLower M hE w q))) := by
      apply Finset.sum_congr rfl
      intro q _
      ring
    rw [hswap, ← record_branch_average (mainLower M hE w) (fun _ => maxActual M w)] at hp
    refine hp.trans ?_
    let f := fun r : RecordSeed n => hiddenWorstReward (hidden M hE) w ((recordSeedEquiv n).symm r)
    have he := recordFairSeed_integral_uniform_layout n f
    simp only [f, Equiv.symm_apply_apply] at he
    rw [he]
    exact uniformAverage_mono (worst_ge_branch M hE w hw)

end TightCorner.ChenPolicy

namespace OAI.MatroidProphet

end OAI.MatroidProphet


