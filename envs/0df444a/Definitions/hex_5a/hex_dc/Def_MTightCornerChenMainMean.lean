-- Prove2me | Definitions.hex_5a.hex_dc.Def_MTightCornerChenMainMean
-- name    : MTightCornerChenMainMean
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T20:37:12.788707+00:00
-- url     : https://prove2.me/theorems/5adc458a-b2af-5e26-83d7-aa139b3703e8
-- title:
--   Matroid prophet module Submission.TightCorner.ChenMainMean
-- statement:
--   Module `Submission.TightCorner.ChenMainMean` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/TightCorner/ChenMainMean.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_91.hex_74.Def_MTightCornerChenGroupFinal
import Definitions.hex_53.hex_b0.Def_MTightCornerChenMaximum
import Definitions.hex_84.hex_75.Def_MTightCornerChenWeightedJoin
import Definitions.hex_70.hex_f9.Def_MTightCornerChenPayoffAverage
import Definitions.hex_4a.hex_d8.Def_MTightCornerFloodMass

/-! Aggregation of the conditional rank inequalities and the observed-mask law. -/
namespace TightCorner.ChenPolicy
open Finset OAI.MatroidProphet OAI.MatroidProphet.MainAlgorithm

private theorem observedMask_onto {n : ℕ} (H : Finset (Fin n)) :
    ∃ r : Fin n → Fin 8 → Bool, observedMask r = H := by
  classical
  refine ⟨fun i => if i ∈ H then (recordBitCodeEquiv 8).symm ⟨0, by norm_num⟩
    else (recordBitCodeEquiv 8).symm ⟨255, by norm_num⟩, ?_⟩
  ext i
  by_cases hi : i ∈ H
  · simp only [observedMask, localMask, Finset.mem_filter, Finset.mem_univ, true_and, hi,
      if_true]
    simp only [recordBitCode, Equiv.apply_symm_apply]
    norm_num
  · simp only [observedMask, localMask, Finset.mem_filter, Finset.mem_univ, true_and, hi,
      if_false]
    simp only [recordBitCode, Equiv.apply_symm_apply]
    norm_num

/-- Rounded payoff certified from the final ranks, before the phase scaling. -/
noncomputable def rankPayoff {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (w : Fin n → Option ℤ) (d : MainMasks n) : ℝ :=
  (((B : ℝ) - 1) / B) * ∑ i ∈ chenLargeLevels (trueLevels M w d.H)
    (fun j => (trueGroup M d w j).card), (B : ℝ) ^ i * (trueLambda M hE d w i : ℝ)

private theorem rankPayoff_mean {n : ℕ} (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (w : Fin n → Option ℤ) (H : Finset (Fin n)) (L : Finset ℤ)
    (hf : ∀ d, d.H = H → chenLargeLevels (trueLevels M w d.H)
      (fun j => (trueGroup M d w j).card) = L) :
    chenMainAverage H (rankPayoff M hE w) = (((B : ℝ) - 1) / B) *
      ∑ i ∈ L, (B : ℝ) ^ i * chenMainAverage H (fun d => (trueLambda M hE d w i : ℝ)) := by
  have he : chenMainAverage H (rankPayoff M hE w) =
      chenMainAverage H (fun d => (((B : ℝ) - 1) / B) * ∑ i ∈ L,
        (B : ℝ) ^ i * (trueLambda M hE d w i : ℝ)) := by
    apply le_antisymm <;> apply chenMainAverage_mono <;> intro d hd <;>
      simp only [rankPayoff, hf d hd, le_refl]
  rw [he]
  simp only [chenMainAverage, fairParityExpectation, ← sum_add_distrib, ← mul_add,
    mul_div_assoc, sum_div, bitsExpectation_mul_left, bitsExpectation_sum]

private theorem conditional_rankPayoff {n : ℕ} (hn : Nonempty (Fin n))
    (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (w : Fin n → Option ℤ) (H : Finset (Fin n)) (m : ℝ) (hm : 0 ≤ m)
    (hmx : ∀ e i, M.Indep ({e} : Set (Fin n)) → w e = some i → (B : ℝ)^i ≤ m) :
    (boost : ℝ) / (K : ℝ) * ((((B : ℝ) - 1) / B) *
      ((gamma : ℝ) * (∑ e ∈ Flood.bench M hE w H, levelWeight (B : ℝ) (w e)) -
        (loss B : ℝ) * ∑ e ∈ candidateLabels M w H, levelWeight (B : ℝ) (w e)) -
      ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) * m) ≤
    chenMainAverage H (rankPayoff M hE w) := by
  classical
  obtain ⟨rawH, hr⟩ := observedMask_onto H
  let d₀ : MainMasks n := ⟨H, ∅, ∅, ∅, false⟩
  let L := trueLevels M w H
  let J := Flood.bench M hE w H
  let Y := fun i => J.filter (fun e => w e = some i)
  let U := trueGroup M d₀ w
  have hY (i : ℤ) : Y i ⊆ U i := by
    rw [show U i = trueGroup M d₀ w i from rfl, trueGroup_eq_candidate_filter]
    intro e he
    obtain ⟨heJ, hew⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨Flood.bench_sub M hE w H heJ, hew⟩
  have hI (i : ℤ) : ∀ e ∈ Y i, e ∉ Flood.pool M hE kappa (U i) := by
    intro e he
    unfold Y J at he
    rw [Flood.bench_layer] at he
    unfold U; rw [trueGroup_eq_candidate_filter]
    exact (mem_filter.mp he).2
  have hmx' (i : ℤ) (hi : i ∈ L) : (B : ℝ)^i ≤ m := by
    obtain ⟨e, he, hw⟩ := (mem_weightLevels w (candidateLabels M w H) i).mp hi
    exact hmx e i (candidate_singleton_indep M hE d₀ w e (w e) (mem_filter.mp he).2) hw
  have hgroup (i : ℤ) (_hi : i ∈ chenLargeLevels L (fun j => (U j).card)) :
      (boost : ℝ) / (K : ℝ) * ((gamma : ℝ) * ((Y i).card : ℝ) -
        ((epsilon : ℝ) + (K : ℝ) * (1 - (rho : ℝ)) * tau / 4) * ((U i).card : ℝ) -
        ((K : ℝ) / (boost : ℝ) * ((boost : ℝ) / 4 * ((1 - (rho : ℝ)) * (tau : ℝ)) + ((boost : ℝ) + 1/20) * (rho : ℝ) / (kappa : ℝ))) *
          (∑ j ∈ L with i < j, ((U j).card : ℝ)) - (a0 : ℝ)) ≤
        chenMainAverage H (fun d => (trueLambda M hE d w i : ℝ)) := by
    have hp := chen_group_final_mean hn M hE rawH w i (Y i) (by simpa only [hr] using hY i) (by simpa only [hr] using hI i)
    simpa only [hr, higherTrueGroups_card_eq_sum] using hp
  have hp := chen_weighted_rank_join L (fun j => (U j).card) (fun j => (Y j).card)
    (fun j => chenMainAverage H (fun d => (trueLambda M hE d w j : ℝ))) m hm hmx'
    (fun i _ => card_le_card (hY i)) hgroup
  have hmassU : (∑ i ∈ L, (B : ℝ) ^ i * ((U i).card : ℝ)) =
      ∑ e ∈ candidateLabels M w H, levelWeight (B : ℝ) (w e) := by
    simp only [U, trueGroup_eq_candidate_filter]
    exact sum_weightGroups_mass w _ L Subset.rfl _
  have hmassY : (∑ i ∈ L, (B : ℝ) ^ i * ((Y i).card : ℝ)) =
      ∑ e ∈ J, levelWeight (B : ℝ) (w e) :=
    sum_weightGroups_mass w J L (weightLevels_mono w (Flood.bench_sub M hE w H)) _
  rw [hmassY, hmassU] at hp
  rw [rankPayoff_mean M hE w H (chenLargeLevels L (fun j => (U j).card))]
  · exact hp
  · intro d hd
    simp only [hd, L, U, trueGroup_eq_candidate_filter, d₀]

/-- Average the main-branch rank payoff over the exact `h` observed mask. -/
theorem unscaled_main_mean {n : ℕ} (hn : Nonempty (Fin n)) (M : Matroid (Fin n))
    (hE : M.E = Set.univ) (x : Weights n) (m : ℝ) (hm : 0 ≤ m)
    (hmx : ∀ e i, M.Indep ({e} : Set (Fin n)) → roundedLevel (B : ℝ) (x e) = some i → (B : ℝ)^i ≤ m) :
    (((B : ℝ) - 1) / B) * (boost : ℝ) * (slack B : ℝ) / (K : ℝ) *
      optimum M (fun e => roundedWeight (B : ℝ) (x e)) -
      (boost : ℝ) * ((gamma : ℝ) * (kappa : ℝ) + (a0 : ℝ)) / (K : ℝ) * m ≤
    bitsExpectation (fun _ : Fin n => (h : ℝ)) univ
      (fun H => chenMainAverage H (rankPayoff M hE (fun e => roundedLevel (B : ℝ) (x e)))) := by
  let w := fun e => roundedLevel (B : ℝ) (x e)
  let y := fun e => roundedWeight (B : ℝ) (x e)
  have hb : 1 < (B : ℝ) := by exact_mod_cast ((by norm_num : (1 : ℚ) < 139).trans base_gt)
  apply chen_main_payoff_average univ (fun H => ∑ e ∈ Flood.bench M hE w H, y e)
    (fun H => ∑ e ∈ candidateLabels M w H, y e)
  · exact Flood.mass M hE w
  · have hg : ∑ e ∈ positiveGreedy M w, y e = optimum M y :=
      (sum_positiveGreedy M w _).trans (Priority.rounded_greedy_optimal M hE x hb)
    change (1-(h : ℝ)) * optimum M y ≤ _
    rw [← hg,← Candidates.expectation_sdiff_rate (h : ℝ) univ _ (subset_univ _) y]
    apply bitsExpectation_mono _ (fun _ => by norm_num [h]) (fun _ => by norm_num [h])
    intro H _
    exact sum_le_sum_of_subset_of_nonneg (positiveGreedy_survivors_subset M w H)
      (fun e _ _ => roundedWeight_nonneg (zero_lt_one.trans hb) _)
  · intro H _
    exact conditional_rankPayoff hn M hE w H m hm hmx

end TightCorner.ChenPolicy


