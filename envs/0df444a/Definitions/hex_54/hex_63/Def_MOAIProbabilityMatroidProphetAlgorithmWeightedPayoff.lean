-- Prove2me | Definitions.hex_54.hex_63.Def_MOAIProbabilityMatroidProphetAlgorithmWeightedPayoff
-- name    : MOAIProbabilityMatroidProphetAlgorithmWeightedPayoff
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-12T19:14:20.569637+00:00
-- url     : https://prove2.me/theorems/5463db34-9103-569e-a427-261ab9f5b57c
-- title:
--   Matroid prophet module Submission.OAI.Probability.MatroidProphet.Algorithm.WeightedPayoff
-- statement:
--   Module `Submission.OAI.Probability.MatroidProphet.Algorithm.WeightedPayoff` of the one-sample matroid prophet construction (mvp593/math matroid-prophet, crest package), retargeted to Lean v4.33.1.
-- source:
--   mvp593/math matroid-prophet/crest/package/Submission/OAI/Probability/MatroidProphet/Algorithm/WeightedPayoff.lean (Apache-2.0). Retargeted v4.34.1->v4.33.1.

import Definitions.hex_bb.hex_d9.Def_MOAIProbabilityMatroidProphetAlgorithmWorst
import Definitions.hex_e0.hex_f7.Def_MOAIProbabilityMatroidProphetGroupPayoff
import Definitions.hex_46.hex_22.Def_MOAIProbabilityMatroidProphetAnalyzedMass

namespace OAI

namespace MatroidProphet.MainAlgorithm
open Finset
variable {n : ℕ}

lemma higherTrueGroups_card_eq_sum (M : Matroid (Fin n)) (d : MainMasks n)
    (w : Fin n → Option ℤ) (i : ℤ) :
    ((higherTrueGroups M d w i).card : ℝ) =
      ∑ j ∈ trueLevels M w d.H with i < j, ((trueGroup M d w j).card : ℝ) := by
  simp only [trueGroup_eq_candidate_filter, higherTrueGroups]
  exact highGroup_card w (candidateLabels M w d.H) (trueLevels M w d.H) Subset.rfl i

theorem conditional_main_payoff (M : Matroid (Fin n)) (hE : M.E = Set.univ)
    (d : MainMasks n) (w : Fin n → Option ℤ) :
    (1 - 1 / weightBase) * (thinningRate / densityThreshold) *
      (retainedFraction * analyzedComparisonMass M w d.H - payoffError *
        ∑ e ∈ candidateLabels M w d.H, levelWeight weightBase (w e)) ≤
      mainMean d (fun d' => mainWorstRounded M hE d' w) := by
  classical
  let J := positiveGreedy M w \ d.H
  let Y : ℤ → Finset (Fin n) := fun i => J.filter (fun e => w e = some i)
  have hY (i : ℤ) : (Y i : Set (Fin n)) ⊆ (trueGroup M d w i : Set (Fin n)) := by
    rw [trueGroup_eq_candidate_filter]
    intro e he
    obtain ⟨heJ, hew⟩ := mem_filter.mp he
    exact mem_filter.mpr ⟨positiveGreedy_survivors_subset M w d.H heJ, hew⟩
  have hI (i : ℤ) : M.Indep (Y i : Set (Fin n)) :=
    (positiveGreedy_survivors_indep M hE w d.H).subset (filter_subset _ _)
  have hgroup (i : ℤ) (hi : i ∈ analyzedLevels M w d.H) :
      thinningRate / densityThreshold *
        (retainedFraction * (Y i).card -
          (transferError + thinningRate * densityThreshold / 2) * (trueGroup M d w i).card -
          (thinningRate * densityThreshold + densityRate) *
            ∑ l ∈ trueLevels M w d.H with i < l, ((trueGroup M d w l).card : ℝ)) ≤
        mainMean d (fun d' => (trueLambda M hE d' w i : ℝ)) := by
    have hn : densityThreshold ≤ ((trueGroup M d w i).card : ℝ) := by
      rw [trueGroup_eq_candidate_filter]
      exact (mem_filter.mp hi).2
    have hp := true_group_payoff M hE d w i (Y i : Set (Fin n)) (hY i) (hI i) hn
    simpa only [Set.ncard_coe_finset, higherTrueGroups_card_eq_sum] using hp
  have hpaid := source_weighted_group_payoff (trueLevels M w d.H) (analyzedLevels M w d.H)
    (filter_subset _ _) (fun i => ((trueGroup M d w i).card : ℝ))
    (fun i => ((Y i).card : ℝ)) (fun i => mainMean d (fun d' => (trueLambda M hE d' w i : ℝ)))
    (fun i hi => Nat.cast_nonneg _) hgroup
  have hmass : (∑ i ∈ trueLevels M w d.H, weightBase ^ i * ((trueGroup M d w i).card : ℝ)) =
      ∑ e ∈ candidateLabels M w d.H, levelWeight weightBase (w e) := by
    simp only [trueGroup_eq_candidate_filter]
    exact sum_weightGroups_mass w (candidateLabels M w d.H) (trueLevels M w d.H) Subset.rfl weightBase
  rw [hmass] at hpaid
  exact hpaid.trans (weighted_mean_trueLambda_le_mainWorstRounded M hE d w (analyzedLevels M w d.H))

end MatroidProphet.MainAlgorithm

end OAI


