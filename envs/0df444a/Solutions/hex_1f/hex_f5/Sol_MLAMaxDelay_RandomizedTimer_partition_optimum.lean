-- Prove2me | solution 1 for MLAMaxDelay.RandomizedTimer.partition_optimum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:45:27.78114+00:00
-- url     : https://prove2.me/submissions/5e8acd93-3725-42e0-be7c-b2f658a73af3

import Theorems.hex_6f.hex_f8.Thm_MLAMaxDelay_RandomizedTimer_rc_uncross
import Theorems.hex_2b.hex_41.Thm_MLAMaxDelay_RandomizedTimer_rc_schedule_lower
import Theorems.hex_57.hex_fb.Thm_MLAMaxDelay_RandomizedTimer_rc_dp_correct

open MLAMaxDelay.RandomizedTimer

namespace RC_UX

lemma cost_of_feasible {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (S : Schedule V) (h : Feasible T I S) :
    cost T I S = ENNReal.ofReal (rawCost T I S) := by
  unfold cost; simp [h]

lemma cost_of_not_feasible {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (S : Schedule V) (h : ¬ Feasible T I S) :
    cost T I S = ⊤ := by
  unfold cost; simp [h]

lemma partition_ge {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) (P : Finset (Finset ℕ)) (hP : IsPartition I P) :
    (offlineAlgorithm T I).value ≤ ∑ B ∈ P, idealCost T I B := by
  obtain ⟨L, hL, hle⟩ := rc_uncross T I P hP
  exact le_trans ((rc_dp_correct T I).2.2.2 L hL) hle

lemma optimum_eq {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) :
    optimum T I = ENNReal.ofReal (offlineAlgorithm T I).value := by
  obtain ⟨hF, hraw, -, -⟩ := rc_dp_correct T I
  apply le_antisymm
  · unfold optimum
    refine le_trans (iInf_le _ (offlineAlgorithm T I).schedule) ?_
    rw [cost_of_feasible T I _ hF, hraw]
  · unfold optimum
    refine le_iInf (fun S => ?_)
    by_cases hS : Feasible T I S
    · rw [cost_of_feasible T I S hS]
      obtain ⟨P, hP, hle⟩ := rc_schedule_lower T I S hS
      exact ENNReal.ofReal_le_ofReal (le_trans (partition_ge T I P hP) hle)
    · rw [cost_of_not_feasible T I S hS]; exact le_top

lemma partitionOptimum_eq {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) :
    partitionOptimum T I = ENNReal.ofReal (offlineAlgorithm T I).value := by
  obtain ⟨hF, hraw, -, -⟩ := rc_dp_correct T I
  apply le_antisymm
  · obtain ⟨P, hP, hle⟩ := rc_schedule_lower T I _ hF
    unfold partitionOptimum
    refine le_trans (iInf_le _ ⟨P, hP⟩) ?_
    exact ENNReal.ofReal_le_ofReal (by rw [← hraw]; exact hle)
  · unfold partitionOptimum
    refine le_iInf (fun P => ?_)
    exact ENNReal.ofReal_le_ofReal (partition_ge T I P.1 P.2)

end RC_UX

open RC_UX in
theorem solution {V : Type} [Fintype V] [DecidableEq V]
    (T : WeightedTree V) (I : Input V) :
    optimum T I = partitionOptimum T I ∧ optimum T I ≠ ⊤ ∧
      ∃ S : Schedule V, Feasible T I S ∧ cost T I S = optimum T I := by
  obtain ⟨hF, hraw, -, -⟩ := rc_dp_correct T I
  refine ⟨by rw [optimum_eq, partitionOptimum_eq], by rw [optimum_eq]; exact ENNReal.ofReal_ne_top,
    (offlineAlgorithm T I).schedule, hF, ?_⟩
  rw [cost_of_feasible T I _ hF, hraw, optimum_eq]
