-- Prove2me | solution 1 for SingleSampleCombPI.XOS.Supplement.observation_5_3
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-19T01:46:44.313196+00:00
-- url     : https://prove2.me/submissions/6f78217b-26a9-4cda-8495-7cd84806bf05

import Mathlib
import Definitions.hex_f4.hex_3a.Def_SingleSampleCombPI_XOS_Supplement_Knapsack

open scoped ENNReal

open SingleSampleCombPI.XOS SingleSampleCombPI.XOS.Supplement

open MeasureTheory

private noncomputable def ordered {n : ℕ} (r : Fin n → Item) :=
  ((List.finRange n).map r).mergeSort (fun a b => decide (b.1 ≤ a.1))

private lemma orderPerm {n : ℕ} (r : Fin n → Item) :
    (ordered r).Perm ((List.finRange n).map r) := List.mergeSort_perm _ _

private lemma orderedSum {n : ℕ} (r : Fin n → Item) (f : Item → ℝ) :
    ((ordered r).map f).sum = ∑ i, f (r i) := by
  rw [((orderPerm r).map f).sum_eq, ← List.ofFn_id, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
  rfl

private lemma orderedMem {n : ℕ} (r : Fin n → Item) {a : Item} (h : a ∈ ordered r) :
    ∃ i, r i = a := by
  obtain ⟨i, _, h⟩ := List.mem_map.mp ((orderPerm r).mem_iff.mp h)
  exact ⟨i, h⟩

private lemma scan_tail (L : List Item) (hl : L.Pairwise (fun a b => b.1 ≤ a.1))
    (hn : ∀ a ∈ L, 0 ≤ a.2) (t : ℝ) (ht : 0 ≤ t) (u : ℝ) (hu : 0 ≤ u) :
    t < quantileScan L u ↔ u < (L.map (fun a => if t < a.1 then a.2 else 0)).sum := by
  induction L generalizing u with
  | nil => simp [quantileScan, not_lt.mpr ht, not_lt.mpr hu]
  | cons a L ih =>
    obtain ⟨ha, hs⟩ := List.pairwise_cons.mp hl
    have hn' (b) (h : b ∈ L) := hn b (List.mem_cons_of_mem _ h)
    let f := fun b : Item => if t < b.1 then b.2 else 0
    have hp : 0 ≤ (L.map f).sum := by
      refine List.sum_nonneg fun z hz => ?_
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
      unfold f; split <;> [exact hn' b hb; exact le_rfl]
    simp only [List.map_cons, List.sum_cons, quantileScan]
    split_ifs with h hta hta
    · exact iff_of_true hta (h.trans_le (le_add_of_nonneg_right hp))
    · have he : (L.map f).sum = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
        exact if_neg (not_lt.mpr ((ha b hb).trans (le_of_not_gt hta)))
      rw [zero_add, he]
      exact iff_of_false hta (not_lt.mpr hu)
    · rw [ih hs hn' _ (sub_nonneg.mpr (le_of_not_gt h))]
      exact sub_lt_iff_lt_add'.trans Iff.rfl
    · have he : (L.map f).sum = 0 := by
        refine List.sum_eq_zero fun z hz => ?_
        obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hz
        exact if_neg (not_lt.mpr ((ha b hb).trans (le_of_not_gt hta)))
      rw [ih hs hn' _ (sub_nonneg.mpr (le_of_not_gt h)), zero_add, he]
      exact iff_of_false (not_lt.mpr (sub_nonneg.mpr (le_of_not_gt h))) (not_lt.mpr hu)

private lemma tail {n : ℕ} (r : Fin n → Item) (hr : ∀ i, ItemValid .divisible (r i))
    (t : ℝ) (ht : 0 ≤ t) :
    knapTail r t = uavg (fun u => if t < densityQuantile r u then 1 else 0) := by
  have sorted : (ordered r).Pairwise (fun a b => b.1 ≤ a.1) := by
    have h := List.pairwise_mergeSort (le := fun a b : Item => decide (b.1 ≤ a.1))
      (by simp only [decide_eq_true_eq]; exact fun _ _ _ h k => k.trans h)
      (by simp only [Bool.or_eq_true, decide_eq_true_eq]; exact fun a b => le_total _ _)
      ((List.finRange n).map r)
    simpa only [ordered, decide_eq_true_eq] using h
  have hn (a) (ha : a ∈ ordered r) : 0 ≤ a.2 := by
    obtain ⟨i, rfl⟩ := orderedMem r ha
    exact (hr i).2.1
  let M := ∑ i, if t < (r i).1 then (r i).2 else 0
  have hm : 0 ≤ M := Finset.sum_nonneg fun i _ => by split <;> [exact (hr i).2.1; exact le_rfl]
  have htau (u : ℝ) (hu : 0 ≤ u) : t < densityQuantile r u ↔ u < M := by
    have h := scan_tail _ sorted hn t ht u hu
    rw [orderedSum] at h
    exact h
  unfold uavg
  rw [← setIntegral_congr_set Ico_ae_eq_Icc]
  symm
  calc
    _ = ∫ u in Set.Ico (0:ℝ) 1, (Set.Iio M).indicator (fun _ => (1:ℝ)) u := by
      apply setIntegral_congr_fun measurableSet_Ico
      intro u hu
      simp [Set.indicator, htau u hu.1]
    _ = _ := by
      rw [setIntegral_indicator measurableSet_Iio, Set.Ico_inter_Iio, setIntegral_const,
        Real.volume_real_Ico, sub_zero, max_eq_left (le_min zero_le_one hm), smul_eq_mul, mul_one]
      rfl

theorem solution {n : ℕ} (r : Fin n → Item)
    (hr : ∀ i, ItemValid .divisible (r i)) (hf : 1 ≤ ∑ i, (r i).2)
    (t : ℝ) (ht : 0 ≤ t) :
    knapTail r t = uavg (fun u => if t < densityQuantile r u then 1 else 0) ∧
    knapTail r t = min 1 (∑ i, if t < (r i).1 then (r i).2 else 0) := by
  exact ⟨tail r hr t ht, rfl⟩
