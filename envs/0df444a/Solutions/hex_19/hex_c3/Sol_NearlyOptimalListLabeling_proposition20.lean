-- Prove2me | solution 1 for NearlyOptimalListLabeling.proposition20
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-03T21:51:18.270295+00:00
-- url     : https://prove2.me/submissions/23ba6238-71dc-4241-85e7-73c321a71025

import Definitions.hex_56.hex_22.Def_NearlyOptimalListLabeling_Windows

open NearlyOptimalListLabeling NearlyOptimalListLabeling.WindowExperiment

theorem p20_width_pos (E : WindowExperiment) (hbase : 0 < E.base) (k : ℕ) : 0 < E.width k := by
  unfold width windowWidth; positivity

theorem p20_width_pred (E : WindowExperiment) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ E.maxScale) :
    E.width (k - 1) = 2 * E.width k := by
  unfold width windowWidth
  have : E.maxScale - (k - 1) = (E.maxScale - k) + 1 := by omega
  rw [this, pow_succ]; ring

theorem p20_skew_zero (E : WindowExperiment) (k j : ℕ) (hj : E.directions.length ≤ j * E.width k) :
    E.insertionSkew k j = 0 := by
  unfold insertionSkew window
  rw [List.drop_eq_nil_of_le hj]; simp [skewOf]

theorem p20_count_le (E : WindowExperiment) (hbase : 0 < E.base) (k M : ℕ)
    (hM : E.directions.length ≤ M * E.width k) : E.windowCount k ≤ M := by
  have hw := p20_width_pos E hbase k
  unfold windowCount
  rw [Nat.div_le_iff_le_mul_add_pred hw]
  have := Nat.mul_comm M (E.width k)
  omega

theorem p20_sq_ext (E : WindowExperiment) (hbase : 0 < E.base) (k M : ℕ)
    (hM : E.directions.length ≤ M * E.width k) :
    E.squaredSkews k = ∑ j ∈ Finset.range M, (E.insertionSkew k j : ℝ) ^ 2 := by
  have hw := p20_width_pos E hbase k
  unfold squaredSkews
  apply Finset.sum_subset (Finset.range_subset_range.mpr (p20_count_le E hbase k M hM))
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  have : E.directions.length ≤ j * E.width k := by
    unfold windowCount at hj
    rw [Nat.div_le_iff_le_mul_add_pred hw] at hj
    have := Nat.mul_comm j (E.width k)
    omega
  rw [p20_skew_zero E k j this]; simp

theorem p20_pair_ext (E : WindowExperiment) (hbase : 0 < E.base) (k M : ℕ)
    (hM : E.directions.length ≤ M * E.width k) :
    E.pairedSkews k = ∑ j ∈ Finset.range M,
      if j % 2 = 1 then (E.insertionSkew k (j - 1) : ℝ) * E.insertionSkew k j else 0 := by
  have hw := p20_width_pos E hbase k
  unfold pairedSkews
  apply Finset.sum_subset (Finset.range_subset_range.mpr (p20_count_le E hbase k M hM))
  intro j _ hj
  simp only [Finset.mem_range, not_lt] at hj
  have : E.directions.length ≤ j * E.width k := by
    unfold windowCount at hj
    rw [Nat.div_le_iff_le_mul_add_pred hw] at hj
    have := Nat.mul_comm j (E.width k)
    omega
  rw [p20_skew_zero E k j this]; simp

theorem p20_split (E : WindowExperiment) {k : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ E.maxScale) (j : ℕ) :
    E.insertionSkew (k - 1) j = E.insertionSkew k (2 * j) + E.insertionSkew k (2 * j + 1) := by
  unfold insertionSkew window
  rw [p20_width_pred E hk1 hk, two_mul (E.width k), List.take_add, List.drop_drop]
  unfold skewOf
  rw [List.map_append, List.sum_append]
  congr 4 <;> congr 1 <;> ring

theorem p20_pairs (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ Finset.range n, (f (2 * j) + f (2 * j + 1)) ^ 2 =
      ∑ i ∈ Finset.range (2 * n), f i ^ 2 +
        2 * ∑ i ∈ Finset.range (2 * n), if i % 2 = 1 then f (i - 1) * f i else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, show 2 * (n + 1) = 2 * n + 1 + 1 by ring]
    simp only [Finset.sum_range_succ]
    have h1 : (2 * n) % 2 = 0 := by omega
    have h2 : (2 * n + 1) % 2 = 1 := by omega
    simp only [h1, h2, Nat.add_sub_cancel]
    simp
    ring

theorem p20_step (E : WindowExperiment) (hbase : 0 < E.base) {k : ℕ} (hk1 : 1 ≤ k)
    (hk : k ≤ E.maxScale) :
    E.squaredSkews (k - 1) - E.squaredSkews k = 2 * E.pairedSkews k := by
  set N := E.directions.length
  have hw := p20_width_pos E hbase k
  have hwp := p20_width_pred E hk1 hk
  rw [p20_sq_ext E hbase (k - 1) (N + 1) (by rw [hwp]; nlinarith),
    p20_sq_ext E hbase k (2 * (N + 1)) (by nlinarith),
    p20_pair_ext E hbase k (2 * (N + 1)) (by nlinarith)]
  simp_rw [p20_split E hk1 hk]
  push_cast
  rw [p20_pairs (fun i => (E.insertionSkew k i : ℝ))]
  ring

theorem solution (E : NearlyOptimalListLabeling.WindowExperiment) (hbase : 0 < E.base) {h l : ℕ}
    (hhl : h < l) (hl : l ≤ E.maxScale) :
    E.squaredSkews h - E.squaredSkews l = 2 * ∑ k ∈ Finset.Ioc h l, E.pairedSkews k := by
  induction l, hhl using Nat.le_induction with
  | base =>
    rw [Nat.Ioc_succ_singleton, Finset.sum_singleton,
      ← p20_step E hbase (by omega) hl]
    simp
  | succ l hhl ih =>
    rw [Finset.sum_Ioc_succ_top (by omega), mul_add, ← ih (by omega),
      ← p20_step E hbase (by omega) hl]
    simp
