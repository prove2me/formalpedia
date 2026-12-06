-- Prove2me | solution 1 for ParallelLotteries.single_item_ratio_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T20:26:24.716154+00:00
-- url     : https://prove2.me/submissions/ac2e8a61-3c36-48ec-bd6b-0ebeb5914793

import Mathlib
import Definitions.hex_e6.hex_73.Def_ParallelLotteries_Model
import Definitions.hex_df.hex_d4.Def_ParallelLotteries_Budget

open ParallelLotteries

lemma parlotS_clause1 (k : ℕ) (hk : 1 ≤ k) (q : ℝ) (hq0 : 0 < q) (hq1 : q ≤ 1) :
    min ((k : ℝ) * q) 1 / (1 - (1 - q) ^ k) ≤ 1 / (1 - (1 - 1 / (k : ℝ)) ^ k) := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have hk1 : 1 / (k : ℝ) ≤ 1 := by rw [div_le_one hkpos]; exact_mod_cast hk
  have hk0 : 0 < 1 / (k : ℝ) := by positivity
  have hD : 0 < 1 - (1 - 1 / (k : ℝ)) ^ k := by
    have : (1 - 1 / (k : ℝ)) ^ k < 1 :=
      pow_lt_one₀ (by linarith) (by linarith) (by omega)
    linarith
  rcases le_or_gt q (1 / (k : ℝ)) with hq | hq
  · have hm : min ((k : ℝ) * q) 1 = k * q := by
      apply min_eq_left
      rw [le_div_iff₀ hkpos] at hq; linarith
    rw [hm]
    set S : ℝ → ℝ := fun x => ∑ i ∈ Finset.range k, (1 - x) ^ i with hS
    have hgeo : ∀ x : ℝ, 1 - (1 - x) ^ k = x * S x := by
      intro x
      have := geom_sum_mul_neg (1 - x) k
      rw [hS]; simp only
      rw [← this]; ring
    have hS1 : ∀ x : ℝ, x ≤ 1 → 1 ≤ S x := by
      intro x hx
      rw [hS]; simp only
      have h0 : (0 : ℕ) ∈ Finset.range k := Finset.mem_range.mpr (by omega)
      calc (1 : ℝ) = (1 - x) ^ 0 := by simp
        _ ≤ ∑ i ∈ Finset.range k, (1 - x) ^ i :=
          Finset.single_le_sum (f := fun i => (1 - x) ^ i)
            (fun i _ => pow_nonneg (by linarith) i) h0
    have hSle : S (1 / (k : ℝ)) ≤ S q := by
      rw [hS]; simp only
      apply Finset.sum_le_sum
      intro i _
      exact pow_le_pow_left₀ (by linarith) (by linarith) i
    rw [hgeo q, hgeo (1 / (k : ℝ))]
    have hSq := hS1 q hq1
    have hSk := hS1 _ hk1
    rw [show (k : ℝ) * q / (q * S q) = k / S q by field_simp,
      show 1 / (1 / (k : ℝ) * S (1 / k)) = k / S (1 / k) by field_simp]
    exact div_le_div_of_nonneg_left hkpos.le (by linarith) hSle
  · have hm : min ((k : ℝ) * q) 1 = 1 := by
      apply min_eq_right
      rw [div_lt_iff₀ hkpos] at hq; linarith
    rw [hm]
    apply one_div_le_one_div_of_le hD
    have : (1 - q) ^ k ≤ (1 - 1 / (k : ℝ)) ^ k :=
      pow_le_pow_left₀ (by linarith) (by linarith) k
    linarith

lemma parlotS_clause2 (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (p : Fin n → ℝ) (y : Fin n → ℝ) (j : Fin n)
    (hpj : 0 < p j) (hy : IsBudgetFeasible k p y) : y j ≤ min ((k : ℝ) * p j) 1 := by
  obtain ⟨hy01, -, hc⟩ := hy
  refine le_min ?_ (hy01 j).2
  unfold cost at hc
  have hmem : j ∈ Finset.univ.filter (fun i => 0 < p i) := by simp [hpj]
  have hsingle : y j / p j ≤ ∑ i ∈ Finset.univ.filter (fun i => 0 < p i), y i / p i :=
    Finset.single_le_sum (f := fun i => y i / p i)
      (fun i hi => div_nonneg (hy01 i).1 (Finset.mem_filter.mp hi).2.le) hmem
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk
  have h1 : y j / p j ≤ k := by
    have := mul_le_mul_of_nonneg_left hsingle (by positivity : (0 : ℝ) ≤ 1 / k)
    have h2 : 1 / (k : ℝ) * (y j / p j) ≤ 1 := le_trans this hc
    rw [one_div, inv_mul_le_iff₀ hkpos] at h2; linarith
  rw [div_le_iff₀ hpj] at h1; linarith

/-- All `k` tickets on item `j`. -/
def parlotS_allOn {n : ℕ} (k : ℕ) (j : Fin n) : Strategy n k :=
  ⟨(fun i => if i = j then Fin.last k else 0, Equiv.refl _), by
    simp [apply_ite (fun x : Fin (k + 1) => (x : ℕ))]⟩

/-- No tickets at all. -/
def parlotS_none (n k : ℕ) : Strategy n k :=
  ⟨(fun _ => 0, Equiv.refl _), by simp⟩

lemma parlotS_welfare_allOn {n : ℕ} (k : ℕ) (v p : Fin n → ℝ) (j : Fin n) :
    welfare v (parlotS_allOn k j) p = (1 - (1 - p j) ^ k) * v j := by
  unfold welfare chi
  rw [Finset.sum_eq_single j]
  · have ht : ∀ i, (parlotS_allOn k j).tickets i = if i = j then k else 0 := by
      intro i; unfold Strategy.tickets parlotS_allOn; split_ifs <;> simp_all
    rw [Finset.prod_eq_one]
    · rw [ht j]; simp; ring
    · intro i hi
      have hij : i ≠ j := by
        rintro rfl; simp at hi
      rw [ht i, if_neg hij]; simp
  · intro i _ hij
    have : (parlotS_allOn k j).tickets i = 0 := by
      unfold Strategy.tickets parlotS_allOn; simp [hij]
    rw [this]; simp
  · simp

lemma parlotS_welfare_none {n : ℕ} (k : ℕ) (v p : Fin n → ℝ) :
    welfare v (parlotS_none n k) p = 0 := by
  unfold welfare chi
  apply Finset.sum_eq_zero
  intro i _
  have : (parlotS_none n k).tickets i = 0 := by unfold Strategy.tickets parlotS_none; simp
  rw [this]; simp

theorem solution (k : ℕ) (hk : 1 ≤ k) :
    (∀ q : ℝ, 0 < q → q ≤ 1 →
      min ((k : ℝ) * q) 1 / (1 - (1 - q) ^ k) ≤ 1 / (1 - (1 - 1 / (k : ℝ)) ^ k)) ∧
    (∀ {n : ℕ} (p : Fin n → ℝ) (y : Fin n → ℝ) (j : Fin n), 0 < p j →
      IsBudgetFeasible k p y → y j ≤ min ((k : ℝ) * p j) 1) ∧
    (∀ {n : ℕ} (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      ∀ Φ : (Fin n → ℝ) → Strategy n k, IsOptimal p Φ →
        ∀ (v : Fin n → ℝ) (j : Fin n), (1 - (1 - p j) ^ k) * v j ≤ welfare v (Φ v) p) ∧
    (∀ {n : ℕ} (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      ∀ Φ : (Fin n → ℝ) → Strategy n k, IsOptimal p Φ →
        ∀ (v y : Fin n → ℝ) (j : Fin n), 0 < p j → IsBudgetFeasible k p y → support y = {j} →
          ∑ i, y i * v i ≤
            min ((k : ℝ) * p j) 1 / (1 - (1 - p j) ^ k) * welfare v (Φ v) p) := by
  have h3 : ∀ {n : ℕ} (p : Fin n → ℝ), (∀ i, 0 ≤ p i ∧ p i ≤ 1) →
      ∀ Φ : (Fin n → ℝ) → Strategy n k, IsOptimal p Φ →
        ∀ (v : Fin n → ℝ) (j : Fin n), (1 - (1 - p j) ^ k) * v j ≤ welfare v (Φ v) p := by
    intro n p _ Φ hΦ v j
    rw [← parlotS_welfare_allOn k v p j]
    exact hΦ v _
  refine ⟨parlotS_clause1 k hk, fun p y j hpj hy => parlotS_clause2 k hk p y j hpj hy, h3, ?_⟩
  intro n p hp Φ hΦ v y j hpj hy hsupp
  have hzero : ∀ i, i ≠ j → y i = 0 := by
    intro i hij
    by_contra hne
    have : i ∈ support y := by unfold support; simp [hne]
    rw [hsupp] at this; exact hij (Finset.mem_singleton.mp this)
  rw [Finset.sum_eq_single j (fun i _ hij => by rw [hzero i hij, zero_mul]) (by simp)]
  have hD : 0 < 1 - (1 - p j) ^ k := by
    have : (1 - p j) ^ k < 1 := pow_lt_one₀ (by linarith [(hp j).2]) (by linarith) (by omega)
    linarith
  have hW0 : 0 ≤ welfare v (Φ v) p := by
    rw [← parlotS_welfare_none k v p]; exact hΦ v _
  have hyj := parlotS_clause2 k hk p y j hpj hy
  have hy0 := (hy.1 j).1
  set m := min ((k : ℝ) * p j) 1
  have hm0 : 0 ≤ m := le_trans hy0 hyj
  rcases le_or_gt 0 (v j) with hv | hv
  · have h3' := h3 p hp Φ hΦ v j
    calc y j * v j ≤ m * v j := mul_le_mul_of_nonneg_right hyj hv
      _ = m / (1 - (1 - p j) ^ k) * ((1 - (1 - p j) ^ k) * v j) := by field_simp
      _ ≤ m / (1 - (1 - p j) ^ k) * welfare v (Φ v) p :=
        mul_le_mul_of_nonneg_left h3' (div_nonneg hm0 hD.le)
  · have : y j * v j ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hy0 hv.le
    exact le_trans this (mul_nonneg (div_nonneg hm0 hD.le) hW0)
