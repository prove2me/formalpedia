-- Prove2me | solution 1 for MMSImpossibility.Goods.construction_facts
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T03:39:45.438058+00:00
-- url     : https://prove2.me/submissions/a93bbfa5-ba21-441d-a9e6-36a94f30589b

import Mathlib
import Definitions.hex_4e.hex_1c.Def_MMSImpossibility_Goods_Instance
import Definitions.hex_6c.hex_4e.Def_MMSImpossibility_Goods_Base

namespace CFAux

open MMSImpossibility.Goods MMSImpossibility.Goods.Base

theorem n_bound (n : ℕ) (hn : 2 ^ 16 ≤ n) : 2 * kOf n + 2 ≤ n := by
  have hc : 16 ≤ Nat.clog 2 n := by
    have := Nat.clog_mono_right 2 hn
    rwa [Nat.clog_pow 2 16 (by norm_num)] at this
  have hlt := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (x := n) (by omega)
  have key : ∀ c : ℕ, 16 ≤ c → 16 * c + 2 ≤ 2 ^ (c - 1) := by
    intro c hc
    induction c, hc using Nat.le_induction with
    | base => norm_num
    | succ c hc ih =>
      have : 2 ^ (c + 1 - 1) = 2 * 2 ^ (c - 1) := by
        rw [show c + 1 - 1 = (c - 1) + 1 by omega, pow_succ]; ring
      rw [this]; omega
  have := key _ hc
  unfold kOf
  rw [Nat.pred_eq_sub_one] at hlt
  omega

theorem sum_labelSet {k : ℕ} {M : Type*} [AddCommMonoid M] (a : Fin k → Fin 2)
    (f : Fin (2 * k) → M) :
    ∑ j ∈ labelSet a, f j =
      ∑ h : Fin k, f ⟨2 * h.val + (a h).val, by have := h.isLt; have := (a h).isLt; omega⟩ := by
  unfold labelSet
  rw [Finset.sum_image]
  intro x _ y _ hxy
  have := (a x).isLt; have := (a y).isLt
  have h := congrArg Fin.val hxy
  simp only at h
  exact Fin.ext (by omega)

theorem card_labelSet {k : ℕ} (a : Fin k → Fin 2) : (labelSet a).card = k := by
  have := sum_labelSet a (fun _ => (1 : ℕ))
  simpa using this

theorem sum_id_real (k : ℕ) : ∑ h : Fin k, ((h : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun h => ((h : ℕ) : ℝ))]
  have h2 := Finset.sum_range_id_mul_two k
  have : ((∑ i ∈ Finset.range k, i : ℕ) : ℝ) * 2 = (k : ℝ) * ((k : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk; simp
    · have := congrArg (fun x : ℕ => (x : ℝ)) h2
      simp only [Nat.cast_mul, Nat.cast_ofNat] at this
      rw [this, Nat.cast_sub (by omega)]; simp
  push_cast at this
  linarith

theorem sum_xw (k r : ℕ) (hr : k = 2 * r) (a : Fin k → Fin 2) (ha : a ∈ balancedWords k) :
    ∑ j ∈ labelSet a, xw k j = Uw k := by
  rw [sum_labelSet]
  unfold xw Uw
  have hb : ∑ h : Fin k, (((a h : Fin 2) : ℕ) : ℝ) = (r : ℝ) := by
    unfold balancedWords at ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
    have := congrArg (fun x : ℕ => (x : ℝ)) ha
    push_cast at this
    rw [this, hr]; simp
  push_cast
  simp_rw [mul_add, Finset.sum_add_distrib]
  rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hb, sum_id_real]
  have : (k : ℝ) = 2 * r := by rw [hr]; push_cast; ring
  rw [nsmul_eq_mul, this]; ring


theorem kOf_cast (n : ℕ) : (kOf n : ℝ) = 8 * (Nat.clog 2 n : ℝ) := by unfold kOf; push_cast; ring

theorem clog_ge (n : ℕ) (hn : 2 ^ 16 ≤ n) : 16 ≤ Nat.clog 2 n := by
  have := Nat.clog_mono_right 2 hn
  rwa [Nat.clog_pow 2 16 (by norm_num)] at this

/-- Weights are positive multiples of `k`. -/
theorem weight_facts (n : ℕ) (hn : 2 ^ 16 ≤ n) (g : Good (kOf n)) :
    0 < weight g ∧ ∃ z : ℤ, weight g = (kOf n : ℝ) * z := by
  have hc : (16 : ℝ) ≤ (Nat.clog 2 n : ℝ) := by exact_mod_cast clog_ge n hn
  set c : ℝ := (Nat.clog 2 n : ℝ) with hcdef
  have hk := kOf_cast n
  cases g with
  | Z j =>
    simp only [weight, Tw, Hw]; rw [hk]
    refine ⟨by nlinarith, 68 * (8 * Nat.clog 2 n) ^ 2 - 17 * (8 * Nat.clog 2 n), ?_⟩
    push_cast; ring
  | X j =>
    simp only [weight, xw]; rw [hk]
    have : (0 : ℝ) ≤ (j : ℕ) := by positivity
    refine ⟨by nlinarith, 6 * (8 * Nat.clog 2 n) + (j : ℕ), ?_⟩
    push_cast; ring
  | Y j =>
    simp only [weight, xw, Hw]
    have hj : ((j : ℕ) : ℝ) < kOf n * 2 := by
      have := j.isLt; exact_mod_cast (by omega : (j : ℕ) < kOf n * 2)
    rw [hk] at hj ⊢
    refine ⟨by nlinarith, 11 * (8 * Nat.clog 2 n) - (j : ℕ), ?_⟩
    push_cast; ring
  | G h =>
    simp only [weight, Hw]; rw [hk]
    refine ⟨by nlinarith, 17 * (8 * Nat.clog 2 n), ?_⟩
    push_cast; ring
  | P =>
    simp only [weight, Tw, Hw, Uw]; rw [hk]
    refine ⟨by nlinarith, 61 * (8 * Nat.clog 2 n) ^ 2 + 4 * Nat.clog 2 n, ?_⟩
    push_cast; ring
  | Q =>
    simp only [weight, Tw, Hw, Uw]; rw [hk]
    refine ⟨by nlinarith, 58 * (8 * Nat.clog 2 n) ^ 2 - 4 * Nat.clog 2 n, ?_⟩
    push_cast; ring
  | D t =>
    simp only [weight, Tw, Hw]; rw [hk]
    refine ⟨by nlinarith, 68 * (8 * Nat.clog 2 n) ^ 2, ?_⟩
    push_cast; ring

/-- Item values are positive integers. -/
theorem itemValue_facts (n : ℕ) (hn : 2 ^ 16 ≤ n) (S : Finset (Fin (2 * kOf n)))
    (g : Good (kOf n)) : ∃ z : ℤ, 0 < z ∧ itemValue S g = z := by
  obtain ⟨hpos, z, hz⟩ := weight_facts n hn g
  have hk128 : (128 : ℝ) ≤ kOf n := by
    have := clog_ge n hn; rw [kOf_cast]; have : (16 : ℝ) ≤ Nat.clog 2 n := by exact_mod_cast this
    linarith
  -- weight ≥ k since it is a positive multiple of k
  have hz1 : (1 : ℤ) ≤ z := by
    by_contra h
    have : z ≤ 0 := by omega
    have : (z : ℝ) ≤ 0 := by exact_mod_cast this
    nlinarith
  have hwk : (kOf n : ℝ) ≤ weight g := by
    rw [hz]; have : (1 : ℝ) ≤ z := by exact_mod_cast hz1
    nlinarith
  have hkZ : (128 : ℤ) ≤ (kOf n : ℤ) := by exact_mod_cast (by unfold kOf; have := clog_ge n hn; omega : 128 ≤ kOf n)
  unfold itemValue
  cases g with
  | X j =>
    simp only [corr]; split_ifs
    · exact ⟨3 * (kOf n * z), by nlinarith, by rw [hz]; push_cast; ring⟩
    · exact ⟨3 * (kOf n * z) - 1, by nlinarith, by rw [hz]; push_cast; ring⟩
  | Y j =>
    simp only [corr]; split_ifs
    · exact ⟨3 * (kOf n * z) + 1, by nlinarith, by rw [hz]; push_cast; ring⟩
    · exact ⟨3 * (kOf n * z), by nlinarith, by rw [hz]; push_cast; ring⟩
  | Z j => exact ⟨3 * (kOf n * z) + 1, by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩
  | G h => exact ⟨3 * (kOf n * z) - 1, by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩
  | P => exact ⟨3 * (kOf n * z), by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩
  | Q =>
    refine ⟨3 * (kOf n * z) - kOf n, by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩
  | D t => exact ⟨3 * (kOf n * z), by nlinarith, by simp only [corr]; rw [hz]; push_cast; ring⟩

theorem total_weight (n : ℕ) (hn : 2 ^ 16 ≤ n) :
    weightB (Finset.univ : Finset (Fin (n + 5 * kOf n))) = (n : ℝ) * Tw (kOf n) := by
  have hb := n_bound n hn
  unfold weightB
  rw [sum_univ_decode n (kOf n) hb weight]
  simp only [weight]
  have hxy : ∑ j : Fin (2 * kOf n), xw (kOf n) j + ∑ j : Fin (2 * kOf n), (Hw (kOf n) - xw (kOf n) j)
      = ∑ j : Fin (2 * kOf n), Hw (kOf n) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext j; ring
  rw [add_assoc (∑ j : Fin (2 * kOf n), (Tw (kOf n) - Hw (kOf n))), hxy]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  unfold Tw
  push_cast; ring

theorem total_corr (n : ℕ) (hn : 2 ^ 16 ≤ n) (a : Fin (kOf n) → Fin 2) :
    corrB (labelSet a) (Finset.univ : Finset (Fin (n + 5 * kOf n))) = 0 := by
  have hb := n_bound n hn
  unfold corrB
  rw [sum_univ_decode n (kOf n) hb (corr (labelSet a))]
  simp only [corr]
  have hxy : ∑ j : Fin (2 * kOf n), (if j ∈ labelSet a then (0 : ℝ) else -1) +
      ∑ j : Fin (2 * kOf n), (if j ∈ labelSet a then (1 : ℝ) else 0) =
      ∑ j : Fin (2 * kOf n), (2 * (if j ∈ labelSet a then (1 : ℝ) else 0) - 1) := by
    rw [← Finset.sum_add_distrib]; congr 1; ext j; split_ifs <;> ring
  rw [add_assoc (∑ j : Fin (2 * kOf n), (1 : ℝ)), hxy, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_boole]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Finset.card_range,
    nsmul_eq_mul, Finset.filter_mem_eq_inter, Finset.univ_inter, card_labelSet]
  push_cast; ring

theorem total_value (n : ℕ) (hn : 2 ^ 16 ≤ n) (a : Fin (kOf n) → Fin 2) :
    ∑ i : Fin (n + 5 * kOf n), itemValue (labelSet a) (decode n (kOf n) i) =
      (n : ℝ) * mu (kOf n) := by
  have h1 := total_weight n hn
  have h2 := total_corr n hn a
  unfold weightB at h1; unfold corrB at h2
  unfold itemValue mu
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]; ring

end CFAux

open MMSImpossibility.Goods

theorem solution (n : ℕ) (hn : 2 ^ 16 ≤ n) (a : Fin (kOf n) → Fin 2)
    (ha : a ∈ balancedWords (kOf n)) :
    ∑ j ∈ labelSet a, xw (kOf n) j = Uw (kOf n) ∧
    2 * kOf n + 2 ≤ n ∧
    (∀ i : Fin (n + 5 * kOf n), 0 < weight (decode n (kOf n) i) ∧
      ∃ z : ℤ, weight (decode n (kOf n) i) = (kOf n : ℝ) * z) ∧
    weightB (Finset.univ : Finset (Fin (n + 5 * kOf n))) = (n : ℝ) * Tw (kOf n) ∧
    corrB (labelSet a) (Finset.univ : Finset (Fin (n + 5 * kOf n))) = 0 ∧
    (∀ i : Fin (n + 5 * kOf n), ∃ z : ℤ, 0 < z ∧
      itemValue (labelSet a) (decode n (kOf n) i) = z) ∧
    (∑ i : Fin (n + 5 * kOf n), itemValue (labelSet a) (decode n (kOf n) i)) / n
      = mu (kOf n) ∧
    mu (kOf n) = 204 * (kOf n : ℝ) ^ 3 := by
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  refine ⟨CFAux.sum_xw (kOf n) (4 * Nat.clog 2 n) (by unfold kOf; ring) a ha, CFAux.n_bound n hn,
    fun i => CFAux.weight_facts n hn _, CFAux.total_weight n hn, CFAux.total_corr n hn a,
    fun i => CFAux.itemValue_facts n hn _ _, ?_, ?_⟩
  · rw [CFAux.total_value n hn a]; field_simp
  · unfold mu Tw Hw; ring
