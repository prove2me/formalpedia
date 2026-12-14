-- Prove2me | solution 1 for GeneralQPA.lemma_S4_13
-- status  : ACCEPTED   (prove)
-- author  : @quietlantern-001
-- created : 2026-12-14T13:07:30.558852+00:00
-- url     : https://prove2.me/submissions/1da0f544-e499-4ef4-8530-f7167aea6c1b

import Mathlib
import Definitions.hex_3b.hex_f3.Def_GeneralQPA_Rates
set_option autoImplicit false
namespace GeneralQPA

open scoped BigOperators
open Finset Filter Topology

attribute [local instance] Classical.propDecidable

lemma shiftId (x : ℝ) (t : ℕ) :
    (∏ j ∈ range t, (x - j)) * (x - t) = x * ∏ j ∈ range t, (x - 1 - j) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [prod_range_succ, prod_range_succ]
    push_cast
    calc (∏ j ∈ range t, (x - j)) * (x - t) * (x - (t + 1))
        = ((∏ j ∈ range t, (x - j)) * (x - t)) * (x - (t + 1)) := by ring
      _ = x * ((∏ j ∈ range t, (x - 1 - j)) * (x - 1 - t)) := by
        rw [ih]; ring

lemma mainId (A : ℝ) (t m : ℕ) :
    (∏ i ∈ range m, (A + i - t)) * ∏ j ∈ range t, (A + m - 1 - j)
      = (∏ i ∈ range m, (A + i)) * ∏ j ∈ range t, (A - 1 - j) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h := shiftId (A + m) t
    rw [prod_range_succ, prod_range_succ]
    have e : ∏ j ∈ range t, (A + ((m + 1 : ℕ) : ℝ) - 1 - j) = ∏ j ∈ range t, (A + m - j) := by
      apply prod_congr rfl; intro j _; push_cast; ring
    rw [e]
    have e2 : ∏ j ∈ range t, (A + m - 1 - j) = ∏ j ∈ range t, (A + m - 1 - j) := rfl
    calc (∏ i ∈ range m, (A + i - t)) * (A + m - t) * ∏ j ∈ range t, (A + m - j)
        = (∏ i ∈ range m, (A + i - t)) * ((∏ j ∈ range t, (A + m - j)) * (A + m - t)) := by ring
      _ = (∏ i ∈ range m, (A + i - t)) * ((A + m) * ∏ j ∈ range t, (A + m - 1 - j)) := by rw [h]
      _ = (A + m) * ((∏ i ∈ range m, (A + i - t)) * ∏ j ∈ range t, (A + m - 1 - j)) := by ring
      _ = (A + m) * ((∏ i ∈ range m, (A + i)) * ∏ j ∈ range t, (A - 1 - j)) := by rw [ih]
      _ = _ := by ring

lemma prodForm (A : ℝ) (t m : ℕ) (hA : (t : ℝ) < A) :
    ∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) = ∏ j ∈ range t, ((A - 1 - j) / (A + m - 1 - j)) := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have h1 : ∀ i ∈ range m, (A + i) ≠ 0 := by
    intro i _; have : (0:ℝ) ≤ i := Nat.cast_nonneg _; intro h; linarith
  have h2 : ∀ j ∈ range t, (A + m - 1 - j) ≠ 0 := by
    intro j hj
    have hj' : (j : ℝ) + 1 ≤ t := by exact_mod_cast Finset.mem_range.1 hj
    have : (0:ℝ) ≤ m := Nat.cast_nonneg _
    intro h; linarith
  have e : ∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) = (∏ i ∈ range m, (A + i - t)) / ∏ i ∈ range m, (A + i) := by
    rw [← prod_div_distrib]
    apply prod_congr rfl; intro i hi; field_simp [h1 i hi]
  rw [e, prod_div_distrib, div_eq_div_iff (prod_ne_zero_iff.2 h1) (prod_ne_zero_iff.2 h2)]
  have := mainId A t m
  linarith

lemma prod01 (A : ℝ) (t m : ℕ) (hA : (t : ℝ) < A) :
    0 ≤ ∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) ∧ ∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) ≤ 1 := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  constructor
  · apply prod_nonneg; intro i _
    have : (0:ℝ) ≤ i := Nat.cast_nonneg _
    have hp : 0 < A + i := by linarith
    rw [sub_nonneg, div_le_one hp]; linarith
  · apply prod_le_one
    · intro i _
      have : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have hp : 0 < A + i := by linarith
      rw [sub_nonneg, div_le_one hp]; linarith
    · intro i _
      have : (0:ℝ) ≤ i := Nat.cast_nonneg _
      have hp : 0 < A + i := by linarith
      have : 0 ≤ (t:ℝ) / (A + i) := by positivity
      linarith

lemma telesc (g : ℕ → ℝ) (y e : ℝ) (hy0 : 0 ≤ y) (hy1 : y ≤ 1) (he : 0 ≤ e) (t : ℕ)
    (hg : ∀ j < t, 0 ≤ g j ∧ g j ≤ y ∧ y - g j ≤ e) :
    0 ≤ y ^ t - ∏ j ∈ range t, g j ∧ y ^ t - ∏ j ∈ range t, g j ≤ t * e ∧
      0 ≤ ∏ j ∈ range t, g j := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨h1, h2, h3⟩ := ih (fun j hj => hg j (Nat.lt_succ_of_lt hj))
    obtain ⟨hg0, hgy, hge⟩ := hg t (Nat.lt_succ_self t)
    have hyt : y ^ t ≤ 1 := pow_le_one₀ hy0 hy1
    have hyt0 : 0 ≤ y ^ t := pow_nonneg hy0 t
    rw [prod_range_succ, pow_succ]
    push_cast
    refine ⟨?_, ?_, mul_nonneg h3 hg0⟩
    · nlinarith [mul_nonneg h1 hy0, mul_nonneg h3 (sub_nonneg.2 hgy)]
    · nlinarith [mul_nonneg h1 hy0, mul_nonneg h3 (sub_nonneg.2 hgy),
        mul_le_mul_of_nonneg_left h2 hy0, mul_le_mul_of_nonneg_right hge h3]

lemma errBound (A L : ℝ) (t m : ℕ) (hA : (t : ℝ) < A) (hL : 0 < L) (h2t : 2 * (t : ℝ) ≤ L)
    (hLA : L ≤ A + m) :
    |∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) - (A / (A + m)) ^ t| ≤ 2 * (t : ℝ) ^ 2 / L := by
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hAm : 0 < A + m := by linarith
  have hApos : 0 < A := by linarith
  rw [prodForm A t m hA]
  have hy0 : 0 ≤ A / (A + m) := by positivity
  have hy1 : A / (A + m) ≤ 1 := by rw [div_le_one hAm]; linarith
  have he : (0:ℝ) ≤ 2 * t / L := by positivity
  have key := telesc (fun j => (A - 1 - j) / (A + m - 1 - j)) (A / (A + m)) (2 * t / L) hy0 hy1 he t
    (by
      intro j hj
      have hj' : (j : ℝ) + 1 ≤ t := by exact_mod_cast hj
      have hj0 : (0:ℝ) ≤ j := Nat.cast_nonneg _
      have hd : 0 < A + m - 1 - j := by linarith
      have hn : 0 < A - 1 - j := by linarith
      refine ⟨by positivity, ?_, ?_⟩
      · rw [div_le_div_iff₀ hd hAm]; nlinarith
      · have : A / (A + m) - (A - 1 - j) / (A + m - 1 - j)
            = ((j + 1) * m) / ((A + m) * (A + m - 1 - j)) := by
          field_simp; ring
        rw [this, div_le_div_iff₀ (by positivity) hL]
        have h3 : (A + m) / 2 ≤ A + m - 1 - j := by linarith
        have h4 : (j + 1 : ℝ) * m * L ≤ 2 * t * ((A + m) * (A + m - 1 - j)) := by
          have hmA : (m:ℝ) ≤ A + m := by linarith
          have a1 : (j + 1 : ℝ) * m ≤ t * (A + m) := mul_le_mul hj' hmA hm ht
          have a2 : (j + 1 : ℝ) * m * L ≤ t * (A + m) * (A + m) :=
            mul_le_mul a1 hLA hL.le (by positivity)
          have a3 : 0 ≤ (t : ℝ) * (A + m) * (2 * (A + m - 1 - j) - (A + m)) :=
            mul_nonneg (by positivity) (by linarith)
          nlinarith
        exact h4)
  obtain ⟨k1, k2, _⟩ := key
  rw [abs_sub_comm, abs_of_nonneg k1]
  calc _ ≤ (t : ℝ) * (2 * t / L) := k2
    _ = 2 * (t:ℝ) ^ 2 / L := by ring

lemma icc_to_range (f : ℕ → ℝ) (m : ℕ) :
    ∏ r ∈ Icc 1 m, f r = ∏ i ∈ range m, f (i + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_Icc_succ_top (by omega), ih, prod_range_succ]

lemma core (s C ε : ℝ) (hC0 : 0 ≤ C) (hε : 0 < ε) (hs : 1 < s) (n : ℕ) (hn : 0 < n)
    (hC : ∀ t : ℕ, (t : ℝ) ^ 2 ≤ C * s ^ t)
    (hbig : ∀ t : ℕ, (n : ℝ) * ε < 2 * t → (n : ℝ) ≤ s ^ t)
    (A : ℝ) (m t : ℕ) (hA : 1 ≤ A) (hL : (n : ℝ) * ε ≤ A + m) :
    |(if (t : ℝ) < A then ∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) else 0) - (A / (A + m)) ^ t|
      ≤ (1 + 2 * C / ε) * s ^ t / n := by
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have ht : (0 : ℝ) ≤ t := Nat.cast_nonneg _
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have hst : 0 < s ^ t := pow_pos (by linarith) t
  have hL0 : 0 < (n : ℝ) * ε := by positivity
  have hAm : 0 < A + m := by linarith
  have hy0 : 0 ≤ A / (A + m) := by positivity
  have hy1 : A / (A + m) ≤ 1 := by rw [div_le_one hAm]; linarith
  have hyt1 : (A / (A + m)) ^ t ≤ 1 := pow_le_one₀ hy0 hy1
  have hyt0 : 0 ≤ (A / (A + m)) ^ t := pow_nonneg hy0 t
  have hK : 0 ≤ 2 * C / ε := by positivity
  by_cases h : (n : ℝ) ≤ s ^ t
  · have hP : 0 ≤ (if (t : ℝ) < A then ∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) else 0) ∧
        (if (t : ℝ) < A then ∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) else 0) ≤ 1 := by
      split_ifs with h1
      · exact prod01 A t m h1
      · norm_num
    have : |(if (t : ℝ) < A then ∏ i ∈ range m, (1 - (t : ℝ) / (A + i)) else 0) - (A / (A + m)) ^ t| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith [hP.1, hP.2]
    refine this.trans ?_
    rw [le_div_iff₀ hnr]
    nlinarith
  · push_neg at h
    have h2 : 2 * (t : ℝ) ≤ n * ε := by
      by_contra h3
      push_neg at h3
      linarith [hbig t h3]
    have hCt : (t : ℝ) ^ 2 ≤ C * s ^ t := hC t
    have hfin : ∀ E : ℝ, E ≤ C * s ^ t / ((n : ℝ) * ε) →
        E ≤ (1 + 2 * C / ε) * s ^ t / n := by
      intro E hE
      refine hE.trans ?_
      have : C * s ^ t / ((n : ℝ) * ε) = (C / ε) * s ^ t / n := by field_simp
      rw [this]
      apply div_le_div_of_nonneg_right _ hnr.le
      have : 0 ≤ C / ε * s ^ t := by positivity
      have : 2 * C / ε = 2 * (C / ε) := by ring
      nlinarith
    by_cases h1 : (t : ℝ) < A
    · rw [if_pos h1]
      have := errBound A ((n : ℝ) * ε) t m h1 hL0 h2 hL
      refine this.trans ?_
      have h5 : 2 * (t : ℝ) ^ 2 / ((n : ℝ) * ε) ≤ (1 + 2 * C / ε) * s ^ t / n := by
        have : 2 * (t : ℝ) ^ 2 / ((n : ℝ) * ε) = 2 * ((t : ℝ) ^ 2 / ((n : ℝ) * ε)) := by ring
        rw [this]
        have h6 : (t : ℝ) ^ 2 / ((n : ℝ) * ε) ≤ C * s ^ t / ((n : ℝ) * ε) :=
          div_le_div_of_nonneg_right hCt hL0.le
        have h7 : C * s ^ t / ((n : ℝ) * ε) = (C / ε) * s ^ t / n := by field_simp
        have : 2 * (C / ε * s ^ t / n) ≤ (1 + 2 * C / ε) * s ^ t / n := by
          rw [← mul_div_assoc, div_le_div_iff_of_pos_right hnr]
          have : 0 ≤ s ^ t := hst.le
          have e : 2 * (C / ε * s ^ t) = (2 * C / ε) * s ^ t := by ring
          rw [e]; nlinarith
        linarith
      exact h5
    · rw [if_neg h1, zero_sub, abs_neg, abs_of_nonneg hyt0]
      have ht1 : (1 : ℝ) ≤ t := by linarith [not_lt.1 h1]
      have ht1' : t ≠ 0 := by
        intro h0; rw [h0] at ht1; simp at ht1; linarith
      have hyy : (A / (A + m)) ^ t ≤ A / (A + m) := pow_le_of_le_one hy0 hy1 ht1'
      have hyl : A / (A + m) ≤ t / ((n : ℝ) * ε) := by
        rw [div_le_div_iff₀ hAm hL0]
        nlinarith [not_lt.1 h1]
      have : (t : ℝ) / ((n : ℝ) * ε) ≤ C * s ^ t / ((n : ℝ) * ε) := by
        apply div_le_div_of_nonneg_right _ hL0.le
        nlinarith
      exact hfin _ (hyy.trans (hyl.trans this))

theorem main (s : ℝ) (hs : 1 < s) (ϵ : ℝ) (hϵ : 0 < ϵ) (c : ℤ) (hc : 0 < c) :
    ∃ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (a : ℤ) (m t : ℕ), 0 < m → (n : ℝ) * ϵ ≤ a →
      |extProdPlus a c m t - (((a : ℝ) + c + 1) / ((a : ℝ) + m + c + 1)) ^ t| ≤
          K * s ^ t / n ∧
        ((m : ℤ) ≤ a →
          |extProdMinus a c m t - (((a : ℝ) - m + c) / ((a : ℝ) + c)) ^ t| ≤ K * s ^ t / n) := by
  -- constant C with t^2 ≤ C s^t
  have hC : ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ, (t : ℝ) ^ 2 ≤ C * s ^ t := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 2 hs
    have hev := (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 hev
    refine ⟨(N0 : ℝ) ^ 2 + 1, by positivity, fun t => ?_⟩
    have hst : 0 < s ^ t := pow_pos (by linarith) t
    by_cases ht : N0 ≤ t
    · have := hN0 t ht
      rw [div_lt_one hst] at this
      nlinarith [sq_nonneg (N0 : ℝ)]
    · push_neg at ht
      have h1 : (t : ℝ) ≤ N0 := by exact_mod_cast ht.le
      have h2 : (1 : ℝ) ≤ s ^ t := one_le_pow₀ hs.le
      have h3 : (t : ℝ) ^ 2 ≤ (N0 : ℝ) ^ 2 := by
        have : (0:ℝ) ≤ t := Nat.cast_nonneg _
        nlinarith
      nlinarith [sq_nonneg (N0 : ℝ)]
  obtain ⟨C, hC0, hC⟩ := hC
  -- big n
  have hq : 1 < s ^ (ϵ / 2) := Real.one_lt_rpow hs (by linarith)
  have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) < (s ^ (ϵ / 2)) ^ n := by
    have h := tendsto_pow_const_div_const_pow_of_one_lt 1 hq
    have hev := (h.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)))
    filter_upwards [hev, eventually_gt_atTop 0] with n hn hn0
    have hpos : 0 < (s ^ (ϵ / 2)) ^ n := pow_pos (by linarith) n
    rw [div_lt_one hpos] at hn
    simpa using hn
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hev
  refine ⟨1 + 2 * C / ϵ, max N1 1, le_max_right _ _, fun n hn a m t hm han => ?_⟩
  have hn1 : N1 ≤ n := le_trans (le_max_left _ _) hn
  have hn0 : 0 < n := lt_of_lt_of_le (by norm_num) (le_trans (le_max_right _ _) hn)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  have hbig : ∀ t : ℕ, (n : ℝ) * ϵ < 2 * t → (n : ℝ) ≤ s ^ t := by
    intro t ht
    have h1 : (n : ℝ) < (s ^ (ϵ / 2)) ^ n := hN1 n hn1
    have h2 : (s ^ (ϵ / 2)) ^ n = s ^ ((n : ℝ) * (ϵ / 2)) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
      congr 1; ring
    have h3 : s ^ ((n : ℝ) * (ϵ / 2)) ≤ s ^ (t : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hs.le (by linarith)
    rw [Real.rpow_natCast] at h3
    linarith
  have hcr : (1 : ℝ) ≤ c := by exact_mod_cast hc
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm
  constructor
  · -- plus
    have e : extProdPlus a c m t = if (t : ℝ) < (a : ℝ) + c + 1 then
        ∏ i ∈ range m, (1 - (t : ℝ) / (((a : ℝ) + c + 1) + i)) else 0 := by
      unfold extProdPlus
      have hc' : ((t : ℤ) < a + c + 1) ↔ ((t : ℝ) < (a : ℝ) + c + 1) := by
        constructor
        · intro h; exact_mod_cast h
        · intro h; exact_mod_cast h
      simp only [hc']
      split_ifs
      · rw [icc_to_range (fun r => 1 - (t : ℝ) / ((a : ℝ) + r + c))]
        apply prod_congr rfl; intro i _; push_cast; congr 2; ring
      · rfl
    have e2 : ((a : ℝ) + c + 1) / ((a : ℝ) + m + c + 1) = ((a : ℝ) + c + 1) / (((a : ℝ) + c + 1) + m) := by
      congr 1; ring
    rw [e, e2]
    exact core s C ϵ hC0 hϵ hs n hn0 hC hbig _ m t (by nlinarith [mul_pos hnr hϵ]) (by
      nlinarith [mul_pos hnr hϵ])
  · intro hma
    have hmaR : (m : ℝ) ≤ a := by exact_mod_cast hma
    have e : extProdMinus a c m t = if (t : ℝ) < ((a : ℝ) - m + c) then
        ∏ i ∈ range m, (1 - (t : ℝ) / (((a : ℝ) - m + c) + i)) else 0 := by
      unfold extProdMinus
      have hc' : ((t : ℤ) < a - m + c) ↔ ((t : ℝ) < (a : ℝ) - m + c) := by
        constructor
        · intro h; exact_mod_cast h
        · intro h; exact_mod_cast h
      simp only [hc']
      split_ifs
      · rw [icc_to_range (fun r => 1 - (t : ℝ) / ((a : ℝ) - r + c))]
        rw [← prod_range_reflect (fun i => 1 - (t : ℝ) / (((a : ℝ) - m + c) + i)) m]
        apply prod_congr rfl; intro i hi
        have hi' := Finset.mem_range.1 hi
        have : ((m - 1 - i : ℕ) : ℝ) = (m : ℝ) - 1 - i := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; simp
        simp only [this]
        push_cast
        congr 2; ring
      · rfl
    have e2 : ((a : ℝ) - m + c) / ((a : ℝ) + c) = ((a : ℝ) - m + c) / (((a : ℝ) - m + c) + m) := by
      congr 1; ring
    rw [e, e2]
    exact core s C ϵ hC0 hϵ hs n hn0 hC hbig _ m t (by linarith) (by
      nlinarith [mul_pos hnr hϵ])

end GeneralQPA

theorem solution (s : ℝ) (hs : 1 < s) (ϵ : ℝ) (hϵ : 0 < ϵ) (c : ℤ) (hc : 0 < c) :
    ∃ K : ℝ, ∃ N : ℕ, 1 ≤ N ∧ ∀ n ≥ N, ∀ (a : ℤ) (m t : ℕ), 0 < m → (n : ℝ) * ϵ ≤ a →
      |GeneralQPA.extProdPlus a c m t - (((a : ℝ) + c + 1) / ((a : ℝ) + m + c + 1)) ^ t| ≤
          K * s ^ t / n ∧
        ((m : ℤ) ≤ a →
          |GeneralQPA.extProdMinus a c m t - (((a : ℝ) - m + c) / ((a : ℝ) + c)) ^ t| ≤ K * s ^ t / n) :=
  GeneralQPA.main s hs ϵ hϵ c hc
