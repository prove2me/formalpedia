-- Prove2me | solution 1 for LefebvreVariations.zeta5_not_rational_denominator_le_10000
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T13:43:14.28138+00:00
-- url     : https://prove2.me/submissions/be97580d-730d-4b46-bfea-dafb1dd79373

import Mathlib


/-!
Informal proof. Let f n = 1/n^5 (f 0 = 0). With g m = 1/(m(m+1)(m+2)(m+3)),
g m - g (m+1) = 4/(m(m+1)(m+2)(m+3)(m+4)) and (n-2)(n-1)n(n+1)(n+2) ≤ n^5, so
f (i+101) ≤ (g(99+i) - g(100+i))/4. Telescoping gives ∑_{i<j} f(i+101) ≤ g 99 / 4.
Hence S ≤ ζ(5) ≤ S + g 99/4 with S = ∑_{n≤100} 1/n^5 (exact rational), and both ends lie
in [L/10^10, H/10^10] with L = 10369277526, H = 10369277552. A kernel loop checks that for each
1 ≤ b ≤ 10000 no integer a has b*L ≤ a*10^10 ≤ b*H.
-/

namespace Zeta5Den

def P (b : ℕ) : Bool := decide (b * 10369277552 < (b * 10369277526 + (10^10 - 1)) / 10^10 * 10^10)

def blk (s k : ℕ) : Bool := Nat.rec true (fun i ih => ih && P (s + i + 1)) k

def chk (n : ℕ) : Bool := Nat.rec true (fun j ih => ih && blk (100 * j) 100) n

lemma blk_sound (s k : ℕ) (h : blk s k = true) : ∀ i, i < k → P (s + i + 1) = true := by
  induction k with
  | zero => intro i hi; omega
  | succ k ih =>
    intro i hi
    have h' : blk s k = true ∧ P (s + k + 1) = true := by
      simpa [blk, Bool.and_eq_true] using h
    rcases Nat.lt_or_ge i k with hb | hb
    · exact ih h'.1 i hb
    · have : i = k := by omega
      subst this; exact h'.2

lemma chk_sound (n : ℕ) (h : chk n = true) : ∀ b, 1 ≤ b → b ≤ 100 * n → P b = true := by
  induction n with
  | zero => intro b h1 h2; omega
  | succ k ih =>
    intro b h1 h2
    have h' : chk k = true ∧ blk (100 * k) 100 = true := by
      simpa [chk, Bool.and_eq_true] using h
    rcases Nat.lt_or_ge b (100 * k + 1) with hb | hb
    · exact ih h'.1 b h1 (by omega)
    · have := blk_sound _ _ h'.2 (b - 100 * k - 1) (by omega)
      have e : 100 * k + (b - 100 * k - 1) + 1 = b := by omega
      rwa [e] at this

lemma chk_all : chk 100 = true := by decide +kernel

noncomputable def g (m : ℝ) : ℝ := 1 / (m * (m + 1) * (m + 2) * (m + 3))

lemma term_le (i : ℕ) :
    1 / ((i + 101 : ℕ) : ℝ) ^ 5 ≤ (g (99 + i) - g (100 + i)) / 4 := by
  have hx : (0 : ℝ) ≤ i := Nat.cast_nonneg i
  push_cast
  have e : (g (99 + i) - g (100 + i)) / 4 =
      1 / ((99 + i) * (100 + i) * (101 + i) * (102 + i) * (103 + i)) := by
    unfold g
    field_simp
    ring
  rw [e]
  apply one_div_le_one_div_of_le (by positivity)
  nlinarith [mul_nonneg hx hx, mul_nonneg (mul_nonneg hx hx) hx, pow_nonneg hx 4, pow_nonneg hx 5]

lemma g_nonneg (i : ℕ) : 0 ≤ g (100 + i) := by
  unfold g; positivity

lemma partial_le (j : ℕ) :
    ∑ i ∈ Finset.range j, 1 / ((i + 101 : ℕ) : ℝ) ^ 5 ≤ (g 99 - g (99 + j)) / 4 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ]
    have := term_le j
    have e : g (99 + ((j + 1 : ℕ) : ℝ)) = g (100 + j) := by push_cast; ring_nf
    rw [e]
    have e2 : g (99 + (j : ℝ)) = g (99 + j) := rfl
    linarith

lemma zeta_bounds :
    (∑ n ∈ Finset.range 101, 1 / (n : ℝ) ^ 5) ≤ (riemannZeta 5).re ∧
    (riemannZeta 5).re ≤ (∑ n ∈ Finset.range 101, 1 / (n : ℝ) ^ 5) + g 99 / 4 := by
  have hz : (riemannZeta 5).re = ∑' n : ℕ, 1 / (n : ℝ) ^ 5 := by
    have := zeta_nat_eq_tsum_of_gt_one (k := 5) (by norm_num)
    have h2 : ((5 : ℕ) : ℂ) = 5 := by norm_num
    rw [h2] at this
    rw [this]
    rw [Complex.re_tsum]
    · congr 1; ext n
      have : (1 / (n : ℂ) ^ 5) = ((1 / (n : ℝ) ^ 5 : ℝ) : ℂ) := by push_cast; rfl
      rw [this, Complex.ofReal_re]
    · have := Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 5)
      have h3 := Complex.summable_ofReal.mpr this
      refine h3.congr ?_
      intro n; push_cast; rfl
  have hs : Summable (fun n : ℕ => 1 / (n : ℝ) ^ 5) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num)
  have hsplit := hs.sum_add_tsum_nat_add 101
  rw [hz]
  have hnn : 0 ≤ ∑' i : ℕ, 1 / ((i + 101 : ℕ) : ℝ) ^ 5 := tsum_nonneg (fun i => by positivity)
  have hle : ∑' i : ℕ, 1 / ((i + 101 : ℕ) : ℝ) ^ 5 ≤ g 99 / 4 := by
    apply Real.tsum_le_of_sum_range_le (fun i => by positivity)
    intro j
    have := partial_le j
    have : 0 ≤ g (99 + j) := by unfold g; positivity
    linarith
  constructor <;> linarith

theorem key : ∀ (a b : ℤ), 0 < b → b ≤ 10000 → (riemannZeta 5).re ≠ (a : ℝ) / b := by
  intro a b hb hb' h
  obtain ⟨hlo, hhi⟩ := zeta_bounds
  have hS : ((∑ n ∈ Finset.range 101, (1 : ℚ) / (n : ℚ) ^ 5 : ℚ) : ℝ) =
      ∑ n ∈ Finset.range 101, 1 / (n : ℝ) ^ 5 := by push_cast; rfl
  have q1 : (10369277526 : ℚ) / 10^10 ≤ ∑ n ∈ Finset.range 101, (1 : ℚ) / (n : ℚ) ^ 5 := by
    decide +kernel
  have q2 : (∑ n ∈ Finset.range 101, (1 : ℚ) / (n : ℚ) ^ 5) +
      1 / (99 * 100 * 101 * 102) / 4 ≤ (10369277552 : ℚ) / 10^10 := by
    decide +kernel
  have r1 : (10369277526 : ℝ) / 10^10 ≤ ∑ n ∈ Finset.range 101, 1 / (n : ℝ) ^ 5 := by
    have := (Rat.cast_le (K := ℝ)).mpr q1; push_cast at this; rw [← hS]; push_cast; exact this
  have r2 : (∑ n ∈ Finset.range 101, 1 / (n : ℝ) ^ 5) + g 99 / 4 ≤ (10369277552 : ℝ) / 10^10 := by
    have : g 99 = 1 / (99 * 100 * 101 * 102) := by unfold g; norm_num
    rw [this, ← hS]; have := (Rat.cast_le (K := ℝ)).mpr q2; push_cast at this ⊢; exact this
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have e1 : (10369277526 : ℝ) / 10^10 ≤ (a : ℝ) / b := h ▸ (r1.trans hlo)
  have e2 : (a : ℝ) / b ≤ (10369277552 : ℝ) / 10^10 := h ▸ (hhi.trans r2)
  rw [le_div_iff₀ hbR] at e1
  rw [div_le_iff₀ hbR] at e2
  have i1 : (10369277526 : ℤ) * b ≤ a * 10^10 := by
    have : ((10369277526 : ℤ) * b : ℝ) ≤ (a * 10^10 : ℤ) := by push_cast; linarith
    exact_mod_cast this
  have i2 : a * 10^10 ≤ (10369277552 : ℤ) * b := by
    have : ((a * 10^10 : ℤ) : ℝ) ≤ ((10369277552 : ℤ) * b : ℤ) := by push_cast; linarith
    exact_mod_cast this
  lift b to ℕ using hb.le
  have ha : 0 < a := by
    have : (0 : ℤ) < 10369277526 * (b : ℤ) := by positivity
    linarith [i1]
  lift a to ℕ using ha.le
  have i1' : 10369277526 * b ≤ a * 10^10 := by exact_mod_cast i1
  have i2' : a * 10^10 ≤ 10369277552 * b := by exact_mod_cast i2
  have hP := chk_sound 100 chk_all b (by exact_mod_cast hb) (by omega)
  simp only [P, decide_eq_true_eq] at hP
  norm_num at hP
  have hd : (b * 10369277526 + 9999999999) / 10000000000 < a + 1 :=
    (Nat.div_lt_iff_lt_mul (by norm_num)).mpr (by linarith)
  omega

end Zeta5Den

theorem solution (a b : ℤ) (hb : 0 < b) (h : b ≤ 10000) :
    (riemannZeta 5).re ≠ (a : ℝ) / b := Zeta5Den.key a b hb h
