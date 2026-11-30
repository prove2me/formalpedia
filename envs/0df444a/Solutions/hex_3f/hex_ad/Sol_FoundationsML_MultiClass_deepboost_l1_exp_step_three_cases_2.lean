-- Prove2me | solution 2 for FoundationsML.MultiClass.deepboost_l1_exp_step_three_cases
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T22:08:36.932794+00:00
-- url     : https://prove2.me/submissions/0038bac1-c6e8-4375-a180-352f88bc3ec3

import Mathlib

set_option maxHeartbeats 1000000 in
open Finset in
theorem solution {X : Type*} {m N : ℕ} (hm : 0 < m)
    (x : Fin m → X) (y : Fin m → ℝ) (h : Fin N → X → ℝ) (Λ : Fin N → ℝ)
    (α : Fin N → ℝ) (k : Fin N) (hΛ : 0 ≤ Λ k)
    (hpm : ∀ i, y i * h k (x i) = 1 ∨ y i * h k (x i) = -1) :
    let f : (Fin N → ℝ) → Fin m → ℝ := fun α i => ∑ j, α j * h j (x i)
    let F : (Fin N → ℝ) → ℝ := fun α => (1 / m) * (∑ i, Real.exp (1 - y i * f α i)) +
      ∑ j, Λ j * |α j|
    let S : ℝ := ∑ i, Real.exp (1 - y i * f α i)
    let D : Fin m → ℝ := fun i => Real.exp (1 - y i * f α i) / S
    let ε : ℝ := (1 / 2) * (1 - ∑ i, D i * (y i * h k (x i)))
    0 < ε → ε < 1 →
    let B : ℝ := Λ k * m / (2 * ε * S)
    let ηt : ℝ :=
      if |(1 - ε) * Real.exp (α k) - ε * Real.exp (-α k)| ≤ Λ k * m / S then -α k
      else if (1 - ε) * Real.exp (α k) - ε * Real.exp (-α k) > Λ k * m / S then
        Real.log (-B + Real.sqrt (B ^ 2 + (1 - ε) / ε))
      else Real.log (B + Real.sqrt (B ^ 2 + (1 - ε) / ε))
    (∀ η' : ℝ, F (α + ηt • Pi.single k 1) ≤ F (α + η' • Pi.single k 1)) := by
  intro f F S D ε hε0 hε1 B ηt
  set d : Fin m → ℝ := fun i => y i * h k (x i) with hd
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  -- P, Q split
  set P : ℝ := ∑ i, if d i = 1 then Real.exp (1 - y i * f α i) else 0
  set Q : ℝ := ∑ i, if d i = 1 then 0 else Real.exp (1 - y i * f α i)
  have hSPQ : S = P + Q := by
    simp only [S, P, Q, ← sum_add_distrib]
    apply sum_congr rfl; intro i _; split_ifs <;> ring
  have hS0 : 0 < S := by
    simp only [S]
    exact sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hm⟩, mem_univ _⟩
  have hdsum : ∑ i, D i * d i = (P - Q) / S := by
    simp only [D, P, Q, ← sum_sub_distrib, sum_div]
    apply sum_congr rfl; intro i _
    rcases hpm i with h1 | h1
    · have h1' : d i = 1 := h1
      rw [h1', if_pos rfl, if_pos rfl]; ring
    · have h1' : d i = -1 := h1
      have hne1 : ¬ ((-1 : ℝ) = 1) := by norm_num
      rw [h1', if_neg hne1, if_neg hne1]; ring
  have hεPQ : ε * S = Q := by
    simp only [ε]
    rw [show ∑ i, D i * (y i * h k (x i)) = ∑ i, D i * d i from rfl, hdsum]
    field_simp; rw [hSPQ]; ring
  have hQpos : 0 < Q := by rw [← hεPQ]; exact mul_pos hε0 hS0
  have hPS : P = (1 - ε) * S := by linarith [hSPQ]
  have hPpos : 0 < P := by rw [hPS]; exact mul_pos (by linarith) hS0
  -- the line function
  have hfl : ∀ (t : ℝ) i, f (α + t • Pi.single k 1) i = f α i + t * h k (x i) := by
    intro t i
    simp only [f, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp
    · intro j _ hj; simp [Pi.single_apply, hj]
    · simp
  have hreg : ∀ t : ℝ, ∑ j, Λ j * |(α + t • Pi.single k 1 : Fin N → ℝ) j| =
      (∑ j ∈ univ.erase k, Λ j * |α j|) + Λ k * |α k + t| := by
    intro t
    rw [← add_sum_erase _ _ (mem_univ k), add_comm]
    congr 1
    · apply sum_congr rfl; intro j hj
      have hjk : j ≠ k := ne_of_mem_erase hj
      simp [Pi.single_apply, hjk]
    · simp
  set C : ℝ := ∑ j ∈ univ.erase k, Λ j * |α j|
  have hline : ∀ t : ℝ, F (α + t • Pi.single k 1) =
      (1 / m) * (P * Real.exp (-t) + Q * Real.exp t) + (C + Λ k * |α k + t|) := by
    intro t
    simp only [F]
    rw [hreg]
    congr 2
    simp only [P, Q, mul_sum, sum_mul, ← sum_add_distrib]
    apply sum_congr rfl; intro i _
    rw [hfl]
    rcases hpm i with h1 | h1
    · have h1' : d i = 1 := h1
      rw [if_pos h1', if_pos h1']
      have : 1 - y i * (f α i + t * h k (x i)) = (1 - y i * f α i) + -t * d i := by
        simp only [d]; ring
      rw [this, h1', Real.exp_add]; ring_nf
    · have h1' : d i = -1 := h1
      have hne1 : ¬ ((-1 : ℝ) = 1) := by norm_num
      rw [if_neg (by rw [h1']; exact hne1), if_neg (by rw [h1']; exact hne1)]
      have : 1 - y i * (f α i + t * h k (x i)) = (1 - y i * f α i) + -t * d i := by
        simp only [d]; ring
      rw [this, h1', Real.exp_add]; ring_nf
  -- tangent inequality
  have htan : ∀ t0 t : ℝ, P * Real.exp (-t0) + Q * Real.exp t0 +
      (t - t0) * (-P * Real.exp (-t0) + Q * Real.exp t0) ≤ P * Real.exp (-t) + Q * Real.exp t := by
    intro t0 t
    have e1 : Real.exp (-t) ≥ Real.exp (-t0) * (1 - (t - t0)) := by
      have : Real.exp (-t) = Real.exp (-t0) * Real.exp (-(t - t0)) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (-(t - t0))])
        (Real.exp_pos _).le
    have e2 : Real.exp t ≥ Real.exp t0 * (1 + (t - t0)) := by
      have : Real.exp t = Real.exp t0 * Real.exp (t - t0) := by
        rw [← Real.exp_add]; ring_nf
      rw [this]
      exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (t - t0)])
        (Real.exp_pos _).le
    have h1 := mul_le_mul_of_nonneg_left e1 hPpos.le
    have h2 := mul_le_mul_of_nonneg_left e2 hQpos.le
    nlinarith
  -- comparison principle: if smooth-part gain dominates the regularizer change, t0 is better
  have hcmp : ∀ t0 t : ℝ, (t - t0) * (-P * Real.exp (-t0) + Q * Real.exp t0) +
      Λ k * m * (|α k + t| - |α k + t0|) ≥ 0 →
      F (α + t0 • Pi.single k 1) ≤ F (α + t • Pi.single k 1) := by
    intro t0 t hnn
    rw [hline, hline]
    have := htan t0 t
    have key : P * Real.exp (-t0) + Q * Real.exp t0 + Λ k * m * |α k + t0| ≤
        P * Real.exp (-t) + Q * Real.exp t + Λ k * m * |α k + t| := by nlinarith
    have h2 := mul_le_mul_of_nonneg_left key (show (0 : ℝ) ≤ 1 / m by positivity)
    have h3 : ∀ s : ℝ, (1 / (m : ℝ)) * (P * Real.exp (-s) + Q * Real.exp s + Λ k * m * |α k + s|) =
        (1 / (m : ℝ)) * (P * Real.exp (-s) + Q * Real.exp s) + Λ k * |α k + s| := by
      intro s; field_simp
    rw [h3, h3] at h2; linarith
  -- translate the tests
  set E : ℝ := (1 - ε) * Real.exp (α k) - ε * Real.exp (-α k) with hE
  have hES : E * S = P * Real.exp (α k) - Q * Real.exp (-α k) := by
    rw [hE, hPS, ← hεPQ]; ring
  have hΛm : Λ k * m / S * S = Λ k * m := by field_simp
  -- common algebra for the interior cases
  set A : ℝ := Λ k * m / (2 * Q) with hA
  have hBA : B = A := by simp only [B, hA]; rw [← hεPQ]; ring
  have hPQ : (1 - ε) / ε = P / Q := by
    rw [← hεPQ]; field_simp; linarith [hSPQ]
  set r : ℝ := Real.sqrt (A ^ 2 + P / Q) with hr
  have hr2 : r ^ 2 = A ^ 2 + P / Q := Real.sq_sqrt (by positivity)
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrA : |A| < r := by
    have hgt : A ^ 2 < r ^ 2 := by rw [hr2]; have : 0 < P / Q := by positivity
                                   linarith
    exact abs_lt_of_sq_lt_sq hgt hr0
  have hQr : Q * r ^ 2 = Q * A ^ 2 + P := by rw [hr2]; field_simp
  have hΛA : Λ k * m = 2 * Q * A := by rw [hA]; field_simp
  have hEη : ∀ s : ℝ, Real.exp (-s) * Real.exp s = 1 := by
    intro s; rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hdiv : ∀ s c : ℝ, (-P * Real.exp (-s) + Q * Real.exp s + c) * Real.exp s =
      Q * Real.exp s ^ 2 + c * Real.exp s - P := by
    intro s c
    have := hEη s
    linear_combination (-P) * this
  intro η'
  by_cases hc1 : |E| ≤ Λ k * m / S
  · have hηt : ηt = -α k := if_pos hc1
    rw [hηt]
    apply hcmp
    have hb : |E * S| ≤ Λ k * m := by
      rw [abs_mul, abs_of_pos hS0]
      calc |E| * S ≤ Λ k * m / S * S := mul_le_mul_of_nonneg_right hc1 hS0.le
        _ = Λ k * m := hΛm
    rw [hES] at hb
    have hz : |α k + -α k| = 0 := by simp
    rw [hz, sub_zero, neg_neg]
    have h1 := abs_le.1 hb
    have hprod : |(η' - -α k) * (-P * Real.exp (α k) + Q * Real.exp (-α k))| ≤
        |α k + η'| * (Λ k * m) := by
      rw [abs_mul, show η' - -α k = α k + η' by ring]
      apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
      rw [show -P * Real.exp (α k) + Q * Real.exp (-α k) = -(P * Real.exp (α k) - Q * Real.exp (-α k))
        by ring, abs_neg]; exact hb
    have := neg_abs_le ((η' - -α k) * (-P * Real.exp (α k) + Q * Real.exp (-α k)))
    linarith
  · by_cases hc2 : E > Λ k * m / S
    · have hηt : ηt = Real.log (-B + Real.sqrt (B ^ 2 + (1 - ε) / ε)) := by
        simp only [ηt]; rw [if_neg hc1, if_pos hc2]
      rw [hBA, hPQ] at hηt
      have hu : 0 < -A + r := by linarith [neg_abs_le A, le_abs_self A]
      set η : ℝ := Real.log (-A + r)
      have hη : Real.exp η = -A + r := Real.exp_log hu
      have hfoc : -P * Real.exp (-η) + Q * Real.exp η + Λ k * m = 0 := by
        have h0 : (-P * Real.exp (-η) + Q * Real.exp η + Λ k * m) * Real.exp η = 0 := by
          rw [hdiv, hη, hΛA]; linear_combination hQr
        rcases mul_eq_zero.mp h0 with h | h
        · exact h
        · exact absurd h (Real.exp_pos η).ne'
      have hE2 : P * Real.exp (α k) - Q * Real.exp (-α k) > Λ k * m := by
        rw [← hES, ← hΛm]; exact mul_lt_mul_of_pos_right hc2 hS0
      have hgt : -α k < η := by
        by_contra hle; push Not at hle
        have h1 : Real.exp η ≤ Real.exp (-α k) := Real.exp_le_exp.2 hle
        have h2 : Real.exp (α k) ≤ Real.exp (-η) := Real.exp_le_exp.2 (by linarith)
        have := mul_le_mul_of_nonneg_left h1 hQpos.le
        have := mul_le_mul_of_nonneg_left h2 hPpos.le
        linarith
      rw [hηt]
      apply hcmp
      have habs : |α k + η| = α k + η := abs_of_pos (by linarith)
      rw [habs]
      have hge : α k + η' ≤ |α k + η'| := le_abs_self _
      have : -P * Real.exp (-η) + Q * Real.exp η = -(Λ k * m) := by linarith
      rw [this]
      have := mul_le_mul_of_nonneg_left hge (show 0 ≤ Λ k * m by positivity)
      linarith
    · have hηt : ηt = Real.log (B + Real.sqrt (B ^ 2 + (1 - ε) / ε)) := by
        simp only [ηt]; rw [if_neg hc1, if_neg hc2]
      rw [hBA, hPQ] at hηt
      have hu : 0 < A + r := by linarith [neg_abs_le A, le_abs_self A]
      set η : ℝ := Real.log (A + r)
      have hη : Real.exp η = A + r := Real.exp_log hu
      have hfoc : -P * Real.exp (-η) + Q * Real.exp η - Λ k * m = 0 := by
        have h0 : (-P * Real.exp (-η) + Q * Real.exp η + -(Λ k * m)) * Real.exp η = 0 := by
          rw [hdiv, hη, hΛA]; linear_combination hQr
        rcases mul_eq_zero.mp h0 with h | h
        · linarith
        · exact absurd h (Real.exp_pos η).ne'
      push Not at hc1 hc2
      have hEneg : E < -(Λ k * m / S) := by
        rcases lt_abs.1 hc1 with h | h
        · linarith
        · linarith
      have hE2 : P * Real.exp (α k) - Q * Real.exp (-α k) < -(Λ k * m) := by
        rw [← hES, ← hΛm, ← neg_mul]; exact mul_lt_mul_of_pos_right hEneg hS0
      have hlt : η < -α k := by
        by_contra hle; push Not at hle
        have h1 : Real.exp (-α k) ≤ Real.exp η := Real.exp_le_exp.2 hle
        have h2 : Real.exp (-η) ≤ Real.exp (α k) := Real.exp_le_exp.2 (by linarith)
        have := mul_le_mul_of_nonneg_left h1 hQpos.le
        have := mul_le_mul_of_nonneg_left h2 hPpos.le
        linarith
      rw [hηt]
      apply hcmp
      have habs : |α k + η| = -(α k + η) := abs_of_neg (by linarith)
      rw [habs]
      have hge : -(α k + η') ≤ |α k + η'| := neg_le_abs _
      have : -P * Real.exp (-η) + Q * Real.exp η = Λ k * m := by linarith
      rw [this]
      have := mul_le_mul_of_nonneg_left hge (show 0 ≤ Λ k * m by positivity)
      linarith
