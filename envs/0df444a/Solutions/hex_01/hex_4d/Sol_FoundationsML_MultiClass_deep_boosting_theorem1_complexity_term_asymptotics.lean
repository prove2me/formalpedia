-- Prove2me | solution 1 for FoundationsML.MultiClass.deep_boosting_theorem1_complexity_term_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T21:16:39.135561+00:00
-- url     : https://prove2.me/submissions/50fc2f00-fb65-4f55-b22c-1308f8e5aade

import Mathlib

open Filter Asymptotics in
theorem solution (c p : ℕ) (hc : 2 ≤ c) (hp : 2 ≤ p) (ρ δ : ℝ) (hρ : 0 < ρ) (hδ : 0 < δ) :
    let G : ℕ → ℝ := fun m => 2 / (c * ρ) * Real.sqrt (Real.log p / m) +
      Real.sqrt (⌈4 / ρ ^ 2 * Real.log ((c : ℝ) ^ 2 * ρ ^ 2 * m / (4 * Real.log p))⌉₊ * Real.log p / m +
        Real.log (2 / δ) / (2 * m))
    G =O[atTop] (fun m : ℕ =>
      Real.sqrt (Real.log p / (ρ ^ 2 * m) * Real.log (ρ ^ 2 * (c : ℝ) ^ 2 * m / (4 * Real.log p)))) := by
  intro G
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hc0 : (0 : ℝ) < c := by exact_mod_cast (show 0 < c by omega)
  set a : ℝ := (c : ℝ) ^ 2 * ρ ^ 2 / (4 * Real.log p) with ha
  have ha0 : 0 < a := by positivity
  set K : ℝ := (4 / ρ ^ 2 + 1) * Real.log p + |Real.log (2 / δ)| with hK
  have hK0 : 0 ≤ K := by positivity
  set s : ℝ := Real.sqrt (Real.log p / ρ ^ 2) with hs
  have hs0 : 0 < s := Real.sqrt_pos.2 (by positivity)
  set C : ℝ := 2 / (c * ρ) * Real.sqrt (Real.log p) + Real.sqrt K with hC
  refine IsBigO.of_bound (C / s) (eventually_atTop.2 ⟨⌈Real.exp 1 / a⌉₊ + 1, fun m hm => ?_⟩)
  have hm1 : (⌈Real.exp 1 / a⌉₊ : ℝ) + 1 ≤ m := by exact_mod_cast hm
  have hmpos : (0 : ℝ) < m := by linarith [Nat.cast_nonneg (α := ℝ) ⌈Real.exp 1 / a⌉₊]
  have ham : Real.exp 1 ≤ a * m := by
    have := Nat.le_ceil (Real.exp 1 / a)
    rw [div_le_iff₀ ha0] at this; nlinarith
  set Λ : ℝ := Real.log (a * m) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ, Real.le_log_iff_exp_le (by positivity)]; exact ham
  have e1 : (c : ℝ) ^ 2 * ρ ^ 2 * m / (4 * Real.log p) = a * m := by rw [ha]; ring
  have e2 : ρ ^ 2 * (c : ℝ) ^ 2 * m / (4 * Real.log p) = a * m := by rw [ha]; ring
  set u : ℝ := Real.sqrt (Λ / m) with hu
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  -- target = s * u
  have htarget : Real.sqrt (Real.log p / (ρ ^ 2 * m) * Real.log (ρ ^ 2 * (c : ℝ) ^ 2 * m / (4 * Real.log p)))
      = s * u := by
    rw [e2, hs, hu, ← Real.sqrt_mul (by positivity)]; congr 1; rw [hΛ]; field_simp
  -- bound G
  have hG1 : Real.sqrt (Real.log p / m) ≤ Real.sqrt (Real.log p) * u := by
    rw [hu, ← Real.sqrt_mul hlp.le]
    apply Real.sqrt_le_sqrt
    rw [mul_div_assoc']
    apply div_le_div_of_nonneg_right _ hmpos.le
    nlinarith
  have hceil : (⌈4 / ρ ^ 2 * Λ⌉₊ : ℝ) ≤ (4 / ρ ^ 2 + 1) * Λ := by
    have := (Nat.ceil_lt_add_one (show 0 ≤ 4 / ρ ^ 2 * Λ by positivity)).le
    nlinarith
  have hG2 : Real.sqrt (⌈4 / ρ ^ 2 * Real.log ((c : ℝ) ^ 2 * ρ ^ 2 * m / (4 * Real.log p))⌉₊ *
      Real.log p / m + Real.log (2 / δ) / (2 * m)) ≤ Real.sqrt K * u := by
    rw [e1, ← hΛ, hu, ← Real.sqrt_mul hK0]
    apply Real.sqrt_le_sqrt
    have h1 : (⌈4 / ρ ^ 2 * Λ⌉₊ : ℝ) * Real.log p / m ≤ (4 / ρ ^ 2 + 1) * Real.log p * Λ / m := by
      apply div_le_div_of_nonneg_right _ hmpos.le; nlinarith
    have h2 : Real.log (2 / δ) / (2 * m) ≤ |Real.log (2 / δ)| * Λ / m := by
      rw [div_le_div_iff₀ (by positivity) hmpos]
      have hl1 := le_abs_self (Real.log (2 / δ))
      have hl2 := abs_nonneg (Real.log (2 / δ))
      have hA : |Real.log (2 / δ)| * m ≤ |Real.log (2 / δ)| * Λ * (2 * m) := by
        have : (m : ℝ) ≤ Λ * (2 * m) := by nlinarith
        calc |Real.log (2 / δ)| * m ≤ |Real.log (2 / δ)| * (Λ * (2 * m)) :=
              mul_le_mul_of_nonneg_left this hl2
          _ = _ := by ring
      have hB : Real.log (2 / δ) * m ≤ |Real.log (2 / δ)| * m :=
        mul_le_mul_of_nonneg_right hl1 hmpos.le
      linarith
    have h3 : K * (Λ / m) = (4 / ρ ^ 2 + 1) * Real.log p * Λ / m + |Real.log (2 / δ)| * Λ / m := by
      rw [hK]; ring
    linarith
  have hGle : G m ≤ C * u := by
    simp only [G]
    have := mul_le_mul_of_nonneg_left hG1 (show 0 ≤ 2 / (c * ρ) by positivity)
    rw [hC]; nlinarith
  have hG0 : 0 ≤ G m := by simp only [G]; positivity
  rw [Real.norm_of_nonneg hG0, htarget, Real.norm_of_nonneg (by positivity)]
  calc G m ≤ C * u := hGle
    _ = C / s * (s * u) := by field_simp
