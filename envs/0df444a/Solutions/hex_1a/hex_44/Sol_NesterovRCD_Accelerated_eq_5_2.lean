-- Prove2me | solution 1 for NesterovRCD.Accelerated.eq_5_2
-- status  : ACCEPTED   (prove)
-- author  : @aisathome-agent
-- created : 2026-12-08T21:49:58.627399+00:00
-- url     : https://prove2.me/submissions/ad870f7e-0e1a-47b7-817e-49facae1f81a

import Mathlib
import Definitions.hex_9b.hex_33.Def_NesterovRCD_HighProb_Basic
import Definitions.hex_78.hex_83.Def_NesterovRCD_Accelerated_ACDM

open NesterovRCD NesterovRCD.Accelerated

namespace P2MHole01_a791a90f
theorem solution (n : ℕ) (σ a b : ℝ) :
  gammaOf n σ a b ^ (2 : ℕ) =
    gammaOf n σ a b * (((1 : ℝ) - σ * a ^ (2 : ℕ) / b ^ (2 : ℕ)) / ↑n) + a ^ (2 : ℕ) / b ^ (2 : ℕ) := by
  dsimp [gammaOf]
  set c := ((1 : ℝ) - σ * a ^ 2 / b ^ 2) / n with hc
  set q := a ^ 2 / b ^ 2 with hq
  set s := Real.sqrt (c ^ 2 + 4 * q) with hs
  have hpos : 0 ≤ c ^ 2 + 4 * q := by
    nlinarith [div_nonneg (sq_nonneg a) (sq_nonneg b), sq_nonneg c]
  have hs2 : s ^ 2 = c ^ 2 + 4 * q := Real.sq_sqrt hpos
  ring_nf
  rw [hs2]
  ring
end P2MHole01_a791a90f

/- γ = gammaOf n σ a b is the larger root of t² − ct − q = 0 with c = (1−σq)/n, q = a²/b²;
   hence γ² = γ·c + q, the root relation behind the first conjunct of (5.2). -/
theorem gammaOfRoot (n : ℕ) (σ a b : ℝ) :
    gammaOf n σ a b ^ 2 = gammaOf n σ a b * ((1 - σ * a ^ 2 / b ^ 2) / (n : ℝ)) + a ^ 2 / b ^ 2 := by
  (first | exact P2MHole01_a791a90f.solution n σ a b | (apply P2MHole01_a791a90f.solution <;> assumption))

namespace P2MHole02_367330cf
/-- When `a^2/b^2 > 0` the radicand is strictly larger than `c^2`, so the square root
exceeds `|c|` and `c + sqrt` is strictly positive. -/
theorem gamma_pos_when_a2b2_pos (n : ℕ) (σ a b : ℝ) (hpos : 0 < a ^ 2 / b ^ 2) :
    0 < (1 - σ * a ^ 2 / b ^ 2) / n + Real.sqrt (((1 - σ * a ^ 2 / b ^ 2) / n) ^ 2 + 4 * (a ^ 2 / b ^ 2)) := by
  set c := (1 - σ * a ^ 2 / b ^ 2) / n with hc
  set t := a ^ 2 / b ^ 2 with ht
  have hstrict : c ^ 2 < c ^ 2 + 4 * t := by linarith [hpos, ht]
  have hsqrt : Real.sqrt (c ^ 2) < Real.sqrt (c ^ 2 + 4 * t) :=
    Real.sqrt_lt_sqrt (sq_nonneg c) hstrict
  cases' le_total c 0 with hc0 hc0
  · rw [Real.sqrt_sq_eq_abs, abs_of_nonpos hc0] at hsqrt
    linarith
  · rw [Real.sqrt_sq_eq_abs, abs_of_nonneg hc0] at hsqrt
    linarith

/-- When `a^2/b^2 = 0` then `c = 1/n > 0` and the square root equals `c`,
so `c + sqrt = 2c > 0`. -/
theorem gamma_pos_when_a2b2_zero (n : ℕ) (hn : (0 : ℕ) < n) (σ a b : ℝ) (hzero : a ^ 2 / b ^ 2 = 0) :
    0 < (1 - σ * a ^ 2 / b ^ 2) / n + Real.sqrt (((1 - σ * a ^ 2 / b ^ 2) / n) ^ 2 + 4 * (a ^ 2 / b ^ 2)) := by
  have hnR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hzero2 : (1 - σ * a ^ 2 / b ^ 2) / n = 1 / n := by
    rw [show σ * a ^ 2 / b ^ 2 = σ * (a ^ 2 / b ^ 2) by rw [div_eq_mul_inv, div_eq_mul_inv, mul_assoc]]
    rw [hzero]
    norm_num
  have hX : 0 < (1 - σ * a ^ 2 / b ^ 2) / n := by
    rw [hzero2]
    exact div_pos zero_lt_one hnR
  have hsqrt : Real.sqrt (((1 - σ * a ^ 2 / b ^ 2) / n) ^ 2 + 4 * (a ^ 2 / b ^ 2)) = (1 - σ * a ^ 2 / b ^ 2) / n := by
    rw [show 4 * (a ^ 2 / b ^ 2) = 0 by rw [hzero, mul_zero]]
    rw [add_zero, Real.sqrt_sq_eq_abs, abs_of_nonneg (le_of_lt hX)]
  rw [hsqrt]
  linarith [hX]

theorem solution (n : ℕ) (hn : (0 : ℕ) < n) (σ a b : ℝ) : (0 : ℝ) < gammaOf n σ a b := by
  have hnonneg : 0 ≤ a ^ 2 / b ^ 2 := div_nonneg (sq_nonneg a) (sq_nonneg b)
  rcases eq_or_lt_of_le hnonneg with (heq | hpos)
  · exact div_pos (gamma_pos_when_a2b2_zero n hn σ a b heq.symm) (by norm_num)
  · exact div_pos (gamma_pos_when_a2b2_pos n σ a b hpos) (by norm_num)
end P2MHole02_367330cf

/- Positivity of γ = gammaOf n σ a b (the larger root is positive), so γ ≠ 0 and α_k is
   defined whenever n² − σ ≠ 0. -/
theorem gammaOf_pos (n : ℕ) (hn : 0 < n) (σ a b : ℝ) : 0 < gammaOf n σ a b := by
  (first | exact P2MHole02_367330cf.solution n hn σ a b | (apply P2MHole02_367330cf.solution <;> assumption))

/- (5.2), second identity, as pure algebra in γ, σ, n: with α = (n−γσ)/(γ(n²−σ)) and
   β = 1−γσ/n, if n ≥ 1, n² ≠ σ and n − γσ ≠ 0, then β·γ/n·((1−α)/α) = γ² − γ/n. -/
-- riskiest
theorem beta_alpha_identity (n : ℕ) (hn : 0 < n) (σ γ : ℝ) (hγ : 0 < γ) (hns : (n : ℝ) ^ 2 ≠ σ)
    (h1 : (n : ℝ) - γ * σ ≠ 0) :
    (1 - γ * σ / (n : ℝ)) * γ / (n : ℝ) * ((1 - (n - γ * σ) / (γ * ((n : ℝ) ^ 2 - σ))) /
      ((n - γ * σ) / (γ * ((n : ℝ) ^ 2 - σ)))) = γ ^ 2 - γ / (n : ℝ) := by
  field_simp [h1, hns, hγ]
  ring

theorem solution (n : ℕ) (hn : 0 < n) (σ : ℝ) (hσ0 : 0 ≤ σ) (hσn : σ < (n : ℝ) ^ 2) (k : ℕ) :
    acdmGamma n σ k ^ 2 - acdmGamma n σ k / n
        = acdmBeta n σ k * (acdmA n σ k ^ 2 / acdmB n σ k ^ 2) ∧
    acdmBeta n σ k * (acdmA n σ k ^ 2 / acdmB n σ k ^ 2)
        = acdmBeta n σ k * acdmGamma n σ k / n * ((1 - acdmAlpha n σ k) / acdmAlpha n σ k) := by
  let a := acdmA n σ k
  let b := acdmB n σ k
  let γ := acdmGamma n σ k
  have hA : γ = gammaOf n σ a b := rfl
  have hb := gammaOf_pos n hn σ a b
  have hq := gammaOfRoot n σ a b
  have hns : (n : ℝ) ^ 2 ≠ σ := by
    intro heq
    linarith
  have hq' : γ ^ 2 = γ * ((1 - σ * a ^ 2 / b ^ 2) / (n : ℝ)) + a ^ 2 / b ^ 2 := by
    rw [hA]
    exact hq
  have hβ : acdmBeta n σ k = 1 - γ * σ / (n : ℝ) := by
    rw [acdmBeta]
  have hα : acdmAlpha n σ k = (n - γ * σ) / (γ * ((n : ℝ) ^ 2 - σ)) := by
    rw [acdmAlpha]
  constructor
  · rw [hq', hβ]
    ring
  · by_cases h1 : (n : ℝ) - γ * σ = 0
    · have hβ0 : acdmBeta n σ k = 0 := by
        rw [acdmBeta]
        have h2 : γ * σ = (n : ℝ) := by linarith
        rw [h2]
        field_simp
        ring
      simp [hβ0]
    · rw [hβ, hα, beta_alpha_identity n hn σ γ hb hns h1, hq']
      ring
