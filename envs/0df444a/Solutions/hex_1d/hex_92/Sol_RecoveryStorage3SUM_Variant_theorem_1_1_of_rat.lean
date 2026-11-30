-- Prove2me | solution 1 for RecoveryStorage3SUM.Variant.theorem_1_1_of_rat
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T12:35:00.965905+00:00
-- url     : https://prove2.me/submissions/50b59db9-5a14-4752-8bab-366da8b61487

import Mathlib
import Definitions.hex_e6.hex_93.Def_MatroidSensOracle_WordRAM
import Definitions.hex_f6.hex_e2.Def_RecoveryStorage3SUM_Adaptive_Protocol
import Theorems.hex_48.hex_02.Thm_RecoveryStorage3SUM_Variant_theorem_1_1_rat

set_option autoImplicit false

open MatroidSensOracle RecoveryStorage3SUM.Adaptive in
theorem solution (ε : ℝ) (q : ℚ) (hεq : ε = q) (hε₀ : 0 ≤ ε) (hε₁ : ε ≤ 1 / 2)
    (H κ q' : ℕ) (hH : 1 ≤ H) (hq : 1 ≤ q') (d : ℝ) (hd : 0 < d) :
    ∃ (b e : ℕ) (C : ℝ) (D : Oracle), 0 < b ∧ 0 < C ∧ CoinFree D.query ∧
      ∀ (n : ℕ) (as bs : List ℤ), LegalInput H κ n as bs →
        D.PrepWithin (wordWidth b n) (prepInput as bs) (softSteps C 2 e n)
            (softBound C (2 - ε) e n) ∧
          coinLaw {ω : Coins | ¬ PreprocessingSucceeds D H κ q' n (wordWidth b n)
              (softSteps C 2 e n) (softSteps C (3 / 2 + ε) e n) as bs ω} ≤
            ENNReal.ofReal (((n : ℝ) + 2) ^ (-d)) := by
  have hq0 : (0 : ℚ) ≤ q := by exact_mod_cast (hεq ▸ hε₀ : (0 : ℝ) ≤ (q : ℝ))
  have hq1 : q ≤ 1 / 2 := by
    have : (q : ℝ) ≤ ((1 / 2 : ℚ) : ℝ) := by push_cast; exact hεq ▸ hε₁
    exact Rat.cast_le.mp this
  have hnum : 0 ≤ q.num := Rat.num_nonneg.mpr hq0
  set a : ℕ := q.num.toNat with ha
  set c : ℕ := q.den with hc
  have hc0 : 0 < c := q.den_pos
  have haq : (a : ℚ) / c = q := by
    have h1 : ((a : ℤ) : ℚ) = (q.num : ℚ) := by rw [ha, Int.toNat_of_nonneg hnum]
    rw [show ((a : ℕ) : ℚ) = ((a : ℤ) : ℚ) by push_cast; rfl, h1, hc]
    exact Rat.num_div_den q
  have hac : 2 * a ≤ c := by
    have h1 : (a : ℚ) ≤ c / 2 := by
      have hcq : (0 : ℚ) < c := by exact_mod_cast hc0
      rw [← haq] at hq1
      rw [div_le_iff₀ hcq] at hq1
      linarith
    have : ((2 * a : ℕ) : ℚ) ≤ (c : ℚ) := by push_cast; linarith
    exact_mod_cast this
  have hεac : ε = (a : ℝ) / c := by
    rw [hεq, ← haq]; push_cast; rfl
  subst hεac
  exact RecoveryStorage3SUM.Variant.theorem_1_1_rat a c hc0 hac H κ q' hH hq d hd
