-- Prove2me | solution 1 for KhintchineTwoRegime.sixProfile_endpoint
-- status  : ACCEPTED   (prove)
-- author  : @HaZeLnU7
-- created : 2026-11-28T16:15:44.13406+00:00
-- url     : https://prove2.me/submissions/ad1feb61-f3e2-4089-9b3c-6292977e3508

import Mathlib
import Definitions.hex_2b.hex_10.Def_KhintchineTwoRegime_sixProfile
import Definitions.hex_25.hex_85.Def_KhintchineTwoRegime_fourProfile
import Definitions.hex_7a.hex_78.Def_KhintchineTwoRegime_Abound

open KhintchineTwoRegime

theorem solution (n : ℕ) (hn : 4 ≤ n) :
    sixProfile n (Real.sqrt (2 - Real.sqrt 2)) =
      fourProfile n (Real.sqrt (2 - Real.sqrt 2)) ∧
    Abound ((2 - Real.sqrt (2 - Real.sqrt 2) ^ 2) / Real.sqrt 2) =
      1 / Real.sqrt 2 +
        (Real.sqrt (1 - Real.sqrt (2 - Real.sqrt 2) ^ 2 / 4) -
          Real.sqrt (2 - Real.sqrt 2)) *
          (Real.sqrt (2 - Real.sqrt 2) / (2 * Real.sqrt 2)) := by
  have hu2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu0 : 0 < Real.sqrt 2 := by positivity
  have hu1 : Real.sqrt 2 < 2 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hw2 : Real.sqrt (2 - Real.sqrt 2) ^ 2 = 2 - Real.sqrt 2 :=
    Real.sq_sqrt (by linarith)
  have hw4 : Real.sqrt (2 - Real.sqrt 2) ^ 4 = (2 - Real.sqrt 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, hw2]
  have hw0 : 0 ≤ Real.sqrt (2 - Real.sqrt 2) := Real.sqrt_nonneg _
  have hhalf : Real.sqrt (1 / 2) = Real.sqrt 2 / 2 := by
    rw [show (1 / 2 : ℝ) = (Real.sqrt 2 / 2) ^ 2 by rw [div_pow, hu2]; norm_num]
    exact Real.sqrt_sq (by positivity)
  have hvw : Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (1 - (2 - Real.sqrt 2) / 4)
      = Real.sqrt 2 / 2 := by
    rw [← Real.sqrt_mul (by linarith)]
    rw [show (2 - Real.sqrt 2) * (1 - (2 - Real.sqrt 2) / 4) = 1 / 2 by nlinarith]
    exact hhalf
  have hone : (2 - (2 - Real.sqrt 2)) / Real.sqrt 2 = 1 := by
    rw [show 2 - (2 - Real.sqrt 2) = Real.sqrt 2 by ring]; exact div_self hu0.ne'
  have hrad0 : (2 - Real.sqrt 2) - (2 - Real.sqrt 2) ^ 2 / 4 - 1 / 2 = 0 := by nlinarith
  constructor
  · funext i
    simp only [sixProfile, fourProfile]
    rw [hw4, hw2, hrad0, Real.sqrt_zero]
    split_ifs with h1 h2 h3 h4 <;> try rfl
    · first | (field_simp; done) | (field_simp; ring)
    · rw [div_mul_eq_mul_div, hvw]; first | (field_simp; done) | (field_simp; ring)
    · omega
    · omega
  · unfold Abound
    rw [hw2, hone]
    norm_num
    have e : (Real.sqrt (1 - (2 - Real.sqrt 2) / 4) - Real.sqrt (2 - Real.sqrt 2)) *
        (Real.sqrt (2 - Real.sqrt 2) / (2 * Real.sqrt 2))
        = (Real.sqrt (2 - Real.sqrt 2) * Real.sqrt (1 - (2 - Real.sqrt 2) / 4)
          - Real.sqrt (2 - Real.sqrt 2) ^ 2) / (2 * Real.sqrt 2) := by ring
    rw [e, hvw, hw2]
    field_simp
    nlinarith [hu2, hu0]
