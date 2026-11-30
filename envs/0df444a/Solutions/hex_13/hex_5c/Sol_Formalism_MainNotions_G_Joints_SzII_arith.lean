-- Prove2me | solution 1 for Formalism.MainNotions.G.Joints.SzII_arith
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T20:25:15.93514+00:00
-- url     : https://prove2.me/submissions/03470f1e-a16c-4a4c-88e7-9630a8993acc

import Definitions.hex_ec.hex_c5.Def_Formalism_SharpRestriction_GrowthBounds_Joints
import Definitions.hex_fe.hex_02.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_MeanNum
import Definitions.hex_c1.hex_81.Def_Development_AutomorphicArithmetic_CyclotomicBounds_NotInert
import Definitions.hex_c0.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_SizesAtRecord

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism.MainNotions Formalism.MainNotions.AuxBlock8
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.Joints
namespace Formalism.MainNotions.G.Joints
theorem _root_.solution (x sz k r N n' Q5 DIIc c c0 XA E2 b' R : ℝ) (hx : 500 ≤ x) (hsz0 : 0 ≤ sz) (hk0 : 0 ≤ k)
    (hr0 : 0 ≤ r) (hN0 : 0 ≤ N) (hn0 : 0 ≤ n') (hQ0 : 0 ≤ Q5) (hD0 : 0 ≤ DIIc) (hc0 : 0 ≤ c) (hc00 : 0 ≤ c0)
    (hsz : sz ≤ x) (hk : k ≤ x ^ 6) (hr : r ≤ x) (hN : N ≤ x ^ 3) (hn : n' ≤ x ^ 3) (hQ : Q5 ≤ E2)
    (hD : DIIc ≤ x ^ 18 * b') (hc : c ≤ b') (hc0' : c0 ≤ 5 * b') (hb : 1 ≤ b') (hXA : XA = x ^ 26)
    (hR : x ^ 69 * (E2 * b') ≤ R) :
    sz * k ^ 3 * r ^ 2 * N * Q5 * (8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c)) * XA ≤ R := by

  have hx0 : (0:ℝ) ≤ x := by linarith
  have hx1 : (1:ℝ) ≤ x := by linarith
  have hb0 : (0:ℝ) ≤ b' := by linarith
  have hX0 : 0 ≤ x * (x ^ 6) ^ 3 := mul_nonneg hx0 (pow_nonneg (pow_nonneg hx0 6) 3)
  have hX1 : 0 ≤ x * (x ^ 6) ^ 3 * x ^ 2 := mul_nonneg hX0 (pow_nonneg hx0 2)
  have hP : sz * k ^ 3 * r ^ 2 * N ≤ x * (x ^ 6) ^ 3 * x ^ 2 * x ^ 3 :=
    mul_le_mul (mul_le_mul (mul_le_mul hsz (pow_le_pow_left₀ hk0 hk 3) (pow_nonneg hk0 3) hx0)
      (pow_le_pow_left₀ hr0 hr 2) (sq_nonneg r) hX0) hN hN0 hX1
  have h_rNc0 : r * N * c0 ≤ x * x ^ 3 * (5 * b') :=
    mul_le_mul (mul_le_mul hr hN hN0 hx0) hc0' hc00 (mul_nonneg hx0 (pow_nonneg hx0 3))
  have h_rnc : 2 * r * n' * c ≤ 2 * x * x ^ 3 * b' :=
    mul_le_mul (mul_le_mul (by linarith) hn hn0 (by linarith)) hc hc0
      (mul_nonneg (by linarith) (pow_nonneg hx0 3))
  have hx14 : (15:ℝ) ≤ x ^ 14 := by
    have := pow_le_pow_right₀ hx1 (by norm_num : 1 ≤ 14)
    rw [pow_one] at this
    linarith
  have hx4b : 0 ≤ x ^ 4 * b' := mul_nonneg (pow_nonneg hx0 4) hb0
  have h15a : 15 * (x ^ 4 * b') ≤ x ^ 14 * (x ^ 4 * b') := mul_le_mul_of_nonneg_right hx14 hx4b
  have h15b : x ^ 14 * (x ^ 4 * b') = x ^ 18 * b' := by ring
  have h15c : 1 ≤ x ^ 4 * b' := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hx1) hb
  have hI : 8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c) ≤ 9 * x ^ 18 * b' := by
    linarith [hD, h_rNc0, h_rnc, h15a, h15b, h15c]
  have hI0 : 0 ≤ 8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c) := by
    have : 0 ≤ r * N * c0 := mul_nonneg (mul_nonneg hr0 hN0) hc00
    have : 0 ≤ 2 * r * n' * c := mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hr0) hn0) hc0
    linarith
  have hE0 : 0 ≤ E2 := le_trans hQ0 hQ
  have hQI : Q5 * (8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c)) ≤ E2 * (9 * x ^ 18 * b') :=
    mul_le_mul hQ hI hI0 hE0
  have hPQI : sz * k ^ 3 * r ^ 2 * N * Q5 * (8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c)) ≤
      x * (x ^ 6) ^ 3 * x ^ 2 * x ^ 3 * (E2 * (9 * x ^ 18 * b')) := by
    calc sz * k ^ 3 * r ^ 2 * N * Q5 * (8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c))
        = (sz * k ^ 3 * r ^ 2 * N) * (Q5 * (8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c))) := by ring
      _ ≤ _ := mul_le_mul hP hQI (mul_nonneg hQ0 hI0) (mul_nonneg hX1 (pow_nonneg hx0 3))
  have hEb : 0 ≤ E2 * b' := mul_nonneg hE0 hb0
  have h9 : 9 * x ^ 68 ≤ x ^ 69 := by
    have : x ^ 69 = x * x ^ 68 := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg hx0 68)
  rw [hXA]
  calc sz * k ^ 3 * r ^ 2 * N * Q5 * (8 * (DIIc + 1) + (r * N * c0 + 2 * r * n' * c)) * x ^ 26
      ≤ x * (x ^ 6) ^ 3 * x ^ 2 * x ^ 3 * (E2 * (9 * x ^ 18 * b')) * x ^ 26 :=
        mul_le_mul_of_nonneg_right hPQI (pow_nonneg hx0 26)
    _ = 9 * x ^ 68 * (E2 * b') := by ring
    _ ≤ x ^ 69 * (E2 * b') := mul_le_mul_of_nonneg_right h9 hEb
    _ ≤ R := hR
end Formalism.MainNotions.G.Joints
