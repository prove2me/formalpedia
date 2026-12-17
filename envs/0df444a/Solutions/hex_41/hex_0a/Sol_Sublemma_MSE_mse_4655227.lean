-- Prove2me | solution 1 for Sublemma.MSE.mse_4655227
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T23:56:55.855921+00:00
-- url     : https://prove2.me/submissions/c83939c1-9e56-447e-8295-f967244dd29f

import Mathlib

set_option autoImplicit false

/-!
# The dihedral angle of the regular tetrahedron lies strictly between `2π/6` and `2π/5`

`arccos` is strictly decreasing on `[-1, 1]`, `cos (π/3) = 1/2 > 1/3` and
`cos (2π/5) = 2 cos²(π/5) - 1 = (√5 - 1)/4 < 1/3`. So `π/3 < arccos (1/3) < 2π/5`, and a multiple
`n arccos (1/3) = 2π` would need `5 < n < 6`.
-/

theorem solution :
    Real.pi/3 < Real.arccos (1/3) ∧ Real.arccos (1/3) < 2*Real.pi/5 ∧
    ∀ n : ℕ, (n:ℝ)*Real.arccos (1/3) ≠ 2*Real.pi := by
  have hpi := Real.pi_pos
  have h1 : Real.pi / 3 < Real.arccos (1 / 3) := by
    have e : Real.arccos (1 / 2) = Real.pi / 3 := by
      rw [← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith)]
    rw [← e]
    exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)
  have h2 : Real.arccos (1 / 3) < 2 * Real.pi / 5 := by
    have e : Real.arccos (Real.cos (2 * Real.pi / 5)) = 2 * Real.pi / 5 :=
      Real.arccos_cos (by positivity) (by linarith)
    have hc : Real.cos (2 * Real.pi / 5) < 1 / 3 := by
      rw [show 2 * Real.pi / 5 = 2 * (Real.pi / 5) by ring, Real.cos_two_mul,
        Real.cos_pi_div_five]
      have h5 : Real.sqrt 5 < 7 / 3 := by
        rw [Real.sqrt_lt' (by norm_num)]
        norm_num
      have h5sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
      nlinarith [Real.sqrt_nonneg 5]
    rw [← e]
    exact Real.arccos_lt_arccos (Real.neg_one_le_cos _) hc (by norm_num)
  refine ⟨h1, h2, ?_⟩
  intro n hn
  have ha : 0 < Real.arccos (1 / 3) := by linarith [div_pos hpi (by norm_num : (0 : ℝ) < 3)]
  have hlt : (n : ℝ) * Real.arccos (1 / 3) < 6 * Real.arccos (1 / 3) := by linarith
  have hgt : 5 * Real.arccos (1 / 3) < (n : ℝ) * Real.arccos (1 / 3) := by linarith
  have h6 : (n : ℝ) < 6 := lt_of_mul_lt_mul_right hlt ha.le
  have h5 : (5 : ℝ) < n := lt_of_mul_lt_mul_right hgt ha.le
  have h6' : n < 6 := by exact_mod_cast h6
  have h5' : 5 < n := by exact_mod_cast h5
  omega
