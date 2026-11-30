-- Prove2me | solution 1 for FoundationsML.MultiClass.confidence_rated_abstaining_alpha
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T15:17:11.590389+00:00
-- url     : https://prove2.me/submissions/d1cda611-de39-4288-80af-044841d133a0

import Mathlib

theorem solution (W0 Wm Wp : ℝ) (h0 : 0 ≤ W0) (hm : 0 < Wm) (hp : 0 < Wp) :
    (∀ a : ℝ, W0 + 2 * Real.sqrt (Wm * Wp) ≤ W0 + Wm * Real.exp a + Wp * Real.exp (-a)) ∧
    W0 + Wm * Real.exp (1 / 2 * Real.log (Wp / Wm)) + Wp * Real.exp (-(1 / 2 * Real.log (Wp / Wm))) =
      W0 + 2 * Real.sqrt (Wm * Wp) ∧
    W0 + Wm * Real.exp (1 / 2 * Real.log ((Wp + 1 / 2 * W0) / (Wm + 1 / 2 * W0))) +
        Wp * Real.exp (-(1 / 2 * Real.log ((Wp + 1 / 2 * W0) / (Wm + 1 / 2 * W0)))) ≤
      2 * Real.sqrt ((Wm + 1 / 2 * W0) * (Wp + 1 / 2 * W0)) ∧
    W0 + 2 * Real.sqrt (Wm * Wp) ≤ 2 * Real.sqrt ((Wm + 1 / 2 * W0) * (Wp + 1 / 2 * W0)) := by
  -- generic facts for A, B > 0
  have amgm : ∀ A B : ℝ, 0 < A → 0 < B → ∀ a : ℝ,
      2 * Real.sqrt (A * B) ≤ A * Real.exp a + B * Real.exp (-a) := by
    intro A B hA hB a
    set p := Real.sqrt A
    set q := Real.sqrt B
    have hp2 : p ^ 2 = A := Real.sq_sqrt hA.le
    have hq2 : q ^ 2 = B := Real.sq_sqrt hB.le
    have hpq : Real.sqrt (A * B) = p * q := Real.sqrt_mul hA.le _
    set s := Real.exp a with hs
    have hspos : 0 < s := Real.exp_pos _
    have hinv : Real.exp (-a) = s⁻¹ := by rw [hs, Real.exp_neg]
    rw [hpq, hinv, ← hp2, ← hq2]
    have : 0 ≤ (p * s - q) ^ 2 / s := div_nonneg (sq_nonneg _) hspos.le
    have e : (p * s - q) ^ 2 / s = p ^ 2 * s + q ^ 2 * s⁻¹ - 2 * (p * q) := by
      field_simp; ring
    linarith
  have opt : ∀ A B : ℝ, 0 < A → 0 < B →
      A * Real.exp (1 / 2 * Real.log (B / A)) + B * Real.exp (-(1 / 2 * Real.log (B / A))) =
        2 * Real.sqrt (A * B) := by
    intro A B hA hB
    have hs : Real.exp (1 / 2 * Real.log (B / A)) = Real.sqrt B / Real.sqrt A := by
      rw [← Real.sqrt_div' _ hA.le, Real.sqrt_eq_rpow, Real.rpow_def_of_pos (div_pos hB hA)]
      ring_nf
    have hs' : Real.exp (-(1 / 2 * Real.log (B / A))) = Real.sqrt A / Real.sqrt B := by
      rw [Real.exp_neg, hs, inv_div]
    rw [hs, hs', Real.sqrt_mul hA.le]
    have hpA : 0 < Real.sqrt A := Real.sqrt_pos.2 hA
    have hpB : 0 < Real.sqrt B := Real.sqrt_pos.2 hB
    have e1 : A * (Real.sqrt B / Real.sqrt A) = Real.sqrt A * Real.sqrt B := by
      rw [mul_div_assoc', div_eq_iff hpA.ne']; nth_rewrite 1 [← Real.mul_self_sqrt hA.le]; ring
    have e2 : B * (Real.sqrt A / Real.sqrt B) = Real.sqrt A * Real.sqrt B := by
      rw [mul_div_assoc', div_eq_iff hpB.ne']; nth_rewrite 1 [← Real.mul_self_sqrt hB.le]; ring
    rw [e1, e2]; ring
  have hA : 0 < Wm + 1 / 2 * W0 := by linarith
  have hB : 0 < Wp + 1 / 2 * W0 := by linarith
  -- W0 ≤ W0/2 (e^a + e^{-a})
  have hcosh : ∀ a : ℝ, 2 ≤ Real.exp a + Real.exp (-a) := by
    intro a
    have := amgm 1 1 one_pos one_pos a
    simpa using this
  have hFS : ∀ a : ℝ, W0 + Wm * Real.exp a + Wp * Real.exp (-a) ≤
      (Wm + 1 / 2 * W0) * Real.exp a + (Wp + 1 / 2 * W0) * Real.exp (-a) := by
    intro a
    have := hcosh a
    nlinarith
  have h3 : W0 + Wm * Real.exp (1 / 2 * Real.log ((Wp + 1 / 2 * W0) / (Wm + 1 / 2 * W0))) +
        Wp * Real.exp (-(1 / 2 * Real.log ((Wp + 1 / 2 * W0) / (Wm + 1 / 2 * W0)))) ≤
      2 * Real.sqrt ((Wm + 1 / 2 * W0) * (Wp + 1 / 2 * W0)) := by
    set a := 1 / 2 * Real.log ((Wp + 1 / 2 * W0) / (Wm + 1 / 2 * W0))
    calc W0 + Wm * Real.exp a + Wp * Real.exp (-a)
        ≤ (Wm + 1 / 2 * W0) * Real.exp a + (Wp + 1 / 2 * W0) * Real.exp (-a) := hFS a
      _ = 2 * Real.sqrt ((Wm + 1 / 2 * W0) * (Wp + 1 / 2 * W0)) := opt _ _ hA hB
  refine ⟨fun a => by linarith [amgm Wm Wp hm hp a], by linarith [opt Wm Wp hm hp], h3, ?_⟩
  have := amgm Wm Wp hm hp (1 / 2 * Real.log ((Wp + 1 / 2 * W0) / (Wm + 1 / 2 * W0)))
  linarith
