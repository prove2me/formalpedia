-- Prove2me | solution 1 for SATotalCoeffLB.theorem_3_functional_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T10:35:22.325985+00:00
-- url     : https://prove2.me/submissions/2c4c5f0f-269b-4884-ace9-da41435a3702

import Mathlib
import Definitions.hex_50.hex_4f.Def_SATotalCoeffLB_andCheck
import Definitions.hex_0f.hex_0d.Def_SATotalCoeffLB_parityCheckH
import Definitions.hex_8c.hex_55.Def_SATotalCoeffLB_coeffNorm
import Definitions.hex_b6.hex_d8.Def_SATotalCoeffLB_DependsOnAtMost

open SATotalCoeffLB

theorem solution (n t : ℕ) (E : Finset (Pair n))
    (H : Matrix (Fin t) E (ZMod 2)) (s : E → ℝ) (ε : ℝ) (hε : 0 < ε) (k : ℕ)
    (Lt : CubeFn (Var n t) →ₗ[ℝ] ℝ) (h1 : Lt 1 = 1)
    (hq : ∀ (e : E) (D : CubeFn (Var n t)), Lt (D * parityCheckH H s e) = 0)
    (hp : ∀ (e : Pair n) (Cf : CubeFn (Var n t)), |Lt (Cf * andCheck t e)| ≤ ε / 2 * coeffNorm Cf)
    (hpos : ∀ h : CubeFn (Var n t), DependsOnAtMost k h → (∀ x, 0 ≤ h x) → 0 ≤ Lt h)
    (r : ℕ) (h : Fin r → CubeFn (Var n t)) (C : Pair n → CubeFn (Var n t))
    (D : E → CubeFn (Var n t))
    (hh : ∀ j, DependsOnAtMost k (h j) ∧ ∀ x, 0 ≤ h j x)
    (hid : (-1 : CubeFn (Var n t)) =
      ∑ j, h j + ∑ e, C e * andCheck t e + ∑ e, D e * parityCheckH H s e) :
    2 / ε ≤ ∑ e, coeffNorm (C e) := by
  have key := congrArg Lt hid
  rw [map_neg, h1, map_add, map_add, map_sum, map_sum, map_sum] at key
  have h3 : ∑ e, Lt (D e * parityCheckH H s e) = 0 := Finset.sum_eq_zero (fun e _ => hq e (D e))
  have h1' : 0 ≤ ∑ j, Lt (h j) := Finset.sum_nonneg (fun j _ => hpos _ (hh j).1 (hh j).2)
  have h2 : -(ε / 2 * ∑ e, coeffNorm (C e)) ≤ ∑ e, Lt (C e * andCheck t e) := by
    rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum (fun e _ => neg_le_of_abs_le (hp e (C e)))
  rw [div_le_iff₀ hε]
  linarith
