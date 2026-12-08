-- Prove2me | solution 1 for Sabau2026.equilibrium_unique
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-08T09:13:04.524759+00:00
-- url     : https://prove2.me/submissions/1fa4b1fe-c3ad-4b81-91a3-a88458a29d77

import Definitions.hex_71.hex_b4.Def_Sabau2026_Defs
import Mathlib
open Sabau2026

theorem solution (x : Fin 3 → ℝ) : IsEquilibrium W0 d0 x ↔ x = xstar := by
  constructor
  · intro h
    have hx : ∀ i, x i = max (W0.mulVec x i + d0 i) 0 := by
      intro i
      have := congrFun h i
      simp only [field, relu, Pi.add_apply, Pi.neg_apply, Pi.zero_apply] at this
      linarith
    have e0 : x 0 = max (-57 / 10 * x 0 + -19 / 10 * x 1 + 57 / 20 * x 2 + -9 / 10) 0 := by
      refine (hx 0).trans ?_; congr 1
      (simp [W0, d0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) <;> ring
    have e1 : x 1 = max (19 / 5 * x 0 + 19 / 20 * x 1 + 57 / 20 * x 2 + -14 / 5) 0 := by
      refine (hx 1).trans ?_; congr 1
      (simp [W0, d0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) <;> ring
    have e2 : x 2 = max (0 * x 0 + -19 / 5 * x 1 + 19 / 20 * x 2 + 77 / 20) 0 := by
      refine (hx 2).trans ?_; congr 1
      (simp [W0, d0, Matrix.mulVec, dotProduct, Fin.sum_univ_three]) <;> ring
    rcases max_cases (-57 / 10 * x 0 + -19 / 10 * x 1 + 57 / 20 * x 2 + -9 / 10) 0 with ⟨a0, b0⟩ | ⟨a0, b0⟩ <;>
    rcases max_cases (19 / 5 * x 0 + 19 / 20 * x 1 + 57 / 20 * x 2 + -14 / 5) 0 with ⟨a1, b1⟩ | ⟨a1, b1⟩ <;>
    rcases max_cases (0 * x 0 + -19 / 5 * x 1 + 19 / 20 * x 2 + 77 / 20) 0 with ⟨a2, b2⟩ | ⟨a2, b2⟩ <;>
    · rw [a0] at e0; rw [a1] at e1; rw [a2] at e2
      first
      | (exfalso; linarith)
      | (funext i; fin_cases i <;> simp [xstar] <;> linarith)
  · rintro rfl
    funext i
    simp only [field, relu, Pi.add_apply, Pi.neg_apply, Pi.zero_apply]
    fin_cases i <;> simp [xstar, W0, d0, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num


