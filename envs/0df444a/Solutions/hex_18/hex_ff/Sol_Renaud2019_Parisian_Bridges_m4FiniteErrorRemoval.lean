-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.m4FiniteErrorRemoval
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T03:51:02.158663+00:00
-- url     : https://prove2.me/submissions/039141bc-df0e-48d3-b365-8d15d4b8b4c7

import Mathlib.Data.ENNReal.Inv
import Mathlib.Tactic

open scoped NNReal ENNReal
set_option autoImplicit false

/-- Uniform finite-horizon ε-errors vanish at every nonnegative extended
target, including infinite values. -/
theorem solution (n : ℕ) (u v : ℝ≥0∞)
    (h : ∀ ε : ℝ≥0∞, 0 < ε → ε ≠ ⊤ → u ≤ v+(n:ℝ≥0∞)*ε) :
    u ≤ v := by
  apply ENNReal.le_of_forall_pos_le_add
  intro δ hδ _
  let M : ℝ≥0∞ := (n:ℝ≥0∞)+1
  have hM0 : M ≠ 0 := by simp [M]
  have hMtop : M ≠ ⊤ := by simp [M]
  let ε : ℝ≥0∞ := (δ:ℝ≥0∞)/M
  have hε : 0 < ε := ENNReal.div_pos (by exact_mod_cast hδ.ne') hMtop
  have hε' : ε ≠ ⊤ := ENNReal.div_ne_top ENNReal.coe_ne_top hM0
  have H : (n:ℝ≥0∞)*ε ≤ δ := calc
    _ ≤ M*ε := mul_le_mul_left le_self_add _
    _ = _ := ENNReal.mul_div_cancel hM0 hMtop
  exact (h ε hε hε').trans (add_le_add_right H _)
