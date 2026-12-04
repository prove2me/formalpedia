-- Prove2me | solution 1 for FracTruthSched.averageMech_properties
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-03T11:13:28.71954+00:00
-- url     : https://prove2.me/submissions/3e4ea22f-f13e-4e7d-9f84-ad636824c7dc

import Definitions.hex_7a.hex_61.Def_FracTruthSched_IsFeasibleOn
import Definitions.hex_78.hex_c2.Def_FracTruthSched_IsTruthfulOn
import Definitions.hex_91.hex_ed.Def_FracTruthSched_PaddedConstruction
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity

open FracTruthSched

theorem solution {n : ℕ} {τ ι : Type*} [Fintype τ] [Fintype ι] [Nonempty ι]
    (D : (Fin n → τ → ℝ) → Prop) (N : ι → FracMech n τ)
    (hfeas : ∀ a, IsFeasibleOn D (N a)) (htruth : ∀ a, IsTruthfulOn D (N a)) :
    IsFeasibleOn D (averageMech N) ∧ IsTruthfulOn D (averageMech N) := by
  classical
  let w : ℝ := 1 / (Fintype.card ι : ℝ)
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hw : 0 ≤ w := by dsimp [w]; positivity
  have hnorm : w * (∑ _a : ι, (1 : ℝ)) = 1 := by simp [w, hcard]
  constructor
  · intro t ht
    constructor
    · intro i j
      change 0 ≤ w * ∑ a, (N a).x t i j ∧ w * ∑ a, (N a).x t i j ≤ 1
      constructor
      · exact mul_nonneg hw (Finset.sum_nonneg fun a _ => ((hfeas a t ht).1 i j).1)
      · rw [← hnorm]
        exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => ((hfeas a t ht).1 i j).2) hw
    · intro j
      change (∑ i, w * ∑ a, (N a).x t i j) = 1
      rw [← Finset.mul_sum, Finset.sum_comm]
      simpa only [fun a => (hfeas a t ht).2 j] using hnorm
  · intro t ht i b hb
    have utility (s : Fin n → τ → ℝ) :
        (averageMech N).P s i - ∑ j, t i j * (averageMech N).x s i j =
        w * ∑ a, ((N a).P s i - ∑ j, t i j * (N a).x s i j) := by
      change w * ∑ a, (N a).P s i - ∑ j, t i j * (w * ∑ a, (N a).x s i j) = _
      rw [Finset.sum_sub_distrib, mul_sub]
      congr 1
      calc
        (∑ j, t i j * (w * ∑ a, (N a).x s i j)) =
            ∑ j, w * ∑ a, t i j * (N a).x s i j := by
              apply Finset.sum_congr rfl
              intro j _
              rw [mul_left_comm, Finset.mul_sum]
        _ = w * ∑ a, ∑ j, t i j * (N a).x s i j := by
              rw [← Finset.mul_sum, Finset.sum_comm]
    rw [utility, utility]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => htruth a t ht i b hb) hw
