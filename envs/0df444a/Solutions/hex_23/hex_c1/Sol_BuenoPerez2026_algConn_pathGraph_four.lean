-- Prove2me | solution 1 for BuenoPerez2026.algConn_pathGraph_four
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-14T03:13:25.869199+00:00
-- url     : https://prove2.me/submissions/1164dd22-8981-4e52-85cb-b7caaed400f4

import Definitions.hex_ae.hex_11.Def_BuenoPerez2026_Defs
import Mathlib
open BuenoPerez2026

open Matrix

theorem solution : algConn (SimpleGraph.pathGraph 4) = 2 - Real.sqrt 2 := by
  classical
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs1 : 1 < Real.sqrt 2 := by
    rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hQ : ∀ [DecidableRel (SimpleGraph.pathGraph 4).Adj] (x : Fin 4 → ℝ),
      x ⬝ᵥ ((SimpleGraph.pathGraph 4).lapMatrix ℝ *ᵥ x) =
        (x 0 - x 1)^2 + (x 1 - x 2)^2 + (x 2 - x 3)^2 := by
    intro _ x
    have := (SimpleGraph.pathGraph 4).lapMatrix_toLinearMap₂' ℝ x
    rw [Matrix.toLinearMap₂'_apply'] at this
    rw [this]; simp [Fin.sum_univ_four, SimpleGraph.pathGraph_adj]; ring
  unfold algConn
  apply IsLeast.csInf_eq
  constructor
  · refine ⟨![1, Real.sqrt 2 - 1, 1 - Real.sqrt 2, -1], ⟨?_, ?_⟩, ?_⟩
    · intro h; have := congrFun h 0; simp at this
    · simp [Fin.sum_univ_four]
    · have hv : (![1, Real.sqrt 2 - 1, 1 - Real.sqrt 2, -1] : Fin 4 → ℝ) ⬝ᵥ
          ![1, Real.sqrt 2 - 1, 1 - Real.sqrt 2, -1] = 8 - 4 * Real.sqrt 2 := by
        simp [dotProduct, Fin.sum_univ_four]; linear_combination 2 * hs
      have hne : (8:ℝ) - 4 * Real.sqrt 2 ≠ 0 := by nlinarith
      dsimp only
      rw [hQ, hv, div_eq_iff hne]
      simp
      linear_combination 2 * hs
  · rintro y ⟨x, ⟨hx0, hxs⟩, rfl⟩
    dsimp only
    rw [hQ]
    have hpos : 0 < x ⬝ᵥ x := by
      have hnn : ∀ j ∈ (Finset.univ : Finset (Fin 4)), 0 ≤ x j * x j := fun j _ => mul_self_nonneg _
      rcases (Finset.sum_nonneg hnn).lt_or_eq with h | h
      · exact h
      · exfalso; apply hx0; funext i
        have := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h.symm i (Finset.mem_univ _)
        simpa using this
    rw [le_div_iff₀ hpos]
    have hS : x 0 + x 1 + x 2 + x 3 = 0 := by simpa [Fin.sum_univ_four] using hxs
    set s := Real.sqrt 2
    have key : (x 0 - x 1)^2 + (x 1 - x 2)^2 + (x 2 - x 3)^2
        - (2 - s) * (x 0 * x 0 + x 1 * x 1 + x 2 * x 2 + x 3 * x 3)
        = s/4 * (x 0 - x 1 - x 2 + x 3)^2 + (s-1)/2 * (x 0 - (1+s)*x 1 + (1+s)*x 2 - x 3)^2
          - (2-s)/4 * (x 0 + x 1 + x 2 + x 3)^2 := by
      linear_combination (-(x 1 - x 2)*(-2*x 0 + x 1*s + x 1 - x 2*s - x 2 + 2*x 3)/2) * hs
    rw [hS] at key
    have h1 : 0 ≤ s/4 * (x 0 - x 1 - x 2 + x 3)^2 := by positivity
    have h2 : 0 ≤ (s-1)/2 * (x 0 - (1+s)*x 1 + (1+s)*x 2 - x 3)^2 := by
      have := sub_nonneg.2 hs1.le; positivity
    simp only [dotProduct, Fin.sum_univ_four]
    nlinarith


