-- Prove2me | solution 1 for Erdos128.Slab.exists_half_le_of_offCycle_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:51:37.790433+00:00
-- url     : https://prove2.me/submissions/c1b727dc-a5aa-46b2-991f-36ca437ec866

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab
import Theorems.hex_af.hex_23.Thm_Erdos128_Slab_exists_half_le

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}
theorem solution (hG : G.CliqueFree 3) (hC : IsInducedC5 G c)
    (x : V → ℝ) (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1)
    (hW : ∑ v ∈ univ.filter (· ∉ cyc c), x v ≤ 3 / 100) :
    ∃ y : V → ℝ, (∀ v, 0 ≤ y v ∧ y v ≤ x v) ∧ ∑ v, y v = 1 / 2 ∧ edgeW G y ≤ 1 / 50 := by
  obtain ⟨y, hy, hys, hyw⟩ := exists_half_le hG hC x hx0 hx1
  refine ⟨y, hy, hys, hyw.trans ?_⟩
  set W := ∑ v ∈ univ.filter (· ∉ cyc c), x v with hWdef
  have hε0 : 0 ≤ eps G c x := sum_nonneg fun v _ => hx0 v
  have hεW : eps G c x ≤ W := by
    apply sum_le_sum_of_subset_of_nonneg
    · intro v hv; simp only [U, mem_filter, mem_univ, true_and] at hv; simp [hv.1]
    · intro v _ _; exact hx0 v
  have hBle : B G c x ≤ eps G c x * W := by
    have hpt : ∀ u v, (if u ∈ U G c ∧ v ∉ cyc c ∧ G.Adj u v then x u * x v else 0) ≤
        (if u ∈ U G c then x u else 0) * (if v ∉ cyc c then x v else 0) := by
      intro u v
      by_cases h1 : u ∈ U G c <;> by_cases h2 : v ∉ cyc c <;> by_cases h3 : G.Adj u v <;>
        simp [h1, h2, h3, mul_nonneg (hx0 u) (hx0 v)]
    calc B G c x ≤ ∑ u, ∑ v, (if u ∈ U G c then x u else 0) * (if v ∉ cyc c then x v else 0) :=
          sum_le_sum fun u _ => sum_le_sum fun v _ => hpt u v
      _ = eps G c x * W := by
          simp only [← mul_sum, ← sum_mul, eps, hWdef, sum_ite_mem, univ_inter, sum_filter]
  have hmax : max 0 (1 / 50 - 3 / 100 * eps G c x) = 1 / 50 - 3 / 100 * eps G c x :=
    max_eq_right (by linarith)
  rw [hmax]
  nlinarith
