-- Prove2me | solution 1 for Erdos128.Slab.exists_good_target
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-15T19:49:31.871536+00:00
-- url     : https://prove2.me/submissions/d779f0dd-92f0-4050-9e6f-ed3463ccbec3

import Mathlib
import Definitions.hex_bd.hex_02.Def_E128_Slab
import Theorems.hex_a5.hex_f6.Thm_Erdos128_Slab_count_target

section
namespace Erdos128.Slab

open Finset

noncomputable section

theorem ne_add_two : ∀ i : Fin 5, i ≠ i + 2 := by decide

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

variable (c : Fin 5 → V)

variable {G c}

end

end Erdos128.Slab
end

open Erdos128
open Erdos128.Slab
open Finset
variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
variable (c : Fin 5 → V)
variable {G c}
theorem solution (hG : G.CliqueFree 3) (hC : IsInducedC5 G c) {x : V → ℝ}
    (hx0 : ∀ v, 0 ≤ x v) (hx1 : ∑ v, x v = 1) :
    ∃ i, (2 + eps G c x) / 5 ≤
      merged (G := G) (c := c) x i i + merged (G := G) (c := c) x i (i + 2) := by
  have hQ : ∀ i, merged (G := G) (c := c) x i i + merged (G := G) (c := c) x i (i + 2) =
      ∑ v, if fold G c i v = i ∨ fold G c i v = i + 2 then x v else 0 := by
    intro i
    unfold merged
    rw [← sum_add_distrib]
    refine sum_congr rfl fun v _ => ?_
    by_cases h1 : fold G c i v = i
    · rw [if_pos (Or.inl h1), if_pos h1, if_neg (by rw [h1]; exact ne_add_two i), add_zero]
    · by_cases h2 : fold G c i v = i + 2 <;> simp [h1, h2]
  have htot : 2 + eps G c x ≤
      ∑ i, ∑ v, if fold G c i v = i ∨ fold G c i v = i + 2 then x v else 0 := by
    rw [sum_comm]
    have hpt : ∀ v, x v * ((if v ∈ U G c then 3 else 2 : ℕ) : ℝ) ≤
        ∑ i, if fold G c i v = i ∨ fold G c i v = i + 2 then x v else 0 := by
      intro v
      rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (count_target hG hC v) (hx0 v)
    refine le_trans (le_of_eq ?_) (sum_le_sum fun v _ => hpt v)
    have : ∀ v, x v * ((if v ∈ U G c then 3 else 2 : ℕ) : ℝ) =
        2 * x v + (if v ∈ U G c then x v else 0) := by
      intro v; split_ifs <;> push_cast <;> ring
    simp only [this, sum_add_distrib, ← mul_sum, hx1, eps, sum_ite_mem, univ_inter]
    ring
  by_contra hne
  push Not at hne
  have : ∑ i : Fin 5, (∑ v, if fold G c i v = i ∨ fold G c i v = i + 2 then x v else 0) <
      ∑ _i : Fin 5, (2 + eps G c x) / 5 :=
    sum_lt_sum_of_nonempty univ_nonempty fun i _ => by rw [← hQ]; exact hne i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
  linarith
