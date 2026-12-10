-- Prove2me | solution 1 for HolmesPeres2026.ex51_tail_half
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T07:45:16.463661+00:00
-- url     : https://prove2.me/submissions/fdcd841f-3811-4caa-904d-066ef144b9d3

import Definitions.hex_79.hex_6c.Def_HolmesPeres2026_Defs
import Mathlib
open HolmesPeres2026
theorem solution : coverTail (lazy alt (1 / 2 : ℝ)) 0 ![3, 1] 3 = 5 / 8 := by
  have key : ∀ (n : ℕ) (f : (Fin (n+1) → Fin 2) → ℝ),
      ∑ ω, f ω = ∑ a : Fin 2, ∑ ω' : Fin n → Fin 2, f (Fin.cons a ω') := by
    intro n f
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp, Fintype.sum_prod_type]
    rfl
  have e : ∀ (a b c d : Fin 2) (w : Fin 0 → Fin 2),
      (Fin.cons a (Fin.cons b (Fin.cons c (Fin.cons d w))) : Fin 4 → Fin 2) = ![a, b, c, d] := by
    intros; ext i; fin_cases i <;> rfl
  unfold coverTail
  rw [Finset.sum_filter, key]
  simp only [key, e, Fintype.sum_unique]
  simp [Fin.sum_univ_two, Covered, visits, pathWeight, lazy, alt, Fin.prod_univ_succ, Fin.univ_succ, Finset.filter_insert, Finset.filter_singleton]
  norm_num
