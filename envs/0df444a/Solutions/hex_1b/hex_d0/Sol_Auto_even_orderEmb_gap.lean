-- Prove2me | solution 1 for Auto.even_orderEmb_gap
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:41:08.872836+00:00
-- url     : https://prove2.me/submissions/9690cb2f-5f57-4539-8e24-c148adc83e20

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{J : ℕ} (s : Finset (Fin J)) :
    ∀ i j : Fin ((s.filter fun x ↦ x.val % 2 = 0).card), i < j →
      ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl i).val + 1 <
        ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl j).val := by
  intro i j hij
  have hi := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (s.filter fun x ↦ x.val % 2 = 0) rfl i)).2
  have hj := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (s.filter fun x ↦ x.val % 2 = 0) rfl j)).2
  have hlt := ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl).strictMono hij
  generalize ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl i) = A at hi hlt ⊢
  generalize ((s.filter fun x ↦ x.val % 2 = 0).orderEmbOfFin rfl j) = B at hj hlt ⊢
  have := Fin.lt_def.mp hlt
  omega
