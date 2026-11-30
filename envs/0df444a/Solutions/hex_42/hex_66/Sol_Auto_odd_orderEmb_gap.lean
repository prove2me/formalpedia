-- Prove2me | solution 1 for Auto.odd_orderEmb_gap
-- status  : ACCEPTED   (prove)
-- author  : @DerDachDecker
-- created : 2026-11-30T01:41:23.25862+00:00
-- url     : https://prove2.me/submissions/c6337d38-12a0-405c-972b-c512c5bda720

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Finset Real
open scoped BigOperators ENNReal NNReal
noncomputable section

theorem solution{J : ℕ} (s : Finset (Fin J)) :
    ∀ i j : Fin ((s.filter fun x ↦ x.val % 2 ≠ 0).card), i < j →
      ((s.filter fun x ↦ x.val % 2 ≠ 0).orderEmbOfFin rfl i).val + 1 <
        ((s.filter fun x ↦ x.val % 2 ≠ 0).orderEmbOfFin rfl j).val := by
  intro i j hij
  have hi := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (s.filter fun x ↦ x.val % 2 ≠ 0) rfl i)).2
  have hj := (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem (s.filter fun x ↦ x.val % 2 ≠ 0) rfl j)).2
  have hlt := ((s.filter fun x ↦ x.val % 2 ≠ 0).orderEmbOfFin rfl).strictMono hij
  generalize ((s.filter fun x ↦ x.val % 2 ≠ 0).orderEmbOfFin rfl i) = A at hi hlt ⊢
  generalize ((s.filter fun x ↦ x.val % 2 ≠ 0).orderEmbOfFin rfl j) = B at hj hlt ⊢
  have := Fin.lt_def.mp hlt
  omega
