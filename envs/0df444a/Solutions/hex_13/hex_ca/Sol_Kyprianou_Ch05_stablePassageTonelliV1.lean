-- Prove2me | solution 1 for Kyprianou.Ch05.stablePassageTonelliV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T11:37:08.086686+00:00
-- url     : https://prove2.me/submissions/0bf67f40-11c3-40fb-867b-6bede17de97f

import Mathlib
open MeasureTheory Set Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution (f g : Real → ENNReal) (hf : Measurable f) (hg : Measurable g)
    (x : Real) (A B : Set Real) :
    (∫⁻ y in B, f (x-y) * (∫⁻ u in A, g (u+y) ∂volume) ∂volume) =
      ∫⁻ u in A, ∫⁻ y in B, f (x-y) * g (u+y) ∂volume := by
  calc
    _ = ∫⁻ y in B, ∫⁻ u in A, f (x-y) * g (u+y) ∂volume ∂volume := by
      apply lintegral_congr
      intro y
      exact (lintegral_const_mul _
        (show Measurable (fun u : Real => g (u+y)) by fun_prop)).symm
    _ = _ := by
      let F : Real × Real → ENNReal := fun p => f (x-p.1) * g (p.2+p.1)
      have hF : Measurable F := by dsimp [F]; fun_prop
      exact (lintegral_prod F hF.aemeasurable).symm.trans (lintegral_prod_symm' F hF)
