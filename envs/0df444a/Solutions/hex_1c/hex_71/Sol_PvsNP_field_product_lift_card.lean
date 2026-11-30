-- Prove2me | solution 1 for PvsNP.field_product_lift_card
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-11-27T21:02:39.746332+00:00
-- url     : https://prove2.me/submissions/cdf4f9f7-5ecc-487f-8fa3-b5e5b49d666b

import Mathlib

set_option autoImplicit false

theorem solution {U F : Type*} [Fintype U] [Field F] [Fintype F]
    (value : U → F) (test : F → Bool) (zeroTest : test 0 = false) :
    Nat.card {uv : U × F // test (uv.2 * value uv.1) = true} =
      Nat.card {u : U // value u ≠ 0} * Nat.card {v : F // test v = true} := by
  classical
  let map :
      {uv : U × F // test (uv.2 * value uv.1) = true} ≃
        ({u : U // value u ≠ 0} × {v : F // test v = true}) :=
    { toFun := fun uv =>
        (⟨uv.val.1, fun hz => by simpa [hz, zeroTest] using uv.prop⟩,
          ⟨uv.val.2 * value uv.val.1, uv.prop⟩)
      invFun := fun uv =>
        ⟨(uv.1.val, uv.2.val / value uv.1.val), by
          simpa only [div_mul_cancel₀ _ uv.1.prop] using uv.2.prop⟩
      left_inv := by
        intro uv
        apply Subtype.ext
        apply Prod.ext
        · rfl
        · have h : value uv.val.1 ≠ 0 := fun hz => by
            simpa [hz, zeroTest] using uv.prop
          exact mul_div_cancel_right₀ _ h
      right_inv := by
        intro uv
        apply Prod.ext
        · exact Subtype.ext rfl
        · apply Subtype.ext
          exact div_mul_cancel₀ _ uv.1.prop }
  exact (Nat.card_congr map).trans (Nat.card_prod _ _)

#print axioms solution
