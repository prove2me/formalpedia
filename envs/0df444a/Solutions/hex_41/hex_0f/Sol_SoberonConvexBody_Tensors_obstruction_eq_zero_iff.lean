-- Prove2me | solution 1 for SoberonConvexBody.Tensors.obstruction_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:56:47.860632+00:00
-- url     : https://prove2.me/submissions/f4dc3136-9adf-432e-bf40-6ec7d52698c2

import Mathlib
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs
import Theorems.hex_10.hex_0b.Thm_SoberonConvexBody_Tensors_A_zero
attribute [local simp] SoberonConvexBody.Tensors.A_zero

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open SoberonConvexBody.Tensors
open scoped BigOperators
local notation "x₀(" x ")" => x (0 : Fin 4)
local notation "x₁(" x ")" => x (1 : Fin 4)
local notation "x₂(" x ")" => x (2 : Fin 4)
local notation "x₃(" x ")" => x (3 : Fin 4)
namespace SoberonConvexBody.Tensors
theorem _root_.solution (tau : Real) (q : Fin 4 -> E4) :
    obstruction tau q = 0 <->
      A tau (q 1) (q 2) (q 3) = 0 /\
      A tau (q 0) (q 2) (q 3) = 0 /\
      A tau (q 0) (q 1) (q 3) = 0 /\
      A tau (q 0) (q 1) (q 2) = 0 /\
      B (q 0) (q 1) (q 2) (q 3) = 0 := by
  constructor
  · intro h
    have h0 := congrArg (fun v : E5 => v 0) h
    have h1 := congrArg (fun v : E5 => v 1) h
    have h2 := congrArg (fun v : E5 => v 2) h
    have h3 := congrArg (fun v : E5 => v 3) h
    have h4 := congrArg (fun v : E5 => v 4) h
    exact ⟨by simpa [obstruction, PiLp.toLp_apply] using h0,
      by simpa [obstruction, PiLp.toLp_apply] using h1,
      by simpa [obstruction, PiLp.toLp_apply] using h2,
      by simpa [obstruction, PiLp.toLp_apply] using h3,
      by simpa [obstruction, PiLp.toLp_apply] using h4⟩
  · rintro ⟨h0, h1, h2, h3, h4⟩
    ext i
    fin_cases i <;> simp [obstruction, PiLp.toLp_apply, h0, h1, h2, h3, h4]
end SoberonConvexBody.Tensors
