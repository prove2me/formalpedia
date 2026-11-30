-- Prove2me | solution 1 for SoberonConvexBody.Tensors.A_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:54:21.968626+00:00
-- url     : https://prove2.me/submissions/9fcff302-3cd9-4313-8dc4-28fb1cd64999

import Mathlib
import Definitions.hex_79.hex_69.Def_SoberonConvexBody_TensorDefs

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
theorem _root_.solution (x y z : E4) : A 0 x y z = A0 x y z := by
  simp [A]
end SoberonConvexBody.Tensors
