-- Prove2me | solution 1 for SoberonConvexBody.Tensors.three_mul_B
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:56:15.050018+00:00
-- url     : https://prove2.me/submissions/0f492162-9975-4a45-b550-856209b30d17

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
theorem _root_.solution (q0 q1 q2 q3 : E4) :
    3 * B q0 q1 q2 q3 =
      nForm q0 q1 * nForm q2 q3 +
      nForm q0 q2 * nForm q1 q3 +
      nForm q0 q3 * nForm q1 q2 := by
  simp [B]
  ring
end SoberonConvexBody.Tensors
