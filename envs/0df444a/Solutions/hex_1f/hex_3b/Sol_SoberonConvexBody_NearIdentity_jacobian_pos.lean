-- Prove2me | solution 1 for SoberonConvexBody.NearIdentity.jacobian_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:50:31.398423+00:00
-- url     : https://prove2.me/submissions/a1c21d29-f828-4750-89ec-dee1330962e5

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c0.hex_80.Def_SoberonConvexBody_NearIdentity

set_option autoImplicit true
noncomputable section
open SoberonConvexBody
open scoped BigOperators
open Tensors
open SoberonConvexBody.NearIdentity
namespace SoberonConvexBody.NearIdentity
theorem _root_.solution (e : E4 ≃ₗ[Real] E4) : 0 < jacobian e := by
  exact abs_pos.mpr (inv_ne_zero ((LinearEquiv.isUnit_det' e).ne_zero))
end SoberonConvexBody.NearIdentity
