-- Prove2me | solution 1 for SoberonConvexBody.Tensors.QuantitativeFrame.abs_inner_of_near
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-29T23:24:34.386817+00:00
-- url     : https://prove2.me/submissions/1fad3323-b1bb-4e2d-9900-ab50be59e3fe

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame
import Mathlib.Tactic

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (u v w : E4) (delta a : Real)
    (hu : norm u = 1) (hiv : |inner Real u v| ≤ delta)
    (hn : norm (w-v) ≤ a) : |inner Real u w| ≤ delta+a  := by
  have h : inner Real u w = inner Real u v + inner Real u (w - v) := by
    rw [inner_sub_right]; ring
  rw [h]
  refine (abs_add_le _ _).trans (add_le_add hiv ?_)
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hu, one_mul]; exact hn

