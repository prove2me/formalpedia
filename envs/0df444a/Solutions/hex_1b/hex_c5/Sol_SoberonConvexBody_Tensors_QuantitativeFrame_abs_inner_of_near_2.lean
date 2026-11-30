-- Prove2me | solution 2 for SoberonConvexBody.Tensors.QuantitativeFrame.abs_inner_of_near
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:40:23.163934+00:00
-- url     : https://prove2.me/submissions/d12936e4-3e0a-4333-9df5-dd97aef2666e

import Definitions.hex_2c.hex_24.Def_SoberonConvexBody_FrameBasics
import Definitions.hex_c8.hex_fe.Def_SoberonConvexBody_QuantitativeFrame

set_option autoImplicit true
noncomputable section
open SoberonConvexBody SoberonConvexBody.Tensors
open scoped BigOperators
open SoberonConvexBody.Tensors.QuantitativeFrame
namespace SoberonConvexBody.Tensors.QuantitativeFrame
theorem _root_.solution (u v w : E4) (delta a : Real)
    (hu : norm u = 1) (hiv : |inner Real u v| ≤ delta)
    (hn : norm (w-v) ≤ a) : |inner Real u w| ≤ delta+a := by
  have heq : inner Real u w = inner Real u v + inner Real u (w-v) := by
    rw [inner_sub_right]
    ring
  calc
    |inner Real u w| = |inner Real u v + inner Real u (w-v)| := by rw [heq]
    _ ≤ |inner Real u v| + |inner Real u (w-v)| := abs_add_le _ _
    _ ≤ delta + norm u * norm (w-v) :=
      add_le_add hiv (abs_real_inner_le_norm _ _)
    _ ≤ delta+a := by rw [hu, one_mul]; linarith
end SoberonConvexBody.Tensors.QuantitativeFrame
