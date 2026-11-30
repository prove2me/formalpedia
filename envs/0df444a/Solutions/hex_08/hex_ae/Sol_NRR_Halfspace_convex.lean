-- Prove2me | solution 1 for NRR.Halfspace.convex
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:59:29.76041+00:00
-- url     : https://prove2.me/submissions/47398fa5-08ae-4e1d-b6b8-263b469a59d6

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace

set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace
namespace NRR.Halfspace
theorem _root_.solution (u : E2) (c : ℝ) : Convex ℝ (Halfspace.of u c) :=
  Geometry.lowerClosedHalfspace_convex u c
end NRR.Halfspace
