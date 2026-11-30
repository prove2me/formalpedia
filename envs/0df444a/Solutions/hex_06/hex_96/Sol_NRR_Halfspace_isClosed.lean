-- Prove2me | solution 1 for NRR.Halfspace.isClosed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T11:29:36.377723+00:00
-- url     : https://prove2.me/submissions/7c3c1dd9-889f-41e5-87e7-a35ba28d3cf0

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_43.hex_f6.Def_NRR_Geometry_ConvexBody_HalfspaceCut
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace

set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.Halfspace
namespace NRR.Halfspace
theorem _root_.solution (u : E2) (c : ℝ) : IsClosed (Halfspace.of u c) :=
  Geometry.lowerClosedHalfspace_isClosed u c
end NRR.Halfspace
