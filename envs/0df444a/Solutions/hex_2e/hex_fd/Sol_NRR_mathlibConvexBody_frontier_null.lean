-- Prove2me | solution 1 for NRR.mathlibConvexBody_frontier_null
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:38:48.885896+00:00
-- url     : https://prove2.me/submissions/43e12a21-bee6-479f-be1e-a8edec2903f4

import Mathlib
import Definitions.hex_31.hex_c4.Def_NRR_BodySpace_Basic
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull

set_option autoImplicit true
open MeasureTheory
open NRR.Geometry
open NRR
namespace NRR
theorem _root_.solution (C : _root_.ConvexBody Plane) :
    volume (frontier (C : Set Plane)) = 0 :=
  C.convex'.addHaar_frontier volume
end NRR
