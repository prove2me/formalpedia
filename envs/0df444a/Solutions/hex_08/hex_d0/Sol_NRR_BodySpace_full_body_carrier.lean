-- Prove2me | solution 1 for NRR.BodySpace.full_body_carrier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:45:26.853+00:00
-- url     : https://prove2.me/submissions/c3f1b9d1-68fd-42ff-9dc3-0b73915b6a09

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody

set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace
namespace NRR.BodySpace
theorem _root_.solution (K : Geometry.ConvexBody Plane) :
    ((full K).body : Set Plane) = (K : Set Plane) :=
  rfl
end NRR.BodySpace
