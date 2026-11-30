-- Prove2me | solution 1 for NRR.BodySpace.full_body_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:44:28.366241+00:00
-- url     : https://prove2.me/submissions/4acf66ce-4d49-400d-912f-8207254afc6b

import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_7c.hex_3c.Def_NRR_BodySpace_FullBody

set_option autoImplicit true
open NRR
open Geometry
open NRR.BodySpace
namespace NRR.BodySpace
theorem _root_.solution (K : Geometry.ConvexBody Plane) :
    (full K).body.area = K.area :=
  rfl
end NRR.BodySpace
