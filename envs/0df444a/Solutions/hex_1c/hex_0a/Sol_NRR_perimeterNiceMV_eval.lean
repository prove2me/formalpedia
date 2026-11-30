-- Prove2me | solution 1 for NRR.perimeterNiceMV_eval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T10:57:11.662788+00:00
-- url     : https://prove2.me/submissions/74b3ab58-bf4a-4845-a3b3-c7e23c98d308

import Definitions.hex_f0.hex_fc.Def_NRR_Multivalued_Operations
import Definitions.hex_2e.hex_ab.Def_NRR_Multivalued_PerimeterObservable

set_option autoImplicit true
open NRR.Geometry
open NRR
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR
theorem _root_.solution
    (hA : 0 < A) (C : BodySpace K A) (t : SignedInterval) :
    (perimeterNiceMV K A hA).eval C t =
      (t : ℝ) - normalizedPerimeter K A hA C := rfl
end NRR
