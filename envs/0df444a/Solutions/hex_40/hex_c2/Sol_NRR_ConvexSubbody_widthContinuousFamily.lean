-- Prove2me | solution 1 for NRR.ConvexSubbody.widthContinuousFamily
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:58:40.622026+00:00
-- url     : https://prove2.me/submissions/2f9553a1-c9cb-4ba5-9399-4abb37c14ffa

import Mathlib
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Definitions.hex_5a.hex_30.Def_NRR_Geometry_ConvexBody_SupportFunctionParametric
import Definitions.hex_d8.hex_4e.Def_NRR_Geometry_ConvexBody_WidthFamilies
import Definitions.hex_83.hex_7c.Def_NRR_BodySpace_SupportWidthContinuity
import Theorems.hex_48.hex_49.Thm_NRR_ConvexSubbody_continuous_width

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution :
    Continuous fun z : ConvexSubbody K × Plane => z.1.widthFunction z.2 :=
  continuous_width
end NRR.ConvexSubbody
