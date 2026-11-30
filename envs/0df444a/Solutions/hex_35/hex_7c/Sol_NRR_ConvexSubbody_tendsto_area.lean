-- Prove2me | solution 1 for NRR.ConvexSubbody.tendsto_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:40:26.751133+00:00
-- url     : https://prove2.me/submissions/090d86eb-3866-413f-80f8-d647f339cfaf

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Theorems.hex_43.hex_e4.Thm_NRR_ConvexSubbody_continuousAt_area

set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀)) :
    Tendsto (fun a => (C a).area) l (𝓝 C₀.area) :=
  ((continuous_iff_continuousAt.mpr (fun C₀ => continuousAt_area C₀)).tendsto C₀).comp hC
end NRR.ConvexSubbody
