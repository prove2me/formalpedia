-- Prove2me | solution 1 for NRR.BodySpace.eventually_mem_iff_of_not_mem_frontier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:46:09.62755+00:00
-- url     : https://prove2.me/submissions/328357d8-c230-4125-b9e8-f67b6c2503ff

import Mathlib
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Theorems.hex_ec.hex_03.Thm_NRR_BodySpace_continuous_body
import Theorems.hex_32.hex_57.Thm_NRR_ConvexSubbody_eventually_mem_iff_of_not_mem_frontier


set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open NRR.Geometry
open NRR
open NRR.BodySpace
variable {K : Geometry.ConvexBody Plane} {A : ℝ}
namespace NRR.BodySpace
theorem _root_.solution
    {α : Type*} {l : Filter α}
    {C : α → BodySpace K A} {C₀ : BodySpace K A}
    (hC : Tendsto C l (𝓝 C₀))
    {x : Plane} (hx : x ∉ frontier (C₀.body : Set Plane)) :
    ∀ᶠ a in l,
      (x ∈ ((C a).body : Set Plane) ↔
       x ∈ (C₀.body : Set Plane)) :=
  ConvexSubbody.eventually_mem_iff_of_not_mem_frontier
    ((continuous_body.tendsto C₀).comp hC) hx
end NRR.BodySpace
