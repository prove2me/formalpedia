-- Prove2me | solution 1 for NRR.BodySpace.tendsto_mem_ae
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:46:55.7717+00:00
-- url     : https://prove2.me/submissions/dbdde27e-3124-4ba4-9fb5-1c37605b45d8

import Mathlib
import Definitions.hex_76.hex_d8.Def_NRR_BodySpace_Compactness
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Definitions.hex_50.hex_73.Def_NRR_Geometry_ConvexBody_PositiveAreaInterior
import Definitions.hex_f9.hex_8f.Def_NRR_BodySpace_PositiveArea
import Theorems.hex_ec.hex_03.Thm_NRR_BodySpace_continuous_body
import Theorems.hex_6d.hex_ea.Thm_NRR_ConvexSubbody_tendsto_indicator_ae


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
    (hC : Tendsto C l (𝓝 C₀)) :
    ∀ᵐ x ∂volume,
      Tendsto
        (fun a =>
          ((C a).body : Set Plane).indicator (fun _ => (1 : ℝ)) x)
        l
        (𝓝
          ((C₀.body : Set Plane).indicator (fun _ => (1 : ℝ)) x)) :=
  ConvexSubbody.tendsto_indicator_ae ((continuous_body.tendsto C₀).comp hC)
end NRR.BodySpace
