-- Prove2me | solution 1 for NRR.ConvexSubbody.continuousAt_area
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T22:38:57.026134+00:00
-- url     : https://prove2.me/submissions/83d091a5-f397-4f55-a688-5ace5daab5ef

import Mathlib
import Definitions.hex_11.hex_e5.Def_NRR_BodySpace_BoundaryNull
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Definitions.hex_bc.hex_98.Def_NRR_BodySpace_AreaContinuity
import Theorems.hex_00.hex_cc.Thm_NRR_ConvexSubbody_measurableSet_body
import Theorems.hex_12.hex_2c.Thm_NRR_ConvexSubbody_area_eq_integral_indicator
import Theorems.hex_6d.hex_ea.Thm_NRR_ConvexSubbody_tendsto_indicator_ae
import Theorems.hex_6c.hex_4b.Thm_NRR_ConvexSubbody_norm_indicator_le_parent
import Theorems.hex_ad.hex_b4.Thm_NRR_ConvexSubbody_integrable_parent_indicator

set_option autoImplicit true
open MeasureTheory
open Filter Topology
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution (C₀ : ConvexSubbody K) :
    ContinuousAt (fun C : ConvexSubbody K => C.area) C₀ := by
  have h_dominated : Filter.Tendsto (fun C => ∫ x, (C.body : Set Plane).indicator (fun _ => (1 : ℝ)) x ∂volume) (nhds C₀) (nhds (∫ x, (C₀.body : Set Plane).indicator (fun _ => (1 : ℝ)) x ∂volume)) := by
    refine' MeasureTheory.tendsto_integral_filter_of_dominated_convergence _ _ _ _ _;
    refine' fun x => ( K : Set Plane ).indicator ( fun _ => 1 ) x;
    · exact Filter.Eventually.of_forall fun n => Measurable.aestronglyMeasurable ( by exact Measurable.indicator measurable_const ( by exact n.measurableSet_body ) );
    · exact Filter.Eventually.of_forall fun C => Filter.Eventually.of_forall fun x => norm_indicator_le_parent C x;
    · convert integrable_parent_indicator K;
    · convert ConvexSubbody.tendsto_indicator_ae _;
      exact Filter.tendsto_id;
  convert h_dominated using 1;
  rw [ show ( fun C : ConvexSubbody K => C.area ) = fun C => ∫ x, ( C.body : Set Plane ).indicator ( fun _ => ( 1 : ℝ ) ) x ∂volume from funext fun _ => ConvexSubbody.area_eq_integral_indicator _ ] ; rw [ ContinuousAt ] ;
end NRR.ConvexSubbody
