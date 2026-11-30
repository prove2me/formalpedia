-- Prove2me | solution 1 for NRR.ConvexSubbody.eventually_mem_iff_of_not_mem_frontier
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T23:28:02.994221+00:00
-- url     : https://prove2.me/submissions/0639e199-286b-43e9-8ff9-e5400648cf49

import Mathlib
import Definitions.hex_40.hex_81.Def_NRR_BodySpace_ConvexClosed
import Definitions.hex_c4.hex_e0.Def_NRR_BodySpace_MembershipStability
import Theorems.hex_a3.hex_1a.Thm_NRR_ConvexSubbody_eventually_not_mem_of_not_mem
import Theorems.hex_44.hex_f6.Thm_NRR_ConvexSubbody_eventually_mem_of_mem_interior

set_option autoImplicit true
open MeasureTheory Metric Filter Topology
open scoped RealInnerProductSpace
open NRR.Geometry
open NRR
open NRR.ConvexSubbody
variable {K : Geometry.ConvexBody Plane}
namespace NRR.ConvexSubbody
theorem _root_.solution
    {α : Type*} {l : Filter α}
    {C : α → ConvexSubbody K} {C₀ : ConvexSubbody K}
    (hC : Tendsto C l (𝓝 C₀))
    {x : Plane} (hx : x ∉ frontier (C₀.body : Set Plane)) :
    ∀ᶠ a in l,
      (x ∈ ((C a).body : Set Plane) ↔ x ∈ (C₀.body : Set Plane)) := by
  by_cases hx' : x ∈ (C₀.body : Set Plane);
  · have := NRR.ConvexSubbody.eventually_mem_of_mem_interior hC ( show x ∈ interior ( C₀.body : Set Plane ) from ?_ );
    · filter_upwards [ this ] with a ha using iff_of_true ha hx';
    · contrapose! hx;
      exact ⟨ subset_closure hx', hx ⟩;
  · filter_upwards [ NRR.ConvexSubbody.eventually_not_mem_of_not_mem hC hx' ] with a ha using iff_of_false ha hx'
end NRR.ConvexSubbody
