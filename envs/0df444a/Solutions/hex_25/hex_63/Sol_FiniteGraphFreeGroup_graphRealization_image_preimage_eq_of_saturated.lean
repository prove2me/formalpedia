-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealization_image_preimage_eq_of_saturated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:01:44.92429+00:00
-- url     : https://prove2.me/submissions/9f789823-9110-4a2f-9a3f-6beccc0b652c

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] {s : Set (graphRealizationPre V)}
    (hs : ∀ {x y : graphRealizationPre V},
      Relation.EqvGen (graphRealizationGenerator (V := V)) x y →
        (x ∈ s ↔ y ∈ s)) :
    graphRealizationQuotient ⁻¹' (graphRealizationQuotient '' s) = s := by
  ext x
  constructor
  · rintro ⟨y, hy, hxy⟩
    exact (hs (Quotient.exact hxy)).mp hy
  · intro hx
    exact ⟨x, hx, rfl⟩
end FiniteGraphFreeGroup
