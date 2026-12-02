-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphEdgeInterior_preimage
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:06:52.801664+00:00
-- url     : https://prove2.me/submissions/ade7c1dd-446e-4e21-a1af-3caf6bc08902

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_53.hex_5f.Thm_FiniteGraphFreeGroup_graphEdgeInteriorPre_saturated
import Theorems.hex_25.hex_63.Thm_FiniteGraphFreeGroup_graphRealization_image_preimage_eq_of_saturated


set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) :
    graphRealizationQuotient ⁻¹' graphEdgeInterior e = graphEdgeInteriorPre e :=
  graphRealization_image_preimage_eq_of_saturated (graphEdgeInteriorPre_saturated e)
end FiniteGraphFreeGroup
