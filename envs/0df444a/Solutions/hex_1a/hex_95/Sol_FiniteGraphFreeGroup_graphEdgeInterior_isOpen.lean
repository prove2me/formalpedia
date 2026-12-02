-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphEdgeInterior_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:58.462981+00:00
-- url     : https://prove2.me/submissions/1b154439-ab63-46e7-a797-5eab5a0df3e8

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_24.hex_e7.Thm_FiniteGraphFreeGroup_graphEdgeInteriorPre_isOpen
import Theorems.hex_53.hex_5f.Thm_FiniteGraphFreeGroup_graphEdgeInteriorPre_saturated
import Theorems.hex_5a.hex_1a.Thm_FiniteGraphFreeGroup_graphRealization_image_isOpen_of_saturated


set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    (e : Quiver.Total V) : IsOpen (graphEdgeInterior e) :=
  graphRealization_image_isOpen_of_saturated
    (graphEdgeInteriorPre_saturated e) (graphEdgeInteriorPre_isOpen e)
end FiniteGraphFreeGroup
