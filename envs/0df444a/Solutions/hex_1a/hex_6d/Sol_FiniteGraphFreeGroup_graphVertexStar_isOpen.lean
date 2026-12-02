-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphVertexStar_isOpen
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:54.21191+00:00
-- url     : https://prove2.me/submissions/b9ddd803-5e41-4a04-83c7-f823414b6d5f

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_c2.hex_0c.Thm_FiniteGraphFreeGroup_graphVertexStarPre_isOpen
import Theorems.hex_7e.hex_9f.Thm_FiniteGraphFreeGroup_graphVertexStarPre_saturated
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
    (v : V) : IsOpen (graphVertexStar v) :=
  graphRealization_image_isOpen_of_saturated
    (graphVertexStarPre_saturated v) (graphVertexStarPre_isOpen v)
end FiniteGraphFreeGroup
