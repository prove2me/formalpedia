-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCoverSymmetricFreeGroupoidMap_map_pos
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:07:39.94655+00:00
-- url     : https://prove2.me/submissions/018c80bd-9738-48ac-9b27-cb2fb34ed138

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] (root : V) {x y : graphCoverVertex root}
    (e : x ⟶ y) :
    (graphCoverSymmetricFreeGroupoidMap root).map (Sum.inl e) =
      (Quiver.FreeGroupoid.of V).map e.1 := by
  rfl
end FiniteGraphFreeGroup
