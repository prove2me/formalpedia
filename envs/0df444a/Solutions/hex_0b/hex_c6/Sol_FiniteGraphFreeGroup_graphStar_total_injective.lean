-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphStar_total_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:51.080361+00:00
-- url     : https://prove2.me/submissions/d587ca8b-fecf-4872-98a6-528fb4ee09f8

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
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    {x : V} : Function.Injective (fun s : Quiver.Star x =>
      (⟨x, s.1, s.2⟩ : Quiver.Total V)) := by
  rintro ⟨y, e⟩ ⟨z, f⟩ h
  cases h
  rfl
end FiniteGraphFreeGroup
