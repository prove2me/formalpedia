-- Prove2me | Definitions.hex_bb.hex_dc.Def_Tile_ATAM_FiniteRun_part3
-- name    : Tile_ATAM_FiniteRun_part3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:12:25.711969+00:00
-- url     : https://prove2.me/theorems/bbdc9158-6b09-43b1-b025-0502274207d9
-- title:
--   Tile.ATAM.FiniteRun (part 3)
-- statement:
--   Explicit finite placement runs.
--
--   Part 3 of the definition layer of module `Tile.ATAM.FiniteRun` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/FiniteRun.lean

import Definitions.hex_45.hex_ed.Def_Tile_ATAM_FiniteRun_part2
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

/-- Positions occurring in an explicit chronological placement list. -/
def placedSupport {S : System d Label} (placements : List S.Placement) :
    Set (Geometry.Position d) :=
  {position | ∃ placement ∈ placements, placement.position = position}

/-- Forget explicit placement labels to recover ordinary finite production. -/
theorem toFiniteProduces (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    S.FiniteProduces before finish := by
  induction run with
  | nil => exact Relation.ReflTransGen.refl
  | @cons before finish placement rest enabled tail ih =>
      exact (Relation.ReflTransGen.single
        (S.canAttach_oneStep before placement.position placement.tile enabled)).trans ih

/-- The empty list has no effect. -/
theorem nil_iff (S : System d Label) (before finish : S.State) :
    S.PlacementRun before [] finish ↔ finish = before := by
  constructor
  · intro run
    cases run
    rfl
  · rintro rfl
    exact PlacementRun.nil _

/-- Every entry of an explicit run belongs to the system inventory. -/
theorem tile_mem (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    placement.tile ∈ S.tileSet := by
  induction run with
  | nil => simp at hmem
  | @cons before finish first rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · exact enabled.1
      · exact ih hrest

/-- No physical cell can occur twice in a genuine placement history. -/
theorem positions_nodup (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    (placements.map Placement.position).Nodup := by
  induction run with
  | nil => exact List.nodup_nil
  | @cons before finish first rest enabled tail ih =>
      rw [List.map_cons]
      apply List.nodup_cons.mpr
      refine ⟨?_, ih⟩
      intro hposition
      rcases List.mem_map.mp hposition with
        ⟨later, hlaterMem, hlaterPosition⟩
      have hfirstValue :
          (S.attachState before first.position first.tile enabled).1
              first.position = some first.tile := by
        rw [S.attachState_val]
        exact Configuration.place_same _ _ _
      exact (tail.position_ne_of_start_value S hfirstValue hlaterMem)
        hlaterPosition

end PlacementRun

end System

end ATAM

end Tile


