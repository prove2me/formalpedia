-- Prove2me | Definitions.hex_45.hex_ed.Def_Tile_ATAM_FiniteRun_part2
-- name    : Tile_ATAM_FiniteRun_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:10:35.016652+00:00
-- url     : https://prove2.me/theorems/45ed1485-897d-4aa8-a689-f567eb18d5ea
-- title:
--   Tile.ATAM.FiniteRun (part 2)
-- statement:
--   Explicit finite placement runs.
--
--   Second part of the definition layer of module `Tile.ATAM.FiniteRun` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_ATAM_FiniteRun`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/FiniteRun.lean

import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Definitions.hex_02.hex_ba.Def_Tile_ATAM_Sequence_part2
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic

namespace Tile

namespace ATAM

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace PlacementRun

/-- A fixed start state and chronological placement list determine a unique
final state.  Enabledness witnesses are propositions and therefore cannot
change the assembly obtained by replaying the list. -/
theorem final_unique (S : System d Label)
    {start firstFinish secondFinish : S.State}
    {placements : List S.Placement}
    (first : S.PlacementRun start placements firstFinish)
    (second : S.PlacementRun start placements secondFinish) :
    firstFinish = secondFinish := by
  induction first generalizing secondFinish with
  | nil =>
      cases second
      rfl
  | @cons before firstFinish placement rest enabled tail ih =>
      cases second with
      | @cons _ secondFinish _ _ enabled' tail' =>
          have henabled : enabled' = enabled := Subsingleton.elim _ _
          subst enabled'
          exact ih tail'

/-- Split a genuine chronological run after exactly `n` source placements. -/
theorem splitAt (S : System d Label)
    {start finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun start placements finish)
    (n : ℕ) (hn : n ≤ placements.length) :
    ∃ middle : S.State,
      S.PlacementRun start (placements.take n) middle ∧
        S.PlacementRun middle (placements.drop n) finish := by
  induction run generalizing n with
  | @nil state =>
      refine ⟨state, ?_, ?_⟩
      · simpa using PlacementRun.nil state
      · simpa using PlacementRun.nil state
  | @cons before finish placement rest enabled tail ih =>
      cases n with
      | zero =>
          exact ⟨before, PlacementRun.nil before,
            by simpa using PlacementRun.cons enabled tail⟩
      | succ n =>
          have hn' : n ≤ rest.length := by simpa using hn
          rcases ih n hn' with ⟨middle, hleading, htrailing⟩
          exact ⟨middle, PlacementRun.cons enabled hleading, htrailing⟩

/-- Split a run whose placement list is presented as an exact append.  The
intermediate state is produced by the left list and is the start state for the
right list. -/
theorem splitAppend (S : System d Label)
    {start finish : S.State} (left right : List S.Placement)
    (run : S.PlacementRun start (left ++ right) finish) :
    ∃ middle : S.State,
      S.PlacementRun start left middle ∧
        S.PlacementRun middle right finish := by
  induction left generalizing start with
  | nil =>
      exact ⟨start, PlacementRun.nil start, by simpa using run⟩
  | cons placement left ih =>
      cases run with
      | @cons before finish _ _ enabled tail =>
          rcases ih tail with ⟨middle, hleft, hright⟩
          exact ⟨middle, PlacementRun.cons enabled hleft, hright⟩

/-- Append one genuine attachment to an explicit run. -/
theorem snoc (S : System d Label)
    {before middle finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements middle)
    {placement : S.Placement}
    (enabled : S.CanAttach middle placement.position placement.tile)
    (hfinish : finish =
      S.attachState middle placement.position placement.tile enabled) :
    S.PlacementRun before (placements ++ [placement]) finish := by
  subst finish
  induction run with
  | nil =>
      simp only [List.nil_append]
      exact PlacementRun.cons enabled (PlacementRun.nil _)
  | @cons first middle firstPlacement rest firstEnabled tail ih =>
      simp only [List.cons_append]
      exact PlacementRun.cons firstEnabled (ih enabled)

/-- Every ordinary finite production has an explicit chronological placement
list. -/
theorem exists_of_finiteProduces (S : System d Label)
    {before finish : S.State} (run : S.FiniteProduces before finish) :
    ∃ placements : List S.Placement,
      S.PlacementRun before placements finish := by
  change Relation.ReflTransGen S.OneStep before finish at run
  induction run with
  | refl => exact ⟨[], PlacementRun.nil _⟩
  | @tail middle last hprefix step ih =>
      rcases ih with ⟨placements, hplacements⟩
      rcases (S.oneStep_iff_exists_canAttach middle last).mp step with
        ⟨p, tile, enabled, hfinish⟩
      let placement : S.Placement := ⟨p, tile⟩
      exact ⟨placements ++ [placement],
        hplacements.snoc S enabled hfinish⟩

/-- A run preserves its initial raw configuration. -/
theorem isSubconfiguration (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish) :
    Configuration.IsSubconfiguration before.1 finish.1 := by
  induction run with
  | nil => exact Configuration.isSubconfiguration_refl _
  | @cons before finish placement rest enabled tail ih =>
      exact (S.canAttach_oneStep before placement.position placement.tile
        enabled).isSubconfiguration S |>.trans ih

/-- Every advertised placement occurs with its exact tile value in the final
state. -/
theorem final_value_of_mem (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    finish.1 placement.position = some placement.tile := by
  induction run with
  | nil => simp at hmem
  | @cons before finish first rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have hsub := isSubconfiguration S tail
        apply hsub placement.position placement.tile
        rw [S.attachState_val]
        exact Configuration.place_same _ _ _
      · exact ih hrest

/-- A cell occupied at the start of a suffix cannot be the target of any
placement in that suffix. -/
theorem position_ne_of_start_value (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hvalue : before.1 p = some tile)
    {placement : S.Placement} (hmem : placement ∈ placements) :
    placement.position ≠ p := by
  induction run with
  | nil => simp at hmem
  | @cons before finish first rest enabled tail ih =>
      rcases List.mem_cons.mp hmem with rfl | hrest
      · intro heq
        subst p
        rw [enabled.2.1] at hvalue
        contradiction
      · have hnextValue :
            (S.attachState before first.position first.tile enabled).1 p =
              some tile := by
          apply (S.canAttach_oneStep before first.position first.tile enabled)
            |>.isSubconfiguration S p tile hvalue
        exact ih hnextValue hrest

/-- Every final tile was either already present at the start or was supplied
by one uniquely positioned entry of the placement suffix. -/
theorem start_value_or_exists_placement (S : System d Label)
    {before finish : S.State} {placements : List S.Placement}
    (run : S.PlacementRun before placements finish)
    {p : Geometry.Position d} {tile : TileType d (GluePort Label)}
    (hfinal : finish.1 p = some tile) :
    before.1 p = some tile ∨
      ∃ placement ∈ placements,
        placement.position = p ∧ placement.tile = tile := by
  induction run with
  | nil => exact Or.inl hfinal
  | @cons before finish first rest enabled tail ih =>
      rcases ih hfinal with hnext | ⟨placement, hmem, hposition, htile⟩
      · rw [S.attachState_val] at hnext
        by_cases hp : p = first.position
        · subst p
          have hfirstTile : first.tile = tile := by
            exact Option.some.inj
              ((Configuration.place_same before.1 first.position first.tile).symm.trans
                hnext)
          exact Or.inr ⟨first, List.mem_cons_self, rfl, hfirstTile⟩
        · have hstart : before.1 p = some tile := by
            simpa [Configuration.place, hp] using hnext
          exact Or.inl hstart
      · exact Or.inr ⟨placement, List.mem_cons_of_mem first hmem,
          hposition, htile⟩

end PlacementRun

end System

end ATAM

end Tile


