-- Prove2me | Definitions.hex_19.hex_bf.Def_Tile_ATAM_Binding_part3
-- name    : Tile_ATAM_Binding_part3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:18:20.291104+00:00
-- url     : https://prove2.me/theorems/19bfb574-2bf5-49e4-8245-6d95a656e7b1
-- title:
--   Tile.ATAM.Binding (part 3)
-- statement:
--   Positive bonds and the binding graph.
--
--   Part 3 of the definition layer of module `Tile.ATAM.Binding` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/Binding.lean

import Definitions.hex_55.hex_2a.Def_Tile_ATAM_Binding_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

namespace Tile

namespace ATAM

/-- Translating both the assembly and oriented face preserves bond strength. -/
theorem faceStrength_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v : Geometry.Position d) (f : Geometry.Face d) :
    faceStrength law (Configuration.translate v assembly) (f.translate v) =
      faceStrength law assembly f := by
  unfold faceStrength
  simp only [Geometry.Face.translate_cell, Geometry.Face.translate_direction]
  rw [Configuration.translate_apply]
  rw [Geometry.Face.translate_neighbor]
  rw [Configuration.translate_apply]

end ATAM

end Tile


