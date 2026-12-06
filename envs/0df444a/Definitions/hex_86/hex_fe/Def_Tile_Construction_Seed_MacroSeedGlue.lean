-- Prove2me | Definitions.hex_86.hex_fe.Def_Tile_Construction_Seed_MacroSeedGlue
-- name    : Tile_Construction_Seed_MacroSeedGlue
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:32:40.300969+00:00
-- url     : https://prove2.me/theorems/86fe2d5a-148b-4381-b3c0-4540534a60e1
-- title:
--   Tile.Construction.Seed.MacroSeedGlue
-- statement:
--   P13: gluing finite seed pieces (sub-manifests, rigid motion, relabelling).
--
--   Definition layer of module `Tile.Construction.Seed.MacroSeedGlue` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Seed/MacroSeedGlue.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_37.hex_73.Def_Tile_Checker_FiniteSeedCertificate
import Definitions.hex_19.hex_71.Def_Tile_ATAM_QuarterTurn
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Fin.VecNotation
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Seed.MacroSeedGlue

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSeed

section Sub

variable {α : Type} [DecidableEq α]

/-- The positive-bond path relation of an assembly, restricted to its support. -/
abbrev Reach {β : Type} (law : Model.InteractionLaw β) (A : RawAssembly 3 β) :
    Position 3 → Position 3 → Prop :=
  Relation.ReflTransGen (RestrictedEdge (Bonded law A) A.support)

end Sub

section Move

variable {α β : Type} [DecidableEq α] [DecidableEq β]

/-- Relabel every glue of a tile. -/
def mapTile (f : α → β) (t : PhysicalTile 3 α) : PhysicalTile 3 β := fun d => (t d).map f

/-- The rigid motion: quarter turn `k`, then translation by `v`. -/
def move (k : QuarterTurn) (v : Position 3) (p : Position 3) : Position 3 :=
  Position.translate v (k.rotatePosition p)

/-- Move a seed cell: rotate and translate its position, rotate and relabel its tile. -/
def moveCell (k : QuarterTurn) (v : Position 3) (f : α → β) (c : SeedCell 3 α) : SeedCell 3 β :=
  ⟨move k v c.position, mapTile f (rotateTile k c.tile)⟩

/-- A moved manifest. -/
def movedM (k : QuarterTurn) (v : Position 3) (f : α → β) (M : Manifest 3 α) : Manifest 3 β :=
  M.map (moveCell k v f)

end Move

end Tile.Construction.Seed.MacroSeedGlue


