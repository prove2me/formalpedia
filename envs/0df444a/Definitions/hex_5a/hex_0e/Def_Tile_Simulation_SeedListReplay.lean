-- Prove2me | Definitions.hex_5a.hex_0e.Def_Tile_Simulation_SeedListReplay
-- name    : Tile_Simulation_SeedListReplay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:13:58.03547+00:00
-- url     : https://prove2.me/theorems/5a0efe31-8194-4993-a936-0b5c2d12ea47
-- title:
--   Tile.Simulation.SeedListReplay
-- statement:
--   Replaying temperature-one growth on serialized placement lists.
--
--   Definition layer of module `Tile.Simulation.SeedListReplay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Simulation/SeedListReplay.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_81.hex_95.Def_Tile_Simulation_ProgramData
import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile

namespace Simulation

namespace SeedListReplay

open ATAM Geometry

universe v

noncomputable section

/-- Signs as booleans. -/
def signEquiv : AxisSign ≃ Bool where
  toFun s := match s with
    | .negative => false
    | .positive => true
  invFun b := if b then .positive else .negative
  left_inv s := by cases s <;> rfl
  right_inv b := by cases b <;> rfl

instance : Primcodable AxisSign := Primcodable.ofEquiv _ signEquiv

instance {d : ℕ} : Primcodable (Direction d) :=
  Primcodable.ofEquiv _ Direction.equivProd

/-- All directions, listed. -/
def dirs (d : ℕ) : List (Direction d) :=
  (List.finRange d).flatMap fun a => [⟨a, .negative⟩, ⟨a, .positive⟩]

/-- Two codes denote the same `d`-dimensional cell. -/
def samePos (d : ℕ) (e c : SeedPlacementCode) : Bool :=
  (List.range d).all fun i => e.coords.getD i 0 == c.coords.getD i 0

/-- The first listed code at the cell of `c`. -/
def lookupAt (d : ℕ) (L : List SeedPlacementCode) (c : SeedPlacementCode) :
    Option SeedPlacementCode :=
  L.find? fun e => samePos d e c

/-- The code of a cell. -/
def posCode {d : ℕ} (p : Position d) : List ℤ := List.ofFn p

/-- The neighbouring cell of `c` across direction `e`. -/
def nbCode (d : ℕ) (c : SeedPlacementCode) (e : Direction d) : SeedPlacementCode :=
  ⟨List.ofFn fun i : Fin d => e.step i + c.coords.getD i 0, 0⟩

variable {d : ℕ} {Label : Type v} [DecidableEq Label] {platform : TilePlatform d Label}

/-- The raw assembly decoded from a bare placement list. -/
def cfg (index : PlatformTileIndex platform) (L : List SeedPlacementCode) :
    RawAssembly d (GluePort Label) :=
  (⟨0, L, []⟩ : ProgramData).decodeSeed index

/-- Positive bond between two decoded ids across `e`. -/
def bondB (index : PlatformTileIndex platform) (t u : ℕ) (e : Direction d) : Bool :=
  decide (0 < bondStrength platform.glue.interactionLaw
    (index.decodeTileId t) (index.decodeTileId u) e)

/-- One neighbour of `c` across `e` is listed and binds `c`. -/
def nbOK (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (c : SeedPlacementCode) (e : Direction d) : Bool :=
  Option.casesOn (lookupAt d L (nbCode d c e)) false fun u => bondB index c.tileId u.tileId e

/-- **The attachment test.** -/
def attachB (index : PlatformTileIndex platform) (L : List SeedPlacementCode)
    (c : SeedPlacementCode) : Bool :=
  (lookupAt d L c).isNone && decide (c.tileId < index.tileCount) &&
    decide (c.coords.length = d) && (dirs d).any (nbOK index L c)

/-- **Validity of a growth history.** -/
def valid (index : PlatformTileIndex platform) :
    List SeedPlacementCode → List SeedPlacementCode → Bool
  | _, [] => true
  | L, c :: h => attachB index L c && valid index (L ++ [c]) h

/-- The placements read off a history. -/
def placements (S : System d Label) (index : PlatformTileIndex platform)
    (h : List SeedPlacementCode) : List S.Placement :=
  h.map fun c => ⟨c.position d, index.decodeTileId c.tileId⟩

section Run

variable (S : System d Label) (hglue : S.glue = platform.glue)
  (htiles : S.tileSet = platform.tileSet) (htemp : S.temperature = 1)

include hglue htiles htemp

end Run

section Complete

variable (S : System d Label) (hglue : S.glue = platform.glue)
  (htiles : S.tileSet = platform.tileSet) (htemp : S.temperature = 1)

include hglue htiles htemp

end Complete

/-- Capped ids: every id at least the tile count decodes to the blank tile. -/
def capId (index : PlatformTileIndex platform) (t : ℕ) : Fin (index.tileCount + 1) :=
  ⟨min t index.tileCount, Nat.lt_succ_of_le (min_le_right _ _)⟩

/-- The fold form of `valid`. -/
def validStep (index : PlatformTileIndex platform) (s : Bool × List SeedPlacementCode)
    (c : SeedPlacementCode) : Bool × List SeedPlacementCode :=
  (s.1 && attachB index s.2 c, s.2 ++ [c])

end

end SeedListReplay

end Simulation

end Tile


