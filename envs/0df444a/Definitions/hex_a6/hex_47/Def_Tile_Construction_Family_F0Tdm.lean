-- Prove2me | Definitions.hex_a6.hex_47.Def_Tile_Construction_Family_F0Tdm
-- name    : Tile_Construction_Family_F0Tdm
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:51:34.731041+00:00
-- url     : https://prove2.me/theorems/a647b57d-9aad-4be9-9dd5-02c2b3b01c3f
-- title:
--   Tile.Construction.Family.F0Tdm
-- statement:
--   # Physical label constructors for the pending keyed route and shear -/.
--
--   Definition layer of module `Tile.Construction.Family.F0Tdm` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/F0Tdm.lean

import Definitions.hex_1c.hex_27.Def_Tile_Construction_Passes_Lift_Lft1Store_grp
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Family.F0Tdm

open Tile.Construction.Passes.Tdm.Core

/-- One iteration of the exact TDM source loops. The `Fin` seed ranks the
`itertools.product((0,1), repeat=min(n,2))` bit vectors in Python order. -/
structure TdmParam where
  pass : Pass
  mode : Mode
  parity : Parity
  n0 : Fin 5
  seed : Fin (2 ^ Nat.min (n0.val + 1) 2)
  deriving Fintype

open Tile.ATAM Tile.Geometry Tile.Checker.TreeStock

open Tile.Checker.FiniteSingletonTrace

/-- Override one physical face, matching the source's `with_faces`. -/
def withFace (t : PhysicalTile 3 String) (face : Direction 3)
    (value : Option String) : PhysicalTile 3 String :=
  fun d => if d = face then value else t d

/-- The source's private `shear` glue between one cut endpoint and the seven
inserted vertical bridge cells. The crossed glue itself is part of the
formula, so labels shared by different crossings remain distinguishable. -/
def shearSpelling (crossed : String) (k : Nat) : String :=
  "c43-r1-shear[tdm," ++ crossed ++ "," ++ toString k ++ "]"

/-- One physical vertical shear bridge with its two consecutive private
labels. The pending shear pass determines its position and two directions. -/
def shearBridgeTile (crossed : String) (k : Nat)
    (incoming outgoing : Direction 3) : PhysicalTile 3 String :=
  fun d =>
    if d = incoming then some (shearSpelling crossed k)
    else if d = outgoing then some (shearSpelling crossed (k + 1))
    else none

end Tile.Construction.Family.F0Tdm


