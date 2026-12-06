-- Prove2me | Definitions.hex_7e.hex_d2.Def_Tile_Construction_Race_Generated
-- name    : Tile_Construction_Race_Generated
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:11:59.182632+00:00
-- url     : https://prove2.me/theorems/7ed2c12c-5f6d-4488-943f-0ed6f5022261
-- title:
--   Tile.Construction.Race.Generated
-- statement:
--   R5 centre competition: stock, side pieces and demo seed.
--
--   Definition layer of module `Tile.Construction.Race.Generated` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Race/Generated.lean

/- GENERATED R5 CENTRE-COMPETITION DATA. DO NOT EDIT BY HAND. -/

import Definitions.hex_5a.hex_bb.Def_Tile_Geometry_Direction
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

set_option autoImplicit false

set_option linter.style.longLine false

namespace Tile.Construction.Race.Generated

open Tile.Geometry

def zp : Direction 3 := ⟨2, .positive⟩

def pos (x y z : ℤ) : Position 3 := ![x, y, z]

/-- Six face codes of a stock row (`0` blank, `c + 1` label `c`). -/
structure TileRow where
  xmCode : Nat
  xpCode : Nat
  ymCode : Nat
  ypCode : Nat
  zmCode : Nat
  zpCode : Nat
  deriving DecidableEq, Repr

namespace Native

end Native

end Tile.Construction.Race.Generated


