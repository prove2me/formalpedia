-- Prove2me | Definitions.hex_a1.hex_e0.Def_Tile_Checker_RouteTransport
-- name    : Tile_Checker_RouteTransport
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:31:42.047067+00:00
-- url     : https://prove2.me/theorems/a1e0168d-2413-461c-b43b-2a843032a4e2
-- title:
--   Tile.Checker.RouteTransport
-- statement:
--   Carrying a route certificate to a larger stock.
--
--   Definition layer of module `Tile.Checker.RouteTransport` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/RouteTransport.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_81.hex_f0.Def_Tile_Checker_FiniteSingletonTraceCertificate
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

set_option autoImplicit false

namespace Tile.Checker.FiniteSingletonTrace

open Tile.ATAM Tile.Geometry

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **The canonical port index of a stock**: keys and fibres read off the face
graph `expectedPortEntries T`. -/
def canonicalIndex (T : Finset (PhysicalTile d Label)) : PortIndex d Label where
  keys := (expectedPortEntries T).image Prod.fst
  fiber k := ((expectedPortEntries T).filter fun e => e.1 = k).image Prod.snd

variable {Label' : Type*} [DecidableEq Label']

end Tile.Checker.FiniteSingletonTrace


