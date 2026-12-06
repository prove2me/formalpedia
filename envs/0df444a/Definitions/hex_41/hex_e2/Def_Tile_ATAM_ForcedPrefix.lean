-- Prove2me | Definitions.hex_41.hex_e2.Def_Tile_ATAM_ForcedPrefix
-- name    : Tile_ATAM_ForcedPrefix
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:09:30.416935+00:00
-- url     : https://prove2.me/theorems/41e29073-7de6-4f7b-9864-ecf6d5810b3d
-- title:
--   Tile.ATAM.ForcedPrefix
-- statement:
--   Forced prefixes of a growth.
--
--   Definition layer of module `Tile.ATAM.ForcedPrefix` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/ForcedPrefix.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_8a.hex_66.Def_Tile_ATAM_System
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

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- **A forced prefix of length `N`**: `N + 1` states joined by `N` placements,
each of which is the unique attachment available at its state.

The states are indexed by `Fin (N + 1)` and the placements by `Fin N`, so a
placement's source is `i.castSucc` and its target `i.succ`, and the two
endpoints of the trace are `0` and `Fin.last N`. -/
structure ForcedPrefix (S : System d Label) (N : ℕ) where
  /-- The states of the trace, from the initial one to the last forced one. -/
  state : Fin (N + 1) → S.State
  /-- Where the `i`-th attachment happens. -/
  pos : Fin N → Geometry.Position d
  /-- What the `i`-th attachment places. -/
  tile : Fin N → TileType d (GluePort Label)
  /-- Each placement is a legal attachment at its source state. -/
  legal : ∀ i, S.CanAttach (state i.castSucc) (pos i) (tile i)
  /-- And it produces the next state. -/
  next : ∀ i, S.attachState (state i.castSucc) (pos i) (tile i) (legal i) = state i.succ
  /-- **Forced**: at each source state it is the *only* attachment available.
  This is the field that carries the content; everything below is bookkeeping
  on top of it. -/
  unique : ∀ i p t, S.CanAttach (state i.castSucc) p t ↔ (p = pos i ∧ t = tile i)

namespace ForcedPrefix

variable {S : System d Label} {N : ℕ} (P : ForcedPrefix S N)

end ForcedPrefix

end ATAM

end Tile


