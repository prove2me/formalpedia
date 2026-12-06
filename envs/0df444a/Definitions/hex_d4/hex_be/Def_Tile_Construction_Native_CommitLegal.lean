-- Prove2me | Definitions.hex_d4.hex_be.Def_Tile_Construction_Native_CommitLegal
-- name    : Tile_Construction_Native_CommitLegal
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:26:41.293254+00:00
-- url     : https://prove2.me/theorems/d4be3465-558c-49c6-a01b-d7f3fa8c30c1
-- title:
--   Tile.Construction.Native.CommitLegal
-- statement:
--   A7: the first-decode classifier of the §7 decoder and the commit adapter.
--
--   Definition layer of module `Tile.Construction.Native.CommitLegal` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Native/CommitLegal.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
import Definitions.hex_8c.hex_5c.Def_Tile_Construction_Native_CommitDecoder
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Native.CommitLegal

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Native.CommitDecoder

namespace FirstDecode

variable {Cell Tile Side Target : Type*} [DecidableEq Cell]
  (L : CommitLayout Cell Tile Side Target)

end FirstDecode

section Generic

variable {SL : Type} [DecidableEq SL] {scale : ℕ+} {Side : Type}
  {code : CanonicalTargetCode 2} (hcode : code.Valid)
  (S : System 3 SL)
  (L : CommitLayout (Blocks.Offset 3 scale) (TileType 3 (GluePort SL)) Side
    (TileType 2 (GluePort code.Label)))

/-- **Layout separation** (P15 table fact): in-range stations are not the centre, and
distinct in-range stations of one side are distinct cells. -/
structure Separated : Prop where
  station_ne_center : ∀ d k, k < L.entryCount d → L.station d k ≠ L.center
  station_ne_station : ∀ d j k, j < k → k < L.entryCount d → L.station d j ≠ L.station d k

/-- **The entry of `k` does not change when its own station is filled.** -/
def EntryStableAtStation : Prop :=
  ∀ d k (c : Blocks.Content 3 scale (TileType 3 (GluePort SL))) τ, k < L.entryCount d →
    L.entry d k (c.place (L.station d k) τ) = L.entry d k c

/-- **The entry of `k` is ready** in block content `c`: no further placement at a vacant
cell changes its reading. -/
def EntryReady (d : Side) (k : ℕ) (c : Blocks.Content 3 scale (TileType 3 (GluePort SL))) :
    Prop :=
  ∀ x τ, c x = none → L.entry d k (c.place x τ) = L.entry d k c

/-- **The SelectBirth evidence** (the source analysis §4.3) of a take of entry `k` on side `d` at
cell `x` of the pre-event block content `c`. -/
structure SelectBirth (c : Blocks.Content 3 scale (TileType 3 (GluePort SL)))
    (x : Blocks.Offset 3 scale) (τ : TileType 3 (GluePort SL)) (d : Side) (k : ℕ) : Prop where
  gate : ∃ σ, c L.center = some σ ∧ L.seedOf σ = none ∧ L.sideOf σ = some d
  at_station : x = L.station d k
  in_range : k < L.entryCount d
  take : L.IsTake d k τ
  passed : ∀ j < k, ∃ σ, c (L.station d j) = some σ ∧ L.IsPass d j σ

end Generic

section Positional

variable {Cell Tile Side Target : Type*}

/-- The §7 layout whose entry `k` of side `d` is the fixed candidate `cand d k`. -/
def positionalLayout (center : Cell) (seedOf : Tile → Option Target)
    (sideOf : Tile → Option Side) (entryCount : Side → ℕ) (station : Side → ℕ → Cell)
    (IsTake IsPass : Side → ℕ → Tile → Prop)
    (take_not_pass : ∀ d k τ, IsTake d k τ → ¬ IsPass d k τ)
    (cand : Side → ℕ → Option Target) : CommitLayout Cell Tile Side Target where
  center := center
  seedOf := seedOf
  sideOf := sideOf
  entryCount := entryCount
  station := station
  IsTake := IsTake
  IsPass := IsPass
  take_not_pass := take_not_pass
  entry d k _ := cand d k
  entry_mono _ _ _ _ _ _ h := h

end Positional

end Tile.Construction.Native.CommitLegal

namespace Tile.Construction.Native.CommitLegal

end Tile.Construction.Native.CommitLegal


