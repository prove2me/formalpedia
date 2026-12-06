-- Prove2me | Definitions.hex_fd.hex_dc.Def_Tile_Gadgets_Competition_CounterRoute
-- name    : Tile_Gadgets_Competition_CounterRoute
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:20:34.313415+00:00
-- url     : https://prove2.me/theorems/fddc1f8b-0ba0-42ef-8d52-f32f31b14065
-- title:
--   Tile.Gadgets.Competition.CounterRoute
-- statement:
--   The native counter row as a certified route.
--
--   Definition layer of module `Tile.Gadgets.Competition.CounterRoute` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Gadgets/Competition/CounterRoute.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Basic
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Gadgets.Competition

open Tile.ATAM

open Tile.Geometry

noncomputable section

universe u

/-- A directed positive bond from the second placement to the first.  The
direction is recorded because `SelfSupported` needs the actual support face,
not merely an undirected adjacency fact. -/
def PositiveBond {d : ℕ} {Label : Type u} [DecidableEq Label]
    (S : System d Label) (a b : S.Placement) : Prop :=
  ∃ direction : Direction d,
    Position.translate direction.step b.position = a.position ∧
      0 < bondStrength S.glue.interactionLaw b.tile a.tile direction

end

end Tile.Gadgets.Competition


