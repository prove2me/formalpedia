-- Prove2me | Definitions.hex_f2.hex_2a.Def_Tile_Construction_Passes_Lift_ChainStock
-- name    : Tile_Construction_Passes_Lift_ChainStock
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:53:27.23773+00:00
-- url     : https://prove2.me/theorems/f22a423c-cd00-47c7-bc73-db867f2e1461
-- title:
--   Tile.Construction.Passes.Lift.ChainStock
-- statement:
--   Source roles of the CHAIN templates.
--
--   Definition layer of module `Tile.Construction.Passes.Lift.ChainStock` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Lift/ChainStock.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_c2.hex_95.Def_Tile_Construction_Prefix_SealLN
import Definitions.hex_c4.hex_97.Def_Tile_Construction_Prefix_ReaderTriggerWord_grp
import Init.Core
import Init.Data.Bool
import Init.Data.Cast
import Init.Data.Char.Basic
import Init.Data.Fin.Basic
import Init.Data.Fin.Fold
import Init.Data.Int.Basic
import Init.Data.List.Basic
import Init.Data.List.FinRange
import Init.Data.List.Lemmas
import Init.Data.List.OfFn
import Init.Data.List.Zip
import Init.Data.Nat.Basic
import Init.Data.Repr
import Init.Data.String.Basic
import Init.Data.String.Bootstrap
import Init.Data.String.Decode
import Init.Data.String.Defs
import Init.Data.String.Extra
import Init.Data.String.FindPos
import Init.Data.String.Hashable
import Init.Data.String.Iter.Basic
import Init.Data.String.Iter.Intercalate
import Init.Data.String.Iterate
import Init.Data.String.Iterator
import Init.Data.String.Legacy
import Init.Data.String.Length
import Init.Data.String.Modify
import Init.Data.String.OrderInstances
import Init.Data.String.Pattern.Basic
import Init.Data.String.Pattern.Char
import Init.Data.String.Pattern.Pred
import Init.Data.String.Pattern.String
import Init.Data.String.PosRaw
import Init.Data.String.Search
import Init.Data.String.Slice
import Init.Data.String.Stream
import Init.Data.String.Subslice
import Init.Data.String.Substring
import Init.Data.String.TakeDrop
import Init.Data.String.Termination
import Init.Data.String.ToSlice
import Init.Data.ToString.Basic
import Init.Data.Zero
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Defs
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
import Mathlib.Data.List.GetD
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Function.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Lift.ChainStock

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Prefix.Q6serGen (CKind)

/-- Semantic constructor provenance for one CHAIN tile. -/
abbrev Role := Tile.Construction.Prefix.WorkingReset.ResetRole ⊕
  (Tile.Construction.Prefix.Return.Role ⊕ Tile.Construction.Prefix.SealLN.Role)

/-- Full physical tile of a source role before framing. -/
def faces : Role → PhysicalTile 3 String
  | .inl r => Tile.Construction.Prefix.WorkingReset.faces r
  | .inr (.inl r) => Tile.Construction.Prefix.Return.faces r
  | .inr (.inr r) => Tile.Construction.Prefix.SealLN.faces r

def resetRoles (p : Tile.Construction.Prefix.Stitch.ResetPhase) : List Role :=
  List.ofFn fun i : Fin (Tile.Construction.Prefix.Stitch.points p).length => .inl (.inl ⟨p, i⟩)

def resetFork (first : Bool) : Role := .inl (.inr first)

def returnRoles {n : ℕ} (f : Fin n → Tile.Construction.Prefix.Return.Role) : List Role :=
  List.ofFn fun i => .inr (.inl (f i))

def sealRoles {n : ℕ} (f : Fin n → Tile.Construction.Prefix.SealLN.Role) : List Role :=
  List.ofFn fun i => .inr (.inr (f i))

/-- The original eight CHAIN pieces, by semantic phase and phase ordinal.
X is an unplaced PROBE launch and is deliberately outside this grammar. -/
def roles : CKind → List Role
  | .P => resetRoles .tail ++ [resetFork true]
  | .F => resetRoles .lowerFirst ++ resetRoles .west ++ [resetFork false]
  | .M => resetRoles .lowerMiddle ++ resetRoles .west ++ [resetFork false]
  | .HE => resetRoles .head ++ returnRoles (.entrance) ++ [.inr (.inl .fork)]
  | .Q => returnRoles (.middle) ++ [.inr (.inl .fork)]
  | .TC => returnRoles (.terminal) ++ sealRoles (.cap) ++ [.inr (.inr .fork)]
  | .W => sealRoles (.west) ++ [.inr (.inr .fork)]
  | .HS => sealRoles (.head)
  | .X => []

end Tile.Construction.Passes.Lift.ChainStock


