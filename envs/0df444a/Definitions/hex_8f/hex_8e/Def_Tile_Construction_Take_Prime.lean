-- Prove2me | Definitions.hex_8f.hex_8e.Def_Tile_Construction_Take_Prime
-- name    : Tile_Construction_Take_Prime
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T01:18:08.946519+00:00
-- url     : https://prove2.me/theorems/8f8eecf7-3ebe-4491-9175-699ee7d16767
-- title:
--   Tile.Construction.Take.Prime
-- statement:
--   The paper's four named semantic TAKE pairs and its narrowed store test. -/.
--
--   Definition layer of module `Tile.Construction.Take.Prime` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Take/Prime.lean

import Definitions.hex_1a.hex_62.Def_Tile_Construction_Native_SeedRaw_grp
import Init.Core
import Init.Data.Repr
import Init.Data.String.Bootstrap
import Init.Data.String.Defs
import Init.Prelude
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
import Mathlib.Data.String.Basic
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Std.Data.String.ToNat

set_option autoImplicit false

namespace Tile.Construction.Take.Prime

open Tile.ATAM

open Tile.Construction.Native.CommonSelectSourceDecoder

open Tile.Construction.Select.Select (zp)

/-- Exactly the four source-state-name pairs in the repaired TAKE contract. -/
def SemTake (s t : StateName) : Prop :=
  (s = .q 0 ∧ t = .q 2282) ∨
  (s = .q 1 ∧ t = .q 1046) ∨
  (s = .q 1666 ∧ t = .q 2282) ∨
  (s = .q 2357 ∧ t = .q 1046)

/-- Inspect one shared semantic pair on the upward even read-zero/write-one
store face. The station index is geometric and does not enter the label. -/
def TakePrime (i : Fin 4) (_k : Nat) (τ : TileType 3 (GluePort String)) : Prop :=
  ∃ s t : StateName, SemTake s t ∧
    τ zp = some (Tile.Construction.Frames.Frozen.label
        (Tile.Construction.Passes.Cbp.Elbow.cbpFrameIndex i)
      (storeLabel i .e true s t))

/-- Every narrowed TAKE still satisfies the old broad written-one test. -/
theorem takePrime_sourceWrite (i : Fin 4) (k : Nat)
    (τ : TileType 3 (GluePort String)) :
    TakePrime i k τ → SourceWrite i true τ := by
  rintro ⟨s, t, _, h⟩
  exact ⟨.e, s, t, h⟩

/-- Written-bit separation excludes the broad written-zero column. -/
theorem takePrime_not_sourceWrite_false (i : Fin 4) (k : Nat)
    (τ : TileType 3 (GluePort String)) :
    TakePrime i k τ → ¬ SourceWrite i false τ := by
  intro h
  exact sourceWrite_not_both i τ (takePrime_sourceWrite i k τ h)

/-- The unchanged native PASS test is disjoint from the narrowed TAKE test. -/
theorem takePrime_not_pass (i : Fin 4) (k : Nat)
    (τ : TileType 3 (GluePort String)) :
    TakePrime i k τ → ¬ IsPass i k τ :=
  takePrime_not_sourceWrite_false i k τ

end Tile.Construction.Take.Prime


