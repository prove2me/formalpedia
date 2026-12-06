-- Prove2me | Definitions.hex_cc.hex_ca.Def_Tile_Construction_Family_ProbeTailOwnStrings
-- name    : Tile_Construction_Family_ProbeTailOwnStrings
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T20:05:57.989663+00:00
-- url     : https://prove2.me/theorems/ccca0130-66df-46e1-81b6-6cba969fc624
-- title:
--   Tile.Construction.Family.ProbeTailOwnStrings
-- statement:
--   String-level tools of the structural P5 ownership proof (P5T, step 5).
--
--   Definition layer of module `Tile.Construction.Family.ProbeTailOwnStrings` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/ProbeTailOwnStrings.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_9b.hex_7d.Def_Tile_Construction_Prefix_EvenSourceLabels
import Definitions.hex_68.hex_67.Def_Tile_Construction_Frames_FrozenBgateSides_grp
import Init.Core
import Init.Data.Char.Basic
import Init.Data.Option.Basic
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
import Init.Prelude
import Lean
import Lean.Elab.Tactic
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
import Mathlib.Data.List.Infix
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

namespace Tile.Construction.Family.ProbeTailOwnStrings

open Tile.Construction.Frames.Frozen (label suffix)

open Tile.Construction.Prefix.EvenSourceLabels (Closed)

/-- The namespace of the literal heads `H`: labels beginning with one of them. -/
def HeadIn (H : List String) (ℓ : String) : Prop := ∃ h ∈ H, h.toList <+: ℓ.toList

/-- A literal stem `p` separates from every head of `H`: prefix-incomparable with each. -/
def Sep (p : String) (H : List String) : Prop :=
  ∀ h ∈ H, ¬ p.toList <+: h.toList ∧ ¬ h.toList <+: p.toList

instance (p : String) (H : List String) : Decidable (Sep p H) := by
  unfold Sep; infer_instance

/-- The last character of a string. -/
abbrev lastChar (s : String) : Option Char := s.toList.getLast?

/-- The frame digit. -/
def digit : Fin 4 → Char
  | 0 => ' '
  | 1 => '1'
  | 2 => '2'
  | 3 => '3'

/-- A source-shaped label: closed (`]`-terminated) or the side-zero tag (`0`-terminated). -/
def Shaped (ℓ : String) : Prop := Closed ℓ ∨ lastChar ℓ = some '0'

/-- `m` is not the nonzero-frame image of any label (it does not end in `@F1`, `@F2`, `@F3`). -/
def Unframed (m : String) : Prop := ∀ j : Fin 4, j ≠ 0 → ∀ ℓ, m ≠ label j ℓ

/-- The second-to-last character of a string. -/
abbrev penult (s : String) : Option Char := s.toList.reverse[1]?

end Tile.Construction.Family.ProbeTailOwnStrings


