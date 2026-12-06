-- Prove2me | Definitions.hex_8c.hex_af.Def_Tile_Construction_Family_OriginELabelCert
-- name    : Tile_Construction_Family_OriginELabelCert
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T00:54:11.924001+00:00
-- url     : https://prove2.me/theorems/8caff0e2-ff8c-4a16-8807-0f863c39a0ae
-- title:
--   Tile.Construction.Family.OriginELabelCert
-- statement:
--   The ORIGIN-E label codebook is strictly ordered, hence injective.
--
--   Definition layer of module `Tile.Construction.Family.OriginELabelCert` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OriginELabelCert.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f1.hex_0e.Def_Tile_Construction_Family_OriginEProbeData_part12
import Init.Data.String.Lemmas.StringOrder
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
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

set_option autoImplicit false

namespace Tile.Construction.Family.OriginELabelCert

open Lean Elab Command Meta

open Tile.Checker.IndexTree

open Tile.Construction.Family.OriginEProbeData (nativeLabelsTree)

variable {α β : Type}

/-- Map every entry of a tree. -/
def tmap (f : α → β) : T α → T β
  | .leaf => .leaf
  | .node n l v r => .node n (tmap f l) (f v) (tmap f r)

/-- The codebook tree with every label replaced by its character list. -/
def charsTree : T (List Char) := Tile.Construction.Family.OriginEProbeData.charsLabelsTree

deriving instance DecidableEq for Tile.Checker.IndexTree.T

/-- Every neighbouring pair of a list of character lists is strictly increasing. -/
def chainLt : List (List Char) → Bool
  | a :: b :: rest => decide (a < b) && chainLt (b :: rest)
  | _ => true

/-- First and last entries of a tree, and the tree-shaped order check (recursion depth is the
tree height, not the number of labels). -/
def firstT : T (List Char) → Option (List Char)
  | .leaf => none
  | .node _ l v _ => match firstT l with
    | none => some v
    | some a => some a

def lastT : T (List Char) → Option (List Char)
  | .leaf => none
  | .node _ _ v r => match lastT r with
    | none => some v
    | some b => some b

def okT : T (List Char) → Bool
  | .leaf => true
  | .node _ l v r => okT l && okT r &&
      (match lastT l with
        | none => true
        | some b => decide (b < v)) &&
      (match firstT r with
        | none => true
        | some a => decide (v < a))

/-- The child on side `b` (`true` = right); a leaf stays a leaf. -/
def child (b : Bool) : T (List Char) → T (List Char)
  | .leaf => .leaf
  | .node _ l _ r => if b then r else l

/-- The subtree reached by following `p` from the root. -/
def sub (p : List Bool) (t : T (List Char)) : T (List Char) := p.foldl (fun t b => child b t) t

/-- The boundary conditions `okT` checks at the root of a tree. -/
def bnd : T (List Char) → Bool
  | .leaf => true
  | .node _ l v r =>
      (match lastT l with
        | none => true
        | some b => decide (b < v)) &&
      (match firstT r with
        | none => true
        | some a => decide (v < a))

end Tile.Construction.Family.OriginELabelCert


