-- Prove2me | Definitions.hex_a0.hex_01.Def_Tile_Checker_GenStock
-- name    : Tile_Checker_GenStock
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:37:17.656264+00:00
-- url     : https://prove2.me/theorems/a00142bc-7bd0-4e6c-aa2c-ef7df75543db
-- title:
--   Tile.Checker.GenStock
-- statement:
--   Stocks generated from a rule.
--
--   Definition layer of module `Tile.Checker.GenStock` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Checker/GenStock.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d8.hex_1f.Def_Tile_Checker_TreeStock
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

namespace Tile.Checker.IndexTree

variable {α : Type}

/-- The balanced tree listing `f lo, f (lo + 1), ..., f (lo + n - 1)`,
by structural recursion on the fuel `fuel` (enough when `n ≤ fuel`). -/
def T.ofFnAux (f : Nat → α) : Nat → Nat → Nat → T α
  | 0, _, _ => .leaf
  | fuel + 1, lo, n =>
      if n = 0 then .leaf
      else .node n (T.ofFnAux f fuel lo (n / 2)) (f (lo + n / 2))
        (T.ofFnAux f fuel (lo + n / 2 + 1) (n - n / 2 - 1))

/-- The balanced tree listing `f 0, ..., f (n - 1)`. -/
def T.ofFn (f : Nat → α) (n : Nat) : T α := T.ofFnAux f n 0 n

end Tile.Checker.IndexTree

namespace Tile.Checker.TreeStock

open Tile.Geometry Tile.Checker.IndexTree

/-- The row with face code `f q` in direction `q`. -/
def TileRow.ofCodes (f : Direction 3 → Nat) : TileRow := ⟨f xm, f xp, f ym, f yp, f zm, f zp⟩

namespace Stock

variable {N : Nat} (s : Stock)

end Stock

/-- **A stock given by its construction rule.**  Rows and labels are indexed by
types of the rule, numbered by explicit partial inverses; the owners of a label
on a face are given by the rule, with the law `owners_spec`. -/
structure GenStock (N : Nat) where
  /-- Row indices of the rule (e.g. gadget kind and its parameters). -/
  Row : Type
  /-- Labels of the rule. -/
  Lab : Type
  /-- Number of rows. -/
  nR : Nat
  encR : Row → Nat
  decR : Nat → Option Row
  encL : Lab → Nat
  decL : Nat → Option Lab
  /-- The faces of a row. -/
  face : Row → Direction 3 → Option Lab
  /-- The rows carrying a label on a face, by the rule. -/
  owners : Lab → Direction 3 → List Row
  encR_lt : ∀ r, encR r < nR
  decR_encR : ∀ r, decR (encR r) = some r
  encR_of_decR : ∀ i r, decR i = some r → encR r = i
  encL_lt : ∀ l, encL l < N
  decL_encL : ∀ l, decL (encL l) = some l
  encL_of_decL : ∀ c l, decL c = some l → encL l = c
  /-- **The owner law**: a row owns a label on a face exactly when that face
  carries the label. -/
  owners_spec : ∀ l d r, r ∈ owners l d ↔ face r d = some l

namespace GenStock

variable {N : Nat} (g : GenStock N)

/-- The numeric face code of a port (`0` blank, `c + 1` for label code `c`). -/
def codeOf : Option g.Lab → Nat
  | none => 0
  | some l => g.encL l + 1

/-- The numeric row at an index. -/
def rowOf (i : Nat) : TileRow :=
  match g.decR i with
  | none => blankRow
  | some r => TileRow.ofCodes fun q => g.codeOf (g.face r q)

/-- The numeric bucket of a label code. -/
def bucketOf (d : Direction 3) (c : Nat) : List Nat :=
  match g.decL c with
  | none => []
  | some l => (g.owners l d).map g.encR

/-- **The rendered stock**: both trees generated from the rule. -/
def toStock : Stock := ⟨T.ofFn g.rowOf g.nR, fun d => T.ofFn (g.bucketOf d) N⟩

end GenStock

/-- **A stock given by templates.**  Every parameter `p : P` has a local
template of `n` tiles; `params l` lists the parameters whose template may carry
the label `l` (for a label that names its own gadget, one parameter; for a
merge into a shared successor, its predecessors in the driver).  The owners of
a label are then found by searching those local templates only, never the
stock, and the owner law of `GenStock` holds by `params_spec`. -/
structure TemplateStock (N : Nat) where
  P : Type
  Lab : Type
  [decLab : DecidableEq Lab]
  n : Nat
  nP : Nat
  encP : P → Nat
  decP : Nat → Option P
  encP_lt : ∀ p, encP p < nP
  decP_encP : ∀ p, decP (encP p) = some p
  encP_of_decP : ∀ i p, decP i = some p → encP p = i
  encL : Lab → Nat
  decL : Nat → Option Lab
  encL_lt : ∀ l, encL l < N
  decL_encL : ∀ l, decL (encL l) = some l
  encL_of_decL : ∀ c l, decL c = some l → encL l = c
  /-- The local template of a parameter. -/
  tile : P → Fin n → Direction 3 → Option Lab
  /-- The parameters whose template may carry a label. -/
  params : Lab → List P
  /-- **Every label of a template names its parameter.** -/
  params_spec : ∀ p i d l, tile p i d = some l → p ∈ params l

namespace TemplateStock

variable {N : Nat} (t : TemplateStock N)

attribute [instance] TemplateStock.decLab

end TemplateStock

end Tile.Checker.TreeStock


