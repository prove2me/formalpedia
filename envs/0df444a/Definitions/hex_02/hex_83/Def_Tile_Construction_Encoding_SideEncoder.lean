-- Prove2me | Definitions.hex_02.hex_83.Def_Tile_Construction_Encoding_SideEncoder
-- name    : Tile_Construction_Encoding_SideEncoder
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:09:34.762856+00:00
-- url     : https://prove2.me/theorems/028320fd-c096-410c-9149-e63e7123035f
-- title:
--   Tile.Construction.Encoding.SideEncoder
-- statement:
--   The paper's Figure-13 side encoder and its target-side binding sets.
--
--   Definition layer of module `Tile.Construction.Encoding.SideEncoder` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Encoding/SideEncoder.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_2f.hex_cb.Def_Tile_Simulation_CanonicalTarget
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
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Encoding.SideEncoder

open ATAM Geometry Simulation

variable {targetDim : ℕ}

/-- The decoded target tile type of a canonical target code. -/
abbrev TargetTile (code : CanonicalTargetCode targetDim) : Type :=
  TileType targetDim (GluePort code.Label)

variable (code : CanonicalTargetCode targetDim)

/-- The decoded tile at inventory index `j`. -/
def tileAt (j : Fin code.tiles.length) : TargetTile code :=
  code.decodeTile (code.tiles[(j : ℕ)]'j.isLt)

variable (hcode : code.Valid) (t' : TargetTile code) (e : Direction targetDim)

/-- `Binds code hcode t' e t` : the target tile `t`, placed one `e`-step *away*
from the anchor `t'`, bonds to it with positive strength.  The orientation is
the one `ATAM.contribution` uses and the one `SupertileSemantics.bindingSet_spec`
demands: the placed tile's `e` face against the anchor's `e.opposite` face. -/
def Binds (t : TargetTile code) : Prop :=
  0 < bondStrength (code.system hcode).glue.interactionLaw t t' e

/-- Binding is decidable: glue strengths are list lookups and ports have
decidable equality, so the bond is a computable numeral. -/
instance instDecidableBinds (t : TargetTile code) :
    Decidable (Binds code hcode t' e t) :=
  Nat.decLt 0 (bondStrength (code.system hcode).glue.interactionLaw t t' e)

/-- The binding set of the anchor `t'` across side `e`: the decoded inventory
tiles that bond positively to `t'` in that orientation. -/
def bindingSet : Finset (TargetTile code) :=
  code.tileFinset.filter (Binds code hcode t' e)

/-- The inventory indices that bind, as a finite set of indices. -/
def bindingIdx : Finset (Fin code.tiles.length) :=
  Finset.univ.filter fun j => Binds code hcode t' e (tileAt code j)

/-- A Figure-13 mark.  `y` is a binder that is not the last one, `f` is the
last binder, `n` is a non-binder. -/
inductive Mark
  | y
  | f
  | n
  deriving DecidableEq, Repr

/-- Some strictly later inventory index also binds; this is Figure 13's inner
`for j < k < |T|` loop, whose result is the `last` flag. -/
def LaterBinds (j : Fin code.tiles.length) : Prop :=
  ∃ k : Fin code.tiles.length, j < k ∧ Binds code hcode t' e (tileAt code k)

instance instDecidableLaterBinds (j : Fin code.tiles.length) :
    Decidable (LaterBinds code hcode t' e j) :=
  inferInstanceAs (Decidable (∃ k : Fin code.tiles.length,
    j < k ∧ Binds code hcode t' e (tileAt code k)))

/-- The Figure-13 mark printed for inventory index `j` on side `e` of `t'`. -/
def markAt (j : Fin code.tiles.length) : Mark :=
  if Binds code hcode t' e (tileAt code j) then
    if LaterBinds code hcode t' e j then Mark.y else Mark.f
  else Mark.n

/-- The Figure-13 string for one side: one mark/index entry per inventory
index, in the enumeration order, the mark printed before the index. -/
def sideString : List (Mark × Fin code.tiles.length) :=
  List.ofFn fun j => (markAt code hcode t' e j, j)

end Tile.Construction.Encoding.SideEncoder


