-- Prove2me | Definitions.hex_95.hex_37.Def_Tile_Construction_Passes_Cbp_Elbow
-- name    : Tile_Construction_Passes_Cbp_Elbow
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T21:53:56.924415+00:00
-- url     : https://prove2.me/theorems/95377654-aa0a-4660-829a-f2f05b019876
-- title:
--   Tile.Construction.Passes.Cbp.Elbow
-- statement:
--   The odd SELECT elbow as a transform of the symbolic station data.
--
--   Definition layer of module `Tile.Construction.Passes.Cbp.Elbow` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/Elbow.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_21.hex_bd.Def_Tile_Construction_Select_BF1oGenerated_grp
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
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.Elbow

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Construction.Select.Select

/-- `SA` after the elbow: the `−x` store bond moves to `+z`. -/
def saKind (κa : Kind) : Kind := { κa with fxm := none, fzp := κa.fxm }

/-- The elbow tile: receives `SA`'s store bond on `−z`, offers `SA2`'s on `−x`. -/
def elbowKind (κa κ2 : Kind) : Kind := ⟨κ2.fzp, none, none, none, κa.fxm, none⟩

/-- `SB` after the elbow: the `−z` store bond moves to `+x`. -/
def sbKind (κ2 κb : Kind) : Kind := { κb with fzm := none, fxp := κ2.fzp }

/-- The store pattern on three consecutive slots `SA, SA2, SB`. -/
def storeMatch (a b c : Slot) : Bool :=
  decide (b.1 = a.1 + pos (-1) 0 0) && decide (c.1 = a.1 + pos (-1) 0 1) &&
    decide (a.2.1.fxm = b.2.1.fxp) && a.2.1.fxm.isSome &&
    decide (b.2.1.fzp = c.2.1.fzm) && b.2.1.fzp.isSome &&
    a.2.1.fzp.isNone && c.2.1.fxp.isNone

/-- The number of store patterns in a shape. -/
def storeMatches : List Slot → ℕ
  | a :: b :: c :: rest => (if storeMatch a b c then 1 else 0) + storeMatches (b :: c :: rest)
  | _ => 0

/-- The shape after the elbow: the first store triple rewritten. -/
def elbowSlots : List Slot → List Slot
  | a :: b :: c :: rest =>
      if storeMatch a b c then
        (a.1, saKind a.2.1, a.2.2) :: (a.1 + pos 0 0 1, elbowKind a.2.1 b.2.1, b.2.2) ::
          (c.1, sbKind b.2.1 c.2.1, c.2.2) :: rest
      else a :: elbowSlots (b :: c :: rest)
  | l => l

/-- The four shapes `(b, bp)`. -/
def shapes : List (Bool × Bool) := [(false, false), (false, true), (true, false), (true, true)]

/-- The sites of class `c` in the shapes `slots`: every face of every slot naming `c`. -/
def sitesOfSlots (slots : Bool → Bool → List Slot) (c : ℕ) : List Site :=
  shapes.flatMap fun bb => (slots bb.1 bb.2).flatMap fun x =>
    (directions 3).filterMap fun q =>
      if x.2.1.classAt q = some c then some (bb.1, bb.2, q, x.2.1, x.2.2) else none

/-- The site table of `nClasses` classes recomputed from the shapes. -/
def sitesFromSlots (slots : Bool → Bool → List Slot) (nClasses : ℕ) : List (List Site) :=
  (List.range nClasses).map (sitesOfSlots slots)

/-- Every class named on a shape is below `nClasses` (executable). -/
def classBoundB (D : Data) : Bool :=
  shapes.all fun bb => (D.slots bb.1 bb.2).all fun x => (directions 3).all fun q =>
    match x.2.1.classAt q with
    | none => true
    | some c => decide (c < D.nClasses)

/-- **The post-elbow data**: the same machine, rows, extras, extra sites and classes; the
four shapes rewritten and the class sites recomputed from them. -/
def _root_.Tile.Construction.Select.Select.Data.elbow (D : Data) : Data :=
  { D with slots := fun b bp => elbowSlots (D.slots b bp),
           sites := sitesFromSlots (fun b bp => elbowSlots (D.slots b bp)) D.nClasses }

theorem rows_elbow (D : Data) : D.elbow.rows = D.rows := rfl

/-- The six-face stock of one side: the even leaf and the elbowed odd leaf, parity-tagged
(the class numbering is local to a parity). -/
def cbpFamily (De Do : Data) : Tile.Construction.Family.Family (Bool × Label) :=
  ((Tile.Construction.Family.Family.ofFinset De.stock).lift fun l => (false, l)).union
    ((Tile.Construction.Family.Family.ofFinset Do.elbow.stock).lift fun l => (true, l))

/-- `κ` names class `c` on one of its six faces. -/
def NamesClass (κ : Kind) (c : ℕ) : Prop :=
  κ.fxm.map Prod.fst = some c ∨ κ.fxp.map Prod.fst = some c ∨ κ.fym.map Prod.fst = some c ∨
    κ.fyp.map Prod.fst = some c ∨ κ.fzm.map Prod.fst = some c ∨ κ.fzp.map Prod.fst = some c

/-- **The CBP families of the four sides** (native frame, pre-wire: the parity tag is the
only identification made here). -/
def cbp : Fin 4 → Tile.Construction.Family.Family (Bool × Label)
  | 0 => cbpFamily BF.data BF0o.data
  | 1 => cbpFamily BF1e.data BF1o.data
  | 2 => cbpFamily BF2e.data BF2o.data
  | 3 => cbpFamily BF3e.data BF3o.data

/-- The frame of `CBP d`: `(−d) mod 4`. -/
def cbpFrameIndex (d : Fin 4) : Fin 4 := -d

/-- The label type of a framed CBP family: parity tag, native label, frame tag. -/
abbrev CL := (Bool × Label) × Fin 4

instance instDecidableEqCL : DecidableEq CL := inferInstance

instance instDecidableEqGluePortCL : DecidableEq (GluePort CL) := inferInstance

instance instDecidableEqTileCL : DecidableEq (PhysicalTile 3 CL) := Fintype.decidablePiFintype

end Tile.Construction.Passes.Cbp.Elbow


