-- Prove2me | Definitions.hex_c2.hex_10.Def_Tile_Construction_Family_OriginE
-- name    : Tile_Construction_Family_OriginE
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-23T01:32:02.763957+00:00
-- url     : https://prove2.me/theorems/c2108ece-29a6-4ed9-b55f-89c528e2c2ea
-- title:
--   Tile.Construction.Family.OriginE
-- statement:
--   Origin-e transport from the pinned source stock.
--
--   Definition layer of module `Tile.Construction.Family.OriginE` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Family/OriginE.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_09.hex_d8.Def_Tile_Construction_Family_SeedFrozenRoots_grp
import Definitions.hex_c4.hex_ea.Def_Tile_Construction_Family_OriginECodeBase
import Definitions.hex_ed.hex_99.Def_Tile_Construction_Family_OriginELabelBase
import Init.Data.String.Lemmas.StringOrder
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
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Family.OriginE

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace

open Tile.Construction.Family.OriginEProbeData

abbrev Label := String

/-- The ordered native label codebook from the pinned probe/race records. -/
def nativeLabel (i : Fin labelCount) : Label :=
  Tile.Construction.Family.OriginELabelBase.labelAt i.val

/-- A native numeric tile spelled with the actual source labels. -/
def nativeTile (i : Fin 17842) : PhysicalTile 3 Label :=
  GlueLift.liftTile nativeLabel (Tile.Construction.Family.OriginECodeBase.codedTile i)

/-- The exact native probe/race stock before origin transport. -/
@[irreducible] def nativeFamily : Family Label where
  Index := Fin 17842
  gen := nativeTile

/-- The pin's origin-e map on every nonblank glue. -/
def tag (s : Label) : Label := "WRITER_ORIGIN_E:" ++ s

/-- The tagged probe/race family before framing. -/
def taggedFamily : Family Label :=
  nativeFamily.map (GlueLift.liftTile tag)

/-- The `fam.py` frame-label action on labels without an existing frame suffix. -/
def frameLabel (j : Fin 4) (s : Label) : Label :=
  if j.val = 0 then s else s ++ "@F" ++ toString j.val

/-- Rotate faces as `rot_faces`, and add the frame suffix to each present label. -/
def rotate (j : Fin 4) (t : PhysicalTile 3 Label) : PhysicalTile 3 Label :=
  fun d => (t ((FrameAction.dirPerm
    (Tile.Construction.Native.QT.rhoPow j.val)).symm d)).map (frameLabel j)

/-- `ORIGIN_E_PROBE_RACE_Fj`, a concrete family for each frame. -/
@[irreducible] def probeRace (j : Fin 4) : Family Label :=
  taggedFamily.map (rotate j)

/-- `ORIGIN_E_RET_CD_Fj`: the 195-key RET/CD′ base product, tagged and rotated. -/
@[irreducible] def retCd (j : Fin 4) : Family Label :=
  (Tile.Construction.Family.OriginERetCDData.nativeFamily.map (GlueLift.liftTile tag)).map
      (rotate j)

/-- A literal physical tile in six-face order. -/
def mk (a b c d e f : GluePort Label) : PhysicalTile 3 Label :=
  fun q => if q = Tile.Checker.TreeStock.xm then a else
    if q = Tile.Checker.TreeStock.xp then b else
    if q = Tile.Checker.TreeStock.ym then c else
    if q = Tile.Checker.TreeStock.yp then d else
    if q = Tile.Checker.TreeStock.zm then e else f

/-- `seal_add` from the pin, replacing the removed Q6SEAL head's outgoing port. -/
def seal0 : PhysicalTile 3 Label :=
  mk none none
    (some "c43-r1-Q6SEAL-even[c43-r1-edge[Q6SEAL,head,5]]") none none
    (some "WRITER_ORIGIN_E:c43-r1-north[north17[base,lo[o,o:kPROBE6.HEAD,3]]]")

/-- `ORIGIN_E_SEAL_Fj`. -/
def sealFamily (j : Fin 4) : Family Label :=
  Tile.Construction.Family.Family.ofList [rotate j seal0]

/-- `gates[j]` from the pin; these keys have already undergone their frame action. -/
def gateTile : Fin 4 → PhysicalTile 3 Label
  | ⟨0, _⟩ => mk none none none
      (some "WRITER_ORIGIN_E:c43-r1-RET:ret[D,gate]") none
      (some "c43-r1-BF0:north[north17[base,lo[o,o:kH.sel,3]]]")
  | ⟨1, _⟩ => mk none
      (some "WRITER_ORIGIN_E:c43-r1-RET:ret[D,gate]@F1") none none none
      (some "c43-r1-BF3:north[north17[base,lo[o,o:kH.sel,3]]]@F1")
  | ⟨2, _⟩ => mk none none
      (some "WRITER_ORIGIN_E:c43-r1-RET:ret[D,gate]@F2") none none
      (some "c43-r1-BF2:north[north17[base,lo[o,o:kH.sel,3]]]@F2")
  | ⟨3, _⟩ => mk
      (some "WRITER_ORIGIN_E:c43-r1-RET:ret[D,gate]@F3") none none none none
      (some "c43-r1-BF1:north[north17[base,lo[o,o:kH.sel,3]]]@F3")

/-- `ORIGIN_E_GATE_Fj`: one already-rotated literal gate per frame. -/
def gate (j : Fin 4) : Family Label :=
  Tile.Construction.Family.Family.ofList [gateTile j]

end Tile.Construction.Family.OriginE


