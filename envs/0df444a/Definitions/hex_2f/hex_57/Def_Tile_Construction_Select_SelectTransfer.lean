-- Prove2me | Definitions.hex_2f.hex_57.Def_Tile_Construction_Select_SelectTransfer
-- name    : Tile_Construction_Select_SelectTransfer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T23:14:53.393697+00:00
-- url     : https://prove2.me/theorems/2f57f2ef-c053-4a6c-bff0-6e28de515e6e
-- title:
--   Tile.Construction.Select.SelectTransfer
-- statement:
--   Moving the SELECT checks to a sibling table.
--
--   Definition layer of module `Tile.Construction.Select.SelectTransfer` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/SelectTransfer.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_17.hex_6e.Def_Tile_Construction_Select_TakeRealized_grp
import Definitions.hex_5e.hex_a0.Def_Tile_Construction_Select_Transfer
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
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation
import Mathlib.Tactic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

set_option autoImplicit false

namespace Tile.Construction.Select.Select

open Tile.Construction.Passes.Out.CarriedWord

namespace Data

namespace TablesAgree

variable {R : List ℕ} {D E : Data}

/-- **The SELECT symbol check of a code table outside `R` is the same in both tables.** -/
theorem selStepCheckB_eq (h : TablesAgree R D E) {ct : SelCode}
    (hc : ct.all (fun x => !R.contains x.2) = true) :
    D.selStepCheckB ct = E.selStepCheckB ct := by
  unfold Data.selStepCheckB
  refine all_congr_mem fun x hx => ?_
  unfold Data.selRowB
  rw [h.tableScan_fun (out_of_all hc hx)]

/-- **The SELECT end check of a code table outside `R` is the same in both tables.** -/
theorem selEndCheckB_eq (h : TablesAgree R D E) {ct : SelCode}
    (hc : ct.all (fun x => !R.contains x.2) = true) (kAlign : ℕ) :
    D.selEndCheckB ct kAlign = E.selEndCheckB ct kAlign := by
  unfold Data.selEndCheckB
  refine all_congr_mem fun x hx => ?_
  try dsimp only
  rw [h.tableScan_fun (out_of_all hc hx), h.keyOf_eq, h.live]

/-- **The SELECT header check from a start outside `R` is the same in both tables.** -/
theorem selHeaderCheckB_eq (h : TablesAgree R D E) (ct : SelCode) {start : ℕ}
    (hs : R.contains start = false) :
    D.selHeaderCheckB ct start = E.selHeaderCheckB ct start := by
  unfold Data.selHeaderCheckB
  rw [h.pick hs]

theorem selStepCheckB (h : TablesAgree R D E) {ct : SelCode}
    (hc : ct.all (fun x => !R.contains x.2) = true)
    (hD : D.selStepCheckB ct = true) : E.selStepCheckB ct = true :=
  (h.selStepCheckB_eq hc).symm.trans hD

theorem selEndCheckB (h : TablesAgree R D E) {ct : SelCode} {kAlign : ℕ}
    (hc : ct.all (fun x => !R.contains x.2) = true)
    (hD : D.selEndCheckB ct kAlign = true) : E.selEndCheckB ct kAlign = true :=
  (h.selEndCheckB_eq hc kAlign).symm.trans hD

theorem selHeaderCheckB (h : TablesAgree R D E) {ct : SelCode} {start : ℕ}
    (hs : R.contains start = false)
    (hD : D.selHeaderCheckB ct start = true) : E.selHeaderCheckB ct start = true :=
  (h.selHeaderCheckB_eq ct hs).symm.trans hD

end TablesAgree

end Data

end Tile.Construction.Select.Select


