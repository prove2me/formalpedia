-- Prove2me | Definitions.hex_2d.hex_fa.Def_Tile_Construction_Select_OutSide
-- name    : Tile_Construction_Select_OutSide
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T22:45:18.268569+00:00
-- url     : https://prove2.me/theorems/2dfadee9-6e40-4d47-ab2d-4a3c5912dffb
-- title:
--   Tile.Construction.Select.OutSide
-- statement:
--   The OUT checks of winner side `d` from the OUT checks of side `0`.
--
--   Definition layer of module `Tile.Construction.Select.OutSide` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Select/OutSide.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_98.hex_76.Def_Tile_Construction_Select_OutTable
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

/-- A side-`d` OUT state read as a side-`0` state: the digit value replaced by the segment index it
selects. -/
def outRelQ (d : Fin 4) (q : OState) : OState := ⟨turnSeg d q.dig, q.insel, q.seg, q.tgt, q.ok⟩

/-- The side-`d` digit value of a side-`0` digit value below `4`. -/
def outUnrelQ (d : Fin 4) (q : OState) : OState :=
  ⟨(q.dig + d.val) % 4, q.insel, q.seg, q.tgt, q.ok⟩

/-- A side-`d` key of the wrapped OUT scan read as a side-`0` key. -/
def outRelabel (d : Fin 4) (g : Ph × (ℕ × OState)) : Ph × (ℕ × OState) :=
  (g.1, (g.2.1, outRelQ d g.2.2))

/-- The side-`d` key of a side-`0` key. -/
def outUnlabel (d : Fin 4) (g : Ph × (ℕ × OState)) : Ph × (ℕ × OState) :=
  (g.1, (g.2.1, outUnrelQ d g.2.2))

namespace Data

/-- **The comparison of a side-`d` OUT code table `L` on the data `D` with a side-`0` OUT code table
`M`**, outside the states `R`, for the `bterm` reset-key id `kb`: every code of `L` past the
digits has digit value below `4`, lies outside `R`, and its relabelling has the same table state
in `M`; every code of `M` past the digits has digit value below `4` and its side-`d` key has the
same table state in `L`; every other code of `L` passes the symbol and end checks on `D`. -/
def outSideB (d : Fin 4) (R : List ℕ) (D : Data) (kb : ℕ)
    (L M : List ((Ph × (ℕ × OState)) × ℕ)) : Bool :=
  L.all (fun x => if x.1.2.1 = 2 then
      decide (x.1.2.2.dig < 4) && decide (lookupCode M (outRelabel d x.1) = some x.2) &&
        !R.contains x.2
    else D.rowCheckB (gstep (outStepN d)) (admG outAdm) outAlphabet L x &&
      D.endScanCheckB (keyG outKeyN) (kidOut kb) [x]) &&
  M.all (fun y => !decide (y.1.2.1 = 2) ||
      (decide (y.1.2.2.dig < 4) && decide (lookupCode L (outUnlabel d y.1) = some y.2)))

variable {d : Fin 4} {R : List ℕ} {D E : Data} {kb : ℕ}
  {L M : List ((Ph × (ℕ × OState)) × ℕ)}

end Data

end Tile.Construction.Select.Select


