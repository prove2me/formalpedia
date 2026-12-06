-- Prove2me | Definitions.hex_9e.hex_fe.Def_Tile_Construction_Model_Repr
-- name    : Tile_Construction_Model_Repr
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:38:37.132528+00:00
-- url     : https://prove2.me/theorems/9efe08c4-bb34-49da-bd69-ec27bc7978ca
-- title:
--   Tile.Construction.Model.Repr
-- statement:
--   P15 on the R5 platform: the centre gate of the §7 decoder on the race stock.
--
--   Definition layer of module `Tile.Construction.Model.Repr` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Model/Repr.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_b2.hex_77.Def_Tile_Construction_Model_Scale
import Definitions.hex_2e.hex_f5.Def_Tile_Blocks_Index
import Definitions.hex_6e.hex_7b.Def_Tile_Construction_Race_Checks
import Aesop.Search.Queue
import Init.Core
import Init.Prelude
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Hom.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.AbsoluteValue.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Computability.Primrec.List
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Size
import Mathlib.Data.Option.Basic
import Mathlib.Data.PNat.Basic
import Mathlib.Data.PNat.Xgcd
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.Logic.Relation
import Mathlib.Tactic.DeriveFintype
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Antilipschitz

set_option autoImplicit false

namespace Tile.Construction.Model.Repr

open Tile.Geometry

open Tile.Construction.Race.Race Tile.Construction.Race.Generated

variable (par : Fin 4 → Bool)

variable {Target : Type*}

open Tile.Blocks in
/-- R5's block side `c(n)` as a positive scale.  `Tile.Construction.Model.Scale.scaleR5_closed_form`
gives `c(n) = 34·heightR5(n) + 340 ≥ 340 > 0`. -/
def blockScale (n : ℕ) : ℕ+ :=
  ⟨Tile.Construction.Model.Scale.scaleR5 n, by
    have h := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
    omega⟩

/-- Half the block side, as an integer (exact: `scaleR5 n` is always even). This is the
forced xy shift and, per the resolution above, the z shift too: `frameShift` below is the
fully symmetric `(c/2, c/2, c/2)`. -/
def halfScale (n : ℕ) : ℤ := ((Tile.Construction.Model.Scale.scaleR5 n / 2 : ℕ) : ℤ)

/-- The R5 signed-frame → block-offset frame shift, resolved as `(c/2, c/2, c/2)`
(reconciling the source analysis §1 with the macroseed worker's proposal; see the section note). -/
def frameShift (n : ℕ) : Position 3 := pos (halfScale n) (halfScale n) (halfScale n)

/-- A physical R5 cell in signed coordinates, converted to its block offset
(`Blocks.offset`, the canonical Euclidean-remainder conversion). -/
def blockOff (n : ℕ) (p : Position 3) : Blocks.Offset 3 (blockScale n) :=
  Blocks.offset (blockScale n) (Position.translate (frameShift n) p)

/-- The race centre cell, converted to its block offset under the resolved frame. -/
def centerOff (n : ℕ) : Blocks.Offset 3 (blockScale n) := blockOff n (cellPos centreCell)

/-- **Every physical R5 coordinate within ±150 of the block centre lands in `[0, c(n))`
with no wraparound, for every `n : ℕ`, unconditionally.**  `c(n) = 34·heightR5(n) + 340`
with `heightR5(n) : ℕ`, so `c(n) ≥ 340` and `c(n)/2 ≥ 170` for every `n`, no matter how
small; `170 > 150` gives 20 cells of margin beyond the bound this theorem uses.  This
covers every named R5 z-coordinate either audit found: the macroseed worker's seed lanes
at `z = -32` (`R5/MACROSEED.md:52`), the source analysis's race/probe centre `z = -14`, SELECT
`z = 0..7`, and FAN/LIFT bands up to `z ≈ 95`; by symmetry it also covers xy offsets of
the same size.  It is **not** a whole-family envelope theorem in the sense of enumerating
every committed cell (the final `lift_r5` LIFT generator and the final macroseed tree are
not committed), but unlike a per-cell check it does not need one: any future R5 family
cell within this margin is automatically covered. -/
theorem shift_inBounds (n : ℕ) {z : ℤ} (hz : -150 ≤ z ∧ z < 150) :
    0 ≤ halfScale n + z ∧ halfScale n + z < Blocks.scaleInt (blockScale n) := by
  obtain ⟨hz1, hz2⟩ := hz
  have hc : Tile.Construction.Model.Scale.scaleR5 n = 34 *
      Tile.Construction.Model.Scale.heightR5 n + 340 :=
    (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hs : Blocks.scaleInt (blockScale n) = (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
  unfold halfScale
  omega

/-- **The centre cell lands in `[0, c(n))³` with no wraparound**, for every `n`: the
shifted coordinates are `(c/2, c/2, c/2 − 14)`, an instance of `shift_inBounds` (the
untranslated coordinates `0, 0, -14` are all within `±150`). -/
theorem centerOff_shift_inBounds (n : ℕ) (i : Fin 3) :
    0 ≤ Position.translate (frameShift n) (cellPos centreCell) i ∧
      Position.translate (frameShift n) (cellPos centreCell) i <
        Blocks.scaleInt (blockScale n) := by
  have hc : Tile.Construction.Model.Scale.scaleR5 n = 34 *
      Tile.Construction.Model.Scale.heightR5 n + 340 :=
    (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  have hs : Blocks.scaleInt (blockScale n) = (Tile.Construction.Model.Scale.scaleR5 n : ℤ) := rfl
  fin_cases i <;>
    simp [frameShift, cellPos, pos, halfScale, centreCell, Position.translate_apply, hs] <;>
      omega

/-- **Proposal** (the source analysis §2): the native-side physical `R1_SA` commit cell of a LIVE
flag at scan-order index `bitStation`, in the R5 signed frame, before rotation to side
`d` and before conversion to a block offset.  `L`, `a` are
`Tile.Construction.Model.Scale.wordLengthR5 n`, `Tile.Construction.Model.Scale.radiusR5 n`. -/
def selectCommitRel (L a bitStation : ℕ) : Position 3 :=
  pos (-(32 * (L : ℤ) + 17) + 32 * (bitStation : ℤ)) (-(a : ℤ) + 1 + 16) 0

end Tile.Construction.Model.Repr


