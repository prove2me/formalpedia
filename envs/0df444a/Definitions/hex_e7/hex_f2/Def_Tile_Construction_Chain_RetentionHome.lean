-- Prove2me | Definitions.hex_e7.hex_f2.Def_Tile_Construction_Chain_RetentionHome
-- name    : Tile_Construction_Chain_RetentionHome
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:50:28.376028+00:00
-- url     : https://prove2.me/theorems/e7f2b1f1-3fab-43af-9125-025a38ac9196
-- title:
--   Tile.Construction.Chain.RetentionHome
-- statement:
--   The R5 support home: the three crossing sites, anchor freedom, and the P12 residual.
--
--   Definition layer of module `Tile.Construction.Chain.RetentionHome` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Chain/RetentionHome.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_9e.hex_fe.Def_Tile_Construction_Model_Repr
import Definitions.hex_5e.hex_67.Def_Tile_Construction_Native_RetentionHome
import Aesop.Search.Queue
import Batteries.Data.Fin.Lemmas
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
import Mathlib.Data.Countable.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Inv
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Order
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.List.Infix
import Mathlib.Data.List.OfFn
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

namespace Tile.Construction.Chain.RetentionHome

open Tile.ATAM Tile.Geometry Tile.Blocks

open Tile.Construction.Native.RetentionHome

open Tile.Construction.Model.Scale (Pt rot rot1)

/-- `L = wordLengthR5 n` as an integer. -/
def Lz (n : ℕ) : ℤ := (Tile.Construction.Model.Scale.wordLengthR5 n : ℤ)

/-- `h = heightR5 n` as an integer. -/
def hz (n : ℕ) : ℤ := (Tile.Construction.Model.Scale.heightR5 n : ℤ)

/-- One transport leg: start `(ox, y, z)`, frame rotation `j` and translation
`T`, the per-pass height step `dz`, and the pass range `[lo, hi]`. -/
structure Leg where
  ox : ℤ
  y : ℤ
  z : ℤ
  j : ℕ
  T : Pt
  dz : ℤ
  lo : ℤ
  hi : ℤ

/-- The five crossing sites of the census. -/
inductive Site
  | c0tdn
  | c1tdn
  | c3stage4
  | c3stage5
  | c3tdn
  deriving DecidableEq

/-- **The R5 crossing legs, symbolically in `n`** (census "OutCells (arithmetic
form)"; pass ranges are the passes that leave the sender block). -/
def leg (n : ℕ) : Site → Leg
  | .c0tdn => ⟨Tile.Construction.Model.Scale.px (Lz n), 17 * hz n + 80, 84, 0, (0, 0, 0), -7, 4, 11⟩
  | .c1tdn => ⟨0, 17 * hz n + 136, 63, 1, (-5, 32 * Lz n + 17, 0), -7, 1, 8⟩
  | .c3stage4 => ⟨0, 0, 21, 3, (90, -32 * Lz n - 17, 0), 0, hz n + 14, hz n + 15⟩
  | .c3stage5 => ⟨0, 17 * hz n + 272, 21, 3, (90, -32 * Lz n - 17, 0), 0, 0, 2⟩
  | .c3tdn => ⟨0, 17 * hz n + 323, 21, 3, (90, -32 * Lz n - 17, 0), -7, 0, 2⟩

/-- Pass `i` of a leg places the local template cell `u` at
`T + rot_j (ox + u.x, y + 17 i + u.y, z + dz·i + u.z)`. -/
def Leg.place (l : Leg) (i : ℤ) (u : Pt) : Pt :=
  let v := rot (l.ox + u.1, l.y + 17 * i + u.2.1, l.z + l.dz * i + u.2.2) l.j
  (l.T.1 + v.1, l.T.2.1 + v.2.1, l.T.2.2 + v.2.2)

/-- The walker's landing cell after `q` passes of a TDN leg
(`Tile.Construction.Model.Scale.landAux`'s last-stage formula `rot (ox − 1, y + 17q + 1, z − 7q) +
T`). -/
def Leg.landing (l : Leg) (q : ℤ) : Pt :=
  let v := rot (l.ox - 1, l.y + 17 * q + 1, l.z + l.dz * q) l.j
  (l.T.1 + v.1, l.T.2.1 + v.2.1, l.T.2.2 + v.2.2)

/-- A lattice point as a position. -/
def vec (p : Pt) : Position 3 := ![p.1, p.2.1, p.2.2]

/-- **The block embedding.**  A point `v` of block `b`'s centred frame, turned by
`side` quarter turns, sits at `c·b + c/2 + rot_side v` (the `Tile.Construction.Model.Repr` frame
shift `(c/2, c/2, c/2)`). -/
def place (n : ℕ) (b : Position 3) (side : ℕ) (v : Pt) : Position 3 :=
  fun k => scaleInt (Tile.Construction.Model.Repr.blockScale n) * b k +
      Tile.Construction.Model.Repr.halfScale n + vec (rot v side) k

/-- **The per-pass templates** (a parameter): the local cells of pass `i` of each
site, constrained to the census's measured pass box. -/
structure PassTemplates (n : ℕ) where
  /-- The local cells of pass `i` of site `s`. -/
  cells : Site → ℤ → Set Pt
  /-- The measured pass box `x ∈ [−3, 32L]`, `y ∈ [−1, 25]`, `z ∈ [−8, 18]`. -/
  box : ∀ s i u, u ∈ cells s i →
    -3 ≤ u.1 ∧ u.1 ≤ 32 * Lz n ∧ -1 ≤ u.2.1 ∧ u.2.1 ≤ 25 ∧ -8 ≤ u.2.2 ∧ u.2.2 ≤ 18

/-- **`OutCells b`**: every cell a post-commit crossing leg of sender `b` can
place, over all four side orientations. -/
def outCells (n : ℕ) (tpl : PassTemplates n) (b : Position 3) : Set (Position 3) :=
  {p | ∃ (side : Fin 4) (s : Site) (i : ℤ), (leg n s).lo ≤ i ∧ i ≤ (leg n s).hi ∧
    ∃ u ∈ tpl.cells s i, p = place n b side ((leg n s).place i u)}

/-- The R5 transit relation: an `OutCells b` cell outside `b`'s block. -/
def r5Transit (n : ℕ) (tpl : PassTemplates n) : Position 3 → Position 3 → Prop :=
  outTransit (Tile.Construction.Model.Repr.blockScale n) (outCells n tpl)

section Interfaces

variable {SL TL : Type*} [DecidableEq SL] [DecidableEq TL] {n : ℕ}
  (S : System 3 SL)
  (R : Representation 3 2 (Tile.Construction.Model.Repr.blockScale n)
    (TileType 3 (GluePort SL)) (TileType 2 (GluePort TL)))
  (slice : SliceEmbedding 2 3) (tpl : PassTemplates n)

variable {S R slice tpl}

end Interfaces

/-- `H = c/2 = 17h + 170`. -/
theorem halfScale_eq (n : ℕ) : Tile.Construction.Model.Repr.halfScale n = 17 * hz n + 170 := by
  have hc := (Tile.Construction.Model.Scale.scaleR5_closed_form n).2.1
  unfold Tile.Construction.Model.Repr.halfScale hz
  rw [hc]
  have e : (34 * Tile.Construction.Model.Scale.heightR5 n + 340) / 2 = 17 *
      Tile.Construction.Model.Scale.heightR5 n + 170 := by omega
  rw [e]
  push_cast
  ring

end Tile.Construction.Chain.RetentionHome


