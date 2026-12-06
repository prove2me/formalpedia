-- Prove2me | Definitions.hex_08.hex_7f.Def_Tile_Construction_Passes_Cbp_GridNodup
-- name    : Tile_Construction_Passes_Cbp_GridNodup
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:14:06.535363+00:00
-- url     : https://prove2.me/theorems/087fb6f9-1564-4e1a-bd83-d7f1341db55f
-- title:
--   Tile.Construction.Passes.Cbp.GridNodup
-- statement:
--   Pairwise distinct cells of a column grid (colored one-step proof §4.6, generic part).
--
--   Definition layer of module `Tile.Construction.Passes.Cbp.GridNodup` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Passes/Cbp/GridNodup.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Tactic.Linarith

set_option autoImplicit false

namespace Tile.Construction.Passes.Cbp.GridNodup

/-- Local lattice points. -/
abbrev Pt := ℤ × ℤ × ℤ

/-- The local box of every column component. -/
def InBox (p : Pt) : Prop :=
  -3 ≤ p.1 ∧ p.1 ≤ 32 ∧ -1 ≤ p.2.1 ∧ p.2.1 ≤ 25 ∧ -44 ≤ p.2.2 ∧ p.2.2 ≤ 18

instance (p : Pt) : Decidable (InBox p) := by unfold InBox; infer_instance

/-- Every point of the list is in the box. -/
def boxB (A : List Pt) : Bool := A.all fun p => decide (InBox p)

/-- **The windowed check**: no `a ∈ A` equals `b + v` with `b ∈ B`.  Only the points that can
take part in such an equation (`a - v`, resp. `b + v`, in the box) are compared. -/
def disjB (A B : List Pt) (v : Pt) : Bool :=
  (A.filter fun a => decide (InBox (a - v))).all fun a =>
    (B.filter fun b => decide (InBox (b + v))).all fun b => decide (a ≠ b + v)

/-- The anchor shift of column `a`. -/
def X (a : ℕ) : Pt := ((32 * (a : ℤ)), 0, 0)

/-- The components of the columns `as`. -/
def fam (as : List ℕ) (C : ℕ → List Pt) : List Pt :=
  as.flatMap fun a => (C a).map (· + X a)

/-- Column bits: read bit, written bit, and a variant index. -/
abbrev Bits := Bool × Bool × Fin 3

/-- **The shape of a level**: a station per column (by its bits), the last-column component,
the not-last component and the first-column component. -/
structure LevelData where
  /-- The column bits that occur. -/
  dom : List Bits
  /-- The station of a column. -/
  S : Bits → List Pt
  /-- The component at the last column. -/
  Lst : List Pt
  /-- The component at every column but the last. -/
  NL : List Pt
  /-- The component at the first column. -/
  Fst : List Pt

/-- The cells of a level of `L` columns with column bits `β`. -/
def LevelData.cells (D : LevelData) (β : ℕ → Bits) (L : ℕ) : List Pt :=
  fam (List.range L) (fun a => D.S (β a)) ++
    (D.Lst.map (· + X (L - 1)) ++ (fam (List.range (L - 1)).reverse (fun _ => D.NL) ++ D.Fst))

/-- The shift of the next column. -/
def X1 : Pt := (32, 0, 0)

/-- **The checks of one level.** -/
def LevelData.ok (D : LevelData) : Bool :=
  boxB D.Lst && boxB D.NL && boxB D.Fst &&
  decide D.Lst.Nodup && decide D.NL.Nodup && decide D.Fst.Nodup &&
  disjB D.Lst D.Fst 0 && disjB D.NL D.Fst 0 &&
  disjB D.NL D.NL X1 && disjB D.NL D.Lst X1 && disjB D.Fst D.NL X1 && disjB D.Fst D.Lst X1 &&
  D.dom.all fun d =>
    boxB (D.S d) && decide (D.S d).Nodup &&
    disjB (D.S d) D.Lst 0 && disjB (D.S d) D.NL 0 && disjB (D.S d) D.Fst 0 &&
    disjB (D.S d) D.Lst X1 && disjB (D.S d) D.NL X1 && disjB D.NL (D.S d) X1 &&
    disjB D.Fst (D.S d) X1 &&
    D.dom.all fun d' => disjB (D.S d) (D.S d') X1

/-- The unpacked checks of one level. -/
structure LevelData.OK (D : LevelData) : Prop where
  bL : boxB D.Lst = true
  bN : boxB D.NL = true
  bF : boxB D.Fst = true
  nL : D.Lst.Nodup
  nN : D.NL.Nodup
  nF : D.Fst.Nodup
  LF : disjB D.Lst D.Fst 0 = true
  NF : disjB D.NL D.Fst 0 = true
  NN1 : disjB D.NL D.NL X1 = true
  NL1 : disjB D.NL D.Lst X1 = true
  FN1 : disjB D.Fst D.NL X1 = true
  FL1 : disjB D.Fst D.Lst X1 = true
  bS : ∀ d ∈ D.dom, boxB (D.S d) = true
  nS : ∀ d ∈ D.dom, (D.S d).Nodup
  SL : ∀ d ∈ D.dom, disjB (D.S d) D.Lst 0 = true
  SN : ∀ d ∈ D.dom, disjB (D.S d) D.NL 0 = true
  SF : ∀ d ∈ D.dom, disjB (D.S d) D.Fst 0 = true
  SL1 : ∀ d ∈ D.dom, disjB (D.S d) D.Lst X1 = true
  SN1 : ∀ d ∈ D.dom, disjB (D.S d) D.NL X1 = true
  NS1 : ∀ d ∈ D.dom, disjB D.NL (D.S d) X1 = true
  FS1 : ∀ d ∈ D.dom, disjB D.Fst (D.S d) X1 = true
  SS1 : ∀ d ∈ D.dom, ∀ d' ∈ D.dom, disjB (D.S d) (D.S d') X1 = true

/-- The components of a level, with the columns they occupy. -/
inductive Part | st | lst | nl | fst
  deriving DecidableEq

/-- The local list of a part at column `a`. -/
def LevelData.part (D : LevelData) (β : ℕ → Bits) : Part → ℕ → List Pt
  | .st, a => D.S (β a)
  | .lst, _ => D.Lst
  | .nl, _ => D.NL
  | .fst, _ => D.Fst

/-- The columns a part occupies. -/
def Part.Occ (L : ℕ) : Part → ℕ → Prop
  | .st, a => a < L
  | .lst, a => a = L - 1
  | .nl, a => a + 1 < L
  | .fst, a => a = 0

/-- The shift of the upper level's column `a + δ` relative to the lower's column `a`. -/
def V (δ dz : ℤ) : Pt := (32 * δ, 17, dz)

/-- **The checks of two consecutive levels** (`dz`: the upper level's extra `z`-offset;
`couple`: the relation of the bits of one column in the two levels). -/
def pairOK (D D' : LevelData) (dz : ℤ) (couple : Bits → Bits → Bool) : Bool :=
  -- same column
  (D.dom.all fun d => D'.dom.all fun d' => !(couple d d') || disjB (D.S d) (D'.S d') (V 0 dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.Lst (V 0 dz) && disjB (D.S d) D'.NL (V 0 dz) &&
    disjB (D.S d) D'.Fst (V 0 dz)) &&
  (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V 0 dz) && disjB D.NL (D'.S d') (V 0 dz) &&
    disjB D.Fst (D'.S d') (V 0 dz)) &&
  disjB D.Lst D'.Lst (V 0 dz) && disjB D.Lst D'.Fst (V 0 dz) && disjB D.NL D'.NL (V 0 dz) &&
  disjB D.NL D'.Fst (V 0 dz) && disjB D.Fst D'.Lst (V 0 dz) && disjB D.Fst D'.NL (V 0 dz) &&
  disjB D.Fst D'.Fst (V 0 dz) &&
  -- the upper column one to the right: lower ∈ {S, NL, Fst}, upper ∈ {S, Lst, NL}
  (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V 1 dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.Lst (V 1 dz) && disjB (D.S d) D'.NL (V 1 dz)) &&
  (D'.dom.all fun d' => disjB D.NL (D'.S d') (V 1 dz) && disjB D.Fst (D'.S d') (V 1 dz)) &&
  disjB D.NL D'.Lst (V 1 dz) && disjB D.NL D'.NL (V 1 dz) && disjB D.Fst D'.Lst (V 1 dz) &&
  disjB D.Fst D'.NL (V 1 dz) &&
  -- the upper column one to the left: lower ∈ {S, Lst, NL}, upper ∈ {S, NL, Fst}
  (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V (-1) dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.NL (V (-1) dz) && disjB (D.S d) D'.Fst (V (-1) dz)) &&
  (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V (-1) dz) && disjB D.NL (D'.S d') (V (-1) dz)) &&
  disjB D.Lst D'.NL (V (-1) dz) && disjB D.Lst D'.Fst (V (-1) dz) && disjB D.NL D'.NL (V (-1) dz) &&
  disjB D.NL D'.Fst (V (-1) dz)

/-- The check of one pair of parts at relative column `δ`, as a Prop. -/
def PairPart (D D' : LevelData) (dz : ℤ) (couple : Bits → Bits → Bool) (β β' : ℕ → Bits)
    (c c' : Part) (a a' : ℕ) (δ : ℤ) : Prop :=
  (c = .st → c' = .st → δ = 0 → couple (β a) (β' a') = true) →
    disjB (D.part β c a) (D'.part β' c' a') (V δ dz) = true

/-- The relative shift of two levels: the upper level at `(0, 17, dz)`. -/
def up (dz : ℤ) : Pt := (0, 17, dz)

/-- The `y` range of the level at height `m`. -/
def InLevel (m : ℕ) (p : Pt) : Prop := 17 * (m : ℤ) - 1 ≤ p.2.1 ∧ p.2.1 ≤ 17 * (m : ℤ) + 25

/-- The checks of a level that involve no station. -/
def LevelData.okBase (D : LevelData) : Bool :=
  boxB D.Lst && boxB D.NL && boxB D.Fst &&
  decide D.Lst.Nodup && decide D.NL.Nodup && decide D.Fst.Nodup &&
  disjB D.Lst D.Fst 0 && disjB D.NL D.Fst 0 &&
  disjB D.NL D.NL X1 && disjB D.NL D.Lst X1 && disjB D.Fst D.NL X1 && disjB D.Fst D.Lst X1

/-- The checks of the station with bits `d` against itself and the other components. -/
def LevelData.okOwn (D : LevelData) (d : Bits) : Bool :=
  boxB (D.S d) && decide (D.S d).Nodup &&
  disjB (D.S d) D.Lst 0 && disjB (D.S d) D.NL 0 && disjB (D.S d) D.Fst 0 &&
  disjB (D.S d) D.Lst X1 && disjB (D.S d) D.NL X1 && disjB D.NL (D.S d) X1 &&
  disjB D.Fst (D.S d) X1

/-- The station with bits `d` against the stations of the next column. -/
def LevelData.okCross (D : LevelData) (d : Bits) : Bool :=
  D.dom.all fun d' => disjB (D.S d) (D.S d') X1

/-- The same-column checks of a pair that involve the lower station with bits `d`. -/
def pairSameAt (D D' : LevelData) (dz : ℤ) (couple : Bits → Bits → Bool) (d : Bits) : Bool :=
  (D'.dom.all fun d' => !(couple d d') || disjB (D.S d) (D'.S d') (V 0 dz)) &&
  (disjB (D.S d) D'.Lst (V 0 dz) && disjB (D.S d) D'.NL (V 0 dz) &&
    disjB (D.S d) D'.Fst (V 0 dz))

/-- The other same-column checks of a pair. -/
def pairSameRest (D D' : LevelData) (dz : ℤ) : Bool :=
  (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V 0 dz) && disjB D.NL (D'.S d') (V 0 dz) &&
    disjB D.Fst (D'.S d') (V 0 dz)) &&
  disjB D.Lst D'.Lst (V 0 dz) && disjB D.Lst D'.Fst (V 0 dz) && disjB D.NL D'.NL (V 0 dz) &&
  disjB D.NL D'.Fst (V 0 dz) && disjB D.Fst D'.Lst (V 0 dz) && disjB D.Fst D'.NL (V 0 dz) &&
  disjB D.Fst D'.Fst (V 0 dz)

/-- The checks of a pair with the upper column one to the right. -/
def pairRight (D D' : LevelData) (dz : ℤ) : Bool :=
  (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V 1 dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.Lst (V 1 dz) && disjB (D.S d) D'.NL (V 1 dz)) &&
  (D'.dom.all fun d' => disjB D.NL (D'.S d') (V 1 dz) && disjB D.Fst (D'.S d') (V 1 dz)) &&
  disjB D.NL D'.Lst (V 1 dz) && disjB D.NL D'.NL (V 1 dz) && disjB D.Fst D'.Lst (V 1 dz) &&
  disjB D.Fst D'.NL (V 1 dz)

/-- The checks of a pair with the upper column one to the left. -/
def pairLeft (D D' : LevelData) (dz : ℤ) : Bool :=
  (D.dom.all fun d => D'.dom.all fun d' => disjB (D.S d) (D'.S d') (V (-1) dz)) &&
  (D.dom.all fun d => disjB (D.S d) D'.NL (V (-1) dz) && disjB (D.S d) D'.Fst (V (-1) dz)) &&
  (D'.dom.all fun d' => disjB D.Lst (D'.S d') (V (-1) dz) && disjB D.NL (D'.S d') (V (-1) dz)) &&
  disjB D.Lst D'.NL (V (-1) dz) && disjB D.Lst D'.Fst (V (-1) dz) && disjB D.NL D'.NL (V (-1) dz) &&
  disjB D.NL D'.Fst (V (-1) dz)

end Tile.Construction.Passes.Cbp.GridNodup


