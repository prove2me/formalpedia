-- Prove2me | Definitions.hex_2e.hex_f5.Def_Tile_Blocks_Index
-- name    : Tile_Blocks_Index
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:01:15.658394+00:00
-- url     : https://prove2.me/theorems/2ef59030-5612-487d-9cc5-27c8ab474378
-- title:
--   Tile.Blocks.Index
-- statement:
--   Euclidean macroblock coordinates.
--
--   Definition layer of module `Tile.Blocks.Index` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Blocks/Index.lean

import Definitions.hex_69.hex_ea.Def_Tile_Geometry_Grid
import Definitions.hex_00.hex_b2.Def_Tile_Geometry_Position_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.PNat.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

namespace Tile

namespace Blocks

/-- A finite within-block coordinate. -/
abbrev Offset (d : ℕ) (scale : ℕ+) := Fin d → Fin scale

/-- Integer value of a positive scale. -/
def scaleInt (scale : ℕ+) : ℤ := ((scale : ℕ) : ℤ)

theorem scaleInt_pos (scale : ℕ+) : 0 < scaleInt scale := by
  exact Int.natCast_pos.mpr scale.pos

theorem scaleInt_ne_zero (scale : ℕ+) : scaleInt scale ≠ 0 :=
  ne_of_gt (scaleInt_pos scale)

/-- Increasing a physical coordinate by one either preserves its Euclidean
block quotient or advances it by exactly one block. -/
theorem ediv_add_one_eq_or_eq_add_one (scale : ℕ+) (x : ℤ) :
    Int.ediv (x + 1) (scaleInt scale) = Int.ediv x (scaleInt scale) ∨
      Int.ediv (x + 1) (scaleInt scale) =
        Int.ediv x (scaleInt scale) + 1 := by
  let quotient := Int.ediv x (scaleInt scale)
  let remainder := Int.emod x (scaleInt scale)
  have hreconstruct : remainder + scaleInt scale * quotient = x := by
    exact Int.emod_add_mul_ediv x (scaleInt scale)
  have hremainderNonnegative : 0 ≤ remainder :=
    Int.emod_nonneg x (scaleInt_ne_zero scale)
  have hremainderLt : remainder < scaleInt scale := by
    change Int.emod x (scaleInt scale) < scaleInt scale
    have h := Int.emod_lt_abs x (scaleInt_ne_zero scale)
    rw [abs_of_pos (scaleInt_pos scale)] at h
    exact h
  by_cases hnext : remainder + 1 < scaleInt scale
  · left
    calc
      Int.ediv (x + 1) (scaleInt scale) =
          Int.ediv ((remainder + 1) + scaleInt scale * quotient)
            (scaleInt scale) := by congr 1; omega
      _ = Int.ediv (remainder + 1) (scaleInt scale) + quotient :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
      _ = quotient := by
        have hzero : Int.ediv (remainder + 1) (scaleInt scale) = 0 :=
          Int.ediv_eq_zero_of_lt (by omega) hnext
        rw [hzero]
        omega
  · right
    have hnextEq : remainder + 1 = scaleInt scale := by omega
    calc
      Int.ediv (x + 1) (scaleInt scale) =
          Int.ediv ((remainder + 1) + scaleInt scale * quotient)
            (scaleInt scale) := by congr 1; omega
      _ = Int.ediv (remainder + 1) (scaleInt scale) + quotient :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
      _ = quotient + 1 := by
        have hone : Int.ediv (scaleInt scale) (scaleInt scale) = 1 :=
          Int.ediv_self (scaleInt_ne_zero scale)
        rw [hnextEq, hone]
        omega

/-- Decreasing a physical coordinate by one either preserves its Euclidean
block quotient or retreats by exactly one block. -/
theorem ediv_sub_one_eq_or_eq_sub_one (scale : ℕ+) (x : ℤ) :
    Int.ediv (x - 1) (scaleInt scale) = Int.ediv x (scaleInt scale) ∨
      Int.ediv (x - 1) (scaleInt scale) =
        Int.ediv x (scaleInt scale) - 1 := by
  let quotient := Int.ediv x (scaleInt scale)
  let remainder := Int.emod x (scaleInt scale)
  have hreconstruct : remainder + scaleInt scale * quotient = x := by
    exact Int.emod_add_mul_ediv x (scaleInt scale)
  have hremainderNonnegative : 0 ≤ remainder :=
    Int.emod_nonneg x (scaleInt_ne_zero scale)
  have hremainderLt : remainder < scaleInt scale := by
    change Int.emod x (scaleInt scale) < scaleInt scale
    have h := Int.emod_lt_abs x (scaleInt_ne_zero scale)
    rw [abs_of_pos (scaleInt_pos scale)] at h
    exact h
  by_cases hzero : remainder = 0
  · right
    have hminusOne : Int.ediv (-1) (scaleInt scale) = -1 := by
      rw [Int.ediv_of_neg_of_pos (by omega) (scaleInt_pos scale)]
      simp [Int.zero_ediv]
    calc
      Int.ediv (x - 1) (scaleInt scale) =
          Int.ediv ((remainder - 1) + scaleInt scale * quotient)
            (scaleInt scale) := by congr 1; omega
      _ = Int.ediv (remainder - 1) (scaleInt scale) + quotient :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
      _ = quotient - 1 := by
        rw [hzero]
        change Int.ediv (-1) (scaleInt scale) + quotient = quotient - 1
        rw [hminusOne]
        omega
  · left
    have hnonnegative : 0 ≤ remainder - 1 := by omega
    have hlt : remainder - 1 < scaleInt scale := by omega
    calc
      Int.ediv (x - 1) (scaleInt scale) =
          Int.ediv ((remainder - 1) + scaleInt scale * quotient)
            (scaleInt scale) := by congr 1; omega
      _ = Int.ediv (remainder - 1) (scaleInt scale) + quotient :=
        Int.add_mul_ediv_left _ _ (scaleInt_ne_zero scale)
      _ = quotient := by
        have hzeroQuotient :
            Int.ediv (remainder - 1) (scaleInt scale) = 0 :=
          Int.ediv_eq_zero_of_lt hnonnegative hlt
        rw [hzeroQuotient]
        omega

/-- Coordinatewise Euclidean macroblock index. -/
def blockIndex {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Geometry.Position d := fun i => Int.ediv (p i) (scaleInt scale)

/-- Physical grid adjacency can cross at most one macroblock face.  This is
the arithmetic bridge from cell-level bonds to the block diagrams used by
clean-mapping arguments. -/
theorem blockIndex_eq_or_adjacent_of_adjacent {d : ℕ} (scale : ℕ+)
    {p q : Geometry.Position d} (hadjacent : Geometry.Adjacent p q) :
    blockIndex scale p = blockIndex scale q ∨
      Geometry.Adjacent (blockIndex scale p) (blockIndex scale q) := by
  rcases hadjacent with ⟨direction, rfl⟩
  cases hsign : direction.sign
  · rcases ediv_sub_one_eq_or_eq_sub_one scale (p direction.axis) with
      hsame | hprevious
    · left
      ext i
      by_cases hi : i = direction.axis
      · subst i
        simpa [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign,
          sub_eq_add_neg, add_comm]
          using hsame.symm
      · simp [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign, hi]
    · right
      refine ⟨direction, ?_⟩
      ext i
      by_cases hi : i = direction.axis
      · subst i
        simpa [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign,
          sub_eq_add_neg, add_comm]
          using hprevious
      · simp [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign, hi]
  · rcases ediv_add_one_eq_or_eq_add_one scale (p direction.axis) with
      hsame | hnext
    · left
      ext i
      by_cases hi : i = direction.axis
      · subst i
        simpa [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign,
          add_comm]
          using hsame.symm
      · simp [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign, hi]
    · right
      refine ⟨direction, ?_⟩
      ext i
      by_cases hi : i = direction.axis
      · subst i
        simpa [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign,
          add_comm]
          using hnext
      · simp [blockIndex, Geometry.Position.translate,
          Geometry.Direction.step, Geometry.AxisSign.coefficient, hsign, hi]

/-- Coordinatewise Euclidean remainder as an integer vector. -/
def offsetInt {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Geometry.Position d := fun i => Int.emod (p i) (scaleInt scale)

/-- Coordinatewise Euclidean remainder packaged in the finite block range. -/
def offset {d : ℕ} (scale : ℕ+) (p : Geometry.Position d) :
    Offset d scale := fun i => by
  have hnonneg : 0 ≤ Int.emod (p i) (scaleInt scale) :=
    Int.emod_nonneg _ (scaleInt_ne_zero scale)
  have hltInt : Int.emod (p i) (scaleInt scale) < scaleInt scale := by
    have h := Int.emod_lt_abs (p i) (scaleInt_ne_zero scale)
    rw [abs_of_pos (scaleInt_pos scale)] at h
    exact h
  exact ⟨(Int.emod (p i) (scaleInt scale)).toNat,
    (Int.toNat_lt hnonneg).mpr hltInt⟩

/-- Physical cell selected by a block index and finite offset. -/
def cellOf {d : ℕ} (scale : ℕ+) (q : Geometry.Position d)
    (r : Offset d scale) : Geometry.Position d := fun i =>
  scaleInt scale * q i + ((r i : ℕ) : ℤ)

/-- The finite offset coerces back to the integer Euclidean remainder. -/
theorem offset_coe {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) :
    (((offset scale p i : Fin scale) : ℕ) : ℤ) = offsetInt scale p i := by
  change (((Int.emod (p i) (scaleInt scale)).toNat : ℕ) : ℤ) =
    Int.emod (p i) (scaleInt scale)
  exact Int.toNat_of_nonneg
    (Int.emod_nonneg (p i) (scaleInt_ne_zero scale))

/-- Euclidean quotient and remainder reconstruct every physical cell. -/
theorem cellOf_address {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) :
    cellOf scale (blockIndex scale p) (offset scale p) = p := by
  ext i
  change scaleInt scale * Int.ediv (p i) (scaleInt scale) +
      (((offset scale p i : Fin scale) : ℕ) : ℤ) = p i
  rw [offset_coe]
  exact Int.mul_ediv_add_emod (p i) (scaleInt scale)

/-- Exact coordinate interval denoted by one Euclidean block index. -/
theorem coordinate_bounds_of_blockIndex_eq {d : ℕ} (scale : ℕ+)
    (p : Geometry.Position d) (i : Fin d) (q : ℤ)
    (hindex : blockIndex scale p i = q) :
    scaleInt scale * q ≤ p i ∧
      p i < scaleInt scale * (q + 1) := by
  have hdecomposition := congrFun (cellOf_address scale p) i
  change scaleInt scale * blockIndex scale p i +
      (((offset scale p i : Fin scale) : ℕ) : ℤ) = p i at hdecomposition
  have hoffsetNonnegative :
      0 ≤ (((offset scale p i : Fin scale) : ℕ) : ℤ) := by positivity
  have hoffsetLt :
      (((offset scale p i : Fin scale) : ℕ) : ℤ) < scaleInt scale := by
    change (((offset scale p i : Fin scale) : ℕ) : ℤ) <
      ((scale : ℕ) : ℤ)
    exact_mod_cast (offset scale p i).isLt
  rw [hindex] at hdecomposition
  unfold scaleInt at hdecomposition hoffsetLt ⊢
  constructor
  · calc
      ((scale : ℕ) : ℤ) * q ≤
          ((scale : ℕ) : ℤ) * q +
            (((offset scale p i : Fin scale) : ℕ) : ℤ) := by omega
      _ = p i := hdecomposition
  · calc
      p i = ((scale : ℕ) : ℤ) * q +
          (((offset scale p i : Fin scale) : ℕ) : ℤ) :=
        hdecomposition.symm
      _ < ((scale : ℕ) : ℤ) * q + ((scale : ℕ) : ℤ) := by
        omega
      _ = ((scale : ℕ) : ℤ) * (q + 1) := by
        rw [mul_add]
        simp

/-- Scalar uniqueness of a positive-scale block quotient and offset. -/
theorem ediv_emod_cell (scale : ℕ+) (q : ℤ) (r : Fin scale) :
    Int.ediv (scaleInt scale * q + ((r : ℕ) : ℤ)) (scaleInt scale) = q ∧
      Int.emod (scaleInt scale * q + ((r : ℕ) : ℤ))
        (scaleInt scale) = ((r : ℕ) : ℤ) := by
  apply (Int.ediv_emod_unique (scaleInt_pos scale)).mpr
  refine ⟨by ac_rfl, by positivity, ?_⟩
  change ((r : ℕ) : ℤ) < ((scale : ℕ) : ℤ)
  exact_mod_cast r.isLt

@[simp]
theorem blockIndex_cellOf {d : ℕ} (scale : ℕ+)
    (q : Geometry.Position d) (r : Offset d scale) :
    blockIndex scale (cellOf scale q r) = q := by
  ext i
  exact (ediv_emod_cell scale (q i) (r i)).1

/-- Physical displacement corresponding to a macroblock displacement. -/
def scaleVector {d : ℕ} (scale : ℕ+)
    (k : Geometry.Position d) : Geometry.Position d := fun i =>
  scaleInt scale * k i

/-- Exact scale-aligned translations shift block indices by the advertised
macroblock vector. -/
theorem blockIndex_translate_scale {d : ℕ} (scale : ℕ+)
    (k p : Geometry.Position d) :
    blockIndex scale (Geometry.Position.translate (scaleVector scale k) p) =
      Geometry.Position.translate k (blockIndex scale p) := by
  ext i
  calc
    Int.ediv (scaleInt scale * k i + p i) (scaleInt scale) =
        Int.ediv (p i + scaleInt scale * k i) (scaleInt scale) := by
          congr 1
          ac_rfl
    _ = Int.ediv (p i) (scaleInt scale) + k i :=
      Int.add_mul_ediv_left (p i) (k i) (scaleInt_ne_zero scale)
    _ = k i + Int.ediv (p i) (scaleInt scale) := add_comm _ _

/-- The finite set of physical cells in one macroblock. -/
def cells {d : ℕ} (scale : ℕ+) (q : Geometry.Position d) :
    Finset (Geometry.Position d) :=
  Finset.univ.image (cellOf scale q)

/-- A physical cell belongs to a block exactly when Euclidean lookup returns
that block index. -/
theorem mem_cells_iff {d : ℕ} (scale : ℕ+)
    (q p : Geometry.Position d) :
    p ∈ cells scale q ↔ blockIndex scale p = q := by
  constructor
  · intro hp
    rcases Finset.mem_image.mp hp with ⟨r, _, rfl⟩
    exact blockIndex_cellOf scale q r
  · intro hp
    apply Finset.mem_image.mpr
    refine ⟨offset scale p, Finset.mem_univ _, ?_⟩
    rw [← hp]
    exact cellOf_address scale p

/-- The integer remainder vector evaluated at one axis. -/
theorem offsetInt_apply {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (i : Fin d) :
    offsetInt scale p i = Int.emod (p i) (scaleInt scale) := rfl

/-- A unit step that stays inside its own macroblock: the shifted remainder is
still a legal remainder.  For a positive step this says the cell is not the
last one of its block on that axis; for a negative step, not the first. -/
def InteriorStep {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (e : Geometry.Direction d) : Prop :=
  0 ≤ offsetInt scale p e.axis + e.sign.coefficient ∧
    offsetInt scale p e.axis + e.sign.coefficient < scaleInt scale

instance {d : ℕ} (scale : ℕ+) (p : Geometry.Position d)
    (e : Geometry.Direction d) : Decidable (InteriorStep scale p e) := by
  unfold InteriorStep
  infer_instance

end Blocks

end Tile


