-- Prove2me | Definitions.hex_22.hex_23.Def_Tile_Negative_FlatInterface
-- name    : Tile_Negative_FlatInterface
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:24:19.289483+00:00
-- url     : https://prove2.me/theorems/2223373f-7059-4805-8de7-7be4cf0a392d
-- title:
--   Tile.Negative.FlatInterface
-- statement:
--   Finite physical carrier for a flat bottom-arm cut.
--
--   Definition layer of module `Tile.Negative.FlatInterface` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/FlatInterface.lean

import Definitions.hex_f7.hex_0d.Def_Tile_Negative_Counting
import Definitions.hex_2e.hex_f5.Def_Tile_Blocks_Index
import Definitions.hex_f2.hex_d8.Def_Tile_Movies_BondTrace
import Definitions.hex_47.hex_0c.Def_Tile_Witness_T18_Shape
import Mathlib.Tactic.FinCases

namespace Tile

namespace Negative

open Witness.T18

/-- Owner orientation, one of three macroblock rows, and within-row offset. -/
abbrev ArmSlot2 (scale : ℕ+) :=
  Geometry.AxisSign × Fin 3 × Fin scale

def armSlotRow {scale : ℕ+} (slot : ArmSlot2 scale) : ℤ :=
  ((slot.2.1 : ℕ) : ℤ) - 4

def armSlotY {scale : ℕ+} (slot : ArmSlot2 scale) : ℤ :=
  Blocks.scaleInt scale * armSlotRow slot + ((slot.2.2 : ℕ) : ℤ)

def armSlotX (scale : ℕ+) (cut : ℤ) (sign : Geometry.AxisSign) : ℤ :=
  match sign with
  | .negative => Blocks.scaleInt scale * cut
  | .positive => Blocks.scaleInt scale * cut - 1

/-- The exact oriented physical face represented by one normalized slot. -/
def faceOfArmSlot (scale : ℕ+) (cut : ℤ) (slot : ArmSlot2 scale) :
    Geometry.Face 2 :=
  Geometry.Face.based
    (point (armSlotX scale cut slot.1) (armSlotY slot))
    ⟨0, slot.1⟩

/-- All oriented physical faces in the safe flat-arm carrier. -/
def flatArmFaces (scale : ℕ+) (cut : ℤ) : Finset (Geometry.Face 2) :=
  Finset.univ.image (faceOfArmSlot scale cut)

@[simp]
theorem mem_flatArmFaces_iff (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 2) :
    face ∈ flatArmFaces scale cut ↔
      ∃ slot : ArmSlot2 scale, faceOfArmSlot scale cut slot = face := by
  simp [flatArmFaces]

@[simp]
theorem faceOfArmSlot_direction (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot2 scale) :
    (faceOfArmSlot scale cut slot).direction = ⟨0, slot.1⟩ := rfl

@[simp]
theorem faceOfArmSlot_cell_x (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot2 scale) :
    (faceOfArmSlot scale cut slot).cell 0 = armSlotX scale cut slot.1 := rfl

@[simp]
theorem faceOfArmSlot_cell_y (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot2 scale) :
    (faceOfArmSlot scale cut slot).cell 1 = armSlotY slot := rfl

@[simp]
theorem faceOfArmSlot_blockRow (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot2 scale) :
    Blocks.blockIndex scale (faceOfArmSlot scale cut slot).cell 1 =
      armSlotRow slot := by
  exact (Blocks.ediv_emod_cell scale (armSlotRow slot) slot.2.2).1

/-- Coordinate normal form for the flat carrier.  This is the elimination
rule used after classifying an arbitrary boundary face; it avoids choosing a
slot by visual inspection. -/
theorem mem_flatArmFaces_iff_coordinates (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 2) :
    face ∈ flatArmFaces scale cut ↔
      face.direction.axis = 0 ∧
        face.cell 0 = armSlotX scale cut face.direction.sign ∧
          -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
            Blocks.blockIndex scale face.cell 1 ≤ -2 := by
  constructor
  · intro hface
    rcases (mem_flatArmFaces_iff scale cut face).mp hface with ⟨slot, rfl⟩
    refine ⟨rfl, rfl, ?_⟩
    rw [faceOfArmSlot_blockRow]
    simp [armSlotRow]
    omega
  · rintro ⟨haxis, hx, hrowLower, hrowUpper⟩
    let rowValue := Blocks.blockIndex scale face.cell 1 + 4
    have hrowValueNonnegative : 0 ≤ rowValue := by
      simp [rowValue]
      omega
    have hrowValueLt : rowValue < 3 := by
      simp [rowValue]
      omega
    let row : Fin 3 :=
      ⟨Int.toNat rowValue, (Int.toNat_lt hrowValueNonnegative).mpr hrowValueLt⟩
    let offset : Fin scale := Blocks.offset scale face.cell 1
    let slot : ArmSlot2 scale := (face.direction.sign, row, offset)
    have hrow : armSlotRow slot = Blocks.blockIndex scale face.cell 1 := by
      simp [slot, armSlotRow, row, rowValue,
        Int.toNat_of_nonneg hrowValueNonnegative]
    apply (mem_flatArmFaces_iff scale cut face).mpr
    refine ⟨slot, ?_⟩
    apply Geometry.Face.ext
    · ext i
      fin_cases i
      · simpa [slot] using hx.symm
      · have hdecomposition := congrFun
            (Blocks.cellOf_address scale face.cell) 1
        change Blocks.scaleInt scale *
            (Blocks.blockIndex scale face.cell) 1 +
              (((Blocks.offset scale face.cell 1 : Fin scale) : ℕ) : ℤ) =
            face.cell 1 at hdecomposition
        simpa [faceOfArmSlot, armSlotY, slot, offset, hrow] using
          hdecomposition
    · apply Geometry.Direction.ext
      · simpa [slot] using haxis.symm
      · rfl

/-- Recover the unique abstract slot of a carrier face.  The fallback branch
is never used by the confinement theorems. -/
noncomputable def armSlotOfFace (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 2) : ArmSlot2 scale :=
  if hface : face ∈ flatArmFaces scale cut then
    Classical.choose ((mem_flatArmFaces_iff scale cut face).mp hface)
  else
    (.negative, ⟨0, by omega⟩, ⟨0, scale.pos⟩)

/-- Normalize a physical carrier face to a cut-independent finite slot. -/
noncomputable def normalizedArmSlot (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 2) : Fin (Fintype.card (ArmSlot2 scale)) :=
  Fintype.equivFin (ArmSlot2 scale) (armSlotOfFace scale cut face)

/-- Finite observable carried by one event after normalizing the cut. -/
noncomputable def flatEventCode {Label : Type*} (scale : ℕ+) (cut : ℤ)
    (event : Movies.Event 2 Label) :
    Fin (Fintype.card (ArmSlot2 scale)) × Label :=
  (normalizedArmSlot scale cut event.face, event.label)

end Negative

end Tile


