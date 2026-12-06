-- Prove2me | Definitions.hex_88.hex_ff.Def_Tile_Negative_ThreeD_FlatInterface
-- name    : Tile_Negative_ThreeD_FlatInterface
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:31:17.650947+00:00
-- url     : https://prove2.me/theorems/88ff9dbb-8528-4020-95e3-e11805da810f
-- title:
--   Tile.Negative.ThreeD.FlatInterface
-- statement:
--   Finite physical carrier for a flat bottom-arm cut, three-dimensional simulator.
--
--   Definition layer of module `Tile.Negative.ThreeD.FlatInterface` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/FlatInterface.lean

import Definitions.hex_22.hex_23.Def_Tile_Negative_FlatInterface
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases

namespace Tile

namespace Negative

namespace ThreeD

open Geometry

/-- An oriented slot of the three-dimensional flat-arm carrier: an owner
orientation across the cut, one of the five macroblocks of the transverse
cross, and the two free within-block offsets (`y` then `z`). -/
abbrev ArmSlot3 (scale : ℕ+) :=
  Geometry.AxisSign × Fin 5 × Fin scale × Fin scale

/-- Macro-row (`y`-block coordinate) of the five transverse cross blocks:
the arm block, its two `y`-neighbours, and the two `z`-shadows of the arm. -/
def crossRow : Fin 5 → ℤ := ![-3, -4, -2, -3, -3]

/-- Macro-height (`z`-block coordinate) of the same five blocks.  The arm and
its `y`-neighbours sit on the decoded slice `z = 0`; the last two entries are
the `z = ±1` shadows, which are exactly the blocks the planar picture is
silent about. -/
def crossHeight : Fin 5 → ℤ := ![0, 0, 0, -1, 1]

/-- The macro-row of the block named by a slot. -/
def armSlotRow3 {scale : ℕ+} (slot : ArmSlot3 scale) : ℤ :=
  crossRow slot.2.1

/-- The macro-height of the block named by a slot. -/
def armSlotHeight3 {scale : ℕ+} (slot : ArmSlot3 scale) : ℤ :=
  crossHeight slot.2.1

/-- Physical `y` coordinate of a slot: its macroblock row scaled up, plus the
free within-block offset along `y`. -/
def armSlotY3 {scale : ℕ+} (slot : ArmSlot3 scale) : ℤ :=
  Blocks.scaleInt scale * armSlotRow3 slot + ((slot.2.2.1 : ℕ) : ℤ)

/-- Physical `z` coordinate of a slot.  This coordinate does not exist in the
two-dimensional file; it is the second transverse degree of freedom that turns
the `6m` count into `10m²`. -/
def armSlotZ3 {scale : ℕ+} (slot : ArmSlot3 scale) : ℤ :=
  Blocks.scaleInt scale * armSlotHeight3 slot + ((slot.2.2.2 : ℕ) : ℤ)

/-- The exact oriented physical face named by one normalized slot.  Its cell is
`(armSlotX, armSlotY3, armSlotZ3)` and its direction is the `x` axis with the
owner's sign, so the face is always orthogonal to the arm. -/
def faceOfArmSlot3 (scale : ℕ+) (cut : ℤ) (slot : ArmSlot3 scale) :
    Geometry.Face 3 :=
  Geometry.Face.based
    ![armSlotX scale cut slot.1, armSlotY3 slot, armSlotZ3 slot]
    ⟨0, slot.1⟩

/-- All oriented physical faces in the safe three-dimensional flat-arm
carrier. -/
def flatArmFaces3 (scale : ℕ+) (cut : ℤ) : Finset (Geometry.Face 3) :=
  Finset.univ.image (faceOfArmSlot3 scale cut)

@[simp]
theorem mem_flatArmFaces3_iff (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) :
    face ∈ flatArmFaces3 scale cut ↔
      ∃ slot : ArmSlot3 scale, faceOfArmSlot3 scale cut slot = face := by
  simp [flatArmFaces3]

@[simp]
theorem faceOfArmSlot3_direction (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    (faceOfArmSlot3 scale cut slot).direction = ⟨0, slot.1⟩ := rfl

@[simp]
theorem faceOfArmSlot3_cell_x (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    (faceOfArmSlot3 scale cut slot).cell 0 = armSlotX scale cut slot.1 := rfl

@[simp]
theorem faceOfArmSlot3_cell_y (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    (faceOfArmSlot3 scale cut slot).cell 1 = armSlotY3 slot := rfl

@[simp]
theorem faceOfArmSlot3_cell_z (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    (faceOfArmSlot3 scale cut slot).cell 2 = armSlotZ3 slot := rfl

/-- The macro-row of a carrier face is the cross entry chosen by its slot. -/
@[simp]
theorem faceOfArmSlot3_blockRow (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    Blocks.blockIndex scale (faceOfArmSlot3 scale cut slot).cell 1 =
      armSlotRow3 slot :=
  (Blocks.ediv_emod_cell scale (armSlotRow3 slot) slot.2.2.1).1

/-- The macro-height of a carrier face is the cross entry chosen by its slot.
This lemma has no two-dimensional counterpart: it is the statement that the
second transverse offset never leaves its macroblock. -/
@[simp]
theorem faceOfArmSlot3_blockHeight (scale : ℕ+) (cut : ℤ)
    (slot : ArmSlot3 scale) :
    Blocks.blockIndex scale (faceOfArmSlot3 scale cut slot).cell 2 =
      armSlotHeight3 slot :=
  (Blocks.ediv_emod_cell scale (armSlotHeight3 slot) slot.2.2.2).1

/-- The macroblock `(row, height)` lies in the transverse cross of the arm:
the arm block `(-3, 0)`, its two `y`-neighbours, or its two `z`-shadows. -/
def InArmCross (row height : ℤ) : Prop :=
  (row = -3 ∧ height = 0) ∨ (row = -4 ∧ height = 0) ∨
    (row = -2 ∧ height = 0) ∨ (row = -3 ∧ height = -1) ∨
      (row = -3 ∧ height = 1)

/-- The cross predicate is exactly the range of the five-block listing. -/
theorem inArmCross_iff_exists_index (row height : ℤ) :
    InArmCross row height ↔
      ∃ i : Fin 5, crossRow i = row ∧ crossHeight i = height := by
  constructor
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨0, rfl, rfl⟩
    · exact ⟨1, rfl, rfl⟩
    · exact ⟨2, rfl, rfl⟩
    · exact ⟨3, rfl, rfl⟩
    · exact ⟨4, rfl, rfl⟩
  · rintro ⟨i, rfl, rfl⟩
    fin_cases i <;> simp [InArmCross, crossRow, crossHeight]

/-- Every slot names a cross block. -/
theorem inArmCross_armSlot3 {scale : ℕ+} (slot : ArmSlot3 scale) :
    InArmCross (armSlotRow3 slot) (armSlotHeight3 slot) :=
  (inArmCross_iff_exists_index _ _).mpr ⟨slot.2.1, rfl, rfl⟩

/-- Sufficient condition for carrier membership: a face orthogonal to the arm,
based on the correct side of the cut, whose macroblock is the cross block
named by `i`.  The two within-block offsets are recovered by Euclidean
division, never chosen by inspection. -/
theorem mem_flatArmFaces3_of_cross (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) (i : Fin 5)
    (haxis : face.direction.axis = 0)
    (hx : face.cell 0 = armSlotX scale cut face.direction.sign)
    (hrow : Blocks.blockIndex scale face.cell 1 = crossRow i)
    (hheight : Blocks.blockIndex scale face.cell 2 = crossHeight i) :
    face ∈ flatArmFaces3 scale cut := by
  refine (mem_flatArmFaces3_iff scale cut face).mpr
    ⟨(face.direction.sign, i, Blocks.offset scale face.cell 1,
      Blocks.offset scale face.cell 2), ?_⟩
  apply Geometry.Face.ext
  · ext j
    have hdecompose := Blocks.cellOf_address scale face.cell
    fin_cases j
    · simpa using hx.symm
    · have hcoordinate := congrFun hdecompose 1
      change Blocks.scaleInt scale * (Blocks.blockIndex scale face.cell) 1 +
        (((Blocks.offset scale face.cell 1 : Fin scale) : ℕ) : ℤ) =
          face.cell 1 at hcoordinate
      rw [hrow] at hcoordinate
      simpa [faceOfArmSlot3, armSlotY3, armSlotRow3] using hcoordinate
    · have hcoordinate := congrFun hdecompose 2
      change Blocks.scaleInt scale * (Blocks.blockIndex scale face.cell) 2 +
        (((Blocks.offset scale face.cell 2 : Fin scale) : ℕ) : ℤ) =
          face.cell 2 at hcoordinate
      rw [hheight] at hcoordinate
      simpa [faceOfArmSlot3, armSlotZ3, armSlotHeight3] using hcoordinate
  · apply Geometry.Direction.ext
    · simpa using haxis.symm
    · rfl

/-- Coordinate normal form for the flat carrier.  This is the elimination rule
used after classifying an arbitrary boundary face; it avoids choosing a slot by
visual inspection, and in three dimensions it also records which macro-heights
are legal. -/
theorem mem_flatArmFaces3_iff_coordinates (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) :
    face ∈ flatArmFaces3 scale cut ↔
      face.direction.axis = 0 ∧
        face.cell 0 = armSlotX scale cut face.direction.sign ∧
          InArmCross (Blocks.blockIndex scale face.cell 1)
            (Blocks.blockIndex scale face.cell 2) := by
  constructor
  · intro hface
    rcases (mem_flatArmFaces3_iff scale cut face).mp hface with ⟨slot, rfl⟩
    exact ⟨rfl, rfl, by
      rw [faceOfArmSlot3_blockRow, faceOfArmSlot3_blockHeight]
      exact inArmCross_armSlot3 slot⟩
  · rintro ⟨haxis, hx, hcross⟩
    rcases (inArmCross_iff_exists_index _ _).mp hcross with ⟨i, hrow, hheight⟩
    exact mem_flatArmFaces3_of_cross scale cut face i haxis hx hrow.symm
      hheight.symm

/-- Recover the unique abstract slot of a carrier face.  The fallback branch
is never used by the confinement theorems. -/
noncomputable def armSlotOfFace3 (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) : ArmSlot3 scale :=
  if hface : face ∈ flatArmFaces3 scale cut then
    Classical.choose ((mem_flatArmFaces3_iff scale cut face).mp hface)
  else
    (.negative, ⟨0, by omega⟩, ⟨0, scale.pos⟩, ⟨0, scale.pos⟩)

/-- Normalize a physical carrier face to a cut-independent finite slot. -/
noncomputable def normalizedArmSlot3 (scale : ℕ+) (cut : ℤ)
    (face : Geometry.Face 3) : Fin (Fintype.card (ArmSlot3 scale)) :=
  Fintype.equivFin (ArmSlot3 scale) (armSlotOfFace3 scale cut face)

/-- Finite observable carried by one event after normalizing the cut. -/
noncomputable def flatEventCode3 {Label : Type*} (scale : ℕ+) (cut : ℤ)
    (event : Movies.Event 3 Label) :
    Fin (Fintype.card (ArmSlot3 scale)) × Label :=
  (normalizedArmSlot3 scale cut event.face, event.label)

end ThreeD

end Negative

end Tile


