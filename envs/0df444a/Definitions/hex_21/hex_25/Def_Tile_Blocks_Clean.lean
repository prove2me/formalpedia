-- Prove2me | Definitions.hex_21.hex_25.Def_Tile_Blocks_Clean
-- name    : Tile_Blocks_Clean
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:06:45.321372+00:00
-- url     : https://prove2.me/theorems/21255e6c-0c64-4700-b8df-ae58112b99e7
-- title:
--   Tile.Blocks.Clean
-- statement:
--   Clean macroblock support and face-neighbor fuzz.
--
--   Definition layer of module `Tile.Blocks.Clean` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Blocks/Clean.lean

import Definitions.hex_16.hex_bc.Def_Tile_Blocks_Representation
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Data.Fintype.Order

namespace Tile

namespace Blocks

/-- Equality or one full-grid face adjacency.  This is the exact combinatorial
content of the visual phrase "the same block or non-diagonal fuzz." -/
def WithinOneFace {d : ℕ}
    (p q : Geometry.Position d) : Prop :=
  p = q ∨ Geometry.Adjacent p q

namespace WithinOneFace

@[simp]
theorem refl {d : ℕ} (p : Geometry.Position d) : WithinOneFace p p :=
  Or.inl rfl

end WithinOneFace

/-- The finite same-or-face-neighbor macroblock neighborhood of one center. -/
def faceNeighborhood {d : ℕ} (q : Geometry.Position d) :
    Finset (Geometry.Position d) :=
  insert q (Finset.univ.image fun direction : Geometry.Direction d =>
    Geometry.Position.translate direction.step q)

/-- Finite union of face neighborhoods around a finite target support. -/
def nearBlocks {simulatorDim targetDim : ℕ}
    (slice : SliceEmbedding targetDim simulatorDim)
    (targetCells : Finset (Geometry.Position targetDim)) :
    Finset (Geometry.Position simulatorDim) :=
  targetCells.biUnion fun q => faceNeighborhood (slice.embed q)

/-- Physical cells belonging to any macroblock in a finite index set. -/
def physicalCells {d : ℕ} (scale : ℕ+)
    (macroblocks : Finset (Geometry.Position d)) :
    Finset (Geometry.Position d) :=
  macroblocks.biUnion (cells scale)

theorem mem_physicalCells_iff {d : ℕ} (scale : ℕ+)
    (macroblocks : Finset (Geometry.Position d))
    (cell : Geometry.Position d) :
    cell ∈ physicalCells scale macroblocks ↔
      ∃ q ∈ macroblocks, cell ∈ cells scale q := by
  simp [physicalCells]

/-- A simulator macroblock is occupied when its extracted finite content is
nonempty. -/
def OccupiedBlock {simulatorDim : ℕ} {simulatorTile : Type*}
    (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) : Prop :=
  (extract scale simulator p).support.Nonempty

/-- Physical and macroblock formulations of block occupancy agree. -/
theorem occupiedBlock_iff_exists_physical
    {simulatorDim : ℕ} {scale : ℕ+} {simulatorTile : Type*}
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (p : Geometry.Position simulatorDim) :
    OccupiedBlock scale simulator p ↔
      ∃ cell, cell ∈ cells scale p ∧ cell ∈ simulator.support :=
  extract_support_nonempty_iff scale simulator p

/-- The exceptional clean case printed on page 11: all occupied macroblocks,
if any, lie in the literal origin block.

Correspondence with MW17 (acceptance audit 2026-11-11): the clean predicate of MW17 (paper lines
380-386) is the second disjunct of `MapsCleanlyTo`, "every occupied macroblock lies at or
face-adjacent to a decoded block" (`NearRepresented`), and has no origin exception.  The origin case
only weakens the positive predicate, so literal MW17 clean implies `MapsCleanlyTo`
(`mapsCleanlyTo_of_literal_clean`) and the negative MW17 results lose nothing.  In the seed and
terminal cases of the MW17 shape theorem the represented support contains the origin, and the
exception is discharged by `clean_occupiedBlock_neighborhood_of_origin`
(`Simulation/Zone.lean`).  Do not quote the disjunction as verbatim MW17. -/
def OriginPinned {simulatorDim : ℕ}
    {simulatorTile : Type*}
    (scale : ℕ+)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Prop :=
  ∀ p, OccupiedBlock scale simulator p → p = Geometry.Position.origin

/-- A simulator block is supported by the represented target image when it
is the canonical block of a represented target cell or one simulator face
away from that canonical block. -/
def NearRepresented
    {simulatorDim targetDim : ℕ} {targetTile : Type*}
    (slice : SliceEmbedding targetDim simulatorDim)
    (target : Configuration (Geometry.Position targetDim) targetTile)
    (p : Geometry.Position simulatorDim) : Prop :=
  ∃ q, q ∈ target.support ∧ WithinOneFace p (slice.embed q)

/-- The repaired clean-mapping predicate.  All distance is measured before
projection, in the simulator macrogrid. -/
def MapsCleanlyTo
    {simulatorDim targetDim : ℕ}
    {simulatorTile targetTile : Type*}
    (scale : ℕ+)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile)
    (target : Configuration (Geometry.Position targetDim) targetTile) : Prop :=
  OriginPinned scale simulator ∨
    ∀ p, OccupiedBlock scale simulator p → NearRepresented slice target p

/-- Clean mapping under a local representation uses its induced raw target
configuration. -/
def Representation.MapsCleanly
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    (R : Representation simulatorDim targetDim scale simulatorTile targetTile)
    (slice : SliceEmbedding targetDim simulatorDim)
    (simulator : Configuration (Geometry.Position simulatorDim) simulatorTile) :
    Prop :=
  MapsCleanlyTo scale slice simulator (R.represented slice simulator)

/-- A non-origin occupied macroblock in a clean assembly has an explicit
represented target witness at full-grid face distance at most one.  This is
the positive elimination rule behind the phrase “the block must be fuzz next
to a represented tile”; the exceptional origin-only clause is discharged
explicitly rather than silently ignored. -/
theorem MapsCleanlyTo.nearRepresented_of_occupiedBlock
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hoccupied : OccupiedBlock scale simulator p) :
    NearRepresented slice target p := by
  rcases hclean with horigin | hregular
  · exact (hnonorigin (horigin p hoccupied)).elim
  · exact hregular p hoccupied

/-- Drawing-free elimination rule for clean fuzz.  A non-origin macroblock
that is not the same as, or face-adjacent to, any represented target cell
cannot contain a simulator tile.  This is the logical content behind every
"the shaded block must be empty" step in the later geometric proof. -/
theorem MapsCleanlyTo.not_occupiedBlock_of_not_nearRepresented
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hfar : ¬NearRepresented slice target p) :
    ¬OccupiedBlock scale simulator p := by
  intro hoccupied
  rcases hclean with horigin | hregular
  · exact hnonorigin (horigin p hoccupied)
  · exact hfar (hregular p hoccupied)

/-- Pointwise target-support form of the clean-fuzz eliminator. -/
theorem MapsCleanlyTo.not_occupiedBlock_of_forall_not_withinOneFace
    {simulatorDim targetDim : ℕ} {scale : ℕ+}
    {simulatorTile targetTile : Type*}
    {slice : SliceEmbedding targetDim simulatorDim}
    {simulator : Configuration (Geometry.Position simulatorDim) simulatorTile}
    {target : Configuration (Geometry.Position targetDim) targetTile}
    (hclean : MapsCleanlyTo scale slice simulator target)
    {p : Geometry.Position simulatorDim}
    (hnonorigin : p ≠ Geometry.Position.origin)
    (hfar : ∀ q, q ∈ target.support →
      ¬WithinOneFace p (slice.embed q)) :
    ¬OccupiedBlock scale simulator p := by
  apply hclean.not_occupiedBlock_of_not_nearRepresented hnonorigin
  rintro ⟨q, hq, hnear⟩
  exact hfar q hq hnear

/-- Off the canonical 2D target slice, a block within one simulator face has
the same horizontal coordinates and height exactly `-1` or `1`.  This theorem
is the formal content behind the permitted vertical-fuzz cases in drawings. -/
theorem plane2In3_withinOneFace_offSlice
    (p : Geometry.Position 3) (q : Geometry.Position 2)
    (hnear : WithinOneFace p (SliceEmbedding.plane2In3.embed q))
    (hoff : ¬SliceEmbedding.plane2In3.OnSlice p) :
    p 0 = q 0 ∧ p 1 = q 1 ∧ (p 2 = -1 ∨ p 2 = 1) := by
  have hheight : p 2 ≠ 0 := by
    intro hz
    exact hoff ((SliceEmbedding.plane2In3_onSlice_iff p).mpr hz)
  rcases hnear with heq | hadj
  · subst p
    simp at hheight
  · rcases hadj.symm with ⟨direction, hp⟩
    rcases direction with ⟨axis, sign⟩
    have hp0 := congrFun hp 0
    have hp1 := congrFun hp 1
    have hp2 := congrFun hp 2
    fin_cases axis <;> cases sign <;>
      simp [SliceEmbedding.plane2In3, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
        at hp0 hp1 hp2 ⊢ <;>
      omega

/-- Remote off-plane blocks are rejected even when projection lands on a
represented target coordinate. -/
theorem plane2In3_not_withinOneFace_of_remote_height
    (p : Geometry.Position 3) (q : Geometry.Position 2)
    (hremote : p 2 ≠ -1 ∧ p 2 ≠ 0 ∧ p 2 ≠ 1) :
    ¬WithinOneFace p (SliceEmbedding.plane2In3.embed q) := by
  intro hnear
  have hoff : ¬SliceEmbedding.plane2In3.OnSlice p := by
    rw [SliceEmbedding.plane2In3_onSlice_iff]
    exact hremote.2.1
  obtain ⟨_, _, hheight⟩ :=
    plane2In3_withinOneFace_offSlice p q hnear hoff
  exact hheight.elim hremote.1 hremote.2.2

end Blocks

end Tile


