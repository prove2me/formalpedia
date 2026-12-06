-- Prove2me | Definitions.hex_e7.hex_50.Def_Tile_Negative_ThreeD_Clean
-- name    : Tile_Negative_ThreeD_Clean
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:32:42.827002+00:00
-- url     : https://prove2.me/theorems/e75030b2-b961-49d8-9796-19a6e4a3d741
-- title:
--   Tile.Negative.ThreeD.Clean
-- statement:
--   The z-elimination layer for a three-dimensional simulator.
--
--   Definition layer of module `Tile.Negative.ThreeD.Clean` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/Clean.lean

import Definitions.hex_92.hex_2b.Def_Tile_Negative_ForbiddenReplay

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

/-- The canonical `z = 0` plane reflects face-neighborhoods.

Geometrically: two target macroblocks are embedded into the same horizontal
plane, so a unit simulator step joining their images can only be a `±x` or
`±y` step (a `±z` step would change the height of one image away from `0`).
Those two axes are exactly the target's own axes, so the step is witnessed
back in `ℤ²`. -/
theorem plane2In3_reflectsFaceNeighborhood :
    ReflectsFaceNeighborhood Blocks.SliceEmbedding.plane2In3 := by
  intro p q hnear
  rcases hnear with heq | hadj
  · -- Equal images: the embedding is injective, so the originals are equal.
    exact Or.inl (Blocks.SliceEmbedding.plane2In3.embed_injective heq)
  · refine Or.inr ?_
    obtain ⟨⟨axis, sign⟩, hstep⟩ := hadj
    have h0 := congrFun hstep 0
    have h1 := congrFun hstep 1
    have h2 := congrFun hstep 2
    -- The two `z`-axis cases are impossible: both heights are `0`, so a unit
    -- vertical step cannot join the images.  The four horizontal cases each
    -- transport back to the corresponding target direction.
    fin_cases axis <;> cases sign <;>
      simp [Blocks.SliceEmbedding.plane2In3, Geometry.Position.translate,
        Geometry.Direction.step, Geometry.AxisSign.coefficient]
        at h0 h1 h2 ⊢
    · exact ⟨⟨0, .negative⟩, by
        ext i
        fin_cases i <;>
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] <;> omega⟩
    · exact ⟨⟨0, .positive⟩, by
        ext i
        fin_cases i <;>
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] <;> omega⟩
    · exact ⟨⟨1, .negative⟩, by
        ext i
        fin_cases i <;>
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] <;> omega⟩
    · exact ⟨⟨1, .positive⟩, by
        ext i
        fin_cases i <;>
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] <;> omega⟩

/-- Coordinate test for the origin macroblock of the three-dimensional
macrogrid.  Used only to discharge the origin-pinned branch of clean mapping
by inspecting a single coordinate. -/
theorem eq_origin_iff (b : Geometry.Position 3) :
    b = Geometry.Position.origin ↔ b 0 = 0 ∧ b 1 = 0 ∧ b 2 = 0 := by
  constructor
  · rintro rfl
    exact ⟨rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2⟩
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2

/-- **Derived z-confinement.**  In a clean three-dimensional simulator read
through the canonical plane, every occupied macroblock sits at macro-height
`-1`, `0` or `1`.

This is the exact replacement for the forbidden flatness assumption.  The
origin-pinned exceptional branch of `MapsCleanlyTo` is discharged first (the
origin block has height `0`); otherwise the block is one simulator face from
the height-`0` image of a represented cell, and
`Blocks.plane2In3_not_withinOneFace_of_remote_height`
(`Tile/Blocks/Clean.lean:634`) rejects every other height outright — even when
the horizontal projection happens to land on represented support. -/
theorem occupiedBlock_height_bounds_of_mapsCleanly
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    -1 ≤ b 2 ∧ b 2 ≤ 1 := by
  by_cases horigin : b = Geometry.Position.origin
  · subst horigin
    simp
  · by_contra hbad
    obtain ⟨q, hq, hnear⟩ :=
      hclean.nearRepresented_of_occupiedBlock horigin hoccupied
    exact Blocks.plane2In3_not_withinOneFace_of_remote_height b q
      ⟨by omega, by omega, by omega⟩ hnear

/-- **No diagonal fuzz.**  The horizontal projection of an occupied macroblock
at nonzero macro-height is a represented target cell.

Geometrically: the block is the `+z` or `-z` shadow of the target cell it sits
over.  Note the conclusion is membership in `target.support`, strictly stronger
than the `WithinOneFace` fuzz allowance enjoyed by blocks on the plane. -/
theorem project_mem_support_of_occupiedBlock_offSlice
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hoff : b 2 ≠ 0)
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    Blocks.SliceEmbedding.plane2In3.project b ∈ target.support := by
  -- A block at nonzero height cannot be the origin block, so the exceptional
  -- origin-pinned branch of clean mapping is unavailable.
  have hnonorigin : b ≠ Geometry.Position.origin := by
    intro heq
    exact hoff (((eq_origin_iff b).mp heq).2.2)
  obtain ⟨q, hq, hnear⟩ :=
    hclean.nearRepresented_of_occupiedBlock hnonorigin hoccupied
  have hoffSlice : ¬Blocks.SliceEmbedding.plane2In3.OnSlice b := by
    rw [Blocks.SliceEmbedding.plane2In3_onSlice_iff]
    exact hoff
  -- The single face step is spent on the vertical displacement, so the
  -- horizontal coordinates of the block and of its represented witness agree.
  obtain ⟨hx, hy, -⟩ :=
    Blocks.plane2In3_withinOneFace_offSlice b q hnear hoffSlice
  have hproject : Blocks.SliceEmbedding.plane2In3.project b = q := by
    ext i
    fin_cases i
    · simpa using hx
    · simpa using hy
  rw [hproject]
  exact hq

/-- Explicit coordinate form of the shadow rule: an occupied off-plane block is
one unit above or below a represented cell with the *same* horizontal
coordinates.  Later modules use this to turn a claim about a `z = ±1` block
into a claim about a target cell. -/
theorem occupiedBlock_offSlice_coords
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hoff : b 2 ≠ 0)
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    ∃ q, q ∈ target.support ∧ b 0 = q 0 ∧ b 1 = q 1 ∧ (b 2 = -1 ∨ b 2 = 1) := by
  refine ⟨Blocks.SliceEmbedding.plane2In3.project b,
    project_mem_support_of_occupiedBlock_offSlice hclean hoff hoccupied,
    by simp, by simp, ?_⟩
  obtain ⟨hlower, hupper⟩ :=
    occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
  omega

/-- **Structure of a clean three-dimensional macroblock support.**  The whole
content of clean mapping through `plane2In3`, packaged as a trichotomy on the macro
-height, and the statement that later modules should quote when they need
to know "what can possibly be here".

* the exceptional origin block of Definition 2.1(3); or
* an on-plane block, whose projection is within one *target* face of
  represented support (the ordinary planar fuzz allowance); or
* an off-plane shadow at height exactly `±1`, whose projection is represented.

No fourth case exists: heights `|z| ≥ 2` are eliminated by §2 and diagonal
off-plane fuzz is eliminated by the shadow rule above. -/
theorem occupiedBlock_trichotomy_of_mapsCleanly
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3}
    (hoccupied : Blocks.OccupiedBlock scale simulator b) :
    b = Geometry.Position.origin ∨
      (b 2 = 0 ∧ ∃ q, q ∈ target.support ∧
        Blocks.WithinOneFace (Blocks.SliceEmbedding.plane2In3.project b) q) ∨
      ((b 2 = -1 ∨ b 2 = 1) ∧
        Blocks.SliceEmbedding.plane2In3.project b ∈ target.support) := by
  by_cases horigin : b = Geometry.Position.origin
  · exact Or.inl horigin
  by_cases hz : b 2 = 0
  · -- On the plane the block *is* the embedded image of its projection, so the
    -- clean witness transports back through the metric-reflection property.
    refine Or.inr (Or.inl ⟨hz, ?_⟩)
    obtain ⟨q, hq, hnear⟩ :=
      hclean.nearRepresented_of_occupiedBlock horigin hoccupied
    have hslice : Blocks.SliceEmbedding.plane2In3.embed
        (Blocks.SliceEmbedding.plane2In3.project b) = b :=
      (Blocks.SliceEmbedding.plane2In3_onSlice_iff b).mpr hz
    rw [← hslice] at hnear
    exact ⟨q, hq, plane2In3_reflectsFaceNeighborhood _ _ hnear⟩
  · refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · obtain ⟨hlower, hupper⟩ :=
        occupiedBlock_height_bounds_of_mapsCleanly hclean hoccupied
      omega
    · exact project_mem_support_of_occupiedBlock_offSlice hclean hz hoccupied

/-- The projection of the origin macroblock is the origin macroblock.  A
bookkeeping lemma for transporting the origin exception of Definition 2.1(3)
between the two grids. -/
@[simp]
theorem project_origin :
    Blocks.SliceEmbedding.plane2In3.project
        (Geometry.Position.origin : Geometry.Position 3) =
      (Geometry.Position.origin : Geometry.Position 2) := by
  ext i
  fin_cases i <;> simp

/-- **The 3D clean-fuzz eliminator.**  A non-origin simulator macroblock whose
horizontal projection is farther than one *target* face from every represented
cell is empty, whatever its macro-height.

This is the drawing-free replacement for every "the shaded block must be
empty" step of the page-20 argument, and it is stated so that the caller
supplies only planar geometry. -/
theorem not_occupiedBlock_of_forall_project_not_withinOneFace
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {b : Geometry.Position 3} (hnonorigin : b ≠ Geometry.Position.origin)
    (hfar : ∀ q, q ∈ target.support →
      ¬Blocks.WithinOneFace (Blocks.SliceEmbedding.plane2In3.project b) q) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  intro hoccupied
  rcases occupiedBlock_trichotomy_of_mapsCleanly hclean hoccupied with
    horigin | ⟨-, q, hq, hnear⟩ | ⟨-, hmem⟩
  · exact hnonorigin horigin
  · exact hfar q hq hnear
  · exact hfar _ hmem (Blocks.WithinOneFace.refl _)

/-- **Whole-column emptiness.**  If a planar macroblock address is far from all
represented support, then *every* simulator macroblock over that address is
empty — the decoded `z = 0` block and both of its `z = ±1` shadows alike.

This is the form the Figure-7 replay endpoint needs.  A theorem forbidding only
the embedded `z = 0` block is insufficient in three dimensions: the shadows are
legal clean fuzz whenever the underlying target cell is represented, and a
replay endpoint may sit in one of them. -/
theorem not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace
    {scale : ℕ+} {SimulatorTile TargetTile : Type*}
    {simulator : Configuration (Geometry.Position 3) SimulatorTile}
    {target : Configuration (Geometry.Position 2) TargetTile}
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator target)
    {c : Geometry.Position 2} (hnonorigin : c ≠ Geometry.Position.origin)
    (hfar : ∀ q, q ∈ target.support → ¬Blocks.WithinOneFace c q)
    {b : Geometry.Position 3}
    (hproject : Blocks.SliceEmbedding.plane2In3.project b = c) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  refine not_occupiedBlock_of_forall_project_not_withinOneFace hclean ?_ ?_
  · intro heq
    apply hnonorigin
    rw [← hproject, heq, project_origin]
  · rw [hproject]
    exact hfar

end ThreeD

end Negative

end Tile


