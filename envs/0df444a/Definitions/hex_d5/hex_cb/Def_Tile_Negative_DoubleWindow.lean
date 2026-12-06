-- Prove2me | Definitions.hex_d5.hex_cb.Def_Tile_Negative_DoubleWindow
-- name    : Tile_Negative_DoubleWindow
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:35:50.260183+00:00
-- url     : https://prove2.me/theorems/d5cb56c9-7860-4b81-b42e-a4164478887b
-- title:
--   Tile.Negative.DoubleWindow
-- statement:
--   Constructive double-window certificates.
--
--   Definition layer of module `Tile.Negative.DoubleWindow` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/DoubleWindow.lean

import Definitions.hex_d0.hex_20.Def_Tile_Negative_FlatMovie
import Definitions.hex_ac.hex_be.Def_Tile_Negative_Critical
import Definitions.hex_d9.hex_c5.Def_Tile_Negative_Elimination
import Definitions.hex_ab.hex_8b.Def_Tile_Geometry_Separator
import Definitions.hex_15.hex_2d.Def_Tile_Movies_Splice
import Mathlib.Tactic.FinCases

namespace Tile

namespace Negative

open Witness.T18

/-- A finite support lies far enough west of a vertical coordinate that the
support cells and all of their grid neighbors remain strictly west. -/
def SupportWestWithNeighborMargin (support : Set (Geometry.Position 2))
    (xCut : ℤ) : Prop :=
  ∀ ⦃p⦄, p ∈ support → p 0 + 1 < xCut

theorem SupportWestWithNeighborMargin.mono
    {support : Set (Geometry.Position 2)} {first second : ℤ}
    (hmargin : SupportWestWithNeighborMargin support first)
    (hcuts : first ≤ second) :
    SupportWestWithNeighborMargin support second := by
  intro p hp
  exact (hmargin hp).trans_le hcuts

/-- A grid neighbor can advance by at most one physical x-coordinate. -/
theorem face_neighbor_x_le_add_one (face : Geometry.Face 2) :
    face.neighbor 0 ≤ face.cell 0 + 1 := by
  rcases face with ⟨cell, ⟨axis, sign⟩⟩
  fin_cases axis <;> cases sign <;>
    simp [Geometry.Face.neighbor, Geometry.Direction.step,
      Geometry.AxisSign.coefficient, Geometry.Position.translate] <;> omega

/-- A whole-support one-cell west margin rules out seed-owned boundary bonds
for any window known to be false strictly west of the cut. -/
theorem seedBondClear_of_supportWestWithNeighborMargin
    {Label : Type*} [DecidableEq Label] (S : ATAM.System 2 Label)
    (final : S.State) (window : Geometry.Window 2) (xCut : ℤ)
    (hmargin : SupportWestWithNeighborMargin S.seed.support xCut)
    (hfalse : ∀ ⦃p⦄, p 0 < xCut → window p = false) :
    Movies.SeedBondClear S final window := by
  intro face hboundary _hpositive
  by_contra hseed
  have hsupport : face.cell ∈ S.seed.support := by
    change S.seed face.cell ≠ none
    exact hseed
  have hcellMargin := hmargin hsupport
  have hcellX : face.cell 0 < xCut := by omega
  have hneighborX : face.neighbor 0 < xCut :=
    (face_neighbor_x_le_add_one face).trans_lt hcellMargin
  exact hboundary ((hfalse hcellX).trans (hfalse hneighborX).symm)

/-- Relative southeast quadrant.  Its boundary is a downward vertical ray
and a rightward horizontal ray, meeting at `(xCut,yCut)`. -/
def southeastBase (xCut yCut : ℤ)
    (p : Geometry.Position 2) : Bool :=
  decide (xCut ≤ p 0) && decide (p 1 < yCut)

/-- A scale-aligned horizontal translation moves the corner cut by the same
macroblock displacement. -/
theorem southeastBase_translate_scale (scale : ℕ+) (cut delta : ℤ)
    (p : Geometry.Position 2) :
    southeastBase (Blocks.scaleInt scale * cut) 0 p =
      southeastBase (Blocks.scaleInt scale * (cut + delta)) 0
        (Geometry.Position.translate
          (Blocks.scaleVector scale (point delta 0)) p) := by
  have hx : Blocks.scaleInt scale * cut ≤ p 0 ↔
      Blocks.scaleInt scale * (cut + delta) ≤
        Blocks.scaleInt scale * delta + p 0 := by
    rw [mul_add]
    constructor <;> intro h <;> omega
  simp [southeastBase, Blocks.scaleVector, Geometry.Position.translate, hx]
  rfl

/-- Oriented face on the vertical ray of a southeast quadrant. -/
def OnSoutheastVerticalRay (xCut yCut : ℤ)
    (face : Geometry.Face 2) : Prop :=
  face.cell 1 < yCut ∧
    ((face.direction.axis = 0 ∧
        face.direction.sign = .positive ∧ face.cell 0 = xCut - 1) ∨
      (face.direction.axis = 0 ∧
        face.direction.sign = .negative ∧ face.cell 0 = xCut))

/-- Oriented face on the horizontal ray of a southeast quadrant. -/
def OnSoutheastHorizontalRay (xCut yCut : ℤ)
    (face : Geometry.Face 2) : Prop :=
  xCut ≤ face.cell 0 ∧
    ((face.direction.axis = 1 ∧
        face.direction.sign = .positive ∧ face.cell 1 = yCut - 1) ∨
      (face.direction.axis = 1 ∧
        face.direction.sign = .negative ∧ face.cell 1 = yCut))

theorem bool_and_right_ne {first second common : Bool}
    (h : (first && common) ≠ (second && common)) :
    common = true ∧ first ≠ second := by
  cases first <;> cases second <;> cases common <;> simp_all

theorem bool_and_left_ne {common first second : Bool}
    (h : (common && first) ≠ (common && second)) :
    common = true ∧ first ≠ second := by
  cases common <;> cases first <;> cases second <;> simp_all

/-- Complete classification of the infinite, unpatched corner boundary. -/
theorem southeastBase_ne_neighbor
    (xCut yCut : ℤ) (face : Geometry.Face 2)
    (hcross : southeastBase xCut yCut face.cell ≠
      southeastBase xCut yCut face.neighbor) :
    OnSoutheastVerticalRay xCut yCut face ∨
      OnSoutheastHorizontalRay xCut yCut face := by
  rcases face with ⟨cell, ⟨axis, sign⟩⟩
  fin_cases axis
  · cases sign
    · simp [southeastBase, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_right_ne hcross
      have hy : cell 1 < yCut := of_decide_eq_true hparts.1
      have hx : cell 0 = xCut := by
        by_cases hcurrent : xCut ≤ cell 0 <;>
          by_cases hnext : 1 + xCut ≤ cell 0
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inl ⟨hy, Or.inr ⟨rfl, rfl, hx⟩⟩
    · simp [southeastBase, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_right_ne hcross
      have hy : cell 1 < yCut := of_decide_eq_true hparts.1
      have hx : cell 0 = xCut - 1 := by
        by_cases hcurrent : xCut ≤ cell 0 <;>
          by_cases hnext : xCut ≤ 1 + cell 0
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inl ⟨hy, Or.inl ⟨rfl, rfl, hx⟩⟩
  · cases sign
    · simp [southeastBase, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_left_ne hcross
      have hx : xCut ≤ cell 0 := of_decide_eq_true hparts.1
      have hy : cell 1 = yCut := by
        by_cases hcurrent : cell 1 < yCut <;>
          by_cases hnext : cell 1 < 1 + yCut
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inr ⟨hx, Or.inr ⟨rfl, rfl, hy⟩⟩
    · simp [southeastBase, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_left_ne hcross
      have hx : xCut ≤ cell 0 := of_decide_eq_true hparts.1
      have hy : cell 1 = yCut - 1 := by
        by_cases hcurrent : cell 1 < yCut <;>
          by_cases hnext : 1 + cell 1 < yCut
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inr ⟨hx, Or.inl ⟨rfl, rfl, hy⟩⟩

/-- The two physical macroblocks used by the strengthened critical event. -/
def criticalBoxCells (scale : ℕ+) (column : ℤ) :
    Finset (Geometry.Position 2) :=
  Blocks.physicalCells scale
    {point (column - 1) 0, point column 0}

@[simp]
theorem mem_criticalBoxCells_iff (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 2) :
    p ∈ criticalBoxCells scale column ↔ InCriticalBox scale column p := by
  simp only [criticalBoxCells, Blocks.mem_physicalCells_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq, hp⟩
    rw [Blocks.mem_cells_iff] at hp
    rcases hq with rfl | rfl
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (hp | hp)
    · exact ⟨point (column - 1) 0, Or.inl rfl,
        (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨point column 0, Or.inr rfl,
        (Blocks.mem_cells_iff scale _ p).mpr hp⟩

/-- Critical boxes separated by at least two macroblock columns have no
physical cell in common. -/
theorem criticalBoxCells_disjoint_sub
    (scale : ℕ+) (column delta : ℤ) (hdelta : 2 ≤ delta) :
    Disjoint (criticalBoxCells scale (column - delta))
      (criticalBoxCells scale column) := by
  rw [Finset.disjoint_left]
  intro p hleft hright
  rw [mem_criticalBoxCells_iff] at hleft hright
  rcases hleft with hleft | hleft <;>
    rcases hright with hright | hright
  all_goals rw [hleft] at hright
  all_goals simp only [point_eq_point] at hright
  all_goals omega

/-- Exact covariance of a two-column critical box under a scale-aligned
horizontal translation. -/
theorem inCriticalBox_translate_scale_iff
    (scale : ℕ+) (column delta : ℤ) (p : Geometry.Position 2) :
    InCriticalBox scale (column + delta)
        (Geometry.Position.translate
          (Blocks.scaleVector scale (point delta 0)) p) ↔
      InCriticalBox scale column p := by
  rw [InCriticalBox, Blocks.blockIndex_translate_scale]
  constructor
  · rintro (hwest | heast)
    · left
      apply Geometry.Position.translate_injective (point delta 0)
      rw [hwest]
      simp
      omega
    · right
      apply Geometry.Position.translate_injective (point delta 0)
      rw [heast]
      simp
      omega
  · rintro (hwest | heast)
    · left
      rw [hwest]
      simp
      omega
    · right
      rw [heast]
      simp
      omega

/-- Every cell in a two-column critical box lies physically at or east of
the origin of its west macroblock column. -/
theorem physical_x_lower_of_inCriticalBox
    (scale : ℕ+) (column : ℤ) {p : Geometry.Position 2}
    (hp : InCriticalBox scale column p) :
    Blocks.scaleInt scale * (column - 1) ≤ p 0 := by
  rcases hp with hwest | heast
  · exact (Blocks.coordinate_bounds_of_blockIndex_eq scale p 0
      (column - 1) (congrFun hwest 0)).1
  · have hright := (Blocks.coordinate_bounds_of_blockIndex_eq scale p 0
      column (congrFun heast 0)).1
    have hcolumn : column - 1 ≤ column := by omega
    exact (Int.mul_le_mul_of_nonneg_left hcolumn
      (Blocks.scaleInt_pos scale).le).trans hright

/-- Desired side pattern on the two-box orbit used by the first window.  The
critical box receives `color`; the west dummy box receives the same pattern
translated from the critical box. -/
def twoBoxDesired (scale : ℕ+) (column delta : ℤ)
    (color : Geometry.Position 2 → Bool) (p : Geometry.Position 2) : Bool :=
  if p ∈ criticalBoxCells scale column then color p
  else color (Geometry.Position.translate
    (Blocks.scaleVector scale (point delta 0)) p)

/-- Exact Figure-5 first-window descriptor: a southeast corner patched at
`P-c` and `P`.  Translating it by `c` yields patches at `P` and `P+c`; no
fourth patch is introduced. -/
def figure4WindowDescriptor (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 2 → Bool) :
    Geometry.Window.FiniteOverride 2 :=
  Geometry.Window.FiniteOverride.ofRelativePatch
    (southeastBase (Blocks.scaleInt scale * cut) 0) 0
    (criticalBoxCells scale (column - delta) ∪
      criticalBoxCells scale column)
    (twoBoxDesired scale column delta color)

@[simp]
theorem figure4WindowDescriptor_at_criticalBox
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 2 → Bool) {p : Geometry.Position 2}
    (hp : InCriticalBox scale column p) :
    (figure4WindowDescriptor scale cut column delta color).toWindow p =
      color p := by
  have hpCells : p ∈ criticalBoxCells scale column :=
    (mem_criticalBoxCells_iff scale column p).mpr hp
  have hpRegion : p - 0 ∈
      criticalBoxCells scale (column - delta) ∪
        criticalBoxCells scale column := by
    simpa only [sub_zero] using Finset.mem_union_right _ hpCells
  unfold figure4WindowDescriptor
  rw [Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_mem
    _ _ _ _ hpRegion]
  simp [twoBoxDesired, hpCells]

@[simp]
theorem figure4WindowDescriptor_at_westBox
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 2 → Bool) (hdelta : 2 ≤ delta)
    {p : Geometry.Position 2}
    (hp : InCriticalBox scale (column - delta) p) :
    (figure4WindowDescriptor scale cut column delta color).toWindow p =
      color (Geometry.Position.translate
        (Blocks.scaleVector scale (point delta 0)) p) := by
  have hpWest : p ∈ criticalBoxCells scale (column - delta) :=
    (mem_criticalBoxCells_iff scale (column - delta) p).mpr hp
  have hpNotCritical : p ∉ criticalBoxCells scale column := by
    exact Finset.disjoint_left.mp
      (criticalBoxCells_disjoint_sub scale column delta hdelta) hpWest
  have hpRegion : p - 0 ∈
      criticalBoxCells scale (column - delta) ∪
        criticalBoxCells scale column := by
    simpa only [sub_zero] using Finset.mem_union_left _ hpWest
  unfold figure4WindowDescriptor
  rw [Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_mem
    _ _ _ _ hpRegion]
  simp [twoBoxDesired, hpNotCritical]

/-- Euclidean block lookup immediately west of a scale-aligned cut. -/
theorem scaleMul_sub_one_ediv (scale : ℕ+) (cut : ℤ) :
    Int.ediv (Blocks.scaleInt scale * cut - 1) (Blocks.scaleInt scale) =
      cut - 1 := by
  have hnonnegative : 0 ≤ Blocks.scaleInt scale - 1 := by
    have := Blocks.scaleInt_pos scale
    omega
  have hlt : Blocks.scaleInt scale - 1 < Blocks.scaleInt scale := by omega
  have hzero : Int.ediv (Blocks.scaleInt scale - 1)
      (Blocks.scaleInt scale) = 0 :=
    Int.ediv_eq_zero_of_lt hnonnegative hlt
  calc
    Int.ediv (Blocks.scaleInt scale * cut - 1) (Blocks.scaleInt scale) =
        Int.ediv ((Blocks.scaleInt scale - 1) +
          Blocks.scaleInt scale * (cut - 1)) (Blocks.scaleInt scale) := by
      congr 1
      ring
    _ = Int.ediv (Blocks.scaleInt scale - 1) (Blocks.scaleInt scale) +
        (cut - 1) :=
      Int.add_mul_ediv_left _ _ (Blocks.scaleInt_ne_zero scale)
    _ = cut - 1 := by rw [hzero]; omega

/-- A positive face bond occupies the macroblock of its owner endpoint. -/
theorem occupiedBlock_cell_of_positiveBond
    {PortState : Type*} (scale : ℕ+)
    {law : Model.InteractionLaw PortState}
    {assembly : ATAM.RawAssembly 2 PortState} {face : Geometry.Face 2}
    (hpositive : ATAM.PositiveBond law assembly face) :
    Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale face.cell) := by
  rcases ATAM.exists_cell_tile_of_positiveBond hpositive with ⟨tile, htile⟩
  apply (Blocks.occupiedBlock_iff_exists_physical assembly _).mpr
  refine ⟨face.cell, (Blocks.mem_cells_iff scale _ _).mpr rfl, ?_⟩
  simp [Configuration.support, htile]

/-- A positive face bond also occupies the macroblock of its far endpoint. -/
theorem occupiedBlock_neighbor_of_positiveBond
    {PortState : Type*} (scale : ℕ+)
    {law : Model.InteractionLaw PortState}
    {assembly : ATAM.RawAssembly 2 PortState} {face : Geometry.Face 2}
    (hpositive : ATAM.PositiveBond law assembly face) :
    Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale face.neighbor) := by
  rcases ATAM.exists_neighbor_tile_of_positiveBond hpositive with
    ⟨tile, htile⟩
  apply (Blocks.occupiedBlock_iff_exists_physical assembly _).mpr
  refine ⟨face.neighbor, (Blocks.mem_cells_iff scale _ _).mpr rfl, ?_⟩
  simp [Configuration.support, htile]

/-- Every stored flip lies in one of the two declared critical-box copies. -/
theorem figure4WindowDescriptor_override_boxes
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 2 → Bool) {p : Geometry.Position 2}
    (hoverride :
      (figure4WindowDescriptor scale cut column delta color).IsOverride p) :
    InCriticalBox scale (column - delta) p ∨
      InCriticalBox scale column p := by
  have hregion :=
    (Geometry.Window.FiniteOverride.ofRelativePatch_isOverride_iff
      (southeastBase (Blocks.scaleInt scale * cut) 0) 0
      (criticalBoxCells scale (column - delta) ∪
        criticalBoxCells scale column)
      (twoBoxDesired scale column delta color) p).mp (by
        simpa [figure4WindowDescriptor] using hoverride)
  have hmembership : p ∈ criticalBoxCells scale (column - delta) ∪
      criticalBoxCells scale column := by
    simpa only [sub_zero] using hregion.1
  rcases Finset.mem_union.mp hmembership with hwest | heast
  · exact Or.inl ((mem_criticalBoxCells_iff scale _ p).mp hwest)
  · exact Or.inr ((mem_criticalBoxCells_iff scale _ p).mp heast)

/-- Every patch box occupies macroblock row zero.  At any other block row the
finite descriptor is exactly its southeast-corner base. -/
theorem figure4WindowDescriptor_eq_base_of_blockY_ne_zero
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 2 → Bool) {p : Geometry.Position 2}
    (hy : Blocks.blockIndex scale p 1 ≠ 0) :
    (figure4WindowDescriptor scale cut column delta color).toWindow p =
      southeastBase (Blocks.scaleInt scale * cut) 0 p := by
  have hnotBox (boxColumn : ℤ) :
      p ∉ criticalBoxCells scale boxColumn := by
    intro hp
    have hpBox := (mem_criticalBoxCells_iff scale boxColumn p).mp hp
    rcases hpBox with hwest | heast
    · apply hy
      have hcoordinate := congrFun hwest 1
      simpa using hcoordinate
    · apply hy
      have hcoordinate := congrFun heast 1
      simpa using hcoordinate
  unfold figure4WindowDescriptor
  have hnotRegion : p - 0 ∉
      criticalBoxCells scale (column - delta) ∪
        criticalBoxCells scale column := by
    simpa only [sub_zero, Finset.mem_union, not_or] using
      And.intro (hnotBox (column - delta)) (hnotBox column)
  simpa only [sub_zero] using
    Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_not_mem
      (southeastBase (Blocks.scaleInt scale * cut) 0) 0
      (criticalBoxCells scale (column - delta) ∪
        criticalBoxCells scale column)
      (twoBoxDesired scale column delta color) hnotRegion

/-- All source facts needed by the 2D Figure-5 boundary ledger.  Each field is
semantic or arithmetic; the visual empty regions and separator are derived
below. -/
structure Figure4PrefixGeometry {PortState : Type*}
    (scale : ℕ+) (repeats : ℕ) (cut delta : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly 2 PortState) (shape : Shape) : Prop where
  preFlagpole : shape.PreFlagpole repeats
  clean : Blocks.MapsCleanlyTo scale
    (Blocks.SliceEmbedding.sameDimension 2) assembly (shapeAssembly shape)
  notCritical : ¬CriticalEvent scale ((repeats : ℤ) + 1) law assembly
  cut_west : 3 ≤ cut
  cut_east : cut + delta ≤ (repeats : ℤ) - 2
  gap : 3 ≤ delta

namespace Figure4PrefixGeometry

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 2 PortState} {shape : Shape}

/-- The critical-box component separator is derived from minimality; it is not
an extra geometric assumption. -/
noncomputable def separator
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    BoxSeparator scale ((repeats : ℤ) + 1) law assembly :=
  Classical.choice (exists_boxSeparator_of_not_boxPortCritical scale
    ((repeats : ℤ) + 1) law assembly
    (fun hcritical => context.notCritical (Or.inl hcritical)))

/-- E1, recovered uniformly from the exact target envelope. -/
theorem interiorMoat_empty
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {x y : ℤ} (hwest : 2 ≤ x) (heast : x ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ y) (htop : y ≤ 1) :
    ¬Blocks.OccupiedBlock scale assembly (point x y) :=
  figure4InteriorMoat_empty context.preFlagpole context.clean
    hwest heast hbottom htop

/-- E4: the prospective flagpole block is empty before the first critical
event. -/
theorem flagpole_empty
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    ¬Blocks.OccupiedBlock scale assembly
      (point ((repeats : ℤ) + 2) 0) := by
  intro hoccupied
  exact context.notCritical (Or.inr hoccupied)

/-- E6: all blocks at least two columns east of the critical column are
clean-forbidden. -/
theorem farEast_empty
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {x y : ℤ} (heast : (repeats : ℤ) + 3 ≤ x) :
    ¬Blocks.OccupiedBlock scale assembly (point x y) :=
  figure4FarEast_empty context.preFlagpole context.clean heast

/-- Southern half of E7 in the sampled positive-x range. -/
theorem farSouth_empty
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {x y : ℤ} (hx : x ≠ 0) (hsouth : y ≤ -5) :
    ¬Blocks.OccupiedBlock scale assembly (point x y) :=
  figure4FarSouth_empty context.preFlagpole context.clean hx hsouth

theorem cut_le_repeats_sub_two
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    cut ≤ (repeats : ℤ) - 2 := by
  have := context.cut_east
  have := context.gap
  omega

/-- The west copy of the critical box is only a patch template.  Both of its
macroblock columns lie in the proved empty moat. -/
theorem westDummyBox_empty
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hp : InCriticalBox scale ((repeats : ℤ) + 1 - delta) p) :
    ¬Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale p) := by
  have hcutWest := context.cut_west
  have hcutEast := context.cut_east
  have hgap := context.gap
  rcases hp with hwest | heast
  · rw [hwest]
    apply context.interiorMoat_empty <;> omega
  · rw [heast]
    apply context.interiorMoat_empty <;> omega

/-- The east copy introduced by translating the first descriptor is empty by
the far-east envelope. -/
theorem eastDummyBox_empty
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hp : InCriticalBox scale ((repeats : ℤ) + 1 + delta) p) :
    ¬Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale p) := by
  have hgap := context.gap
  rcases hp with hwest | heast
  · rw [hwest]
    apply context.farEast_empty
    omega
  · rw [heast]
    apply context.farEast_empty
    omega

/-- An occupied endpoint stored by the first descriptor belongs to the real
critical box, not to its empty west template. -/
theorem criticalBox_of_firstOverride_of_occupied
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hoverride : (figure4WindowDescriptor scale cut
      ((repeats : ℤ) + 1) delta context.separator.color).IsOverride p)
    (hoccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale p)) :
    InCriticalBox scale ((repeats : ℤ) + 1) p := by
  have hregion :=
    (Geometry.Window.FiniteOverride.ofRelativePatch_isOverride_iff
      (southeastBase (Blocks.scaleInt scale * cut) 0) 0
      (criticalBoxCells scale (((repeats : ℤ) + 1) - delta) ∪
        criticalBoxCells scale ((repeats : ℤ) + 1))
      (twoBoxDesired scale ((repeats : ℤ) + 1) delta
        context.separator.color) p).mp (by
          simpa [figure4WindowDescriptor] using hoverride)
  have hmembership :
      p ∈ criticalBoxCells scale (((repeats : ℤ) + 1) - delta) ∪
        criticalBoxCells scale ((repeats : ℤ) + 1) := by
    simpa only [sub_zero] using hregion.1
  rcases Finset.mem_union.mp hmembership with hwest | hcritical
  · have hwestBox : InCriticalBox scale
        ((repeats : ℤ) + 1 - delta) p :=
      (mem_criticalBoxCells_iff scale _ p).mp hwest
    exact (context.westDummyBox_empty hwestBox hoccupied).elim
  · exact (mem_criticalBoxCells_iff scale _ p).mp hcritical

/-- Once one endpoint lies in the two-column critical box, a positive-bond
neighbor is either still in the box or crosses its north/south boundary.
The two horizontal escape cases are eliminated by the moat and flagpole
facts, not by a planar drawing. -/
inductive BoxNeighborKind (scale : ℕ+) (column : ℤ)
    (inside outside : Geometry.Position 2) : Prop where
  | internal : InCriticalBox scale column outside →
      BoxNeighborKind scale column inside outside
  | north : Blocks.blockIndex scale outside =
      Geometry.Position.translate (point 0 1)
        (Blocks.blockIndex scale inside) →
      BoxNeighborKind scale column inside outside
  | south : Blocks.blockIndex scale outside =
      Geometry.Position.translate (point 0 (-1))
        (Blocks.blockIndex scale inside) →
      BoxNeighborKind scale column inside outside

theorem classify_criticalBox_neighbor
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {inside outside : Geometry.Position 2}
    (hinside : InCriticalBox scale ((repeats : ℤ) + 1) inside)
    (hbonded : ATAM.Bonded law assembly inside outside)
    (houtsideOccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale outside)) :
    BoxNeighborKind scale ((repeats : ℤ) + 1) inside outside := by
  have hcutWest := context.cut_west
  have hcutEast := context.cut_east
  have hgap := context.gap
  rcases Blocks.blockIndex_eq_or_adjacent_of_adjacent scale
      hbonded.adjacent with hsame | hadjacent
  · exact .internal <| by
      rcases hinside with hwest | heast
      · exact Or.inl (hsame.symm.trans hwest)
      · exact Or.inr (hsame.symm.trans heast)
  · rcases hadjacent with ⟨⟨axis, sign⟩, hstep⟩
    rcases hinside with hwest | heast
    · rw [hwest] at hstep
      fin_cases axis <;> cases sign
      · have houtside : Blocks.blockIndex scale outside =
            point ((repeats : ℤ) - 1) 0 := by
          ext i
          fin_cases i
          · have hi := congrFun hstep 0
            simp [Geometry.Position.translate, Geometry.Direction.step,
              Geometry.AxisSign.coefficient] at hi ⊢
            omega
          · have hi := congrFun hstep 1
            simp [Geometry.Position.translate, Geometry.Direction.step,
              Geometry.AxisSign.coefficient] at hi ⊢
            omega
        rw [houtside] at houtsideOccupied
        exact (context.interiorMoat_empty (by omega) (by omega)
          (by omega) (by omega) houtsideOccupied).elim
      · apply BoxNeighborKind.internal
        right
        ext i
        fin_cases i
        · have hi := congrFun hstep 0
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
        · have hi := congrFun hstep 1
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
      · apply BoxNeighborKind.south
        rw [hwest]
        ext i
        fin_cases i
        · have hi := congrFun hstep 0
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
        · have hi := congrFun hstep 1
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
      · apply BoxNeighborKind.north
        rw [hwest]
        ext i
        fin_cases i
        · have hi := congrFun hstep 0
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
        · have hi := congrFun hstep 1
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
    · rw [heast] at hstep
      fin_cases axis <;> cases sign
      · apply BoxNeighborKind.internal
        left
        ext i
        fin_cases i
        · have hi := congrFun hstep 0
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
        · have hi := congrFun hstep 1
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
      · have houtside : Blocks.blockIndex scale outside =
            point ((repeats : ℤ) + 2) 0 := by
          ext i
          fin_cases i
          · have hi := congrFun hstep 0
            simp [Geometry.Position.translate, Geometry.Direction.step,
              Geometry.AxisSign.coefficient] at hi ⊢
            omega
          · have hi := congrFun hstep 1
            simp [Geometry.Position.translate, Geometry.Direction.step,
              Geometry.AxisSign.coefficient] at hi ⊢
            omega
        rw [houtside] at houtsideOccupied
        exact (context.flagpole_empty houtsideOccupied).elim
      · apply BoxNeighborKind.south
        rw [heast]
        ext i
        fin_cases i
        · have hi := congrFun hstep 0
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
        · have hi := congrFun hstep 1
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
      · apply BoxNeighborKind.north
        rw [heast]
        ext i
        fin_cases i
        · have hi := congrFun hstep 0
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega
        · have hi := congrFun hstep 1
          simp [Geometry.Position.translate, Geometry.Direction.step,
            Geometry.AxisSign.coefficient] at hi ⊢
          omega

/-- The local component coloring agrees with the southeast base at every
possible live exit of the real critical box. -/
theorem window_compatible_from_critical
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (descriptor : Geometry.Window.FiniteOverride 2)
    (hsampleEast : sampleCut ≤ (repeats : ℤ) - 2)
    (hatCritical : ∀ ⦃p⦄,
      InCriticalBox scale ((repeats : ℤ) + 1) p →
        descriptor.toWindow p = context.separator.color p)
    (hoffRow : ∀ ⦃p⦄, Blocks.blockIndex scale p 1 ≠ 0 →
      descriptor.toWindow p =
        southeastBase (Blocks.scaleInt scale * sampleCut) 0 p)
    {inside outside : Geometry.Position 2}
    (hinside : InCriticalBox scale ((repeats : ℤ) + 1) inside)
    (hbonded : ATAM.Bonded law assembly inside outside)
    (houtsideOccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale outside)) :
    descriptor.toWindow inside = descriptor.toWindow outside := by
  rcases classify_criticalBox_neighbor context hinside hbonded
      houtsideOccupied with hinterior | hnorth | hsouth
  · rw [hatCritical hinside, hatCritical hinterior]
    exact context.separator.bond_constant ⟨hinside, hinterior, hbonded⟩
  · have hnorthPort : IsNorthPort scale ((repeats : ℤ) + 1) law
        assembly inside := ⟨hinside, outside, hbonded, hnorth⟩
    have houtsideY : Blocks.blockIndex scale outside 1 = 1 := by
      have hcoordinate := congrFun hnorth 1
      rcases hinside with hwest | heast
      · have hinsideY := congrFun hwest 1
        simp [Geometry.Position.translate] at hcoordinate hinsideY ⊢
        omega
      · have hinsideY := congrFun heast 1
        simp [Geometry.Position.translate] at hcoordinate hinsideY ⊢
        omega
    have hyBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
      outside 1 1 houtsideY
    have hyNonnegative : 0 ≤ outside 1 := by
      have hscale := Blocks.scaleInt_pos scale
      omega
    rw [hatCritical hinside]
    rw [context.separator.north hnorthPort]
    rw [hoffRow (by omega)]
    simp [southeastBase, hyNonnegative]
  · have hsouthPort : IsSouthPort scale ((repeats : ℤ) + 1) law
        assembly inside := ⟨hinside, outside, hbonded, hsouth⟩
    have houtsideY : Blocks.blockIndex scale outside 1 = -1 := by
      have hcoordinate := congrFun hsouth 1
      rcases hinside with hwest | heast
      · have hinsideY := congrFun hwest 1
        simp [Geometry.Position.translate] at hcoordinate hinsideY ⊢
        omega
      · have hinsideY := congrFun heast 1
        simp [Geometry.Position.translate] at hcoordinate hinsideY ⊢
        omega
    have houtsideX :
        Blocks.blockIndex scale outside 0 =
          Blocks.blockIndex scale inside 0 := by
      have hcoordinate := congrFun hsouth 0
      simpa [Geometry.Position.translate] using hcoordinate
    have hxBlockLower : sampleCut ≤ Blocks.blockIndex scale outside 0 := by
      rw [houtsideX]
      rcases hinside with hwest | heast
      · have hinsideX := congrFun hwest 0
        simp at hinsideX ⊢
        have := hsampleEast
        omega
      · have hinsideX := congrFun heast 0
        simp at hinsideX ⊢
        have := hsampleEast
        omega
    have hxBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
      outside 0 (Blocks.blockIndex scale outside 0) rfl
    have hxPhysical : Blocks.scaleInt scale * sampleCut ≤ outside 0 :=
      (Int.mul_le_mul_of_nonneg_left hxBlockLower
        (Blocks.scaleInt_pos scale).le).trans hxBounds.1
    have hyBounds := Blocks.coordinate_bounds_of_blockIndex_eq scale
      outside 1 (-1) houtsideY
    have hyNegative : outside 1 < 0 := by
      simpa using hyBounds.2
    rw [hatCritical hinside]
    rw [context.separator.south hsouthPort]
    rw [hoffRow (by omega)]
    simp [southeastBase, hxPhysical, hyNegative]

theorem vertical_row_bounds_of_block_x
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {face : Geometry.Face 2} (hpositive : ATAM.PositiveBond law assembly face)
    (hy : face.cell 1 < 0) (xBlock : ℤ)
    (hblockX : Blocks.blockIndex scale face.cell 0 = xBlock)
    (hxLower : 2 ≤ xBlock) (hxUpper : xBlock ≤ (repeats : ℤ) - 1) :
    -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
      Blocks.blockIndex scale face.cell 1 ≤ -2 := by
  let row := Blocks.blockIndex scale face.cell 1
  have hrowUpper : row ≤ -1 := by
    change Int.ediv (face.cell 1) (Blocks.scaleInt scale) ≤ -1
    rw [Int.ediv_of_neg_of_pos hy (Blocks.scaleInt_pos scale)]
    have hquotient : 0 ≤
        (-face.cell 1 - 1) / Blocks.scaleInt scale := by
      exact Int.ediv_nonneg (by omega) (Blocks.scaleInt_pos scale).le
    omega
  have hblock : Blocks.blockIndex scale face.cell = point xBlock row := by
    ext i
    fin_cases i
    · exact hblockX
    · rfl
  have hoccupied : Blocks.OccupiedBlock scale assembly (point xBlock row) := by
    rw [← hblock]
    exact occupiedBlock_cell_of_positiveBond scale hpositive
  have hrowLower : -4 ≤ row := by
    by_contra h
    have hfar : row ≤ -5 := by omega
    exact (context.farSouth_empty (by omega) hfar) hoccupied
  have hrowNotMinusOne : row ≠ -1 := by
    intro hrow
    subst row
    exact (context.interiorMoat_empty hxLower hxUpper (by omega) (by omega))
      hoccupied
  exact ⟨hrowLower, by omega⟩

/-- E8 vertical-ray clause: a positive bond below the corner and across the
sampled cut lies in one of the three permitted bottom-arm macroblock rows. -/
theorem vertical_rows_at
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (hsampleWest : 3 ≤ sampleCut)
    (hsampleEast : sampleCut ≤ (repeats : ℤ) - 2)
    (face : Geometry.Face 2) (hpositive : ATAM.PositiveBond law assembly face)
    (hvertical : OnSoutheastVerticalRay
      (Blocks.scaleInt scale * sampleCut) 0 face) :
    -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
      Blocks.blockIndex scale face.cell 1 ≤ -2 := by
  rcases hvertical with ⟨hy, hpositiveDirection | hnegativeDirection⟩
  · rcases hpositiveDirection with ⟨_axis, _sign, hx⟩
    have hblockX : Blocks.blockIndex scale face.cell 0 = sampleCut - 1 := by
      change Int.ediv (face.cell 0) (Blocks.scaleInt scale) = sampleCut - 1
      rw [hx]
      exact scaleMul_sub_one_ediv scale sampleCut
    apply vertical_row_bounds_of_block_x context hpositive hy (sampleCut - 1)
      hblockX
    · have := hsampleWest
      omega
    · have := hsampleEast
      omega
  · rcases hnegativeDirection with ⟨_axis, _sign, hx⟩
    have hblockX : Blocks.blockIndex scale face.cell 0 = sampleCut := by
      change Int.ediv (face.cell 0) (Blocks.scaleInt scale) = sampleCut
      rw [hx]
      exact Int.mul_ediv_cancel_left sampleCut (Blocks.scaleInt_ne_zero scale)
    apply vertical_row_bounds_of_block_x context hpositive hy sampleCut hblockX
    · have := hsampleWest
      omega
    · have := hsampleEast
      omega

/-- First-cut specialization of the uniform vertical-ray eliminator. -/
theorem vertical_rows
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (face : Geometry.Face 2) (hpositive : ATAM.PositiveBond law assembly face)
    (hvertical : OnSoutheastVerticalRay
      (Blocks.scaleInt scale * cut) 0 face) :
    -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
      Blocks.blockIndex scale face.cell 1 ≤ -2 :=
  context.vertical_rows_at cut context.cut_west
    context.cut_le_repeats_sub_two face hpositive hvertical

theorem horizontal_inside_isOverride
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (descriptor : Geometry.Window.FiniteOverride 2)
    (hsampleWest : 3 ≤ sampleCut)
    (hbase : descriptor.base =
      southeastBase (Blocks.scaleInt scale * sampleCut) 0)
    (hcomplement : descriptor.complement = false)
    (hatCritical : ∀ ⦃p⦄,
      InCriticalBox scale ((repeats : ℤ) + 1) p →
        descriptor.toWindow p = context.separator.color p)
    (xBlock : ℤ) (inside outside : Geometry.Position 2)
    (hxLower : sampleCut ≤ xBlock)
    (hinsideBlock : Blocks.blockIndex scale inside = point xBlock 0)
    (houtsideBlock : Blocks.blockIndex scale outside = point xBlock (-1))
    (hinsideY : inside 1 = 0)
    (hbonded : ATAM.Bonded law assembly inside outside)
    (hoccupied : Blocks.OccupiedBlock scale assembly (point xBlock 0)) :
    descriptor.IsOverride inside := by
  by_cases hmoat : xBlock ≤ (repeats : ℤ) - 1
  · have hxWest : 2 ≤ xBlock := by
      have := hsampleWest
      omega
    exact (context.interiorMoat_empty hxWest hmoat (by omega) (by omega)
      hoccupied).elim
  by_cases hwestBox : xBlock = (repeats : ℤ)
  · have hbox : InCriticalBox scale ((repeats : ℤ) + 1) inside := by
      left
      rw [hinsideBlock, hwestBox]
      congr 1
      omega
    have hsouth : IsSouthPort scale ((repeats : ℤ) + 1) law assembly
        inside := by
      refine ⟨hbox, outside, hbonded, ?_⟩
      rw [houtsideBlock, hinsideBlock, hwestBox]
      simp [Geometry.AxisSign.coefficient]
    have hcolor : context.separator.color inside = true :=
      context.separator.south hsouth
    apply descriptor.isOverride_of_toWindow_ne_base hcomplement
    rw [hatCritical hbox, hcolor, congrFun hbase inside]
    simp [southeastBase, hinsideY]
  by_cases heastBox : xBlock = (repeats : ℤ) + 1
  · have hbox : InCriticalBox scale ((repeats : ℤ) + 1) inside := by
      right
      exact hinsideBlock.trans (congrArg (fun x => point x 0) heastBox)
    have hsouth : IsSouthPort scale ((repeats : ℤ) + 1) law assembly
        inside := by
      refine ⟨hbox, outside, hbonded, ?_⟩
      rw [houtsideBlock, hinsideBlock, heastBox]
      simp [Geometry.AxisSign.coefficient]
    have hcolor : context.separator.color inside = true :=
      context.separator.south hsouth
    apply descriptor.isOverride_of_toWindow_ne_base hcomplement
    rw [hatCritical hbox, hcolor, congrFun hbase inside]
    simp [southeastBase, hinsideY]
  by_cases hflagpole : xBlock = (repeats : ℤ) + 2
  · rw [hflagpole] at hoccupied
    exact (context.flagpole_empty hoccupied).elim
  · have hfar : (repeats : ℤ) + 3 ≤ xBlock := by omega
    exact (context.farEast_empty hfar hoccupied).elim

/-- F2 horizontal-ray clause: every positive bond on the rightward midline
touches one of the flips implementing the critical-box separator. -/
theorem horizontal_patched_at
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (sampleCut : ℤ) (descriptor : Geometry.Window.FiniteOverride 2)
    (hsampleWest : 3 ≤ sampleCut)
    (hbase : descriptor.base =
      southeastBase (Blocks.scaleInt scale * sampleCut) 0)
    (hcomplement : descriptor.complement = false)
    (hatCritical : ∀ ⦃p⦄,
      InCriticalBox scale ((repeats : ℤ) + 1) p →
        descriptor.toWindow p = context.separator.color p)
    (face : Geometry.Face 2) (hpositive : ATAM.PositiveBond law assembly face)
    (hhorizontal : OnSoutheastHorizontalRay
      (Blocks.scaleInt scale * sampleCut) 0 face) :
    descriptor.IsOverride face.cell ∨
      descriptor.IsOverride face.neighbor := by
  rcases hhorizontal with ⟨hxPhysical,
    hpositiveDirection | hnegativeDirection⟩
  · rcases hpositiveDirection with ⟨haxis, hsign, hy⟩
    have hdirection : face.direction =
        (⟨1, .positive⟩ : Geometry.Direction 2) :=
      Geometry.Direction.ext haxis hsign
    let xBlock := Blocks.blockIndex scale face.cell 0
    have hxLower : sampleCut ≤ xBlock := by
      change sampleCut ≤ Int.ediv (face.cell 0) (Blocks.scaleInt scale)
      exact (Int.le_ediv_iff_mul_le (Blocks.scaleInt_pos scale)).mpr
        (by simpa [mul_comm] using hxPhysical)
    have hneighborX : face.neighbor 0 = face.cell 0 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate]
    have hneighborY : face.neighbor 1 = 0 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate, Geometry.AxisSign.coefficient, hy]
    have hinsideBlock : Blocks.blockIndex scale face.neighbor =
        point xBlock 0 := by
      ext i
      fin_cases i
      · change Int.ediv (face.neighbor 0) (Blocks.scaleInt scale) = xBlock
        rw [hneighborX]
        rfl
      · change Int.ediv (face.neighbor 1) (Blocks.scaleInt scale) = 0
        rw [hneighborY]
        exact Int.zero_ediv (Blocks.scaleInt scale)
    have houtsideBlock : Blocks.blockIndex scale face.cell =
        point xBlock (-1) := by
      ext i
      fin_cases i
      · rfl
      · change Int.ediv (face.cell 1) (Blocks.scaleInt scale) = -1
        rw [hy]
        simpa using scaleMul_sub_one_ediv scale 0
    have hbonded : ATAM.Bonded law assembly face.neighbor face.cell :=
      (show ATAM.Bonded law assembly face.cell face.neighbor from
        ⟨face, rfl, rfl, hpositive⟩).symm
    right
    apply horizontal_inside_isOverride context sampleCut descriptor hsampleWest
      hbase hcomplement hatCritical xBlock face.neighbor face.cell hxLower
      hinsideBlock houtsideBlock hneighborY hbonded
    rw [← hinsideBlock]
    exact occupiedBlock_neighbor_of_positiveBond scale hpositive
  · rcases hnegativeDirection with ⟨haxis, hsign, hy⟩
    have hdirection : face.direction =
        (⟨1, .negative⟩ : Geometry.Direction 2) :=
      Geometry.Direction.ext haxis hsign
    let xBlock := Blocks.blockIndex scale face.cell 0
    have hxLower : sampleCut ≤ xBlock := by
      change sampleCut ≤ Int.ediv (face.cell 0) (Blocks.scaleInt scale)
      exact (Int.le_ediv_iff_mul_le (Blocks.scaleInt_pos scale)).mpr
        (by simpa [mul_comm] using hxPhysical)
    have hneighborX : face.neighbor 0 = face.cell 0 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate]
    have hneighborY : face.neighbor 1 = -1 := by
      simp [Geometry.Face.neighbor, hdirection, Geometry.Direction.step,
        Geometry.Position.translate, Geometry.AxisSign.coefficient, hy]
    have hinsideBlock : Blocks.blockIndex scale face.cell =
        point xBlock 0 := by
      ext i
      fin_cases i
      · rfl
      · change Int.ediv (face.cell 1) (Blocks.scaleInt scale) = 0
        rw [hy]
        exact Int.zero_ediv (Blocks.scaleInt scale)
    have houtsideBlock : Blocks.blockIndex scale face.neighbor =
        point xBlock (-1) := by
      ext i
      fin_cases i
      · change Int.ediv (face.neighbor 0) (Blocks.scaleInt scale) = xBlock
        rw [hneighborX]
        rfl
      · change Int.ediv (face.neighbor 1) (Blocks.scaleInt scale) = -1
        rw [hneighborY]
        simpa using scaleMul_sub_one_ediv scale 0
    have hbonded : ATAM.Bonded law assembly face.cell face.neighbor :=
      ⟨face, rfl, rfl, hpositive⟩
    left
    apply horizontal_inside_isOverride context sampleCut descriptor hsampleWest
      hbase hcomplement hatCritical xBlock face.cell face.neighbor hxLower
      hinsideBlock houtsideBlock hy hbonded
    rw [← hinsideBlock]
    exact occupiedBlock_cell_of_positiveBond scale hpositive

/-- The exact first Figure-5 descriptor selected by the derived critical-box
separator. -/
noncomputable def firstDescriptor
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    Geometry.Window.FiniteOverride 2 :=
  figure4WindowDescriptor scale cut ((repeats : ℤ) + 1) delta
    context.separator.color

theorem firstDescriptor_base
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    context.firstDescriptor.base =
      southeastBase (Blocks.scaleInt scale * cut) 0 := by
  funext p
  simp [firstDescriptor, figure4WindowDescriptor,
    Geometry.Window.FiniteOverride.base,
    Geometry.Window.FiniteOverride.ofRelativePatch]

@[simp]
theorem firstDescriptor_complement
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    context.firstDescriptor.complement = false := rfl

theorem firstDescriptor_atCritical
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hp : InCriticalBox scale ((repeats : ℤ) + 1) p) :
    context.firstDescriptor.toWindow p = context.separator.color p := by
  simpa [firstDescriptor] using
    figure4WindowDescriptor_at_criticalBox scale cut
      ((repeats : ℤ) + 1) delta context.separator.color hp

/-- First-window specialization of the generic horizontal patch ledger. -/
theorem horizontal_patched
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (face : Geometry.Face 2) (hpositive : ATAM.PositiveBond law assembly face)
    (hhorizontal : OnSoutheastHorizontalRay
      (Blocks.scaleInt scale * cut) 0 face) :
    context.firstDescriptor.IsOverride face.cell ∨
      context.firstDescriptor.IsOverride face.neighbor := by
  apply horizontal_patched_at context cut context.firstDescriptor
    context.cut_west context.firstDescriptor_base
    context.firstDescriptor_complement
    (fun {_p} hp => context.firstDescriptor_atCritical hp)
    face hpositive hhorizontal

theorem firstDescriptor_offRow
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2} (hy : Blocks.blockIndex scale p 1 ≠ 0) :
    context.firstDescriptor.toWindow p =
      southeastBase (Blocks.scaleInt scale * cut) 0 p := by
  simpa [firstDescriptor] using
    figure4WindowDescriptor_eq_base_of_blockY_ne_zero scale cut
      ((repeats : ℤ) + 1) delta context.separator.color hy

theorem firstDescriptor_notOverride_of_x_lt
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hx : p 0 < Blocks.scaleInt scale * cut) :
    ¬context.firstDescriptor.IsOverride p := by
  intro hoverride
  have hboxes := figure4WindowDescriptor_override_boxes scale cut
    ((repeats : ℤ) + 1) delta context.separator.color
    (by simpa [firstDescriptor] using hoverride)
  rcases hboxes with hwest | hcritical
  · have hlower := physical_x_lower_of_inCriticalBox scale
      ((repeats : ℤ) + 1 - delta) hwest
    have hcolumns : cut ≤ (repeats : ℤ) + 1 - delta - 1 := by
      have := context.cut_east
      omega
    have hphysical := (Int.mul_le_mul_of_nonneg_left hcolumns
      (Blocks.scaleInt_pos scale).le).trans hlower
    omega
  · have hlower := physical_x_lower_of_inCriticalBox scale
      ((repeats : ℤ) + 1) hcritical
    have hlower' : Blocks.scaleInt scale * (repeats : ℤ) ≤ p 0 := by
      simpa using hlower
    have hcolumns : cut ≤ (repeats : ℤ) := by
      have := context.cut_le_repeats_sub_two
      omega
    have hphysical := (Int.mul_le_mul_of_nonneg_left hcolumns
      (Blocks.scaleInt_pos scale).le).trans hlower'
    omega

theorem firstDescriptor_eq_false_of_x_lt
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hx : p 0 < Blocks.scaleInt scale * cut) :
    context.firstDescriptor.toWindow p = false := by
  rw [context.firstDescriptor.toWindow_outside
    (context.firstDescriptor_notOverride_of_x_lt hx)]
  rw [context.firstDescriptor_complement,
    congrFun context.firstDescriptor_base p]
  simp [southeastBase, not_le.mpr hx]

/-- The second Figure-5 descriptor is the exact scale-aligned translate of
the first; its physical corner cut is therefore `cut + delta`. -/
noncomputable def secondDescriptor
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    Geometry.Window.FiniteOverride 2 :=
  context.firstDescriptor.translate
    (Blocks.scaleVector scale (point delta 0))

@[simp]
theorem secondDescriptor_complement
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    context.secondDescriptor.complement = false := by
  simp [secondDescriptor]

theorem secondDescriptor_base
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    context.secondDescriptor.base =
      southeastBase (Blocks.scaleInt scale * (cut + delta)) 0 := by
  funext p
  let shift := Blocks.scaleVector scale (point delta 0)
  let q := Geometry.Position.translate (-shift) p
  have hp : p = Geometry.Position.translate shift q := by simp [q]
  calc
    context.secondDescriptor.base p = context.firstDescriptor.base q := by
      rw [hp]
      exact Geometry.Window.FiniteOverride.base_translate shift q
        context.firstDescriptor
    _ = southeastBase (Blocks.scaleInt scale * cut) 0 q :=
      congrFun context.firstDescriptor_base q
    _ = southeastBase (Blocks.scaleInt scale * (cut + delta)) 0 p := by
      rw [hp]
      exact southeastBase_translate_scale scale cut delta q

/-- The shared middle patch has exactly the separator coloring in the second
window as well as the first. -/
theorem secondDescriptor_atCritical
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hp : InCriticalBox scale ((repeats : ℤ) + 1) p) :
    context.secondDescriptor.toWindow p = context.separator.color p := by
  let shift := Blocks.scaleVector scale (point delta 0)
  let q := Geometry.Position.translate (-shift) p
  have hpTranslated : p = Geometry.Position.translate shift q := by simp [q]
  have hq : InCriticalBox scale
      ((repeats : ℤ) + 1 - delta) q := by
    apply (inCriticalBox_translate_scale_iff scale
      ((repeats : ℤ) + 1 - delta) delta q).mp
    rw [← hpTranslated]
    simpa using hp
  calc
    context.secondDescriptor.toWindow p =
        context.firstDescriptor.toWindow q := by
      rw [hpTranslated]
      exact Geometry.Window.FiniteOverride.toWindow_translate_apply
        shift q context.firstDescriptor
    _ = context.separator.color
        (Geometry.Position.translate shift q) := by
      simpa [firstDescriptor] using
        figure4WindowDescriptor_at_westBox scale cut
          ((repeats : ℤ) + 1) delta context.separator.color
          (by have := context.gap; omega) hq
    _ = context.separator.color p := by rw [← hpTranslated]

/-- The translated descriptor stores flips only in the shared real box and
its east dummy copy. -/
theorem secondDescriptor_override_boxes
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hoverride : context.secondDescriptor.IsOverride p) :
    InCriticalBox scale ((repeats : ℤ) + 1) p ∨
      InCriticalBox scale ((repeats : ℤ) + 1 + delta) p := by
  let shift := Blocks.scaleVector scale (point delta 0)
  let q := Geometry.Position.translate (-shift) p
  have hp : p = Geometry.Position.translate shift q := by simp [q]
  have hqOverride : context.firstDescriptor.IsOverride q := by
    apply (Geometry.Window.FiniteOverride.isOverride_translate shift q
      context.firstDescriptor).mp
    rw [← hp]
    simpa [secondDescriptor] using hoverride
  have hboxes := figure4WindowDescriptor_override_boxes scale cut
    ((repeats : ℤ) + 1) delta context.separator.color
    (by simpa [firstDescriptor] using hqOverride)
  rcases hboxes with hwest | heast
  · left
    rw [hp]
    simpa using (inCriticalBox_translate_scale_iff scale
      ((repeats : ℤ) + 1 - delta) delta q).mpr hwest
  · right
    rw [hp]
    exact (inCriticalBox_translate_scale_iff scale
      ((repeats : ℤ) + 1) delta q).mpr heast

theorem secondDescriptor_notOverride_of_x_lt
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hx : p 0 < Blocks.scaleInt scale * (cut + delta)) :
    ¬context.secondDescriptor.IsOverride p := by
  intro hoverride
  rcases context.secondDescriptor_override_boxes hoverride with
    hcritical | heast
  · have hlower := physical_x_lower_of_inCriticalBox scale
      ((repeats : ℤ) + 1) hcritical
    have hlower' : Blocks.scaleInt scale * (repeats : ℤ) ≤ p 0 := by
      simpa using hlower
    have hcolumns : cut + delta ≤ (repeats : ℤ) := by
      have := context.cut_east
      omega
    have hphysical := (Int.mul_le_mul_of_nonneg_left hcolumns
      (Blocks.scaleInt_pos scale).le).trans hlower'
    omega
  · have hlower := physical_x_lower_of_inCriticalBox scale
      ((repeats : ℤ) + 1 + delta) heast
    have hlower' : Blocks.scaleInt scale *
        ((repeats : ℤ) + delta) ≤ p 0 := by
      have heq : (repeats : ℤ) + 1 + delta - 1 =
          (repeats : ℤ) + delta := by ring
      rw [heq] at hlower
      exact hlower
    have hcolumns : cut + delta ≤ (repeats : ℤ) + delta := by
      have := context.cut_le_repeats_sub_two
      omega
    have hphysical := (Int.mul_le_mul_of_nonneg_left hcolumns
      (Blocks.scaleInt_pos scale).le).trans hlower'
    omega

theorem secondDescriptor_eq_false_of_x_lt
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hx : p 0 < Blocks.scaleInt scale * (cut + delta)) :
    context.secondDescriptor.toWindow p = false := by
  rw [context.secondDescriptor.toWindow_outside
    (context.secondDescriptor_notOverride_of_x_lt hx)]
  rw [context.secondDescriptor_complement,
    congrFun context.secondDescriptor_base p]
  simp [southeastBase, not_le.mpr hx]

/-- Vertical-ray ledger for the translated cut. -/
theorem secondVertical_rows
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (face : Geometry.Face 2) (hpositive : ATAM.PositiveBond law assembly face)
    (hvertical : OnSoutheastVerticalRay
      (Blocks.scaleInt scale * (cut + delta)) 0 face) :
    -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
      Blocks.blockIndex scale face.cell 1 ≤ -2 := by
  apply context.vertical_rows_at (cut + delta) (by
    have := context.cut_west
    have := context.gap
    omega) context.cut_east face hpositive hvertical

/-- Horizontal-ray ledger for the translated descriptor. -/
theorem secondHorizontal_patched
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (face : Geometry.Face 2) (hpositive : ATAM.PositiveBond law assembly face)
    (hhorizontal : OnSoutheastHorizontalRay
      (Blocks.scaleInt scale * (cut + delta)) 0 face) :
    context.secondDescriptor.IsOverride face.cell ∨
      context.secondDescriptor.IsOverride face.neighbor := by
  apply horizontal_patched_at context (cut + delta) context.secondDescriptor
    (by have := context.cut_west; have := context.gap; omega)
    context.secondDescriptor_base context.secondDescriptor_complement
    (fun {_p} hp => context.secondDescriptor_atCritical hp)
    face hpositive hhorizontal

theorem secondDescriptor_offRow
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2} (hy : Blocks.blockIndex scale p 1 ≠ 0) :
    context.secondDescriptor.toWindow p =
      southeastBase (Blocks.scaleInt scale * (cut + delta)) 0 p := by
  let shift := Blocks.scaleVector scale (point delta 0)
  let q := Geometry.Position.translate (-shift) p
  have hp : p = Geometry.Position.translate shift q := by simp [q]
  have hindex := Blocks.blockIndex_translate_scale scale (point delta 0) q
  have hyEq : Blocks.blockIndex scale p 1 = Blocks.blockIndex scale q 1 := by
    rw [hp]
    have hcoordinate := congrFun hindex 1
    simpa [Geometry.Position.translate] using hcoordinate
  have hqY : Blocks.blockIndex scale q 1 ≠ 0 := by
    intro hzero
    exact hy (hyEq.trans hzero)
  calc
    context.secondDescriptor.toWindow p =
        context.firstDescriptor.toWindow q := by
      rw [hp]
      exact Geometry.Window.FiniteOverride.toWindow_translate_apply
        shift q context.firstDescriptor
    _ = southeastBase (Blocks.scaleInt scale * cut) 0 q :=
      context.firstDescriptor_offRow hqY
    _ = southeastBase (Blocks.scaleInt scale * (cut + delta)) 0 p := by
      rw [hp]
      exact southeastBase_translate_scale scale cut delta q

/-- An occupied flip of the translated descriptor is in the shared real box;
the other possible flip lies in the proved empty east copy. -/
theorem criticalBox_of_secondOverride_of_occupied
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    {p : Geometry.Position 2}
    (hoverride : context.secondDescriptor.IsOverride p)
    (hoccupied : Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale p)) :
    InCriticalBox scale ((repeats : ℤ) + 1) p := by
  let shift := Blocks.scaleVector scale (point delta 0)
  let q := Geometry.Position.translate (-shift) p
  have hp : p = Geometry.Position.translate shift q := by simp [q]
  have hqOverride : context.firstDescriptor.IsOverride q := by
    apply (Geometry.Window.FiniteOverride.isOverride_translate shift q
      context.firstDescriptor).mp
    rw [← hp]
    simpa [secondDescriptor] using hoverride
  have hboxes := figure4WindowDescriptor_override_boxes scale cut
    ((repeats : ℤ) + 1) delta context.separator.color
    (by simpa [firstDescriptor] using hqOverride)
  rcases hboxes with hwest | heast
  · rw [hp]
    simpa using (inCriticalBox_translate_scale_iff scale
      ((repeats : ℤ) + 1 - delta) delta q).mpr hwest
  · have heastPhysical : InCriticalBox scale
        ((repeats : ℤ) + 1 + delta) p := by
      rw [hp]
      exact (inCriticalBox_translate_scale_iff scale
        ((repeats : ℤ) + 1) delta q).mpr heast
    exact (context.eastDummyBox_empty heastPhysical hoccupied).elim

/-- No positive bond crosses the translated finite detour. -/
theorem secondOverride_compatible
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (face : Geometry.Face 2) (hpositive : ATAM.PositiveBond law assembly face)
    (hoverride : context.secondDescriptor.IsOverride face.cell ∨
      context.secondDescriptor.IsOverride face.neighbor) :
    context.secondDescriptor.toWindow face.cell =
      context.secondDescriptor.toWindow face.neighbor := by
  have hbonded : ATAM.Bonded law assembly face.cell face.neighbor :=
    ⟨face, rfl, rfl, hpositive⟩
  rcases hoverride with hcell | hneighbor
  · have hcritical := context.criticalBox_of_secondOverride_of_occupied
      hcell (occupiedBlock_cell_of_positiveBond scale hpositive)
    exact window_compatible_from_critical context (cut + delta)
      context.secondDescriptor context.cut_east
      (fun {_p} hp => context.secondDescriptor_atCritical hp)
      (fun {_p} hy => context.secondDescriptor_offRow hy)
      hcritical hbonded
      (occupiedBlock_neighbor_of_positiveBond scale hpositive)
  · have hcritical := context.criticalBox_of_secondOverride_of_occupied
      hneighbor (occupiedBlock_neighbor_of_positiveBond scale hpositive)
    have hcompatible := window_compatible_from_critical context (cut + delta)
      context.secondDescriptor context.cut_east
      (fun {_p} hp => context.secondDescriptor_atCritical hp)
      (fun {_p} hy => context.secondDescriptor_offRow hy)
      hcritical hbonded.symm
      (occupiedBlock_cell_of_positiveBond scale hpositive)
    exact hcompatible.symm

/-- No positive bond crosses the finite critical-box detour.  A live override
endpoint is forced into the real box, after which component constancy and the
two port labels cover every neighboring cell. -/
theorem firstOverride_compatible
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape)
    (face : Geometry.Face 2) (hpositive : ATAM.PositiveBond law assembly face)
    (hoverride : context.firstDescriptor.IsOverride face.cell ∨
      context.firstDescriptor.IsOverride face.neighbor) :
    context.firstDescriptor.toWindow face.cell =
      context.firstDescriptor.toWindow face.neighbor := by
  have hbonded : ATAM.Bonded law assembly face.cell face.neighbor :=
    ⟨face, rfl, rfl, hpositive⟩
  rcases hoverride with hcell | hneighbor
  · have hcritical := context.criticalBox_of_firstOverride_of_occupied
      (by simpa [firstDescriptor] using hcell)
      (occupiedBlock_cell_of_positiveBond scale hpositive)
    exact window_compatible_from_critical context cut context.firstDescriptor
      context.cut_le_repeats_sub_two
      (fun {_p} hp => context.firstDescriptor_atCritical hp)
      (fun {_p} hy => context.firstDescriptor_offRow hy) hcritical hbonded
      (occupiedBlock_neighbor_of_positiveBond scale hpositive)
  · have hcritical := context.criticalBox_of_firstOverride_of_occupied
      (by simpa [firstDescriptor] using hneighbor)
      (occupiedBlock_neighbor_of_positiveBond scale hpositive)
    have hcompatible := window_compatible_from_critical context cut
      context.firstDescriptor context.cut_le_repeats_sub_two
      (fun {_p} hp => context.firstDescriptor_atCritical hp)
      (fun {_p} hy => context.firstDescriptor_offRow hy)
      hcritical hbonded.symm
      (occupiedBlock_cell_of_positiveBond scale hpositive)
    exact hcompatible.symm

/-- A one-cell seed margin west of the first cut places the entire seed on
the retained shore of the first descriptor. -/
theorem seed_first
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 2 Label}
    {final : S.State}
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hmargin : SupportWestWithNeighborMargin S.seed.support
      (Blocks.scaleInt scale * cut)) :
    S.seed.support ⊆ context.firstDescriptor.toWindow.shore false := by
  intro p hp
  change context.firstDescriptor.toWindow p = false
  apply context.firstDescriptor_eq_false_of_x_lt
  have := hmargin hp
  omega

/-- The same first-cut margin also places the seed on the retained shore of
the translated descriptor. -/
theorem seed_second
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 2 Label}
    {final : S.State}
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hmargin : SupportWestWithNeighborMargin S.seed.support
      (Blocks.scaleInt scale * cut)) :
    S.seed.support ⊆ context.secondDescriptor.toWindow.shore false := by
  have hcutOrder : Blocks.scaleInt scale * cut ≤
      Blocks.scaleInt scale * (cut + delta) := by
    rw [mul_add]
    have hdelta : 0 ≤ delta := by have := context.gap; omega
    have := Int.mul_nonneg (Blocks.scaleInt_pos scale).le hdelta
    omega
  have hsecondMargin := hmargin.mono hcutOrder
  intro p hp
  change context.secondDescriptor.toWindow p = false
  apply context.secondDescriptor_eq_false_of_x_lt
  have := hsecondMargin hp
  omega

theorem seedBondClear_first
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 2 Label}
    {final : S.State}
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hmargin : SupportWestWithNeighborMargin S.seed.support
      (Blocks.scaleInt scale * cut)) :
    Movies.SeedBondClear S final context.firstDescriptor.toWindow := by
  apply seedBondClear_of_supportWestWithNeighborMargin S final
    context.firstDescriptor.toWindow (Blocks.scaleInt scale * cut) hmargin
  intro p hx
  exact context.firstDescriptor_eq_false_of_x_lt hx

theorem seedBondClear_second
    {Label : Type*} [DecidableEq Label] {S : ATAM.System 2 Label}
    {final : S.State}
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hmargin : SupportWestWithNeighborMargin S.seed.support
      (Blocks.scaleInt scale * cut)) :
    Movies.SeedBondClear S final context.secondDescriptor.toWindow := by
  have hcutOrder : Blocks.scaleInt scale * cut ≤
      Blocks.scaleInt scale * (cut + delta) := by
    rw [mul_add]
    have hdelta : 0 ≤ delta := by have := context.gap; omega
    have := Int.mul_nonneg (Blocks.scaleInt_pos scale).le hdelta
    omega
  apply seedBondClear_of_supportWestWithNeighborMargin S final
    context.secondDescriptor.toWindow
    (Blocks.scaleInt scale * (cut + delta)) (hmargin.mono hcutOrder)
  intro p hx
  exact context.secondDescriptor_eq_false_of_x_lt hx

end Figure4PrefixGeometry

/-- Every positive boundary bond lies in a declared oriented-face carrier. -/
def BoundaryBondsConfined {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly d PortState) (window : Geometry.Window d)
    (carrier : Set (Geometry.Face d)) : Prop :=
  ∀ face, face ∈ window.boundary → ATAM.PositiveBond law assembly face →
    face ∈ carrier

/-- Base-boundary confinement plus compatibility at every finite override
endpoint proves confinement for the complete derived window boundary. -/
theorem boundaryBondsConfined_of_finiteOverride
    {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly d PortState)
    (descriptor : Geometry.Window.FiniteOverride d)
    (carrier : Set (Geometry.Face d))
    (hbase : ∀ face, ATAM.PositiveBond law assembly face →
      ¬descriptor.IsOverride face.cell →
      ¬descriptor.IsOverride face.neighbor →
      descriptor.base face.cell ≠ descriptor.base face.neighbor →
      face ∈ carrier)
    (hoverride : ∀ face, ATAM.PositiveBond law assembly face →
      (descriptor.IsOverride face.cell ∨
        descriptor.IsOverride face.neighbor) →
      descriptor.toWindow face.cell = descriptor.toWindow face.neighbor) :
    BoundaryBondsConfined law assembly descriptor.toWindow carrier := by
  intro face hboundary hpositive
  by_cases hfinite : descriptor.IsOverride face.cell ∨
      descriptor.IsOverride face.neighbor
  · exact (hboundary (hoverride face hpositive hfinite)).elim
  · have hcell : ¬descriptor.IsOverride face.cell := by
      intro h
      exact hfinite (Or.inl h)
    have hneighbor : ¬descriptor.IsOverride face.neighbor := by
      intro h
      exact hfinite (Or.inr h)
    exact hbase face hpositive hcell hneighbor
      ((descriptor.mem_boundary_of_endpoints_outside face hcell hneighbor).mp
        hboundary)

/-- Finite geometric ledger for the unpatched southeast boundary.  Vertical
positive bonds must lie in the three bottom-arm rows; horizontal positive
bonds must touch a stored patch flip.  Later Figure-4 eliminators prove these
two fields from clean mapping. -/
structure SoutheastBondLedger {PortState : Type*}
    (scale : ℕ+) (cut : ℤ) (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly 2 PortState)
    (descriptor : Geometry.Window.FiniteOverride 2) where
  vertical_rows : ∀ face, ATAM.PositiveBond law assembly face →
    OnSoutheastVerticalRay (Blocks.scaleInt scale * cut) 0 face →
      -4 ≤ Blocks.blockIndex scale face.cell 1 ∧
        Blocks.blockIndex scale face.cell 1 ≤ -2
  horizontal_patched : ∀ face, ATAM.PositiveBond law assembly face →
    OnSoutheastHorizontalRay (Blocks.scaleInt scale * cut) 0 face →
      descriptor.IsOverride face.cell ∨
        descriptor.IsOverride face.neighbor

/-- The southeast ledger discharges the entire unpatched base boundary. -/
theorem boundaryBondsConfined_of_southeastLedger
    {PortState : Type*} (scale : ℕ+) (cut : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly 2 PortState)
    (descriptor : Geometry.Window.FiniteOverride 2)
    (hbase : descriptor.base =
      southeastBase (Blocks.scaleInt scale * cut) 0)
    (ledger : SoutheastBondLedger scale cut law assembly descriptor)
    (hoverride : ∀ face, ATAM.PositiveBond law assembly face →
      (descriptor.IsOverride face.cell ∨
        descriptor.IsOverride face.neighbor) →
      descriptor.toWindow face.cell = descriptor.toWindow face.neighbor) :
    BoundaryBondsConfined law assembly descriptor.toWindow
      (flatArmFaces scale cut) := by
  apply boundaryBondsConfined_of_finiteOverride law assembly descriptor
    (flatArmFaces scale cut)
  · intro face hpositive hcell hneighbor hcross
    have hbaseCross : southeastBase (Blocks.scaleInt scale * cut) 0
        face.cell ≠ southeastBase (Blocks.scaleInt scale * cut) 0
          face.neighbor := by
      simpa [hbase] using hcross
    rcases southeastBase_ne_neighbor
        (Blocks.scaleInt scale * cut) 0 face hbaseCross with
      hvertical | hhorizontal
    · apply (mem_flatArmFaces_iff_coordinates scale cut face).mpr
      rcases hvertical with ⟨_ynegative, hpositiveDirection | hnegativeDirection⟩
      · rcases hpositiveDirection with ⟨haxis, hsign, hx⟩
        refine ⟨haxis, ?_, ledger.vertical_rows face hpositive
          ⟨_ynegative, Or.inl ⟨haxis, hsign, hx⟩⟩⟩
        rw [hsign]
        simpa [armSlotX] using hx
      · rcases hnegativeDirection with ⟨haxis, hsign, hx⟩
        refine ⟨haxis, ?_, ledger.vertical_rows face hpositive
          ⟨_ynegative, Or.inr ⟨haxis, hsign, hx⟩⟩⟩
        rw [hsign]
        simpa [armSlotX] using hx
    · have htouchesCell : descriptor.IsOverride face.cell :=
        (ledger.horizontal_patched face hpositive hhorizontal).resolve_right
          hneighbor
      exact (hcell htouchesCell).elim
  · exact hoverride

namespace Figure4PrefixGeometry

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 2 PortState} {shape : Shape}

/-- The Figure-4 eliminators fill both fields of the abstract southeast
boundary ledger. -/
theorem firstLedger
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    SoutheastBondLedger scale cut law assembly context.firstDescriptor where
  vertical_rows := context.vertical_rows
  horizontal_patched := by
    intro face hpositive hhorizontal
    simpa [firstDescriptor] using
      context.horizontal_patched face hpositive hhorizontal

/-- Complete positive-bond confinement for the first finite-override window. -/
theorem firstBoundaryBondsConfined
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    BoundaryBondsConfined law assembly context.firstDescriptor.toWindow
      (flatArmFaces scale cut) := by
  apply boundaryBondsConfined_of_southeastLedger scale cut law assembly
    context.firstDescriptor context.firstDescriptor_base context.firstLedger
  exact context.firstOverride_compatible

/-- Translated-cut ledger, using the same derived separator and the exact
translated finite descriptor. -/
theorem secondLedger
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    SoutheastBondLedger scale (cut + delta) law assembly
      context.secondDescriptor where
  vertical_rows := context.secondVertical_rows
  horizontal_patched := context.secondHorizontal_patched

/-- Complete positive-bond confinement for the translated second window. -/
theorem secondBoundaryBondsConfined
    (context : Figure4PrefixGeometry scale repeats cut delta law assembly shape) :
    BoundaryBondsConfined law assembly context.secondDescriptor.toWindow
      (flatArmFaces scale (cut + delta)) := by
  apply boundaryBondsConfined_of_southeastLedger scale (cut + delta) law
    assembly context.secondDescriptor context.secondDescriptor_base
    context.secondLedger
  exact context.secondOverride_compatible

end Figure4PrefixGeometry

/-- A complete two-window output.  The second window is definitionally the
scale-aligned translation of the first, so exact global covariance is stored
once rather than asserted as a separate visual premise. -/
structure UniformDoubleWindow
    {Label : Type*} [DecidableEq Label] (S : ATAM.System 2 Label)
    (scale : ℕ+) (cut delta : ℤ) (final : S.State) where
  descriptor : Geometry.Window.FiniteOverride 2
  seed_first : S.seed.support ⊆ descriptor.toWindow.shore false
  seed_second : S.seed.support ⊆
    (descriptor.translate
      (Blocks.scaleVector scale (point delta 0))).toWindow.shore false
  seedBond_first : Movies.SeedBondClear S final descriptor.toWindow
  seedBond_second : Movies.SeedBondClear S final
    (descriptor.translate
      (Blocks.scaleVector scale (point delta 0))).toWindow
  first_confined : BoundaryBondsConfined S.glue.interactionLaw final.1
    descriptor.toWindow (flatArmFaces scale cut)
  second_confined : BoundaryBondsConfined S.glue.interactionLaw final.1
    (descriptor.translate
      (Blocks.scaleVector scale (point delta 0))).toWindow
    (flatArmFaces scale (cut + delta))

namespace UniformDoubleWindow

/-- The Figure-4 prefix geometry plus a finite-seed west margin constructs the
complete two-window certificate; no window or separator is assumed. -/
noncomputable def ofFigure4
    {Label : Type*} [DecidableEq Label] (S : ATAM.System 2 Label)
    (scale : ℕ+) (repeats : ℕ) (cut delta : ℤ) (final : S.State)
    (shape : Shape)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw final.1 shape)
    (hseed : SupportWestWithNeighborMargin S.seed.support
      (Blocks.scaleInt scale * cut)) :
    UniformDoubleWindow S scale cut delta final where
  descriptor := context.firstDescriptor
  seed_first := context.seed_first hseed
  seed_second := by
    simpa [Figure4PrefixGeometry.secondDescriptor] using
      context.seed_second hseed
  seedBond_first := context.seedBondClear_first hseed
  seedBond_second := by
    simpa [Figure4PrefixGeometry.secondDescriptor] using
      context.seedBondClear_second hseed
  first_confined := context.firstBoundaryBondsConfined
  second_confined := by
    simpa [Figure4PrefixGeometry.secondDescriptor] using
      context.secondBoundaryBondsConfined

end UniformDoubleWindow

end Negative

end Tile


