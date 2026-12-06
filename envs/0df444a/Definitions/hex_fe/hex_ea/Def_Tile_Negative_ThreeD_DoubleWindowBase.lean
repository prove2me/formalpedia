-- Prove2me | Definitions.hex_fe.hex_ea.Def_Tile_Negative_ThreeD_DoubleWindowBase
-- name    : Tile_Negative_ThreeD_DoubleWindowBase
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:43:18.003524+00:00
-- url     : https://prove2.me/theorems/feea79e9-0026-4386-b9de-7af663312b01
-- title:
--   Tile.Negative.ThreeD.DoubleWindowBase
-- statement:
--   Foundations of the three-dimensional double window.
--
--   Definition layer of module `Tile.Negative.ThreeD.DoubleWindowBase` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/DoubleWindowBase.lean

import Definitions.hex_d6.hex_74.Def_Tile_Negative_ThreeD_Confinement
import Definitions.hex_d5.hex_cb.Def_Tile_Negative_DoubleWindow
import Mathlib.Tactic.FinCases

namespace Tile

namespace Negative

namespace ThreeD

open Witness.T18

/-- A finite simulator support lies far enough west of a vertical *plane*
`x = xCut` that the support cells and all of their grid neighbours remain
strictly west of it.

Only the `x` coordinate is constrained: the seed may be spread arbitrarily in
`y` and in the new `z` direction.  This is the three-dimensional analogue of
`Negative.SupportWestWithNeighborMargin`. -/
def SupportWestWithNeighborMargin3 (support : Set (Geometry.Position 3))
    (xCut : ℤ) : Prop :=
  ∀ ⦃p⦄, p ∈ support → p 0 + 1 < xCut

/-- Moving the cutting plane further east preserves the margin. -/
theorem SupportWestWithNeighborMargin3.mono
    {support : Set (Geometry.Position 3)} {first second : ℤ}
    (hmargin : SupportWestWithNeighborMargin3 support first)
    (hcuts : first ≤ second) :
    SupportWestWithNeighborMargin3 support second := by
  intro p hp
  exact (hmargin hp).trans_le hcuts

/-- A grid neighbour can advance by at most one physical `x` coordinate.

This is the only statement of group A whose proof genuinely changes with the
dimension: `fin_cases` on the axis of the direction now produces **three**
branches instead of two.  The two new branches — steps along `y` and along the
new `z` axis — leave the `x` coordinate fixed, so they satisfy the bound with
room to spare. -/
theorem face_neighbor_x_le_add_one3 (face : Geometry.Face 3) :
    face.neighbor 0 ≤ face.cell 0 + 1 := by
  rcases face with ⟨cell, ⟨axis, sign⟩⟩
  fin_cases axis <;> cases sign <;>
    simp [Geometry.Face.neighbor, Geometry.Direction.step,
      Geometry.AxisSign.coefficient, Geometry.Position.translate] <;> omega

/-- A whole-support one-cell west margin rules out seed-owned boundary bonds
for any window known to be `false` strictly west of the cutting plane.

Both endpoints of a boundary face are then west of the cut, so the window takes
the same value on them and the face is not a boundary face after all.  The
argument is purely one-dimensional in `x`, which is why the vertical extent of
the seed is irrelevant. -/
theorem seedBondClear_of_supportWestWithNeighborMargin3
    {Label : Type*} [DecidableEq Label] (S : ATAM.System 3 Label)
    (final : S.State) (window : Geometry.Window 3) (xCut : ℤ)
    (hmargin : SupportWestWithNeighborMargin3 S.seed.support xCut)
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
    (face_neighbor_x_le_add_one3 face).trans_lt hcellMargin
  exact hboundary ((hfalse hcellX).trans (hfalse hneighborX).symm)

/-- Relative southeast slab.  Its boundary is a downward vertical *plane* and
a rightward horizontal *plane*, meeting along the line `x = xCut, y = yCut`
which runs parallel to the new `z` axis.

The predicate does not mention `p 2`: see the design discussion above. -/
def southeastBase3 (xCut yCut : ℤ)
    (p : Geometry.Position 3) : Bool :=
  decide (xCut ≤ p 0) && decide (p 1 < yCut)

/-- A scale-aligned horizontal translation moves the corner cut by the same
macroblock displacement.  The displacement `![delta, 0, 0]` is purely
horizontal, so the `y` test is untouched and the `z` coordinate does not enter
the statement at all. -/
theorem southeastBase3_translate_scale (scale : ℕ+) (cut delta : ℤ)
    (p : Geometry.Position 3) :
    southeastBase3 (Blocks.scaleInt scale * cut) 0 p =
      southeastBase3 (Blocks.scaleInt scale * (cut + delta)) 0
        (Geometry.Position.translate
          (Blocks.scaleVector scale ![delta, 0, 0]) p) := by
  have hx : Blocks.scaleInt scale * cut ≤ p 0 ↔
      Blocks.scaleInt scale * (cut + delta) ≤
        Blocks.scaleInt scale * delta + p 0 := by
    rw [mul_add]
    constructor <;> intro h <;> omega
  simp [southeastBase3, Blocks.scaleVector, Geometry.Position.translate, hx]
  rfl

/-- Oriented face on the vertical wall of a southeast slab.  Compared with the
planar version this is a two-parameter family — the macro-height `z` is free —
but it is still cut out by the same two coordinate conditions. -/
def OnSoutheastVerticalRay3 (xCut yCut : ℤ)
    (face : Geometry.Face 3) : Prop :=
  face.cell 1 < yCut ∧
    ((face.direction.axis = 0 ∧
        face.direction.sign = .positive ∧ face.cell 0 = xCut - 1) ∨
      (face.direction.axis = 0 ∧
        face.direction.sign = .negative ∧ face.cell 0 = xCut))

/-- Oriented face on the horizontal wall of a southeast slab, again with the macro
-height free. -/
def OnSoutheastHorizontalRay3 (xCut yCut : ℤ)
    (face : Geometry.Face 3) : Prop :=
  xCut ≤ face.cell 0 ∧
    ((face.direction.axis = 1 ∧
        face.direction.sign = .positive ∧ face.cell 1 = yCut - 1) ∨
      (face.direction.axis = 1 ∧
        face.direction.sign = .negative ∧ face.cell 1 = yCut))

/-- Boolean bookkeeping: a conjunction can only change when its varying factor
changes, and then the common factor must have been `true`. -/
theorem bool_and_right_ne3 {first second common : Bool}
    (h : (first && common) ≠ (second && common)) :
    common = true ∧ first ≠ second := by
  cases first <;> cases second <;> cases common <;> simp_all

/-- Mirror image of `bool_and_right_ne3` for the left factor. -/
theorem bool_and_left_ne3 {common first second : Bool}
    (h : (common && first) ≠ (common && second)) :
    common = true ∧ first ≠ second := by
  cases common <;> cases first <;> cases second <;> simp_all

/-- Complete classification of the infinite, unpatched corner boundary in three
dimensions.

There are **three** axes to consider and only two ray families in the
conclusion.  The axis-2 branch is vacuous: `southeastBase3` does not read the
`z` coordinate, so a vertical step cannot change its value and the hypothesis
`hcross` is already contradictory there.  This is the payoff of the
`z`-independence decision, and it is the reason the sampled window inherits its
planar boundary ledger unchanged. -/
theorem southeastBase3_ne_neighbor
    (xCut yCut : ℤ) (face : Geometry.Face 3)
    (hcross : southeastBase3 xCut yCut face.cell ≠
      southeastBase3 xCut yCut face.neighbor) :
    OnSoutheastVerticalRay3 xCut yCut face ∨
      OnSoutheastHorizontalRay3 xCut yCut face := by
  rcases face with ⟨cell, ⟨axis, sign⟩⟩
  fin_cases axis
  · cases sign
    · simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_right_ne3 hcross
      have hy : cell 1 < yCut := of_decide_eq_true hparts.1
      have hx : cell 0 = xCut := by
        by_cases hcurrent : xCut ≤ cell 0 <;>
          by_cases hnext : 1 + xCut ≤ cell 0
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inl ⟨hy, Or.inr ⟨rfl, rfl, hx⟩⟩
    · simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_right_ne3 hcross
      have hy : cell 1 < yCut := of_decide_eq_true hparts.1
      have hx : cell 0 = xCut - 1 := by
        by_cases hcurrent : xCut ≤ cell 0 <;>
          by_cases hnext : xCut ≤ 1 + cell 0
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inl ⟨hy, Or.inl ⟨rfl, rfl, hx⟩⟩
  · cases sign
    · simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_left_ne3 hcross
      have hx : xCut ≤ cell 0 := of_decide_eq_true hparts.1
      have hy : cell 1 = yCut := by
        by_cases hcurrent : cell 1 < yCut <;>
          by_cases hnext : cell 1 < 1 + yCut
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inr ⟨hx, Or.inr ⟨rfl, rfl, hy⟩⟩
    · simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross
      have hparts := bool_and_left_ne3 hcross
      have hx : xCut ≤ cell 0 := of_decide_eq_true hparts.1
      have hy : cell 1 = yCut - 1 := by
        by_cases hcurrent : cell 1 < yCut <;>
          by_cases hnext : 1 + cell 1 < yCut
        all_goals simp [hcurrent, hnext] at hparts
        all_goals omega
      exact Or.inr ⟨hx, Or.inl ⟨rfl, rfl, hy⟩⟩
  · -- Axis 2: a vertical step changes neither `p 0` nor `p 1`, so the base
    -- takes the same value on both endpoints and `hcross` is absurd.
    cases sign <;>
      simp [southeastBase3, Geometry.Face.neighbor,
        Geometry.Direction.step, Geometry.AxisSign.coefficient,
        Geometry.Position.translate] at hcross

/-- The six physical macroblocks used by the repaired critical event: the
prospective keystone macro-column and its western neighbour, at all three
clean-legal macro-heights.

Compare the planar `Negative.criticalBoxCells`, which lists two macroblocks.
The four extra blocks are the `z = ±1` shadows, and the two pairs play
different roles.

* The *keystone-column* pair `![column, 0, ±1]` is the essential one.
  `Witness.T18.Shape.PreFlagpole` permits `tail = .key`, so the keystone target
  cell may be represented; those two blocks then lie one macroblock face from
  represented support and are **legal clean fuzz**.  A positive-bond chain may
  occupy them and connect the two finger sides while the planar critical
  predicate is still false.  Deleting them would restore the planar gap.
* The *western* pair `![column - 1, 0, ±1]` is carried conservatively.  No
  claim is made that it is legal, and none that it is empty: when this
  descriptor is instantiated with `column = repeats + 1`, at `repeats = 0` the
  western column projects onto the represented seed cell, so those shadows are
  clean-legal as well.

All six are therefore a conservative, translation-stable, height-closed
superset, and **no emptiness of any shadow is assumed or used** anywhere in
this development. -/
def criticalBoxCells3 (scale : ℕ+) (column : ℤ) :
    Finset (Geometry.Position 3) :=
  Blocks.physicalCells scale
    {![column - 1, 0, -1], ![column - 1, 0, 0], ![column - 1, 0, 1],
      ![column, 0, -1], ![column, 0, 0], ![column, 0, 1]}

@[simp]
theorem mem_criticalBoxCells3_iff (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    p ∈ criticalBoxCells3 scale column ↔ InCriticalBox3 scale column p := by
  rw [inCriticalBox3_iff_six]
  simp only [criticalBoxCells3, Blocks.mem_physicalCells_iff,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨q, hq, hp⟩
    rw [Blocks.mem_cells_iff] at hp
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> tauto
  · rintro (hp | hp | hp | hp | hp | hp)
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩
    · exact ⟨_, by tauto, (Blocks.mem_cells_iff scale _ p).mpr hp⟩

/-- Six-block critical regions separated by at least two macroblock columns
have no physical cell in common.

Both sides are now three-shell towers, so the separation argument has to hold
column by column *at every height*.  It does, because the two towers occupy
the same macro-row `0` and the same three heights: only the macro-column
distinguishes them, and the hypothesis `2 ≤ delta` keeps the four column
addresses `{column - delta - 1, column - delta}` and `{column - 1, column}`
apart. -/
theorem criticalBoxCells3_disjoint_sub
    (scale : ℕ+) (column delta : ℤ) (hdelta : 2 ≤ delta) :
    Disjoint (criticalBoxCells3 scale (column - delta))
      (criticalBoxCells3 scale column) := by
  rw [Finset.disjoint_left]
  intro p hleft hright
  rw [mem_criticalBoxCells3_iff, inCriticalBox3_iff_coords] at hleft hright
  omega

/-- Exact covariance of the six-block critical region under a scale-aligned
*horizontal* translation.  The displacement `![delta, 0, 0]` moves neither the macro
-row nor the macro-height, so all three shells travel together. -/
theorem inCriticalBox3_translate_scale_iff
    (scale : ℕ+) (column delta : ℤ) (p : Geometry.Position 3) :
    InCriticalBox3 scale (column + delta)
        (Geometry.Position.translate
          (Blocks.scaleVector scale ![delta, 0, 0]) p) ↔
      InCriticalBox3 scale column p := by
  rw [inCriticalBox3_iff_coords, inCriticalBox3_iff_coords,
    Blocks.blockIndex_translate_scale]
  simp only [Geometry.Position.translate, Pi.add_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
    Matrix.cons_val_two, Matrix.tail_cons]
  omega

/-- Every cell in the six-block critical region lies physically at or east of
the origin of its west macroblock column.  The bound is height-blind: it reads
only the macro-column, so all three shells satisfy it. -/
theorem physical_x_lower_of_inCriticalBox3
    (scale : ℕ+) (column : ℤ) {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p) :
    Blocks.scaleInt scale * (column - 1) ≤ p 0 := by
  rw [inCriticalBox3_iff_coords] at hp
  rcases hp.1 with hwest | heast
  · exact (Blocks.coordinate_bounds_of_blockIndex_eq scale p 0
      (column - 1) hwest).1
  · have hright := (Blocks.coordinate_bounds_of_blockIndex_eq scale p 0
      column heast).1
    have hcolumn : column - 1 ≤ column := by omega
    exact (Int.mul_le_mul_of_nonneg_left hcolumn
      (Blocks.scaleInt_pos scale).le).trans hright

/-- Desired side pattern on the two-tower orbit used by the first window.  The
real six-block region receives `color`; the west dummy tower receives the same
pattern pulled back from the real region by the pumping displacement. -/
def twoBoxDesired3 (scale : ℕ+) (column delta : ℤ)
    (color : Geometry.Position 3 → Bool) (p : Geometry.Position 3) : Bool :=
  if p ∈ criticalBoxCells3 scale column then color p
  else color (Geometry.Position.translate
    (Blocks.scaleVector scale ![delta, 0, 0]) p)

/-- Exact three-dimensional Figure-5 first-window descriptor: a southeast slab
patched at the six-block towers `P - c` and `P`.  Translating it by `c` yields
patches at `P` and `P + c`; no fourth tower is introduced. -/
def figure4WindowDescriptor3 (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) :
    Geometry.Window.FiniteOverride 3 :=
  Geometry.Window.FiniteOverride.ofRelativePatch
    (southeastBase3 (Blocks.scaleInt scale * cut) 0) 0
    (criticalBoxCells3 scale (column - delta) ∪
      criticalBoxCells3 scale column)
    (twoBoxDesired3 scale column delta color)

/-- On the real six-block region the descriptor shows exactly the separator
colour, at every one of the three shells. -/
@[simp]
theorem figure4WindowDescriptor3_at_criticalBox
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p) :
    (figure4WindowDescriptor3 scale cut column delta color).toWindow p =
      color p := by
  have hpCells : p ∈ criticalBoxCells3 scale column :=
    (mem_criticalBoxCells3_iff scale column p).mpr hp
  have hpRegion : p - 0 ∈
      criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column := by
    simpa only [sub_zero] using Finset.mem_union_right _ hpCells
  unfold figure4WindowDescriptor3
  rw [Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_mem
    _ _ _ _ hpRegion]
  simp [twoBoxDesired3, hpCells]

/-- On the west dummy tower the descriptor shows the colour of the
corresponding cell of the real tower.  Disjointness of the two towers is what
makes this unambiguous, and it is the six-block disjointness proved above. -/
@[simp]
theorem figure4WindowDescriptor3_at_westBox
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) (hdelta : 2 ≤ delta)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale (column - delta) p) :
    (figure4WindowDescriptor3 scale cut column delta color).toWindow p =
      color (Geometry.Position.translate
        (Blocks.scaleVector scale ![delta, 0, 0]) p) := by
  have hpWest : p ∈ criticalBoxCells3 scale (column - delta) :=
    (mem_criticalBoxCells3_iff scale (column - delta) p).mpr hp
  have hpNotCritical : p ∉ criticalBoxCells3 scale column :=
    Finset.disjoint_left.mp
      (criticalBoxCells3_disjoint_sub scale column delta hdelta) hpWest
  have hpRegion : p - 0 ∈
      criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column := by
    simpa only [sub_zero] using Finset.mem_union_left _ hpWest
  unfold figure4WindowDescriptor3
  rw [Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_mem
    _ _ _ _ hpRegion]
  simp [twoBoxDesired3, hpNotCritical]

/-- A positive face bond occupies the macroblock of its owner endpoint.

`Tile/Negative/DoubleWindow.lean:367` states this for a two-dimensional
assembly only; the body is dimension-agnostic, so re-proving it at dimension
three is accepted rather than duplicated API. -/
theorem occupiedBlock_cell_of_positiveBond3
    {PortState : Type*} (scale : ℕ+)
    {law : Model.InteractionLaw PortState}
    {assembly : ATAM.RawAssembly 3 PortState} {face : Geometry.Face 3}
    (hpositive : ATAM.PositiveBond law assembly face) :
    Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale face.cell) := by
  rcases ATAM.exists_cell_tile_of_positiveBond hpositive with ⟨tile, htile⟩
  apply (Blocks.occupiedBlock_iff_exists_physical assembly _).mpr
  refine ⟨face.cell, (Blocks.mem_cells_iff scale _ _).mpr rfl, ?_⟩
  simp [Configuration.support, htile]

/-- A positive face bond also occupies the macroblock of its far endpoint.
The far endpoint may sit one macroblock away along **any** of the three axes,
including the new vertical one; nothing in the proof depends on which. -/
theorem occupiedBlock_neighbor_of_positiveBond3
    {PortState : Type*} (scale : ℕ+)
    {law : Model.InteractionLaw PortState}
    {assembly : ATAM.RawAssembly 3 PortState} {face : Geometry.Face 3}
    (hpositive : ATAM.PositiveBond law assembly face) :
    Blocks.OccupiedBlock scale assembly
      (Blocks.blockIndex scale face.neighbor) := by
  rcases ATAM.exists_neighbor_tile_of_positiveBond hpositive with
    ⟨tile, htile⟩
  apply (Blocks.occupiedBlock_iff_exists_physical assembly _).mpr
  refine ⟨face.neighbor, (Blocks.mem_cells_iff scale _ _).mpr rfl, ?_⟩
  simp [Configuration.support, htile]

/-- Every stored flip lies in one of the two declared six-block towers.  In
particular a flip can never be a stray shadow: the towers already contain all
three shells, so there is nothing outside them to flip. -/
theorem figure4WindowDescriptor3_override_boxes
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) {p : Geometry.Position 3}
    (hoverride :
      (figure4WindowDescriptor3 scale cut column delta color).IsOverride p) :
    InCriticalBox3 scale (column - delta) p ∨
      InCriticalBox3 scale column p := by
  have hregion :=
    (Geometry.Window.FiniteOverride.ofRelativePatch_isOverride_iff
      (southeastBase3 (Blocks.scaleInt scale * cut) 0) 0
      (criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column)
      (twoBoxDesired3 scale column delta color) p).mp (by
        simpa [figure4WindowDescriptor3] using hoverride)
  have hmembership : p ∈ criticalBoxCells3 scale (column - delta) ∪
      criticalBoxCells3 scale column := by
    simpa only [sub_zero] using hregion.1
  rcases Finset.mem_union.mp hmembership with hwest | heast
  · exact Or.inl ((mem_criticalBoxCells3_iff scale _ p).mp hwest)
  · exact Or.inr ((mem_criticalBoxCells3_iff scale _ p).mp heast)

/-- **The repair enlarges the patch only in `z`.**  Both towers occupy
macroblock row zero; at any other macro-ROW the finite descriptor is exactly
its southeast-slab base.

The hypothesis is deliberately a macro-row condition, `blockIndex scale p 1 ≠ 0`,
and the hook that discharges it is `InCriticalBox3.blockRow_eq_zero`.  It must
not be turned into a macro-height condition: the six-block region spans all
three heights on purpose, so an analogous statement with `blockIndex scale p 2`
in place of `blockIndex scale p 1` is simply false for `z = ±1`.  Keeping the
row/height distinction sharp here is what makes the three-dimensional window
inherit the planar boundary ledger of Figures 5--6. -/
theorem figure4WindowDescriptor3_eq_base_of_blockRow_ne_zero
    (scale : ℕ+) (cut column delta : ℤ)
    (color : Geometry.Position 3 → Bool) {p : Geometry.Position 3}
    (hrow : Blocks.blockIndex scale p 1 ≠ 0) :
    (figure4WindowDescriptor3 scale cut column delta color).toWindow p =
      southeastBase3 (Blocks.scaleInt scale * cut) 0 p := by
  have hnotBox (boxColumn : ℤ) :
      p ∉ criticalBoxCells3 scale boxColumn := by
    intro hp
    exact hrow (InCriticalBox3.blockRow_eq_zero
      ((mem_criticalBoxCells3_iff scale boxColumn p).mp hp))
  unfold figure4WindowDescriptor3
  have hnotRegion : p - 0 ∉
      criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column := by
    simpa only [sub_zero, Finset.mem_union, not_or] using
      And.intro (hnotBox (column - delta)) (hnotBox column)
  simpa only [sub_zero] using
    Geometry.Window.FiniteOverride.ofRelativePatch_toWindow_of_not_mem
      (southeastBase3 (Blocks.scaleInt scale * cut) 0) 0
      (criticalBoxCells3 scale (column - delta) ∪
        criticalBoxCells3 scale column)
      (twoBoxDesired3 scale column delta color) hnotRegion

section Eliminators

variable {scale : ℕ+} {SimulatorTile : Type*}
  {simulator : Configuration (Geometry.Position 3) SimulatorTile}

/-- The horizontal projection of a three-dimensional macroblock, in the
Cartesian notation used by the target envelope.  A pure change of notation,
isolated so that the eliminators below read as planar statements.  It is public
because `ThreeD/PathReplay.lean` needs the same normal form at a macroblock
address; keeping it private there forced a duplicate proof. -/
theorem plane2In3_project_eq_point (b : Geometry.Position 3) :
    Blocks.SliceEmbedding.plane2In3.project b = point (b 0) (b 1) := by
  ext i
  fin_cases i <;> simp

/-- E1 in three dimensions: every simulator macroblock over the one-row-high
central moat is empty, at every macro-height.

The planar footprint is the same as in the two-dimensional argument — one clear
column of margin on each side, `2 ≤ x ≤ repeats - 1`, and macro-rows `-1, 0, 1`
— but the conclusion now deletes an entire vertical column of macroblocks. -/
theorem figure4InteriorMoat3_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator (shapeAssembly shape))
    {b : Geometry.Position 3}
    (hwest : 2 ≤ b 0) (heast : b 0 ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ b 1) (htop : b 1 ≤ 1) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  refine not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace hclean
    (c := point (b 0) (b 1)) ?_ ?_ (plane2In3_project_eq_point b)
  · intro horigin
    have hcoordinates := point_eq_origin.mp horigin
    omega
  · exact hshape.no_target_neighbor_interiorMoat hwest heast hbottom htop

/-- E5/E6 in three dimensions: two macro-columns beyond the possible
finger/keystone column every simulator macroblock is empty, at every macro
-height.  This is the fact that kills the forward pumped copy of the
replay region, including its `z = ±1` shadows. -/
theorem figure4FarEast3_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator (shapeAssembly shape))
    {b : Geometry.Position 3} (heast : (repeats : ℤ) + 3 ≤ b 0) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  refine not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace hclean
    (c := point (b 0) (b 1)) ?_ ?_ (plane2In3_project_eq_point b)
  · intro horigin
    have hcoordinates := point_eq_origin.mp horigin
    omega
  · exact hshape.no_target_neighbor_farEast heast

/-- Southern half of E7 in three dimensions: five macro-rows below the lower
arm lane, outside the seed column, every macroblock is empty at every macro
-height. -/
theorem figure4FarSouth3_empty {shape : Shape} {repeats : ℕ}
    (hshape : shape.PreFlagpole repeats)
    (hclean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
      simulator (shapeAssembly shape))
    {b : Geometry.Position 3} (hx : b 0 ≠ 0) (hsouth : b 1 ≤ -5) :
    ¬Blocks.OccupiedBlock scale simulator b := by
  refine not_occupiedBlock_of_project_eq_of_forall_not_withinOneFace hclean
    (c := point (b 0) (b 1)) ?_ ?_ (plane2In3_project_eq_point b)
  · intro horigin
    exact hx (point_eq_origin.mp horigin).1
  · exact hshape.no_target_neighbor_farSouth hsouth

end Eliminators

/-- All source facts needed by the three-dimensional Figure-5 boundary ledger.
Each field is semantic or arithmetic; the empty regions and the separator are
derived below rather than drawn.

The three-dimensional content sits in exactly two fields.  `clean` is stated at
`Blocks.SliceEmbedding.plane2In3`, which is what makes the height of every
occupied macroblock derivable instead of assumed.  `notCritical` negates
`CriticalEvent3`, the **repaired** event: its condition (1) ranges over the
six-block region and its condition (2) over all three shells of the flagpole
column, so assuming its failure is a strictly stronger hypothesis than
assuming the failure of the planar event drawn on page 20.  No flatness,
planarity, or macro-height field appears, and none may be added. -/
structure Figure4PrefixGeometry3 {PortState : Type*}
    (scale : ℕ+) (repeats : ℕ) (cut delta : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : ATAM.RawAssembly 3 PortState) (shape : Shape) : Prop where
  preFlagpole : shape.PreFlagpole repeats
  clean : Blocks.MapsCleanlyTo scale Blocks.SliceEmbedding.plane2In3
    assembly (shapeAssembly shape)
  notCritical : ¬CriticalEvent3 scale ((repeats : ℤ) + 1) law assembly
  cut_west : 3 ≤ cut
  cut_east : cut + delta ≤ (repeats : ℤ) - 2
  gap : 3 ≤ delta

namespace Figure4PrefixGeometry3

variable {PortState : Type*} {scale : ℕ+} {repeats : ℕ}
  {cut delta : ℤ} {law : Model.InteractionLaw PortState}
  {assembly : ATAM.RawAssembly 3 PortState} {shape : Shape}

/-- The six-block component separator is derived from minimality; it is not an
extra geometric assumption.  Its colouring is total on `Geometry.Position 3`,
so it adjudicates the `z = ±1` shadows of the keystone column exactly as it
adjudicates the drawn plane. -/
noncomputable def separator
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    BoxSeparator3 scale ((repeats : ℤ) + 1) law assembly :=
  Classical.choice (exists_boxSeparator3_of_not_boxPortCritical3 scale
    ((repeats : ℤ) + 1) law assembly
    (fun hcritical => context.notCritical (Or.inl hcritical)))

/-- E1, recovered uniformly from the exact target envelope.  Every height is
covered by the single application; see the section preamble. -/
theorem interiorMoat_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3}
    (hwest : 2 ≤ b 0) (heast : b 0 ≤ (repeats : ℤ) - 1)
    (hbottom : -1 ≤ b 1) (htop : b 1 ≤ 1) :
    ¬Blocks.OccupiedBlock scale assembly b :=
  figure4InteriorMoat3_empty context.preFlagpole context.clean
    hwest heast hbottom htop

/-- E4 in three dimensions: the prospective flagpole macro-column is empty
before the first critical event — **all three of its shells at once**, and in
fact at every macro-height whatsoever.

The route is `Confinement.flagpoleColumnOccupied3_of_occupiedBlock`: an
occupied macroblock over the flagpole address is turned into an instance of
condition (2) at whichever legal height it happens to sit, and cleanliness
supplies that height.  The three-shell form is needed because that seam is
assembly-generic and cannot know the height; it is *not* needed to close a
shadow bypass, since in this clean pre-flagpole setting the two shadows are
provably empty — see `not_occupiedBlock_flagpoleShadow_of_preFlagpole` above,
and the discussion at `InFlagpoleColumn3`. -/
theorem flagpole_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3}
    (hcolumn : b 0 = (repeats : ℤ) + 2) (hrow : b 1 = 0) :
    ¬Blocks.OccupiedBlock scale assembly b := by
  intro hoccupied
  refine context.notCritical (Or.inr ?_)
  exact flagpoleColumnOccupied3_of_occupiedBlock context.clean hoccupied
    (by omega) hrow

/-- E6: all macroblocks at least two macro-columns east of the critical column
are clean-forbidden, at every macro-height. -/
theorem farEast_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3} (heast : (repeats : ℤ) + 3 ≤ b 0) :
    ¬Blocks.OccupiedBlock scale assembly b :=
  figure4FarEast3_empty context.preFlagpole context.clean heast

/-- Southern half of E7 in the sampled positive-`x` range, at every macro
-height. -/
theorem farSouth_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {b : Geometry.Position 3} (hx : b 0 ≠ 0) (hsouth : b 1 ≤ -5) :
    ¬Blocks.OccupiedBlock scale assembly b :=
  figure4FarSouth3_empty context.preFlagpole context.clean hx hsouth

/-- Arithmetic consequence of the two cut constraints: the sampled cut is
itself well inside the arm. -/
theorem cut_le_repeats_sub_two
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape) :
    cut ≤ (repeats : ℤ) - 2 := by
  have := context.cut_east
  have := context.gap
  omega

/-- The west copy of the six-block region is only a patch template.  All six of
its macroblocks lie in the proved empty moat: the two macro-columns are inside
the moat's `x` range, the macro-row is `0`, and the three heights are deleted
together because the moat eliminator does not read the height at all. -/
theorem westDummyBox_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale ((repeats : ℤ) + 1 - delta) p) :
    ¬Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale p) := by
  have hcutWest := context.cut_west
  have hcutEast := context.cut_east
  have hgap := context.gap
  rw [inCriticalBox3_iff_coords] at hp
  apply context.interiorMoat_empty <;> omega

/-- The east copy introduced by translating the first descriptor is empty by
the far-east envelope, again for all six of its macroblocks. -/
theorem eastDummyBox_empty
    (context : Figure4PrefixGeometry3 scale repeats cut delta law assembly shape)
    {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale ((repeats : ℤ) + 1 + delta) p) :
    ¬Blocks.OccupiedBlock scale assembly (Blocks.blockIndex scale p) := by
  have hgap := context.gap
  rw [inCriticalBox3_iff_coords] at hp
  apply context.farEast_empty
  omega

end Figure4PrefixGeometry3

end ThreeD

end Negative

end Tile


