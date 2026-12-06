-- Prove2me | Definitions.hex_d4.hex_63.Def_Tile_Negative_ThreeD_Critical
-- name    : Tile_Negative_ThreeD_Critical
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:14:25.913899+00:00
-- url     : https://prove2.me/theorems/d463aa65-7649-42a1-ae90-d90cdec5b44f
-- title:
--   Tile.Negative.ThreeD.Critical
-- statement:
--   Region-complete critical events for a three-dimensional simulator.
--
--   Definition layer of module `Tile.Negative.ThreeD.Critical` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/Critical.lean

import Definitions.hex_e4.hex_22.Def_Tile_Negative_ConstraintGraph
import Definitions.hex_21.hex_25.Def_Tile_Blocks_Clean
import Definitions.hex_45.hex_ed.Def_Tile_ATAM_FiniteRun_part2
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

/-- Physical simulator cells of the **repaired** critical region: the
prospective keystone macro-column `column` and its immediate western
neighbour `column - 1`, taken at *all three* clean-legal macro-heights
`z ∈ {-1, 0, 1}` rather than only on the decoded `z = 0` slice.

The four off-slice blocks are the repair lane described in the module
docstring, and the two pairs play different roles.  The *keystone-column* pair
`![column, 0, ±1]` is the essential one: when the keystone target cell is
represented those two blocks are legal clean fuzz, so a bond chain may occupy
them and bypass the planar region drawn on page 20.  The *western* pair
`![column - 1, 0, ±1]` is carried conservatively, with no claim that it is
legal and none that it is empty — for instance, when this definition is
instantiated with `column = repeats + 1`, at `repeats = 0` the western column
projects onto the seed cell, which is represented, so its shadows are
clean-legal too.

The height is a *bounded existential* rather than a three-way disjunction so
that the downstream case analyses stay two-way in the column and hand the
height off to `omega`. -/
def InCriticalBox3 (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) : Prop :=
  ∃ z : ℤ, -1 ≤ z ∧ z ≤ 1 ∧
    (Blocks.blockIndex scale p = ![column - 1, 0, z] ∨
      Blocks.blockIndex scale p = ![column, 0, z])

/-- Every cell of the repaired region sits in macro-row `0`: the repair
enlarges the drawn region in the macro-height direction only, never in the macro
-row direction. -/
theorem InCriticalBox3.blockRow_eq_zero
    {scale : ℕ+} {column : ℤ} {p : Geometry.Position 3}
    (hp : InCriticalBox3 scale column p) :
    Blocks.blockIndex scale p 1 = 0 := by
  obtain ⟨z, _, _, hwest | heast⟩ := hp
  · rw [hwest]; simp
  · rw [heast]; simp

/-- The six critical macroblocks together with their north and south port
rows, at every clean-legal macro-height: `x ∈ {column - 1, column}`,
`y ∈ {-1, 0, 1}`, `z ∈ {-1, 0, 1}`, eighteen macroblocks in all.  This is the
complete location family for a first box event together with its external
attachment partner.

The collar is *height-closed by construction*: a north/south port step changes
only the macro-row, so the port neighbour of a box cell sitting at height `z`
again sits at height `z`.  A collar restricted to `z = 0` would be wrong, not
merely weak: `PortIncident3.child_inCriticalCollar3` below would then be
false for a port out of one of the four off-slice box blocks. -/
def InCriticalCollar3 (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) : Prop :=
  ∃ y z : ℤ, -1 ≤ y ∧ y ≤ 1 ∧ -1 ≤ z ∧ z ≤ 1 ∧
    (Blocks.blockIndex scale p = ![column - 1, y, z] ∨
      Blocks.blockIndex scale p = ![column, y, z])

/-- The prospective flagpole macro-column immediately east of the keystone,
again at all three clean-legal macro-heights.

Unlike `InCriticalBox3`, the three shells here are **not** a repair: they are a
conservative, height-closed, assembly-generic carrier, and under cleanliness
they are equivalent to the single `z = 0` block.

The reason for each half of that sentence.  This file is assembly-generic — no
`MapsCleanlyTo` appears anywhere in it — because `CriticalEvent3` drives
least-index selection and monotonicity along a placement run, where the macro
-height of an occupied block is simply not known; the three-shell form is
what lets `Confinement.flagpoleColumnOccupied3_of_occupiedBlock` turn an
occupancy of unknown height into an instance of condition (2).  On the actual
clean chain, however, the two shadows are empty: `criticalEnvelope` caps the macro
-column at `repeats + 1`, and `flaggedEnvelope` extends it by exactly
`point (repeats+2) 0` and `point (repeats+3) 0` — the flagpole and flag cells,
which appear only *after* the critical event.  So `point (repeats+2) 0` is
unrepresented before the flagpole, and by the no-diagonal-fuzz rule an occupied
`![repeats+2, 0, ±1]` would force its projection to be represented.  See
`DoubleWindowBase.not_occupiedBlock_flagpoleShadow_of_preFlagpole`.

This is worth stating precisely because the opposite claim is exactly what the
*printed* clean-map condition would license: its `f` zeroes the third
coordinate, so it reads the shadow as one face from the keystone.  Under the
repaired simulator-L1 predicate the distance from `![repeats+2, 0, ±1]` to
`embed (point (repeats+1) 0)` is two faces, not one.  The contrast with
`InCriticalBox3` is the whole point: `p 0 = repeats + 1` *is* a disjunct of
`criticalEnvelope`, so the keystone shadows can be legal clean fuzz and that
widening cannot be dropped. -/
def InFlagpoleColumn3 (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) : Prop :=
  ∃ z : ℤ, -1 ≤ z ∧ z ≤ 1 ∧
    Blocks.blockIndex scale p = ![column + 1, 0, z]

/-- Complete location classification for the fresh tile of either first
critical event: the eighteen-block collar, or the three-block flagpole
column. -/
def InCriticalReplayRegion3 (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) : Prop :=
  InCriticalCollar3 scale column p ∨ InFlagpoleColumn3 scale column p

/-- An occupied cell of the six-block critical region carrying a positive bond
that leaves the region through the indicated north/south macroblock face.

Because the predicate quantifies over `InCriticalBox3`, the port families
automatically cover **all six** blocks, including the four off-slice shadows
at `z = ±1`; there is no separate "off-slice port".  The face displacement
`![0, sign.coefficient, 0]` moves one macroblock in the macro-row direction
and keeps the macro-height, which is why the attachment partner is again a
collar cell at the same height. -/
def IsBoxPort3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) (sign : Geometry.AxisSign)
    (p : Geometry.Position 3) : Prop :=
  InCriticalBox3 scale column p ∧
    ∃ neighbor,
      Bonded law assembly p neighbor ∧
        Blocks.blockIndex scale neighbor =
          Geometry.Position.translate ![0, sign.coefficient, 0]
            (Blocks.blockIndex scale p)

/-- A region cell attached northwards, i.e. across the `+y` macroblock face. -/
abbrev IsNorthPort3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) : Geometry.Position 3 → Prop :=
  IsBoxPort3 scale column law assembly .positive

/-- A region cell attached southwards, i.e. across the `-y` macroblock face. -/
abbrev IsSouthPort3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) : Geometry.Position 3 → Prop :=
  IsBoxPort3 scale column law assembly .negative

/-- Region-complete condition (1) in three dimensions: a positive-bond
component that stays inside the six-block region touches both external port
families.

`Relation.ReflTransGen` is used deliberately, so that the zero-length path is
included: a single cell that is attached across both the north and the south
macroblock face already joins the two finger sides and is already critical. -/
def BoxPortCritical3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) : Prop :=
  ∃ northCell southCell,
    IsNorthPort3 scale column law assembly northCell ∧
      IsSouthPort3 scale column law assembly southCell ∧
        Relation.ReflTransGen
          (Geometry.RestrictedEdge (Bonded law assembly)
            (InCriticalBox3 scale column))
          northCell southCell

/-- Region-complete condition (2): some physical simulator tile has entered
the flagpole macro-column east of the prospective keystone, at one of its
three clean-legal macro-heights.  Compare `InFlagpoleColumn3`: forbidding only
the decoded `z = 0` block would leave the east wrap live through a shadow. -/
def FlagpoleColumnOccupied3 {SimulatorTile : Type*} (scale : ℕ+)
    (column : ℤ)
    (assembly : Configuration (Geometry.Position 3) SimulatorTile) : Prop :=
  ∃ z : ℤ, -1 ≤ z ∧ z ≤ 1 ∧
    Blocks.OccupiedBlock scale assembly ![column + 1, 0, z]

/-- The monotone event used for least-index selection along a placement
run. -/
def CriticalEvent3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) : Prop :=
  BoxPortCritical3 scale column law assembly ∨
    FlagpoleColumnOccupied3 scale column assembly

/-- A local separator is a component-constant two-colouring of the
positive-bond graph *restricted to the six-block region*, with every
north-attached cell on one shore and every south-attached cell on the other.
`bond_constant` says that no positive bond inside the region crosses the
colour boundary, so the colouring really separates the two shores.

The colouring is total on `Geometry.Position 3`; nothing is restricted to the
decoded slice.  The separator is a *certificate produced from graph
consistency*, not from any planar drawing — which is precisely why the
two-dimensional argument survives the change of dimension. -/
structure BoxSeparator3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) where
  color : Geometry.Position 3 → Bool
  bond_constant : ConstraintGraph.EdgeConstant
    (Geometry.RestrictedEdge (Bonded law assembly)
      (InCriticalBox3 scale column)) color
  north : ∀ ⦃p⦄, IsNorthPort3 scale column law assembly p → color p = false
  south : ∀ ⦃p⦄, IsSouthPort3 scale column law assembly p → color p = true

/-- Before the first region-complete critical event, the required local
separator exists.

This is pure component-graph logic, taken verbatim from the existing
dimension-generic machinery in `Tile.Negative.ConstraintGraph`, instantiated
at `α := Geometry.Position 3`: failure of `BoxPortCritical3` says exactly that
no component of the region-restricted positive-bond graph contains both a
north-attached and a south-attached cell, and
`ConstraintGraph.exists_certificate_iff` turns that consistency statement into
a colouring.  No second separator theory, and no three-dimensional geometric
separation argument, is needed or used. -/
theorem exists_boxSeparator3_of_not_boxPortCritical3
    {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState)
    (hnot : ¬BoxPortCritical3 scale column law assembly) :
    Nonempty (BoxSeparator3 scale column law assembly) := by
  let edge := Geometry.RestrictedEdge (Bonded law assembly)
    (InCriticalBox3 scale column)
  let north : Set (Geometry.Position 3) :=
    {p | IsNorthPort3 scale column law assembly p}
  let south : Set (Geometry.Position 3) :=
    {p | IsSouthPort3 scale column law assembly p}
  -- The region-restricted bond relation is symmetric, since bonding is.
  have hsymm : ∀ ⦃x y⦄, edge x y → edge y x := by
    intro x y hxy
    exact ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩
  -- Non-criticality is exactly graph consistency of the two forced sets.
  have hconsistent : ConstraintGraph.Consistent edge north south := by
    intro x hx y hy hpath
    exact hnot ⟨x, y, hx, hy, hpath⟩
  rcases (ConstraintGraph.exists_certificate_iff hsymm north south).mpr
      hconsistent with ⟨color, hconstant, hforcing⟩
  exact ⟨⟨color, hconstant, hforcing.1, hforcing.2⟩⟩

/-- A newly created *external* port bond incident to the fresh tile: some
region cell is bonded across the north or south macroblock face, and the fresh
tile is one of the two endpoints. -/
structure PortIncident3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 3 PortState) (child : Geometry.Position 3)
    (tile : TileType 3 PortState) (sign : Geometry.AxisSign) where
  cell : Geometry.Position 3
  neighbor : Geometry.Position 3
  cell_in_box : InCriticalBox3 scale column cell
  bond_after : Bonded law (before.place child tile) cell neighbor
  neighbor_block : Blocks.blockIndex scale neighbor =
    Geometry.Position.translate ![0, sign.coefficient, 0]
      (Blocks.blockIndex scale cell)
  incident : cell = child ∨ neighbor = child

/-- A newly created *internal* region bond incident to the fresh tile: both
endpoints lie in the six-block region and the fresh tile is one of them. -/
structure InternalIncident3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 3 PortState) (child : Geometry.Position 3)
    (tile : TileType 3 PortState) where
  first : Geometry.Position 3
  second : Geometry.Position 3
  first_in_box : InCriticalBox3 scale column first
  second_in_box : InCriticalBox3 scale column second
  bond_after : Bonded law (before.place child tile) first second
  incident : first = child ∨ second = child

/-- Exhaustive source of a first region-complete box event.

There are exactly three constructors in three dimensions as well: a single
placement can only make the region critical by creating a north-port bond, a
south-port bond, or an internal region bond.  There is deliberately **no**
`±z` port constructor: the six-block region is closed under a macro-height
step of one (a `±z` bond out of a block at height `z ∈ {-1,0,1}` either lands
at height `z' ∈ {-1,0,1}`, hence stays in the region and is `internal`, or
lands at `|z'| = 2`, a macroblock that the clean-map semantics of `plane2In3`
eliminates one layer up).  The port families therefore stay two-sided. -/
inductive BoxCriticalCause3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 3 PortState) (child : Geometry.Position 3)
    (tile : TileType 3 PortState) : Type _ where
  | northPort : PortIncident3 scale column law before child tile .positive →
      BoxCriticalCause3 scale column law before child tile
  | southPort : PortIncident3 scale column law before child tile .negative →
      BoxCriticalCause3 scale column law before child tile
  | internal : InternalIncident3 scale column law before child tile →
      BoxCriticalCause3 scale column law before child tile

/-- Exact one-cell data at the first critical transition of a
three-dimensional simulator run.  The positive parent is recorded as part of
the data, so it genuinely predates the critical tile; it is never
reconstructed after the fact from a post-event path. -/
structure CriticalStepData3 {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) (column : ℤ)
    (before : S.State) (placement : S.Placement)
    (enabled : S.CanAttach before placement.position placement.tile) where
  not_before : ¬CriticalEvent3 scale column S.glue.interactionLaw before.1
  critical_after : CriticalEvent3 scale column S.glue.interactionLaw
    (S.attachState before placement.position placement.tile enabled).1
  parent : Geometry.Position 3
  parent_mem : parent ∈ before.1.support
  parent_bond : Bonded S.glue.interactionLaw
    (S.attachState before placement.position placement.tile enabled).1
    parent placement.position

namespace CriticalStepData3

variable {Label : Type*} [DecidableEq Label] {S : System 3 Label}
  {scale : ℕ+} {column : ℤ} {before : S.State}
  {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}

/-- The successor state named by the stored enabled placement. -/
def after (_data : CriticalStepData3 S scale column before placement enabled) :
    S.State :=
  S.attachState before placement.position placement.tile enabled

/-- The critical placement really lands on an empty site. -/
theorem child_vacant
    (_data : CriticalStepData3 S scale column before placement enabled) :
    Configuration.Vacant before.1 placement.position :=
  enabled.2.1

end CriticalStepData3

/-- Package the chronological fragments on both sides of the first critical
transition of a three-dimensional simulator run. -/
structure FirstCriticalRunData3 {Label : Type*} [DecidableEq Label]
    (S : System 3 Label) (scale : ℕ+) (column : ℤ) where
  final : S.State
  leading : List S.Placement
  trailing : List S.Placement
  before : S.State
  placement : S.Placement
  enabled : S.CanAttach before placement.position placement.tile
  step : CriticalStepData3 S scale column before placement enabled
  leading_run : S.PlacementRun S.seedState leading before
  trailing_run : S.PlacementRun step.after trailing final

/-- Coordinate form of the six-block region: the macro-column is `column - 1`
or `column`, the macro-row is `0`, and the macro-height is one of the three
clean-legal shells. -/
theorem inCriticalBox3_iff_coords (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    InCriticalBox3 scale column p ↔
      (Blocks.blockIndex scale p 0 = column - 1 ∨
          Blocks.blockIndex scale p 0 = column) ∧
        Blocks.blockIndex scale p 1 = 0 ∧
          -1 ≤ Blocks.blockIndex scale p 2 ∧
            Blocks.blockIndex scale p 2 ≤ 1 := by
  constructor
  · rintro ⟨z, hzlower, hzupper, hwest | heast⟩
    · refine ⟨Or.inl ?_, ?_, ?_, ?_⟩ <;> rw [hwest] <;> simp <;> omega
    · refine ⟨Or.inr ?_, ?_, ?_, ?_⟩ <;> rw [heast] <;> simp <;> omega
  · rintro ⟨hx, hy, hzlower, hzupper⟩
    refine ⟨Blocks.blockIndex scale p 2, hzlower, hzupper, ?_⟩
    rcases hx with hx | hx
    · left
      funext i
      fin_cases i <;> simp [hx, hy]
    · right
      funext i
      fin_cases i <;> simp [hx, hy]

/-- Explicit six-fold disjunction: the repaired region really is the six
macroblocks `{column - 1, column} × {0} × {-1, 0, 1}`.  This is the form a
finite macroblock patch (`Finset` of macroblock indices) is built from. -/
theorem inCriticalBox3_iff_six (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 3) :
    InCriticalBox3 scale column p ↔
      Blocks.blockIndex scale p = ![column - 1, 0, -1] ∨
      Blocks.blockIndex scale p = ![column - 1, 0, 0] ∨
      Blocks.blockIndex scale p = ![column - 1, 0, 1] ∨
      Blocks.blockIndex scale p = ![column, 0, -1] ∨
      Blocks.blockIndex scale p = ![column, 0, 0] ∨
      Blocks.blockIndex scale p = ![column, 0, 1] := by
  constructor
  · rintro ⟨z, hzlower, hzupper, hcase⟩
    have hz : z = -1 ∨ z = 0 ∨ z = 1 := by omega
    rcases hz with rfl | rfl | rfl <;> rcases hcase with h | h <;> tauto
  · rintro (h | h | h | h | h | h)
    · exact ⟨-1, by omega, by omega, Or.inl h⟩
    · exact ⟨0, by omega, by omega, Or.inl h⟩
    · exact ⟨1, by omega, by omega, Or.inl h⟩
    · exact ⟨-1, by omega, by omega, Or.inr h⟩
    · exact ⟨0, by omega, by omega, Or.inr h⟩
    · exact ⟨1, by omega, by omega, Or.inr h⟩

end ThreeD

end Negative

end Tile


