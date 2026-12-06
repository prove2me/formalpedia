-- Prove2me | Definitions.hex_ac.hex_be.Def_Tile_Negative_Critical
-- name    : Tile_Negative_Critical
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:16:07.998775+00:00
-- url     : https://prove2.me/theorems/acbe5e5c-0e0c-4544-8e2c-c9a66d139e0a
-- title:
--   Tile.Negative.Critical
-- statement:
--   Region-complete critical events.
--
--   Definition layer of module `Tile.Negative.Critical` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/Critical.lean

import Definitions.hex_e4.hex_22.Def_Tile_Negative_ConstraintGraph
import Definitions.hex_21.hex_25.Def_Tile_Blocks_Clean
import Definitions.hex_47.hex_0c.Def_Tile_Witness_T18_Shape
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

open ATAM

open Witness.T18

/-- Physical cells in the prospective keystone macroblock or its immediate
western neighbor. -/
def InCriticalBox (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 2) : Prop :=
  Blocks.blockIndex scale p = point (column - 1) 0 ∨
    Blocks.blockIndex scale p = point column 0

/-- The two critical-box columns together with their north/south port rows.
This finite macroblock collar is the complete 2D location family for a first
box event and its external attachment partner. -/
def InCriticalCollar (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 2) : Prop :=
  ∃ y : ℤ, -1 ≤ y ∧ y ≤ 1 ∧
    (Blocks.blockIndex scale p = point (column - 1) y ∨
      Blocks.blockIndex scale p = point column y)

/-- Complete location classification for the fresh tile of either first
critical event: the box-and-port collar or the flagpole macroblock. -/
def InCriticalReplayRegion (scale : ℕ+) (column : ℤ)
    (p : Geometry.Position 2) : Prop :=
  InCriticalCollar scale column p ∨
    Blocks.blockIndex scale p = point (column + 1) 0

/-- An occupied critical-box cell with a positive bond through the indicated
north/south macroblock face.  The neighbor lies outside the box pair; the
path vertices themselves remain inside it. -/
def IsBoxPort {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) (sign : Geometry.AxisSign)
    (p : Geometry.Position 2) : Prop :=
  InCriticalBox scale column p ∧
    ∃ neighbor,
      Bonded law assembly p neighbor ∧
        Blocks.blockIndex scale neighbor =
          Geometry.Position.translate (point 0 sign.coefficient)
            (Blocks.blockIndex scale p)

abbrev IsNorthPort {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) : Geometry.Position 2 → Prop :=
  IsBoxPort scale column law assembly .positive

abbrev IsSouthPort {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) : Geometry.Position 2 → Prop :=
  IsBoxPort scale column law assembly .negative

/-- Strengthened region-complete version of the first critical event: a
positive-bond component inside the two-column box touches both external port
families.  `ReflTransGen.refl` deliberately counts a single cell attached
through both faces. -/
def BoxPortCritical {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) : Prop :=
  ∃ northCell southCell,
    IsNorthPort scale column law assembly northCell ∧
      IsSouthPort scale column law assembly southCell ∧
        Relation.ReflTransGen
          (Geometry.RestrictedEdge (Bonded law assembly)
            (InCriticalBox scale column))
          northCell southCell

/-- The second printed critical event: some physical simulator tile has
entered the flagpole macroblock immediately east of the prospective keystone
column. -/
def FlagpoleBlockOccupied {SimulatorTile : Type*} (scale : ℕ+)
    (column : ℤ)
    (assembly : Configuration (Geometry.Position 2) SimulatorTile) : Prop :=
  Blocks.OccupiedBlock scale assembly (point (column + 1) 0)

/-- The event used for least-index selection. -/
def CriticalEvent {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) : Prop :=
  BoxPortCritical scale column law assembly ∨
    FlagpoleBlockOccupied scale column assembly

/-- A local separator is a component-constant coloring of the positive-bond
graph inside the critical box, with all north ports on one shore and all
south ports on the other. -/
structure BoxSeparator {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) where
  color : Geometry.Position 2 → Bool
  bond_constant : ConstraintGraph.EdgeConstant
    (Geometry.RestrictedEdge (Bonded law assembly)
      (InCriticalBox scale column)) color
  north : ∀ ⦃p⦄, IsNorthPort scale column law assembly p → color p = false
  south : ∀ ⦃p⦄, IsSouthPort scale column law assembly p → color p = true

/-- Before the first region-complete critical event, the required local
separator exists by pure component graph logic. -/
theorem exists_boxSeparator_of_not_boxPortCritical
    {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState)
    (hnot : ¬BoxPortCritical scale column law assembly) :
    Nonempty (BoxSeparator scale column law assembly) := by
  let edge := Geometry.RestrictedEdge (Bonded law assembly)
    (InCriticalBox scale column)
  let north : Set (Geometry.Position 2) :=
    {p | IsNorthPort scale column law assembly p}
  let south : Set (Geometry.Position 2) :=
    {p | IsSouthPort scale column law assembly p}
  have hsymm : ∀ ⦃x y⦄, edge x y → edge y x := by
    intro x y hxy
    exact ⟨hxy.2.1, hxy.1, hxy.2.2.symm⟩
  have hconsistent : ConstraintGraph.Consistent edge north south := by
    intro x hx y hy hpath
    exact hnot ⟨x, y, hx, hy, hpath⟩
  rcases (ConstraintGraph.exists_certificate_iff hsymm north south).mpr
      hconsistent with ⟨color, hconstant, hforcing⟩
  exact ⟨⟨color, hconstant, hforcing.1, hforcing.2⟩⟩

/-- A newly created external port bond incident to the fresh tile. -/
structure PortIncident {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 2 PortState) (child : Geometry.Position 2)
    (tile : TileType 2 PortState) (sign : Geometry.AxisSign) where
  cell : Geometry.Position 2
  neighbor : Geometry.Position 2
  cell_in_box : InCriticalBox scale column cell
  bond_after : Bonded law (before.place child tile) cell neighbor
  neighbor_block : Blocks.blockIndex scale neighbor =
    Geometry.Position.translate (point 0 sign.coefficient)
      (Blocks.blockIndex scale cell)
  incident : cell = child ∨ neighbor = child

/-- A newly created internal critical-box bond incident to the fresh tile. -/
structure InternalIncident {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 2 PortState) (child : Geometry.Position 2)
    (tile : TileType 2 PortState) where
  first : Geometry.Position 2
  second : Geometry.Position 2
  first_in_box : InCriticalBox scale column first
  second_in_box : InCriticalBox scale column second
  bond_after : Bonded law (before.place child tile) first second
  incident : first = child ∨ second = child

/-- Exhaustive source of a first region-complete box event. -/
inductive BoxCriticalCause {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (before : RawAssembly 2 PortState) (child : Geometry.Position 2)
    (tile : TileType 2 PortState) : Type _ where
  | northPort : PortIncident scale column law before child tile .positive →
      BoxCriticalCause scale column law before child tile
  | southPort : PortIncident scale column law before child tile .negative →
      BoxCriticalCause scale column law before child tile
  | internal : InternalIncident scale column law before child tile →
      BoxCriticalCause scale column law before child tile

/-- Exact one-cell data at the first critical transition.  In particular, the
positive parent predates the critical tile; it is not reconstructed from a
post-event path. -/
structure CriticalStepData {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+) (column : ℤ)
    (before : S.State) (placement : S.Placement)
    (enabled : S.CanAttach before placement.position placement.tile) where
  not_before : ¬CriticalEvent scale column S.glue.interactionLaw before.1
  critical_after : CriticalEvent scale column S.glue.interactionLaw
    (S.attachState before placement.position placement.tile enabled).1
  parent : Geometry.Position 2
  parent_mem : parent ∈ before.1.support
  parent_bond : Bonded S.glue.interactionLaw
    (S.attachState before placement.position placement.tile enabled).1
    parent placement.position

namespace CriticalStepData

variable {Label : Type*} [DecidableEq Label] {S : System 2 Label}
  {scale : ℕ+} {column : ℤ} {before : S.State}
  {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}

/-- The successor state named by the stored enabled placement. -/
def after (_data : CriticalStepData S scale column before placement enabled) :
    S.State :=
  S.attachState before placement.position placement.tile enabled

theorem child_vacant
    (_data : CriticalStepData S scale column before placement enabled) :
    Configuration.Vacant before.1 placement.position :=
  enabled.2.1

end CriticalStepData

/-- Package the chronological fragments on both sides of the first critical
transition. -/
structure FirstCriticalRunData {Label : Type*} [DecidableEq Label]
    (S : System 2 Label) (scale : ℕ+) (column : ℤ) where
  final : S.State
  leading : List S.Placement
  trailing : List S.Placement
  before : S.State
  placement : S.Placement
  enabled : S.CanAttach before placement.position placement.tile
  step : CriticalStepData S scale column before placement enabled
  leading_run : S.PlacementRun S.seedState leading before
  trailing_run : S.PlacementRun step.after trailing final

end Negative

end Tile


