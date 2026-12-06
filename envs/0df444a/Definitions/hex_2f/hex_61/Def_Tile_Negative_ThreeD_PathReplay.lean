-- Prove2me | Definitions.hex_2f.hex_61.Def_Tile_Negative_ThreeD_PathReplay
-- name    : Tile_Negative_ThreeD_PathReplay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:52:24.857537+00:00
-- url     : https://prove2.me/theorems/2f614001-0e43-4a6b-9251-4f59e92aa57b
-- title:
--   Tile.Negative.ThreeD.PathReplay
-- statement:
--   Route extraction and critical replay for a three-dimensional simulator.
--
--   Definition layer of module `Tile.Negative.ThreeD.PathReplay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/ThreeD/PathReplay.lean

import Definitions.hex_ca.hex_9b.Def_Tile_Negative_ThreeD_Replay
import Definitions.hex_be.hex_cc.Def_Tile_Negative_ThreeD_DoubleWindowClassify
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

namespace Tile

namespace Negative

namespace ThreeD

open ATAM

open Witness.T18

/-- The positive binding graph of a three-dimensional assembly, restricted to
the six macroblocks of the repaired critical region.

Restricting to `InCriticalBox3` rather than to the drawn plane is what makes
the extracted route able to pass through a `z = ±1` shadow of the keystone
column: such a shadow is an ordinary vertex here, and a vertical bond between
two shells of the same macro-column is an ordinary edge. -/
def criticalBoxBindingGraph3 {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) :
    SimpleGraph (Geometry.Position 3) where
  Adj := Geometry.RestrictedEdge (Bonded law assembly)
    (InCriticalBox3 scale column)
  symm := ⟨by
    intro first second hedge
    exact ⟨hedge.2.1, hedge.1, hedge.2.2.symm⟩⟩
  loopless := ⟨by
    intro p hedge
    exact hedge.2.2.adjacent.ne rfl⟩

@[simp]
theorem criticalBoxBindingGraph3_adj {PortState : Type*}
    (scale : ℕ+) (column : ℤ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState) (first second : Geometry.Position 3) :
    (criticalBoxBindingGraph3 scale column law assembly).Adj first second ↔
      Geometry.RestrictedEdge (Bonded law assembly)
        (InCriticalBox3 scale column) first second :=
  Iff.rfl

/-- The two possible retained copies of a first critical placement in three
dimensions.  In the right case the source coordinates belong to the translated
window and are normalized back into the first window's frame.

Nothing in this definition mentions the macro-height: the pumping displacement
is horizontal, so a critical placement in a `z = ±1` shadow is transported by
exactly the same vector as one in the drawn plane, and the vacancy obligation
is the same statement about the same hybrid. -/
inductive CriticalReplayAnchor3
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {column : ℤ}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale column before placement enabled)
    (window : Geometry.Window 3) (translation : Geometry.Position 3) : Type
  | left
      (parent_side : window data.parent = false)
      (child_vacant : Configuration.Vacant
        (Movies.hybridRaw window translation before.1 before.1)
        placement.position) :
      CriticalReplayAnchor3 data window translation
  | right
      (parent_side : (window.translate translation) data.parent = true)
      (child_vacant : Configuration.Vacant
        (Movies.hybridRaw window translation before.1 before.1)
        (Movies.normalizePosition translation placement.position)) :
      CriticalReplayAnchor3 data window translation

namespace CriticalReplayAnchor3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData3 S scale column before placement enabled}
  {window : Geometry.Window 3} {translation : Geometry.Position 3}

/-- Physical location at which the retained copy of the critical tile is
replayed. -/
def childPosition
    (anchor : CriticalReplayAnchor3 data window translation) :
    Geometry.Position 3 :=
  match anchor with
  | .left _ _ => placement.position
  | .right _ _ => Movies.normalizePosition translation placement.position

/-- Build the untranslated anchor from the exact forward-copy vacancy. -/
def leftOfForwardVacant
    (hparent : window data.parent = false)
    (hforward : Configuration.Vacant before.1
      (Geometry.Position.translate translation placement.position)) :
    CriticalReplayAnchor3 data window translation :=
  .left hparent (Movies.hybridRaw_vacant_original window translation
    before.1 before.1 placement.position data.child_vacant hforward)

/-- Build the translated-back anchor from the exact backward-copy vacancy. -/
def rightOfBackwardVacant
    (hparent : (window.translate translation) data.parent = true)
    (hbackward : Configuration.Vacant before.1
      (Movies.normalizePosition translation placement.position)) :
    CriticalReplayAnchor3 data window translation :=
  .right hparent (Movies.hybridRaw_vacant_normalized window translation
    before.1 before.1 placement.position hbackward data.child_vacant)

end CriticalReplayAnchor3

/-- A simple full-dimensional route from an external north port of the
repaired region to an external south port.  Its only vertex not known to
predate the critical event is the fresh tile, and that tile occurs exactly
once.

Two fields are three-dimensional.  `support_in_collar` lands in the
eighteen-block collar rather than in a six-cell planar collar, so a route
vertex is allowed to sit in a `z = ±1` shadow; and the two `*_block` fields use
the macroblock step `![0, sign.coefficient, 0]`, which fixes the macro-height
of each external partner to that of its own port cell.  Nothing here asserts
that any shadow is empty, and nothing restricts the route to the drawn
plane. -/
structure CriticalPortRoute3
    {Label : Type*} [DecidableEq Label]
    {S : System 3 Label} {scale : ℕ+} {column : ℤ}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData3 S scale column before placement enabled) where
  northCell : Geometry.Position 3
  northOutside : Geometry.Position 3
  southCell : Geometry.Position 3
  southOutside : Geometry.Position 3
  northCell_in_box : InCriticalBox3 scale column northCell
  southCell_in_box : InCriticalBox3 scale column southCell
  northBond : Bonded S.glue.interactionLaw data.after.1
    northCell northOutside
  southBond : Bonded S.glue.interactionLaw data.after.1
    southCell southOutside
  northOutside_block : Blocks.blockIndex scale northOutside =
    Geometry.Position.translate
      ![0, Geometry.AxisSign.positive.coefficient, 0]
      (Blocks.blockIndex scale northCell)
  southOutside_block : Blocks.blockIndex scale southOutside =
    Geometry.Position.translate
      ![0, Geometry.AxisSign.negative.coefficient, 0]
      (Blocks.blockIndex scale southCell)
  route : (bindingGraph S.glue.interactionLaw data.after.1).Walk
    northOutside southOutside
  route_isPath : route.IsPath
  support_kind : ∀ p ∈ route.support,
    p = northOutside ∨ InCriticalBox3 scale column p ∨ p = southOutside
  support_in_collar : ∀ p ∈ route.support,
    InCriticalCollar3 scale column p
  child_mem : placement.position ∈ route.support

namespace CriticalPortRoute3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData3 S scale column before placement enabled}

/-- The simple route segment directed from the critical tile toward the north
external port. -/
def northward (route : CriticalPortRoute3 data) :
    (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position route.northOutside :=
  (route.route.takeUntil placement.position route.child_mem).reverse

/-- The simple route segment directed from the critical tile toward the south
external port. -/
def southward (route : CriticalPortRoute3 data) :
    (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position route.southOutside :=
  route.route.dropUntil placement.position route.child_mem

/-- A labelled copy of one simple route segment.  Every listed tile is an old prefix
tile: `old_values` rolls the value back across the critical placement,
so the list contains no post-event information.  The critical tile is the
occupied parent of the chain and is deliberately *not* an entry of the list. -/
structure LabeledContinuation3
    (route : CriticalPortRoute3 data)
    {endpoint : Geometry.Position 3}
    (walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint) where
  tail : List (Geometry.Position 3 × TileType 3 (GluePort Label))
  positions : tail.map Prod.fst = walk.support.tail
  chain : PositiveLabeledPath S.glue.interactionLaw
    (placement.position, placement.tile) tail
  values_after : ∀ node ∈ tail, data.after.1 node.1 = some node.2
  positions_nodup : (tail.map Prod.fst).Nodup
  old_values : ∀ node ∈ tail, before.1 node.1 = some node.2
  inventory : ∀ node ∈ tail, node.2 ∈ S.tileSet

end CriticalPortRoute3

/-- Exactly what the critical replay route needs to know about the Figure-5
window pair of the three-dimensional double window.

* `first_bond_constant` / `second_bond_constant`: neither window separates a
  live positive bond with one endpoint in the six-block region.  This is what
  lets a route vertex inherit its side from the endpoint of its segment, and it
  is stated for the region including its four off-slice shadows.
* `first_offRow` / `second_offRow`: away from macro-row zero each window is the
  bare southeast slab.  `southeastBase3` does not read the macro-height, which
  is why one statement covers every shell of a port row. -/
structure CriticalRouteWindow3 {PortState : Type*} (scale : ℕ+) (repeats : ℕ)
    (cut delta : ℤ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 3 PortState)
    (descriptor : Geometry.Window.FiniteOverride 3) : Prop where
  first_bond_constant : ∀ ⦃inside outside : Geometry.Position 3⦄,
    InCriticalBox3 scale ((repeats : ℤ) + 1) inside →
      Bonded law assembly inside outside →
        descriptor.toWindow inside = descriptor.toWindow outside
  second_bond_constant : ∀ ⦃inside outside : Geometry.Position 3⦄,
    InCriticalBox3 scale ((repeats : ℤ) + 1) inside →
      Bonded law assembly inside outside →
        (descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow inside =
          (descriptor.translate
            (Blocks.scaleVector scale ![delta, 0, 0])).toWindow outside
  first_offRow : ∀ ⦃p : Geometry.Position 3⦄,
    Blocks.blockIndex scale p 1 ≠ 0 →
      descriptor.toWindow p =
        southeastBase3 (Blocks.scaleInt scale * cut) 0 p
  second_offRow : ∀ ⦃p : Geometry.Position 3⦄,
    Blocks.blockIndex scale p 1 ≠ 0 →
      (descriptor.translate
          (Blocks.scaleVector scale ![delta, 0, 0])).toWindow p =
        southeastBase3 (Blocks.scaleInt scale * (cut + delta)) 0 p

namespace CriticalPortRoute3

section Figure4Route

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {shape : Shape} {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {descriptor : Geometry.Window.FiniteOverride 3}
  {data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
    before placement enabled}

/-- Endpoint reached by copying old prefix tiles after the critical tile.  Which
of the two directed halves is replayed is dictated by the retained parent, not
by a choice made after seeing where the copy lands. -/
def replayExitPosition3
    (route : CriticalPortRoute3 data)
    (anchor : CriticalReplayAnchor3 data descriptor.toWindow
      (Blocks.scaleVector scale ![delta, 0, 0])) :
    Geometry.Position 3 :=
  match anchor with
  | .left _ _ => route.southOutside
  | .right _ _ => Movies.normalizePosition
      (Blocks.scaleVector scale ![delta, 0, 0]) route.northOutside

end Figure4Route

end CriticalPortRoute3

namespace CriticalReplayAnchor3

variable {Label : Type*} [DecidableEq Label]
  {S : System 3 Label} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {shape : Shape} {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {descriptor : Geometry.Window.FiniteOverride 3}
  {data : CriticalStepData3 S scale ((repeats : ℤ) + 1)
    before placement enabled}

end CriticalReplayAnchor3

end ThreeD

end Negative

end Tile


