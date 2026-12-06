-- Prove2me | Definitions.hex_23.hex_55.Def_Tile_Negative_PathReplay
-- name    : Tile_Negative_PathReplay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:46:21.695821+00:00
-- url     : https://prove2.me/theorems/2355f55b-fc10-4df1-bdc7-2fe5b0fe5fae
-- title:
--   Tile.Negative.PathReplay
-- statement:
--   Finite route through the first critical tile.
--
--   Definition layer of module `Tile.Negative.PathReplay` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`: the module's definitions, structures and instances needed by the paper-1 nodes, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/Negative/PathReplay.lean

import Definitions.hex_cf.hex_97.Def_Tile_Negative_Replay
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

namespace Tile

namespace Negative

open ATAM

/-- Two physical assemblies agree on both horizontal arm macro-rows.  The
replay route lives in rows `-1..1`; exposing this invariant prevents the later
target-shape classification from relying on a picture of untouched arms. -/
def ArmRowsUnchanged {Label : Type*} (scale : ℕ+)
    (before after : RawAssembly 2 (GluePort Label)) : Prop :=
  ∀ p, (Blocks.blockIndex scale p 1 = 3 ∨
      Blocks.blockIndex scale p 1 = -3) →
    after p = before p

/-- The positive binding graph restricted to the two critical macroblocks. -/
def criticalBoxBindingGraph {PortState : Type*} (scale : ℕ+) (column : ℤ)
    (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) :
    SimpleGraph (Geometry.Position 2) where
  Adj := Geometry.RestrictedEdge (Bonded law assembly)
    (InCriticalBox scale column)
  symm := ⟨by
    intro first second hedge
    exact ⟨hedge.2.1, hedge.1, hedge.2.2.symm⟩⟩
  loopless := ⟨by
    intro p hedge
    exact hedge.2.2.adjacent.ne rfl⟩

@[simp]
theorem criticalBoxBindingGraph_adj {PortState : Type*}
    (scale : ℕ+) (column : ℤ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly 2 PortState) (first second : Geometry.Position 2) :
    (criticalBoxBindingGraph scale column law assembly).Adj first second ↔
      Geometry.RestrictedEdge (Bonded law assembly)
        (InCriticalBox scale column) first second :=
  Iff.rfl

/-- A simple full-dimensional route from an external north port to an
external south port.  Its only vertex not known to predate the event is the
fresh critical tile, and that tile occurs exactly once. -/
structure CriticalPortRoute
    {Label : Type*} [DecidableEq Label]
    {S : System 2 Label} {scale : ℕ+} {column : ℤ}
    {before : S.State} {placement : S.Placement}
    {enabled : S.CanAttach before placement.position placement.tile}
    (data : CriticalStepData S scale column before placement enabled) where
  northCell : Geometry.Position 2
  northOutside : Geometry.Position 2
  southCell : Geometry.Position 2
  southOutside : Geometry.Position 2
  northCell_in_box : InCriticalBox scale column northCell
  southCell_in_box : InCriticalBox scale column southCell
  northBond : Bonded S.glue.interactionLaw data.after.1
    northCell northOutside
  southBond : Bonded S.glue.interactionLaw data.after.1
    southCell southOutside
  northOutside_block : Blocks.blockIndex scale northOutside =
    Geometry.Position.translate (Witness.T18.point 0 1)
      (Blocks.blockIndex scale northCell)
  southOutside_block : Blocks.blockIndex scale southOutside =
    Geometry.Position.translate (Witness.T18.point 0 (-1))
      (Blocks.blockIndex scale southCell)
  route : (bindingGraph S.glue.interactionLaw data.after.1).Walk
    northOutside southOutside
  route_isPath : route.IsPath
  support_kind : ∀ p ∈ route.support,
    p = northOutside ∨ InCriticalBox scale column p ∨ p = southOutside
  support_in_collar : ∀ p ∈ route.support,
    InCriticalCollar scale column p
  child_mem : placement.position ∈ route.support

namespace CriticalPortRoute

variable {Label : Type*} [DecidableEq Label]
  {S : System 2 Label} {scale : ℕ+} {column : ℤ}
  {before : S.State} {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData S scale column before placement enabled}

/-- The simple route segment directed from the critical tile toward the
north external port. -/
def northward (route : CriticalPortRoute data) :
    (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position route.northOutside :=
  (route.route.takeUntil placement.position route.child_mem).reverse

/-- The simple route segment directed from the critical tile toward the
south external port. -/
def southward (route : CriticalPortRoute data) :
    (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position route.southOutside :=
  route.route.dropUntil placement.position route.child_mem

/-- A labeled copy of one simple route segment.  Every listed tile is an old prefix
tile; the critical tile is the occupied parent and is not repeated in
the list. -/
structure LabeledContinuation
    (route : CriticalPortRoute data)
    {endpoint : Geometry.Position 2}
    (walk : (bindingGraph S.glue.interactionLaw data.after.1).Walk
      placement.position endpoint) where
  tail : List (Geometry.Position 2 × TileType 2 (GluePort Label))
  positions : tail.map Prod.fst = walk.support.tail
  chain : PositiveLabeledPath S.glue.interactionLaw
    (placement.position, placement.tile) tail
  values_after : ∀ node ∈ tail, data.after.1 node.1 = some node.2
  positions_nodup : (tail.map Prod.fst).Nodup
  old_values : ∀ node ∈ tail, before.1 node.1 = some node.2
  inventory : ∀ node ∈ tail, node.2 ∈ S.tileSet

section Figure4Route

variable {repeats : ℕ} {cut delta : ℤ} {shape : Witness.T18.Shape}
  {data : CriticalStepData S scale ((repeats : ℤ) + 1)
    before placement enabled}

/-- Endpoint reached by copying old prefix tiles after the critical tile. -/
def replayExitPosition
    (route : CriticalPortRoute data)
    (context : Figure4PrefixGeometry scale repeats cut delta
      S.glue.interactionLaw before.1 shape)
    (anchor : CriticalReplayAnchor data context.firstDescriptor.toWindow
      (Blocks.scaleVector scale (Witness.T18.point delta 0))) :
    Geometry.Position 2 :=
  match anchor with
  | .left _ _ => route.southOutside
  | .right _ _ => Movies.normalizePosition
      (Blocks.scaleVector scale (Witness.T18.point delta 0))
      route.northOutside

end Figure4Route

end CriticalPortRoute

namespace CriticalReplayAnchor

variable {Label : Type*} [DecidableEq Label]
  {S : System 2 Label} {scale : ℕ+} {repeats : ℕ} {cut delta : ℤ}
  {shape : Witness.T18.Shape} {before : S.State}
  {placement : S.Placement}
  {enabled : S.CanAttach before placement.position placement.tile}
  {data : CriticalStepData S scale ((repeats : ℤ) + 1)
    before placement enabled}

end CriticalReplayAnchor

/-- Complete target-coordinate classification of the first illegal physical
macroblock reached by Figure-7 replay. -/
def Figure7Forbidden (top bottom : ℕ)
    (p : Geometry.Position 2) : Prop :=
  Witness.T18.upperExitFamily bottom p ∨
    Witness.T18.lowerExitFamily top p ∨
      Witness.T18.tailExitFamily top bottom p

end Negative

end Tile


