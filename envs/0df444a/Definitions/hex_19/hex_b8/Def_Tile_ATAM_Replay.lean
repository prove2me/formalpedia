-- Prove2me | Definitions.hex_19.hex_b8.Def_Tile_ATAM_Replay
-- name    : Tile_ATAM_Replay
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:27:08.432208+00:00
-- url     : https://prove2.me/theorems/19b89f8a-7a99-4e5c-8624-d206f1255e17
-- title:
--   Tile.ATAM.Replay
-- statement:
--   Collision-free replay.
--
--   Definition layer of module `Tile.ATAM.Replay` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/Replay.lean

import Definitions.hex_9d.hex_d0.Def_Tile_ATAM_FiniteRun

namespace Tile

namespace ATAM

/-- One oriented positive-bond step from an already present labeled parent to
a proposed labeled child.  The direction is viewed from the child. -/
def PositiveRouteStep {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState)
    (parent child : Geometry.Position d × TileType d PortState) : Prop :=
  ∃ direction,
    Geometry.Position.translate direction.step child.1 = parent.1 ∧
      0 < bondStrength law child.2 parent.2 direction

/-- A finite labeled route whose consecutive entries have explicitly oriented
positive matching bonds. -/
inductive PositiveLabeledPath {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) :
    (Geometry.Position d × TileType d PortState) →
      List (Geometry.Position d × TileType d PortState) → Prop
  | nil (parent) : PositiveLabeledPath law parent []
  | cons {parent child rest} :
      PositiveRouteStep law parent child →
      PositiveLabeledPath law child rest →
          PositiveLabeledPath law parent (child :: rest)

namespace System

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- At temperature one, one explicitly oriented positive predecessor bond is
enough to enable a fresh inventory tile. -/
theorem CanAttach.of_positiveRouteStep (S : System d Label)
    (htemperature : S.TemperatureOne) (current : S.State)
    {parent child : Geometry.Position d × TileType d (GluePort Label)}
    (hparent : current.1 parent.1 = some parent.2)
    (hchildInventory : child.2 ∈ S.tileSet)
    (hchildFree : Configuration.Vacant current.1 child.1)
    (hroute : PositiveRouteStep S.glue.interactionLaw parent child) :
    S.CanAttach current child.1 child.2 := by
  rcases hroute with ⟨direction, hposition, hstrength⟩
  have hsupport : SupportingSide S.glue.interactionLaw current.1
      child.1 child.2 direction := by
    unfold SupportingSide contribution
    rw [hposition, hparent]
    exact hstrength
  refine ⟨hchildInventory, ?_⟩
  have henabledOne : EnabledAt 1 S.glue.interactionLaw current.1
      child.1 child.2 :=
    (enabledAt_one_iff S.glue.interactionLaw current.1 child.1 child.2).mpr
      ⟨hchildFree, direction, hsupport⟩
  unfold TemperatureOne at htemperature
  simpa only [htemperature] using henabledOne

/-- View one labeled route node as the corresponding chronological system
placement.  This small adapter keeps the exact input list visible to clients
that need a `PlacementRun`, rather than only unlabelled finite production. -/
def placementOfNode (S : System d Label)
    (node : Geometry.Position d × TileType d (GluePort Label)) : S.Placement :=
  ⟨node.1, node.2⟩

@[simp]
theorem placementOfNode_position (S : System d Label)
    (node : Geometry.Position d × TileType d (GluePort Label)) :
    (placementOfNode S node).position = node.1 := rfl

@[simp]
theorem placementOfNode_tile (S : System d Label)
    (node : Geometry.Position d × TileType d (GluePort Label)) :
    (placementOfNode S node).tile = node.2 := rfl

end System

end ATAM

end Tile


