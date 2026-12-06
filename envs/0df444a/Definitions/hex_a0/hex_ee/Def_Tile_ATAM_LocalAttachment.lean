-- Prove2me | Definitions.hex_a0.hex_ee.Def_Tile_ATAM_LocalAttachment
-- name    : Tile_ATAM_LocalAttachment
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:15:57.497197+00:00
-- url     : https://prove2.me/theorems/a0ee5073-d8cc-4c74-861e-478789f7ae28
-- title:
--   Tile.ATAM.LocalAttachment
-- statement:
--   Local aTAM attachment strength.
--
--   Definition layer of module `Tile.ATAM.LocalAttachment` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/ATAM/LocalAttachment.lean

import Definitions.hex_af.hex_6c.Def_Tile_ATAM_TileType
import Definitions.hex_a2.hex_30.Def_Tile_Assembly_GridConfiguration
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Tile

namespace ATAM

/-- Raw grid placements of fixed-orientation tile types. -/
abbrev RawAssembly (d : ℕ) (PortState : Type*) :=
  Configuration (Geometry.Position d) (TileType d PortState)

/-- Contribution of one candidate direction from the currently occupied
neighbor, or zero when that neighbor is absent. -/
def contribution {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : ℕ :=
  match assembly (Geometry.Position.translate e.step p) with
  | none => 0
  | some neighbor => bondStrength law tile neighbor e

/-- Total strength initially formed by a candidate placement. -/
def attachmentStrength {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : ℕ :=
  ∑ e, contribution law assembly p tile e

/-- The local threshold test, kept distinct from the paper-facing global
stable-extension definition. -/
def EnabledAt {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  Configuration.Vacant assembly p ∧
    temperature ≤ attachmentStrength law assembly p tile

/-- One direction contributes positive matching strength. -/
def SupportingSide {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) : Prop :=
  0 < contribution law assembly p tile e

/-- A finite sum of nonnegative side strengths is positive exactly when some
side is positive. -/
theorem attachmentStrength_pos_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    0 < attachmentStrength law assembly p tile ↔
      ∃ e, SupportingSide law assembly p tile e := by
  classical
  unfold attachmentStrength SupportingSide
  simpa using
    (Finset.sum_pos_iff_of_nonneg
      (s := Finset.univ)
      (f := fun e => contribution law assembly p tile e)
      (fun _ _ => Nat.zero_le _))

/-- At temperature one, the local threshold test is equivalent to vacancy plus
one positive supporting side. Multiple sides may still bond simultaneously. -/
theorem enabledAt_one_iff {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    EnabledAt 1 law assembly p tile ↔
      Configuration.Vacant assembly p ∧
        ∃ e, SupportingSide law assembly p tile e := by
  unfold EnabledAt
  rw [show 1 ≤ attachmentStrength law assembly p tile ↔
      0 < attachmentStrength law assembly p tile by omega]
  rw [attachmentStrength_pos_iff]

end ATAM

end Tile


