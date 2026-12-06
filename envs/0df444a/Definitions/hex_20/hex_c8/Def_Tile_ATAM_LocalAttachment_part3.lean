-- Prove2me | Definitions.hex_20.hex_c8.Def_Tile_ATAM_LocalAttachment_part3
-- name    : Tile_ATAM_LocalAttachment_part3
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:18:29.457307+00:00
-- url     : https://prove2.me/theorems/20c8c348-988c-4e36-bff1-1f4a143b2b5e
-- title:
--   Tile.ATAM.LocalAttachment (part 3)
-- statement:
--   Local aTAM attachment strength.
--
--   Part 3 of the definition layer of module `Tile.ATAM.LocalAttachment` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/LocalAttachment.lean

import Definitions.hex_7f.hex_94.Def_Tile_ATAM_LocalAttachment_part2
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert

namespace Tile

namespace ATAM

/-- Immutable extension can only add new nonnegative local contributions. -/
theorem contribution_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    contribution law small p tile e ≤ contribution law large p tile e := by
  unfold contribution
  cases hsmall : small (Geometry.Position.translate e.step p) with
  | none => simp
  | some neighbor =>
      have hlarge : large (Geometry.Position.translate e.step p) = some neighbor :=
        hsub _ neighbor hsmall
      simp [hlarge]

/-- Total attachment strength is monotone under immutable extension. -/
theorem attachmentStrength_mono {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    (hsub : Configuration.IsSubconfiguration small large)
    (p : Geometry.Position d) (tile : TileType d PortState) :
    attachmentStrength law small p tile ≤
      attachmentStrength law large p tile := by
  unfold attachmentStrength
  exact Finset.sum_le_sum fun e _ => contribution_mono hsub p tile e

/-- An enabled placement remains enabled in every extension that leaves its
target cell vacant. -/
theorem EnabledAt.mono {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (henabled : EnabledAt temperature law small p tile)
    (hsub : Configuration.IsSubconfiguration small large)
    (hfree : Configuration.Vacant large p) :
    EnabledAt temperature law large p tile :=
  ⟨hfree, henabled.2.trans (attachmentStrength_mono hsub p tile)⟩

end ATAM

end Tile


