-- Prove2me | Definitions.hex_c6.hex_77.Def_Tile_ATAM_Locality_part2
-- name    : Tile_ATAM_Locality_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T19:39:10.992296+00:00
-- url     : https://prove2.me/theorems/c6770303-3963-412e-be9c-986d3124e3f7
-- title:
--   Tile.ATAM.Locality (part 2)
-- statement:
--   Finite locality of attachment.
--
--   Part 2 of the definition layer of module `Tile.ATAM.Locality` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: definitions, structures, instances and definition-supporting lemmas of the module that the Theorem 1.3 nodes need and the earlier parts do not contain, verbatim and in source order. It imports the earlier parts its declarations use and declares none of their names.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/ATAM/Locality.lean

import Definitions.hex_14.hex_22.Def_Tile_ATAM_Locality
import Definitions.hex_74.hex_40.Def_Tile_ATAM_Sequence_part3
import Mathlib.Algebra.BigOperators.Group.Finset.Defs
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Logic.Relation

namespace Tile

namespace ATAM

@[simp]
theorem mem_attachmentRegion_self {d : ℕ} (p : Geometry.Position d) :
    p ∈ attachmentRegion p :=
  Finset.mem_insert_self _ _

theorem mem_attachmentRegion_neighbor {d : ℕ}
    (p : Geometry.Position d) (direction : Geometry.Direction d) :
    Geometry.Position.translate direction.step p ∈ attachmentRegion p := by
  apply Finset.mem_insert_of_mem
  exact Finset.mem_image.mpr ⟨direction, Finset.mem_univ _, rfl⟩

theorem SameAttachmentView.center {d : ℕ} {PortState : Type*}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p) : small p = large p :=
  h p (mem_attachmentRegion_self p)

theorem SameAttachmentView.neighbor {d : ℕ} {PortState : Type*}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (direction : Geometry.Direction d) :
    small (Geometry.Position.translate direction.step p) =
      large (Geometry.Position.translate direction.step p) :=
  h _ (mem_attachmentRegion_neighbor p direction)

/-- One-face contributions depend only on the corresponding neighbor cell. -/
theorem contribution_eq_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) (direction : Geometry.Direction d) :
    contribution law small p tile direction =
      contribution law large p tile direction := by
  unfold contribution
  rw [h.neighbor direction]

/-- Total attachment strength is determined by the finite attachment view. -/
theorem attachmentStrength_eq_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) :
    attachmentStrength law small p tile =
      attachmentStrength law large p tile := by
  unfold attachmentStrength
  apply Finset.sum_congr rfl
  intro direction _
  exact contribution_eq_of_sameAttachmentView h tile direction

/-- Enabledness is exactly invariant under equality of the finite attachment
view. -/
theorem enabledAt_iff_of_sameAttachmentView
    {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {small large : RawAssembly d PortState} {p : Geometry.Position d}
    (h : SameAttachmentView small large p)
    (tile : TileType d PortState) :
    EnabledAt temperature law small p tile ↔
      EnabledAt temperature law large p tile := by
  unfold EnabledAt Configuration.Vacant
  rw [h.center, attachmentStrength_eq_of_sameAttachmentView h tile]

namespace System.OmegaSequence

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

/-- Every attachment view in an omega result agrees with all sufficiently
late finite stages. -/
theorem eventually_sameAttachmentView (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    (p : Geometry.Position d) :
    ∃ N, ∀ n, N ≤ n →
      SameAttachmentView (run.state n).1 (run.limitRaw S) p := by
  rcases run.finite_eventually_eq_limitRaw S (attachmentRegion p) with ⟨N, hN⟩
  exact ⟨N, fun n hn q hq => hN n hn q hq⟩

/-- Any inventory tile enabled at an omega limit was already enabled at all
sufficiently late finite stages.  This is finite locality, not fairness. -/
theorem canAttach_eventually_of_limit (S : System d Label)
    {initial : S.State} (run : S.OmegaSequence initial)
    {p : Geometry.Position d}
    {tile : TileType d (GluePort Label)}
    (hattach : S.CanAttach (run.limitState S) p tile) :
    ∃ N, ∀ n, N ≤ n → S.CanAttach (run.state n) p tile := by
  rcases run.eventually_sameAttachmentView S p with ⟨N, hN⟩
  refine ⟨N, ?_⟩
  intro n hn
  refine ⟨hattach.1, ?_⟩
  apply (enabledAt_iff_of_sameAttachmentView (hN n hn) tile).mpr
  exact hattach.2

end System.OmegaSequence

end ATAM

end Tile


