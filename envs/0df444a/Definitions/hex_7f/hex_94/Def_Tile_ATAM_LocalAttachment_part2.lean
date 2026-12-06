-- Prove2me | Definitions.hex_7f.hex_94.Def_Tile_ATAM_LocalAttachment_part2
-- name    : Tile_ATAM_LocalAttachment_part2
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-22T00:03:53.716984+00:00
-- url     : https://prove2.me/theorems/7f94db38-b698-478a-a3db-05ce156ea8ab
-- title:
--   Tile.ATAM.LocalAttachment (part 2)
-- statement:
--   Local aTAM attachment strength.
--
--   Second part of the definition layer of module `Tile.ATAM.LocalAttachment` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `142ce52f3`. The first part, `Tile_ATAM_LocalAttachment`, was published with the MRW20 layer and holds the declarations of this module that MRW20 needed; this part adds, verbatim and in source order, the definitions, structures, instances and definition-supporting lemmas of the module that the paper-1 nodes need and the first part does not contain. It imports the first part and declares none of its names. The remaining proofs of the module are in the theorem nodes of the paper-1 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/142ce52f3a2588d01ba36c8917f5246fd6916bfe/Tile/ATAM/LocalAttachment.lean

import Definitions.hex_a0.hex_ee.Def_Tile_ATAM_LocalAttachment
import Definitions.hex_68.hex_16.Def_Tile_ATAM_Glue_part2
import Mathlib.Data.Nat.Basic
import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Group.Pi.Basic
import Mathlib.Algebra.Notation.Pi.Basic
import Mathlib.Data.Fintype.OfMap
import Mathlib.Data.Fintype.Prod
import Definitions.hex_f3.hex_e8.Def_Tile_Assembly_GridConfiguration_part2
import Mathlib.Data.Option.Basic
import Mathlib.Data.Set.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators

namespace Tile

namespace ATAM

/-- One direction alone reaches the system threshold. -/
def SingleSideSufficient {d : ℕ} {PortState : Type*} (temperature : ℕ)
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (p : Geometry.Position d) (tile : TileType d PortState) : Prop :=
  ∃ e, temperature ≤ contribution law assembly p tile e

/-- Vacancy and one threshold-sufficient side imply the complete finite-sum
attachment test.  This is the path-growth kernel at arbitrary temperature. -/
theorem enabledAt_of_singleSideSufficient {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {assembly : RawAssembly d PortState} {p : Geometry.Position d}
    {tile : TileType d PortState}
    (hfree : Configuration.Vacant assembly p)
    (hside : SingleSideSufficient temperature law assembly p tile) :
    EnabledAt temperature law assembly p tile := by
  rcases hside with ⟨direction, hdirection⟩
  refine ⟨hfree, hdirection.trans ?_⟩
  unfold attachmentStrength
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ direction)

/-- Translating the whole neighborhood does not change one side's
contribution. -/
theorem contribution_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v p : Geometry.Position d) (tile : TileType d PortState)
    (e : Geometry.Direction d) :
    contribution law (Configuration.translate v assembly)
        (Geometry.Position.translate v p) tile e =
      contribution law assembly p tile e := by
  unfold contribution
  rw [Geometry.Position.translate_commute e.step v p]
  rw [Configuration.translate_apply]

/-- Enabledness transfers when every individual directional contribution is
preserved or increased.  Unlike `EnabledAt.mono`, this lemma does not require
the whole source configuration to survive; it is the local arithmetic kernel
used by window splicing. -/
theorem EnabledAt.of_contribution_le {d : ℕ} {PortState : Type*}
    {temperature : ℕ} {law : Model.InteractionLaw PortState}
    {source target : RawAssembly d PortState}
    {p : Geometry.Position d} {tile : TileType d PortState}
    (henabled : EnabledAt temperature law source p tile)
    (hfree : Configuration.Vacant target p)
    (hcontribution : ∀ direction,
      contribution law source p tile direction ≤
        contribution law target p tile direction) :
    EnabledAt temperature law target p tile := by
  refine ⟨hfree, henabled.2.trans ?_⟩
  unfold attachmentStrength
  exact Finset.sum_le_sum fun direction _ => hcontribution direction

/-- Total local attachment strength is translation invariant. -/
theorem attachmentStrength_translate {d : ℕ} {PortState : Type*}
    (law : Model.InteractionLaw PortState) (assembly : RawAssembly d PortState)
    (v p : Geometry.Position d) (tile : TileType d PortState) :
    attachmentStrength law (Configuration.translate v assembly)
        (Geometry.Position.translate v p) tile =
      attachmentStrength law assembly p tile := by
  unfold attachmentStrength
  apply Finset.sum_congr rfl
  intro e _
  exact contribution_translate law assembly v p tile e

/-- The complete local threshold test is translation invariant when the
assembly and candidate position move together. -/
theorem enabledAt_translate_iff {d : ℕ} {PortState : Type*}
    (temperature : ℕ) (law : Model.InteractionLaw PortState)
    (assembly : RawAssembly d PortState) (v p : Geometry.Position d)
    (tile : TileType d PortState) :
    EnabledAt temperature law (assembly.translate v)
        (Geometry.Position.translate v p) tile ↔
      EnabledAt temperature law assembly p tile := by
  unfold EnabledAt Configuration.Vacant
  rw [Configuration.translate_apply,
    attachmentStrength_translate law assembly v p tile]

end ATAM

end Tile


