-- Prove2me | Definitions.hex_5d.hex_44.Def_Tile_Construction_Tower_WitnessTransfer
-- name    : Tile_Construction_Tower_WitnessTransfer
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:49:52.630798+00:00
-- url     : https://prove2.me/theorems/5d440f40-5ade-5bf1-a581-eabc6798f7bb
-- title:
--   Tile.Construction.Tower.WitnessTransfer
-- statement:
--   Transfer of exact TakePrime decoder witnesses between assemblies,.
--
--   Definition layer of module `Tile.Construction.Tower.WitnessTransfer` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/WitnessTransfer.lean

import Definitions.hex_f0.hex_ac.Def_Tile_Construction_Passes_Cbp_Adm0

set_option autoImplicit false

namespace Tile.Construction.Tower.WitnessTransfer

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Passes.Cbp.Adm0

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- The installed prime entry reader does not read the block content. -/
theorem layout_entry_extract (side : Fin 4) (index : Nat)
    (A B : (simulator code hcode hseed).State) (block : Position 2) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry side index
        (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block)) =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).entry side index
        (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) A.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block)) := by
  rw [Tile.Construction.Platform.Construction.layout_eq_positional]
  rfl

/-- Lemma 2.7: an exact witness at `A` gives one at every `B` that keeps the
tiles of the witness's own cells. -/
def transfer {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (keep : ∀ cell ∈ w.cells, ∀ τ,
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) A.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ) :
    ExactDecoderWitness code hcode hseed B block targetTile :=
  match w, keep with
  | .seed centerTile present seed_eq, keep =>
      .seed centerTile (keep _ (Finset.mem_singleton_self _) _ present) seed_eq
  | .commit centerTile present nonseed side index side_eq bound takeTile take_present
      take_class passTiles pass_present pass_class entry_eq, keep =>
      .commit centerTile (keep _ (Finset.mem_insert_self _ _) _ present) nonseed side index
        side_eq bound takeTile
        (keep _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_range.mpr (Nat.lt_succ_self index)))) _ take_present)
        take_class passTiles
        (fun j => keep _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _
          (Finset.mem_range.mpr (Nat.lt_succ_of_lt j.isLt)))) _ (pass_present j))
        pass_class ((layout_entry_extract side index A B block).trans entry_eq)

/-- The transferred witness has exactly the same finite cells. -/
theorem transfer_cells {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (keep : ∀ cell ∈ w.cells, ∀ τ,
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) A.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ) :
    (transfer w keep).cells = w.cells := by
  cases w <;> rfl

/-- The transferred witness keeps the decoder branch and TAKE index. -/
theorem transfer_selection {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (keep : ∀ cell ∈ w.cells, ∀ τ,
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) A.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
          (Tile.Construction.Encoding.GridLayout.slice.embed block) cell = some τ) :
    witnessSelection (transfer w keep) = witnessSelection w := by
  cases w <;> rfl

/-- The special case of a raw extension: every witness persists. -/
def transferSub {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (sub : Configuration.IsSubconfiguration A.1 B.1) :
    ExactDecoderWitness code hcode hseed B block targetTile :=
  transfer w (fun cell _ τ present => by
    rw [Blocks.extract_apply] at present ⊢
    exact sub _ _ present)

/-- An exact witness in any substate of `B` makes the block decode in `B`. -/
theorem decode_of_sub {A B : (simulator code hcode hseed).State} {block : Position 2}
    {targetTile : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed A block targetTile)
    (sub : Configuration.IsSubconfiguration A.1 B.1) :
    (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
      (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) B.1
        (Tile.Construction.Encoding.GridLayout.slice.embed block)) = some targetTile :=
  (transferSub w sub).decode

end

end Tile.Construction.Tower.WitnessTransfer


