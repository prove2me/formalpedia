-- Prove2me | Definitions.hex_aa.hex_f2.Def_Tile_Construction_Tower_AdvanceCommit
-- name    : Tile_Construction_Tower_AdvanceCommit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:34:42.981841+00:00
-- url     : https://prove2.me/theorems/aaf2ea2a-5290-51ea-af54-0348841e6f1b
-- title:
--   Tile.Construction.Tower.AdvanceCommit
-- statement:
--   AdvanceCommit: a finite-past Commit moves to every later birth of the same history.
--
--   Definition layer of module `Tile.Construction.Tower.AdvanceCommit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/AdvanceCommit.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_73.hex_8a.Def_Tile_Construction_Tower_DecorationReindex

set_option autoImplicit false

namespace Tile.Construction.Tower.AdvanceCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Prefix.DecoderWitness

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
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- An earlier atom of `p` is an earlier atom of every later `c`, with the same reference,
site and full tile. -/
def _root_.Tile.Construction.Tower.History.SourceHistory.EarlierAtom.advance
    {p c : history.NonseedOccurrence} (h : history.rank p < history.rank c)
    (a : history.EarlierAtom p) : history.EarlierAtom c where
  ref := a.ref
  position := a.position
  tile := a.tile
  bound := a.bound
  earlier := by
    obtain ⟨ref, position, tile, bound, earlier⟩ := a
    cases ref with
    | seed q => trivial
    | birth n => exact lt_trans (show n < history.rank p from earlier) h

/-- **Every earlier atom of `c` is present in every finite past of `c`.** -/
theorem earlierAtom_present {c : history.NonseedOccurrence} (a : history.EarlierAtom c)
    (past : history.FinitePast c) : past.state.1 a.position = some a.tile := by
  obtain ⟨ref, position, tile, hbound, hearlier⟩ := a
  obtain ⟨state, prun⟩ := past
  change state.1 position = some tile
  cases ref with
  | seed q =>
    obtain ⟨rfl, hq⟩ := hbound
    exact prun.isSubconfiguration (simulator code hcode hseed) q tile hq
  | birth n =>
    change history.lookup n = some (position, tile) at hbound
    change n < history.rank c at hearlier
    obtain ⟨z, hz, zpos, ztile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some history hbound
    have hmem := Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore history
      (a := z) (b := c) (by rw [hz]; exact hearlier)
    have := prun.final_value_of_mem (simulator code hcode hseed) hmem
    rw [zpos, ztile] at this
    exact this

/-- **AdvanceCommit (construction).** A decorated Commit of `p` for block `b` is a decorated
Commit of every later `c` for the same block: same target tile, same witness cells, every
dependency atom advanced. -/
def advanceCommit {p c : history.NonseedOccurrence} (h : history.rank p < history.rank c)
    {b : Position 2} (dc : DecoratedCommit history p b) : DecoratedCommit history c b := by
  let past := Classical.choice (history.finitePast_nonempty c)
  have keep : ∀ cell ∈ dc.commit.witness.cells, ∀ τ,
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          dc.commit.past.state.1
          (Tile.Construction.Encoding.GridLayout.slice.embed b) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) past.state.1
          (Tile.Construction.Encoding.GridLayout.slice.embed b) cell = some τ := by
    intro cell hcell τ hτ
    have member : dc.commit.witness.ContainsCell cell := by
      unfold ExactDecoderWitness.ContainsCell
      exact hcell
    obtain ⟨hpos, htile⟩ := Tile.Construction.Tower.DecorationReindex.commitAtom_spec dc cell member
    unfold FullAtomAt EarlierCommit.raw at htile
    rw [Blocks.extract_apply] at hτ ⊢
    rw [hpos] at htile
    rw [htile] at hτ
    cases hτ
    have hp := earlierAtom_present ((commitAtom dc cell member).advance h) past
    change past.state.1 (commitAtom dc cell member).position =
      some (commitAtom dc cell member).tile at hp
    rw [hpos] at hp
    exact hp
  let w := Tile.Construction.Tower.WitnessTransfer.transfer dc.commit.witness keep
  have hcells : w.cells = dc.commit.witness.cells :=
    Tile.Construction.Tower.WitnessTransfer.transfer_cells _ keep
  have mem : ∀ cell, w.ContainsCell cell → dc.commit.witness.ContainsCell cell := by
    intro cell m
    unfold ExactDecoderWitness.ContainsCell at m ⊢
    rw [hcells] at m
    exact m
  refine ⟨⟨past, dc.commit.targetTile, w⟩, ?_⟩
  unfold CommitDependencies
  exact {
    atom := fun cell m => (commitAtom dc cell (mem cell m)).advance h
    position_eq := fun cell m => (Tile.Construction.Tower.DecorationReindex.commitAtom_spec dc cell
                                    (mem cell m)).1
    tile_eq := fun cell m => by
      unfold FullAtomAt EarlierCommit.raw
      exact earlierAtom_present ((commitAtom dc cell (mem cell m)).advance h) past }

end

end Tile.Construction.Tower.AdvanceCommit


