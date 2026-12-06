-- Prove2me | Definitions.hex_d1.hex_0b.Def_Tile_Construction_Tower_DecoratedCommit
-- name    : Tile_Construction_Tower_DecoratedCommit
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T19:58:09.07962+00:00
-- url     : https://prove2.me/theorems/d10b63f4-a4b8-4c52-b779-af834fcd8490
-- title:
--   Tile.Construction.Tower.DecoratedCommit
-- statement:
--   Decorated Commits from backed witnesses.
--
--   Definition layer of module `Tile.Construction.Tower.DecoratedCommit` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/DecoratedCommit.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_57.hex_ec.Def_Tile_Construction_Transport_SenderPrime

set_option autoImplicit false

namespace Tile.Construction.Tower.DecoratedCommit

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.SourceAncestry Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Transport.WitnessTransport Tile.Construction.Transport.SenderPrime

noncomputable section

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory
  Tile.Construction.Passes.Delay.DepositRepairStock.E
      Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
    Tile.Construction.Platform.Construction.codeData

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

/-- **An occurrence of smaller rank is present in the finite past.** -/
theorem earlier_present {child a : history.NonseedOccurrence}
    (hlt : history.rank a < history.rank child) (past : history.FinitePast child) :
    past.state.1 (history.placement a).position = some (history.placement a).tile := by
  obtain ⟨state, prun⟩ := past
  change state.1 _ = _
  cases history with
  | finite placements run =>
    change Fin placements.length at child a
    change a.val < child.val at hlt
    change state.1 (placements.get a).position = some (placements.get a).tile
    have h' : (placements.take child.val)[a.val]? = some (placements.get a) := by
      rw [List.getElem?_take_of_lt hlt, List.getElem?_eq_getElem a.isLt, List.get_eq_getElem]
    exact prun.final_value_of_mem (simulator code hcode hseed) (List.mem_of_getElem? h')
  | omega source trace finish_eq =>
    change Nat at child a
    change a < child at hlt
    have hmem : trace.placement a ∈ trace.prefixPlacements child := by
      unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
      exact List.mem_ofFn.mpr ⟨⟨a, hlt⟩, rfl⟩
    exact prun.final_value_of_mem (simulator code hcode hseed) hmem

/-- The seed is in every finite past. -/
theorem seed_sub_past {child : history.NonseedOccurrence} (past : history.FinitePast child) :
    Configuration.IsSubconfiguration (simulator code hcode hseed).seed past.state.1 :=
  past.run.isSubconfiguration (simulator code hcode hseed)

variable {raw : RawSkeleton history}

/-- A backed witness has all its cells in the finite past of `child`. -/
theorem present_past {child : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target} (h : BackedBelow raw child w)
    (past : history.FinitePast child) :
    ∀ cell ∈ w.cells, past.state.1 (cellPos block cell) ≠ none := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨a, hapos, -, hlt⟩
  · intro hnone
    cases hsc : (simulator code hcode hseed).seed (cellPos block cell) with
    | none => exact hs hsc
    | some τ =>
      have := seed_sub_past past _ _ hsc
      rw [hnone] at this
      cases this
  · rw [← hapos, earlier_present hlt past]
    exact Option.some_ne_none _

/-- Each cell of a backed witness carries an earlier atom of `child` at that cell, present in the
finite past. -/
theorem atom_of_backedBelow {child : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    {w : ExactDecoderWitness code hcode hseed finish block target} (h : BackedBelow raw child w)
    (past : history.FinitePast child) :
    ∀ cell ∈ w.cells, Nonempty {atom : history.EarlierAtom child //
      atom.position = cellPos block cell ∧ past.state.1 atom.position = some atom.tile} := by
  intro cell hcell
  rcases h cell hcell with hs | ⟨a, hapos, -, hlt⟩
  · cases hsc : (simulator code hcode hseed).seed (cellPos block cell) with
    | none => exact absurd hsc hs
    | some τ =>
      refine ⟨⟨⟨.seed (cellPos block cell), cellPos block cell, τ, ⟨rfl, hsc⟩, trivial⟩, rfl, ?_⟩⟩
      exact seed_sub_past past _ _ hsc
  · refine ⟨⟨⟨.birth (history.rank a), (history.placement a).position, (history.placement a).tile,
      ?_, hlt⟩, hapos, earlier_present hlt past⟩⟩
    exact history.lookup_rank a

/-- **The `DecoratedCommit` of a backed witness**, with the witness's target. -/
def decoratedCommit_of_backedBelow {child : history.NonseedOccurrence} {block : Position 2}
    {target : TileType 2 (GluePort code.Label)}
    (w : ExactDecoderWitness code hcode hseed finish block target) (h : BackedBelow raw child w) :
    {dc : DecoratedCommit history child block //
      dc.commit.targetTile = target ∧ dc.commit.witness.cells = w.cells} := by
  classical
  let past : history.FinitePast child := Classical.choice (history.finitePast_nonempty child)
  have hsub : Configuration.IsSubconfiguration past.state.1 finish.1 :=
    Tile.Construction.Invariant.ParentPresent.past_sub child past
  let w' : ExactDecoderWitness code hcode hseed past.state block target :=
    w.of_present past.state hsub (present_past h past)
  have hcells : w'.cells = w.cells := w.cells_of_present past.state hsub (present_past h past)
  let commit : EarlierCommit history child block := ⟨past, target, w'⟩
  let pick : ∀ cell, cell ∈ w.cells → {atom : history.EarlierAtom child //
      atom.position = cellPos block cell ∧ past.state.1 atom.position = some atom.tile} :=
    fun cell hc => Classical.choice (atom_of_backedBelow h past cell hc)
  have hmem : ∀ cell, commit.witness.ContainsCell cell → cell ∈ w.cells := by
    intro cell hc
    unfold ExactDecoderWitness.ContainsCell at hc
    rw [← hcells]
    exact hc
  refine ⟨⟨commit, ?_⟩, rfl, hcells⟩
  unfold CommitDependencies
  exact { atom := fun cell hc => (pick cell (hmem cell hc)).1
          position_eq := fun cell hc => (pick cell (hmem cell hc)).2.1
          tile_eq := fun cell hc => by
            unfold FullAtomAt EarlierCommit.raw
            exact (pick cell (hmem cell hc)).2.2 }

/-- **AncBacked** (transport proof §4.2 (i)): every cell of the Commit witness is a seed cell or is
placed by a strict raw ancestor of `child`. -/
def AncBacked (raw : RawSkeleton history) {child : history.NonseedOccurrence} {block : Position 2}
    (dc : DecoratedCommit history child block) : Prop :=
  ∀ cell, dc.commit.witness.ContainsCell cell →
    (simulator code hcode hseed).seed (cellPos block cell) ≠ none ∨
    ∃ a : history.NonseedOccurrence,
      (history.placement a).position = cellPos block cell ∧ Anc raw a child ∧
        history.rank a < history.rank child

end

end Tile.Construction.Tower.DecoratedCommit


