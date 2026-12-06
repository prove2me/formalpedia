-- Prove2me | Definitions.hex_73.hex_8a.Def_Tile_Construction_Tower_DecorationReindex
-- name    : Tile_Construction_Tower_DecorationReindex
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:21:37.14448+00:00
-- url     : https://prove2.me/theorems/738a8f00-fc7c-4d7f-852d-557977873f6a
-- title:
--   Tile.Construction.Tower.DecorationReindex
-- statement:
--   Earlier atoms, finite Commit decorations and parent decorations along an.
--
--   Definition layer of module `Tile.Construction.Tower.DecorationReindex` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/DecorationReindex.lean

import Definitions.hex_5d.hex_44.Def_Tile_Construction_Tower_WitnessTransfer
import Definitions.hex_eb.hex_8c.Def_Tile_Construction_Tower_BindingReindex
import Definitions.hex_eb.hex_a1.Def_Tile_Construction_Tower_PositiveParent_grp

set_option autoImplicit false

namespace Tile.Construction.Tower.DecorationReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.BindingReindex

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

/-- The chosen atom of a Commit cell sits at that cell, with its tile in the Commit past. -/
theorem commitAtom_spec {X : (simulator code hcode hseed).State}
    {old : SourceHistory code hcode hseed X} {x : old.NonseedOccurrence}
    {owner : Position 2} (c : DecoratedCommit old x owner)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (m : c.commit.witness.ContainsCell cell) :
    (commitAtom c cell m).position = Blocks.cellOf (Tile.Construction.Model.Repr.blockScale
        code.tiles.length)
      (Tile.Construction.Encoding.GridLayout.slice.embed owner) cell ∧
    FullAtomAt c.commit.raw (commitAtom c cell m).position (commitAtom c cell m).tile := by
  with_unfolding_all exact ⟨c.dependencies.position_eq cell m,c.dependencies.tile_eq cell m⟩

section Map

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  (hlt : ∀ m n, Good m → Good n → m < n → rk m < rk n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hx : Good (old.rank x)) (hy : new.rank y = rk (old.rank x))

include hlook hlt hx hy

/-- A good earlier atom of `x`, as an earlier atom of `y`. -/
def atom_reindex (a : old.EarlierAtom x) (hg : RefGood Good a.ref) : new.EarlierAtom y where
  ref := a.ref.reindex rk
  position := a.position
  tile := a.tile
  bound := historyBinding_reindex hlook hg a.bound
  earlier := earlier_reindex hlook hlt hx hy hg a.earlier

theorem atom_reindex_rel (a : old.EarlierAtom x) (hg : RefGood Good a.ref) :
    CertificateTransport.Atom rk a (atom_reindex hlook hlt hx hy a hg) := ⟨rfl,rfl,rfl⟩

/-- A good earlier atom of `x` is present in every finite past of `y`. -/
theorem atom_present (a : old.EarlierAtom x) (hg : RefGood Good a.ref)
    (past : new.FinitePast y) : past.state.1 a.position = some a.tile := by
  rcases hr : a.ref with q | n
  · have hb := a.bound
    rw [hr] at hb
    obtain ⟨hq,hs⟩ := hb
    have h0 : ((simulator code hcode hseed).seedState).1 a.position = some a.tile := by
      rw [seedState_raw,← hq]
      exact hs
    exact past.run.isSubconfiguration _ _ _ h0
  · have hb := a.bound
    rw [hr] at hb
    have he := a.earlier
    rw [hr] at he
    have hgn : Good n := by
      have := hg
      rw [hr] at this
      exact this
    change old.lookup n = some (a.position,a.tile) at hb
    have hl := hlook n hgn
    rw [hb] at hl
    obtain ⟨z,hz,zpos,ztile⟩ := lookup_some new hl
    have hzy : new.rank z < new.rank y := by
      rw [hz,hy]
      exact hlt _ _ hgn hx he
    have hmem := Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore new hzy
    have := past.run.final_value_of_mem _ hmem
    rw [zpos,ztile] at this
    exact this

/-- A decorated Commit whose atoms are all good transfers to `y`. -/
def commit_reindex {owner : Position 2} (c : DecoratedCommit old x owner)
    (hg : ∀ cell member, RefGood Good (commitAtom c cell member).ref) :
    DecoratedCommit new y owner := by
  let past := Classical.choice (new.finitePast_nonempty y)
  have keep : ∀ cell ∈ c.commit.witness.cells, ∀ τ,
      Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length)
          c.commit.past.state.1
          (Tile.Construction.Encoding.GridLayout.slice.embed owner) cell = some τ →
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) past.state.1
          (Tile.Construction.Encoding.GridLayout.slice.embed owner) cell = some τ := by
    intro cell hcell τ hτ
    have member : c.commit.witness.ContainsCell cell := by
      unfold ExactDecoderWitness.ContainsCell
      exact hcell
    obtain ⟨hpos,htile⟩ := commitAtom_spec c cell member
    unfold FullAtomAt EarlierCommit.raw at htile
    rw [Blocks.extract_apply] at hτ ⊢
    rw [hpos] at htile
    rw [htile] at hτ
    cases hτ
    have hp := atom_present hlook hlt hx hy (commitAtom c cell member) (hg cell member) past
    rw [hpos] at hp
    exact hp
  let w := Tile.Construction.Tower.WitnessTransfer.transfer c.commit.witness keep
  have hcells : w.cells = c.commit.witness.cells :=
      Tile.Construction.Tower.WitnessTransfer.transfer_cells _ keep
  have mem : ∀ cell, w.ContainsCell cell → c.commit.witness.ContainsCell cell := by
    intro cell m
    unfold ExactDecoderWitness.ContainsCell at m ⊢
    rw [hcells] at m
    exact m
  refine ⟨⟨past,c.commit.targetTile,w⟩,?_⟩
  unfold CommitDependencies
  exact {
    atom := fun cell m => atom_reindex hlook hlt hx hy (commitAtom c cell (mem cell m))
      (hg cell (mem cell m))
    position_eq := fun cell m => (commitAtom_spec c cell (mem cell m)).1
    tile_eq := fun cell m => by
      unfold FullAtomAt EarlierCommit.raw
      exact atom_present hlook hlt hx hy (commitAtom c cell (mem cell m))
        (hg cell (mem cell m)) past }

theorem commit_reindex_rel {owner : Position 2} (c : DecoratedCommit old x owner)
    (hg : ∀ cell member, RefGood Good (commitAtom c cell member).ref) :
    CertificateTransport.Commit rk c (commit_reindex hlook hlt hx hy c hg) := by
  unfold CertificateTransport.Commit
  refine ⟨rfl,rfl,Tile.Construction.Tower.WitnessTransfer.transfer_selection _ _,
    Tile.Construction.Tower.WitnessTransfer.transfer_cells _ _,?_⟩
  intro cell oldMember newMember
  with_unfolding_all exact ⟨rfl,rfl,rfl⟩

/-- A parent decoration whose Commit atoms are all good transfers to `y`. -/
def decoration_reindex {parentOwner childOwner : Position 2}
    (d : ParentDecoration old x parentOwner childOwner)
    (hg : ∀ c, d = .represented c → ∀ cell member, RefGood Good (commitAtom c cell member).ref) :
    ParentDecoration new y parentOwner childOwner :=
  match d, hg with
  | .same e, _ => .same e
  | .represented c, hg => .represented (commit_reindex hlook hlt hx hy c (hg c rfl))

theorem decoration_reindex_rel {parentOwner childOwner : Position 2}
    (d : ParentDecoration old x parentOwner childOwner)
    (hg : ∀ c, d = .represented c → ∀ cell member, RefGood Good (commitAtom c cell member).ref) :
    CertificateTransport.Decoration rk d (decoration_reindex hlook hlt hx hy d hg) := by
  cases d with
  | same e => exact ⟨rfl,rfl,trivial⟩
  | represented c => exact ⟨rfl,rfl,commit_reindex_rel hlook hlt hx hy c (hg c rfl)⟩

end Map

end

end Tile.Construction.Tower.DecorationReindex


