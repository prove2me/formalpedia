-- Prove2me | Definitions.hex_e3.hex_9a.Def_Tile_Construction_Tower_HseKeep
-- name    : Tile_Construction_Tower_HseKeep
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:51:56.303402+00:00
-- url     : https://prove2.me/theorems/e39a718b-293d-42ed-ac41-6ef435776fe9
-- title:
--   Tile.Construction.Tower.HseKeep
-- statement:
--   The decoded-owner kept set of an HSE endpoint and its closure facts.
--
--   Definition layer of module `Tile.Construction.Tower.HseKeep` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/HseKeep.lean

import Definitions.hex_e2.hex_8b.Def_Tile_Construction_Tower_ReferenceOwner
import Definitions.hex_73.hex_8a.Def_Tile_Construction_Tower_DecorationReindex

set_option autoImplicit false

namespace Tile.Construction.Tower.HseKeep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.ReferenceOwner

open Classical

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

/-- A block decoded in `X`. -/
def Dec (X : (simulator code hcode hseed).State) (b : Position 2) : Prop :=
  ∃ t, (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X.1
      b = some t

/-- The represented value is the fixed prime layout's decode. -/
theorem represented_eq_decode (X : (simulator code hcode hseed).State) (b : Position 2) :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice X.1
        b =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).decode
        (Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) X.1
          (Tile.Construction.Encoding.GridLayout.slice.embed b)) := by
  have hR : representation code hcode hseed =
      (Tile.Construction.Platform.Construction.layout code hcode hseed 0 []).toRepresentation
          (targetDim := 2) :=
    Tile.Construction.Platform.Construction.representation_eq code hcode hseed 0 []
  rw [hR]
  rfl

/-- An exact witness in a substate of `X` decodes its block in `X`. -/
theorem dec_of_witness {X A : (simulator code hcode hseed).State} {block : Position 2}
    {t : TileType 2 (GluePort code.Label)} (w : ExactDecoderWitness code hcode hseed A block t)
    (sub : Configuration.IsSubconfiguration A.1 X.1) : Dec X block :=
  ⟨t,by rw [represented_eq_decode]; exact Tile.Construction.Tower.WitnessTransfer.decode_of_sub w
          sub⟩

/-- A smaller rank than an occurrence's rank is itself an occurrence rank. -/
theorem exists_rank_of_lt {X : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed X) {x : history.NonseedOccurrence} {n : ℕ}
    (h : n < history.rank x) : ∃ z : history.NonseedOccurrence, history.rank z = n := by
  cases history with
  | finite placements run =>
    change Fin placements.length at x
    change n < x.val at h
    exact ⟨(⟨n,lt_trans h x.isLt⟩ : Fin placements.length),rfl⟩
  | omega source trace finish_eq => exact ⟨(n : Nat),rfl⟩

section Keep

variable {X : (simulator code hcode hseed).State} (cX : SourceCertificate code hcode hseed X)

/-- Occurrences whose record owner is decoded in `X`. -/
def Keep (x : cX.history.NonseedOccurrence) : Prop :=
  Dec X (cX.ancestry.registration x).source.owner

/-- Kept birth ranks. -/
abbrev Good : ℕ → Prop := KeepRank cX.history (Keep cX)

/-- Every finite Commit decoration decodes its block in `X`. -/
theorem dec_commit {x : cX.history.NonseedOccurrence} {po : Position 2}
    (c : DecoratedCommit cX.history x po) : Dec X po :=
  dec_of_witness c.commit.witness (Tile.Construction.Invariant.ParentPresent.past_sub x
      c.commit.past)

theorem dec_decoration {x : cX.history.NonseedOccurrence} {po co : Position 2}
    (d : ParentDecoration cX.history x po co) (h : Dec X co) : Dec X po := by
  cases d with
  | same e => rw [e]; exact h
  | represented c => exact dec_commit cX c

/-- An earlier-or-self reference whose named occurrences are kept is good. -/
theorem good_of {x : cX.history.NonseedOccurrence} {ref : EntryRef}
    (hE : cX.history.Earlier ref x ∨ ref = .birth (cX.history.rank x))
    (hown : ∀ z : cX.history.NonseedOccurrence, ref = .birth (cX.history.rank z) → Keep cX z) :
    RefGood (Good cX) ref := by
  cases ref with
  | seed q => trivial
  | birth n =>
    have hz : ∃ z : cX.history.NonseedOccurrence, cX.history.rank z = n := by
      rcases hE with hE | hE
      · change n < cX.history.rank x at hE
        exact exists_rank_of_lt cX.history hE
      · exact ⟨x,(EntryRef.birth.inj hE).symm⟩
    obtain ⟨z,hz⟩ := hz
    exact ⟨z,hz,hown z (by rw [hz])⟩

/-- Every Commit atom reference names an occurrence owned by the Commit's
decoded block; hence it is good. -/
theorem atom_good {x : cX.history.NonseedOccurrence} {po : Position 2}
    (c : DecoratedCommit cX.history x po)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (m : c.commit.witness.ContainsCell cell) : RefGood (Good cX) (commitAtom c cell m).ref := by
  obtain ⟨hpos,-⟩ := Tile.Construction.Tower.DecorationReindex.commitAtom_spec c cell m
  have hb := (commitAtom c cell m).bound
  rcases hr : (commitAtom c cell m).ref with q | n
  · trivial
  · rw [hr] at hb
    change cX.history.lookup n = some ((commitAtom c cell m).position,(commitAtom c cell m).tile)
      at hb
    obtain ⟨z,hz,zpos,-⟩ := lookup_some cX.history hb
    refine ⟨z,hz,?_⟩
    have sub := Tile.Construction.Invariant.ParentPresent.past_sub x c.commit.past
    let w := Tile.Construction.Tower.WitnessTransfer.transferSub c.commit.witness sub
    have hm : cell ∈ c.commit.witness.cells := by
      unfold ExactDecoderWitness.ContainsCell at m
      exact m
    have uses : w.UsesOccurrence cX.history z := by
      refine ⟨cell,?_,zpos.trans hpos⟩
      change cell ∈ (Tile.Construction.Tower.WitnessTransfer.transfer c.commit.witness _).cells
      rw [Tile.Construction.Tower.WitnessTransfer.transfer_cells]
      exact hm
    have howner := (cX.roots po _ w).2 z uses
    change Dec X (cX.ancestry.registration z).source.owner
    rw [howner]
    exact dec_commit cX c

theorem decoration_good {x : cX.history.NonseedOccurrence} {po co : Position 2}
    (d : ParentDecoration cX.history x po co) :
    ∀ c, d = .represented c → ∀ cell member, RefGood (Good cX) (commitAtom c cell member).ref :=
  fun c _ cell member => atom_good cX c cell member

/-- Kept occurrences are closed under raw birth parents. -/
theorem parentClosed : ParentClosed cX.history cX.raw (Keep cX) := by
  intro child hc parent hp
  exact dec_decoration cX (cX.ancestry.represented_parent child parent hp) hc

theorem parent_good {x : cX.history.NonseedOccurrence} (hx : Keep cX x) :
    RefGood (Good cX) (cX.raw.parent x).atom.ref :=
  good_of cX (Or.inl (cX.raw.parent x).atom.earlier) (parentClosed cX x hx)

/-- Bound choice references of kept records are good. -/
theorem choice_good {x : cX.history.NonseedOccurrence} (hx : Keep cX x) :
    ChoiceRefsGood (Good cX) (cX.ancestry.registration x).source := by
  have key : ∀ ref, choiceRef (cX.ancestry.registration x).source = some ref →
      (cX.history.Earlier ref x ∨ ref = .birth (cX.history.rank x)) → RefGood (Good cX) ref := by
    intro ref h hE
    apply good_of cX hE
    intro z hz
    change Dec X (cX.ancestry.registration z).source.owner
    rw [choice_owner cX.ancestry x h z hz]
    exact hx
  have hb := (cX.ancestry.registration x).choice_bound
  generalize (cX.ancestry.registration x).source = s at hb key ⊢
  cases s with
  | receiver => trivial
  | selectStation role choice =>
    intro ref hr
    subst hr
    obtain ⟨i,-,hrest⟩ := hb
    exact key ref rfl hrest.2.2
  | selectReturn role choice => exact key choice rfl (Or.inl hb.2)
  | dispatch role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact key ref hr (Or.inl hE)
    · exact key ref hr (Or.inr (hE.trans hb.1))
  | outgoing role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact key ref hr (Or.inl hE)
    · exact key ref hr (Or.inr (hE.trans hb.1))

/-- HEAD references of kept receiver records are good. -/
theorem head_good {x : cX.history.NonseedOccurrence} (hx : Keep cX x) :
    HeadGood (Good cX) (cX.ancestry.registration x).source := by
  have hb := (cX.ancestry.registration x).root_bound
  have hx' := hx
  unfold Keep at hx'
  rcases hs : (cX.ancestry.registration x).source with
    ⟨context,role⟩ | ⟨role,choice⟩ | ⟨role,choice⟩ | role | role
  · rw [hs] at hb hx'
    obtain ⟨⟨head,hhead,-⟩,-⟩ := hb
    change RefGood (Good cX) context.head
    rw [hhead]
    refine ⟨head,rfl,?_⟩
    change Dec X (cX.ancestry.registration head).source.owner
    rw [head_owner cX.ancestry x hs head hhead]
    exact hx'
  all_goals trivial

/-- A registered earlier writer of a decoded consumer owner is kept. -/
theorem registered_keep {entry : cX.history.NonseedOccurrence} {own : Position 2}
    {source : AuthSource code hcode hseed}
    (r : SourceMaterial.RegisteredEarlier cX.ancestry entry own source) (h : Dec X own) :
    Keep cX r.occurrence := by
  change Dec X (cX.ancestry.registration r.occurrence).source.owner
  rw [r.source_eq]
  exact dec_decoration cX r.decoration h

/-- The consuming entry of a kept record's stage is kept. -/
theorem entry_keep {child : cX.history.NonseedOccurrence} {T : SourceMaterial.Stage code}
    (m : SourceMaterial.EntryMaterial cX.ancestry child T)
    (hst : SourceMaterial.stage (cX.ancestry.registration child).source = some T)
    (h : Keep cX child) : Keep cX m.entry := by
  change Dec X (cX.ancestry.registration m.entry).source.owner
  rw [Tile.Construction.Tower.OwnerTransport.owner_eq_of_stage m.sameStage hst]
  exact h

end Keep

end

end Tile.Construction.Tower.HseKeep


