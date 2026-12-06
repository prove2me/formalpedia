-- Prove2me | Definitions.hex_e2.hex_8b.Def_Tile_Construction_Tower_ReferenceOwner
-- name    : Tile_Construction_Tower_ReferenceOwner
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T12:59:30.790986+00:00
-- url     : https://prove2.me/theorems/e28b9f01-db74-58e5-9ce6-9503ebd69708
-- title:
--   Tile.Construction.Tower.ReferenceOwner
-- statement:
--   Choice and HEAD references name same-owner occurrences.
--
--   Definition layer of module `Tile.Construction.Tower.ReferenceOwner` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/ReferenceOwner.lean

import Definitions.hex_4c.hex_9e.Def_Tile_Construction_Progress_ReceiverIdentity

set_option autoImplicit false

namespace Tile.Construction.Tower.ReferenceOwner

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Progress.OwnerDescent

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

/-- The bound choice reference carried by a source record, if any. -/
def choiceRef : AuthSource code hcode hseed → Option EntryRef
  | .receiver _ _ => none
  | .selectStation _ choice => choice
  | .selectReturn _ choice => some choice
  | .dispatch role => role.choice
  | .outgoing role => role.choice

/-- The record's own occurrence reference, for the two record kinds carrying one. -/
def OwnRef : AuthSource code hcode hseed → EntryRef → Prop
  | .dispatch role, ref => ref = role.ref
  | .outgoing role, ref => ref = role.ref
  | _, _ => False

theorem ownRef_birth {finish : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed finish} {child : history.NonseedOccurrence}
    {s : AuthSource code hcode hseed} (bound : s.ChoiceBound history child) {ref : EntryRef}
    (h : OwnRef s ref) : ref = .birth (history.rank child) := by
  cases s with
  | dispatch role => exact h.trans bound.1
  | outgoing role => exact h.trans bound.1
  | receiver => exact h.elim
  | selectStation => exact h.elim
  | selectReturn => exact h.elim

theorem initial_choiceRef {s : AuthSource code hcode hseed} {parent self : EntryRef}
    (h : s.Initial parent self) : choiceRef s = none := by
  cases s with
  | receiver => rfl
  | _ => exact h.elim

theorem selectStationEdge_word {before after : SelectStationRole}
    (h : SelectStationEdge before after) : before.word = after.word := by
  cases h with
  | serial word => exact word
  | pending refinement => exact refinement.1
  | nextColumn word => exact word

theorem fanBranch_choice {p c : Dispatch.Occurrence} (h : Dispatch.FanBranch p c) :
    c.choice = none := by
  unfold Dispatch.FanBranch at h
  split at h
  · rename_i hp hc
    have key : ∀ i, c.source.choiceReached i = false := by
      intro i
      rw [hc]
      rfl
    have e := c.choice_eq
    rw [key] at e
    cases hcc : c.choice with
    | none => rfl
    | some r =>
      rw [hcc] at e
      simp at e
  · exact h.elim

theorem outgoingJoin_choice {a : Dispatch.Occurrence} {b : Occurrence}
    (h : Dispatch.OutgoingJoin a b) : b.choice = none := by
  unfold Dispatch.OutgoingJoin at h
  split at h
  · exact h.2.2.2.2.2.2.1
  · exact h.elim

/-- One source edge: a child choice is the edge's new birth, the child's own
reference, or the parent's choice across an owner-preserving edge. -/
theorem edge_choice {childRef : EntryRef} {s t : AuthSource code hcode hseed}
    (h : AuthSourceEdge childRef s t) {ref : EntryRef} (ht : choiceRef t = some ref) :
    ref = childRef ∨ OwnRef t ref ∨ (choiceRef s = some ref ∧ s.owner = t.owner) := by
  cases h with
  | receiver => simp [choiceRef] at ht
  | receiverSelect => simp [choiceRef] at ht
  | selectStation before after oldChoice newChoice edge choice =>
    change newChoice = some ref at ht
    unfold SelectChoiceStep at choice
    split at choice
    · rw [choice] at ht
      cases ht
    · cases oldChoice with
      | none =>
        rcases choice with hn | hn
        · rw [hn] at ht
          cases ht
        · rw [hn] at ht
          cases ht
          exact Or.inl rfl
      | some r =>
        rw [choice] at ht
        cases ht
        exact Or.inr (Or.inr ⟨rfl,congrArg WordVersion.sender (selectStationEdge_word edge)⟩)
  | selectReset before after choice edge =>
    change some choice = some ref at ht
    cases ht
    exact Or.inr (Or.inr ⟨rfl,congrArg WordVersion.sender edge.1⟩)
  | selectReturn before after choice edge =>
    change some choice = some ref at ht
    cases ht
    exact Or.inr (Or.inr ⟨rfl,congrArg WordVersion.sender edge.1⟩)
  | selectDispatch before choice after root phase column trace piece body last word sender job
      version anchor side parity frame phaseZero columnZero first pending =>
    change after.choice = some ref at ht
    rw [pending] at ht
    cases ht
  | dispatch before after edge =>
    change after.choice = some ref at ht
    have owner : (AuthSource.dispatch before : AuthSource code hcode hseed).owner =
        (AuthSource.dispatch after : AuthSource code hcode hseed).owner :=
            dispatch_successor_owner edge
    have step : ∀ {p c : Dispatch.Occurrence}, Dispatch.ChoiceStep p c → c.choice = some ref →
        ref = c.ref ∨ p.choice = some ref := by
      intro p c hstep hc
      unfold Dispatch.ChoiceStep at hstep
      cases hp : p.choice with
      | none =>
        rw [hp] at hstep
        rcases hstep with hn | hn
        · rw [hn] at hc
          cases hc
        · rw [hn] at hc
          cases hc
          exact Or.inl rfl
      | some r =>
        rw [hp] at hstep
        rw [hstep] at hc
        cases hc
        exact Or.inr rfl
    cases edge.graph with
    | serial _ _ choice =>
      rcases step choice ht with hr | hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨hr,owner⟩)
    | pending _ _ choice =>
      rcases step choice ht with hr | hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨hr,owner⟩)
    | join _ _ _ choice =>
      unfold Dispatch.JoinChoice at choice
      split at choice
      · rw [choice] at ht
        exact Or.inr (Or.inr ⟨ht,owner⟩)
      · rw [choice] at ht
        exact Or.inr (Or.inr ⟨ht,owner⟩)
      · rw [choice] at ht
        cases ht
    | fanBranch branch =>
      rw [fanBranch_choice branch] at ht
      cases ht
  | dispatchOutgoing before after edge =>
    change after.choice = some ref at ht
    rw [outgoingJoin_choice edge.graph] at ht
    cases ht
  | outgoing before after edge =>
    change after.choice = some ref at ht
    have owner : (AuthSource.outgoing before : AuthSource code hcode hseed).owner =
        (AuthSource.outgoing after : AuthSource code hcode hseed).owner :=
            outgoing_successor_owner edge
    have step : ∀ {p c : Occurrence}, ChoiceStep p c → c.choice = some ref →
        ref = c.ref ∨ p.choice = some ref := by
      intro p c hstep hc
      unfold ChoiceStep at hstep
      cases hp : p.choice with
      | none =>
        rw [hp] at hstep
        rcases hstep with hn | hn
        · rw [hn] at hc
          cases hc
        · rw [hn] at hc
          cases hc
          exact Or.inl rfl
      | some r =>
        rw [hp] at hstep
        rw [hstep] at hc
        cases hc
        exact Or.inr rfl
    cases edge.graph with
    | serial _ _ _ choice =>
      rcases step choice ht with hr | hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨hr,owner⟩)
    | pending _ _ _ choice =>
      rcases step choice ht with hr | hr
      · exact Or.inr (Or.inl hr)
      · exact Or.inr (Or.inr ⟨hr,owner⟩)
    | join _ _ _ _ choice =>
      unfold JoinChoice at choice
      split at choice
      · rw [choice] at ht
        cases ht
      · rw [choice] at ht
        exact Or.inr (Or.inr ⟨ht,owner⟩)
    | handoff _ _ _ choice =>
      rw [choice] at ht
      cases ht
  | outgoingReceiver => simp [choiceRef] at ht

/-- L5 (choice): a bound choice reference names an occurrence of the same owner. -/
theorem choice_owner {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence) {ref : EntryRef}
    (h : choiceRef (ancestry.registration child).source = some ref)
    (x : history.NonseedOccurrence) (hx : ref = .birth (history.rank x)) :
    (ancestry.registration x).source.owner = (ancestry.registration child).source.owner := by
  suffices key : ∀ k : Nat, ∀ child : history.NonseedOccurrence, history.rank child = k →
      ∀ ref, choiceRef (ancestry.registration child).source = some ref →
      ref = .birth (history.rank x) →
      (ancestry.registration x).source.owner = (ancestry.registration child).source.owner from
    key _ child rfl ref h hx
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro child hk ref h hx
    have self : ref = .birth (history.rank child) →
        (ancestry.registration x).source.owner = (ancestry.registration child).source.owner := by
      intro hs
      have hr : history.rank x = history.rank child := EntryRef.birth.inj (hx.symm.trans hs)
      rw [Tile.Construction.Progress.ReceiverIdentity.rank_injective history hr]
    rcases ancestry.source_edge child with hinit | ⟨parent,href,hedge⟩
    · rw [initial_choiceRef hinit] at h
      cases h
    · rcases edge_choice hedge h with hr | hr | ⟨hp,howner⟩
      · exact self hr
      · exact self (ownRef_birth (ancestry.registration child).choice_bound hr)
      · have hlt : history.rank parent < history.rank child := by
          have hearlier := (raw.parent child).atom.earlier
          rw [href] at hearlier
          exact hearlier
        rw [← howner]
        exact ih _ (hk ▸ hlt) parent rfl ref hp hx

/-- One source edge into a receiver record comes from the same context, or
is the `outgoingReceiver` entry at Q6 column 0, index 0. -/
theorem edge_receiver {childRef : EntryRef} {s : AuthSource code hcode hseed}
    {context : ReceiverContext code} {role : ReceiverRole hcode hseed context}
    (h : AuthSourceEdge childRef s (.receiver context role)) :
    (∃ role' : ReceiverRole hcode hseed context, s = .receiver context role') ∨
    ∃ (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length),
      role = .q6 column index ∧ column.val = 0 ∧ index.val = 0 := by
  generalize ht : (AuthSource.receiver context role : AuthSource code hcode hseed) = t at h
  cases h
  case receiver context' before after edge =>
    cases ht
    exact Or.inl ⟨before,rfl⟩
  case outgoingReceiver before context' column index target last gate firstColumn first =>
    cases ht
    exact Or.inr ⟨column,index,rfl,firstColumn,first⟩
  all_goals cases ht

/-- L5 (HEAD): a receiver HEAD reference names an occurrence owned by the receiver. -/
theorem head_owner {source : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed source} {raw : RawSkeleton history}
    (ancestry : AuthenticatedAncestry raw) (child : history.NonseedOccurrence)
    {context : ReceiverContext code} {role : ReceiverRole hcode hseed context}
    (h : (ancestry.registration child).source = .receiver context role)
    (x : history.NonseedOccurrence) (hx : context.head = .birth (history.rank x)) :
    (ancestry.registration x).source.owner = context.receiver := by
  suffices key : ∀ k : Nat, ∀ child : history.NonseedOccurrence, history.rank child = k →
      ∀ role : ReceiverRole hcode hseed context,
      (ancestry.registration child).source = .receiver context role →
      (ancestry.registration x).source.owner = context.receiver from
    key _ child rfl role h
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro child hk role h
    have self : context.head = .birth (history.rank child) →
        (ancestry.registration x).source.owner = context.receiver := by
      intro hs
      have hr : history.rank x = history.rank child := EntryRef.birth.inj (hx.symm.trans hs)
      rw [Tile.Construction.Progress.ReceiverIdentity.rank_injective history hr,h]
      rfl
    rcases ancestry.source_edge child with hinit | ⟨parent,href,hedge⟩
    · rw [h] at hinit
      cases role with
      | q6 column index =>
        obtain ⟨_,_,_,_,_,_,_,head,_,_⟩ := hinit
        exact self head
      | _ => exact hinit.elim
    · rw [h] at hedge
      rcases edge_receiver hedge with ⟨role',hp⟩ | ⟨column,index,hrole,c0,i0⟩
      · have hlt : history.rank parent < history.rank child := by
          have hearlier := (raw.parent child).atom.earlier
          rw [href] at hearlier
          exact hearlier
        exact ih _ (hk ▸ hlt) parent rfl role' hp
      · have bound := (ancestry.registration child).root_bound
        rw [h,hrole] at bound
        exact self (bound.2 c0 i0)

end

end Tile.Construction.Tower.ReferenceOwner


