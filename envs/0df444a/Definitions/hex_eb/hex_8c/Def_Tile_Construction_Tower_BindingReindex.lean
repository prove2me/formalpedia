-- Prove2me | Definitions.hex_eb.hex_8c.Def_Tile_Construction_Tower_BindingReindex
-- name    : Tile_Construction_Tower_BindingReindex
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:06:33.719503+00:00
-- url     : https://prove2.me/theorems/eb8c20d0-fb1d-5efb-b30a-d498ee754259
-- title:
--   Tile.Construction.Tower.BindingReindex
-- statement:
--   # Choice bindings -/.
--
--   Definition layer of module `Tile.Construction.Tower.BindingReindex` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/BindingReindex.lean

import Definitions.hex_b0.hex_90.Def_Tile_Construction_Tower_RecordReindex

set_option autoImplicit false

namespace Tile.Construction.Tower.BindingReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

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

/-- A reference whose birth rank, if any, satisfies `Good`. -/
def RefGood (Good : ℕ → Prop) : EntryRef → Prop
  | .seed _ => True
  | .birth n => Good n

theorem historyBinding_reindex {seed : RawAssembly 3 (GluePort String)}
    {eOld eNew : Nat → Option (Position 3 × TileType 3 (GluePort String))} {rk : ℕ → ℕ}
    {Good : ℕ → Prop} (hlook : ∀ n, Good n → eNew (rk n) = eOld n)
    {ref : EntryRef} (hg : RefGood Good ref) {p : Position 3} {t : TileType 3 (GluePort String)}
    (h : HistoryBinding seed eOld ref p t) : HistoryBinding seed eNew (ref.reindex rk) p t := by
  cases ref with
  | seed q => exact h
  | birth n =>
    change eNew (rk n) = some (p,t)
    rw [hlook n hg]
    exact h

theorem lookup_some {X : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed X) {n : ℕ}
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : history.lookup n = some (p,t)) :
    ∃ z : history.NonseedOccurrence, history.rank z = n ∧
      (history.placement z).position = p ∧ (history.placement z).tile = t := by
  cases history with
  | finite placements run =>
    change (placements[n]?.map fun pl => (pl.position,pl.tile)) = some (p,t) at h
    have hn : n < placements.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hcon)] at h
      cases h
    rw [List.getElem?_eq_getElem hn] at h
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨⟨n,hn⟩,rfl,h.1,h.2⟩
  | omega source trace finish_eq =>
    change some ((trace.placement n).position,(trace.placement n).tile) = some (p,t) at h
    simp only [Option.some.injEq,Prod.mk.injEq] at h
    exact ⟨n,rfl,h.1,h.2⟩

section Map

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  (hlt : ∀ m n, Good m → Good n → m < n → rk m < rk n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hx : Good (old.rank x)) (hy : new.rank y = rk (old.rank x))

include hlook hlt hx hy

theorem earlier_reindex {ref : EntryRef} (hg : RefGood Good ref) (h : old.Earlier ref x) :
    new.Earlier (ref.reindex rk) y := by
  cases ref with
  | seed q => trivial
  | birth n =>
    change rk n < new.rank y
    rw [hy]
    exact hlt _ _ hg hx h

theorem self_reindex {ref : EntryRef} (h : ref = .birth (old.rank x)) :
    ref.reindex rk = .birth (new.rank y) := by
  rw [h,hy]
  rfl

theorem earlierOrSelf_reindex {ref : EntryRef} (hg : RefGood Good ref)
    (h : old.Earlier ref x ∨ ref = .birth (old.rank x)) :
    new.Earlier (ref.reindex rk) y ∨ ref.reindex rk = .birth (new.rank y) := by
  rcases h with h | h
  · exact Or.inl (earlier_reindex hlook hlt hx hy hg h)
  · exact Or.inr (self_reindex hlook hlt hx hy h)

end Map

section Choice

variable {seed : RawAssembly 3 (GluePort String)}
  {eOld eNew : Nat → Option (Position 3 × TileType 3 (GluePort String))} {rk : ℕ → ℕ}
  {Good : ℕ → Prop} (hlook : ∀ n, Good n → eNew (rk n) = eOld n)

include hlook

theorem outgoing_choiceBinding_reindex {r : Occurrence}
    (hg : ∀ ref, r.choice = some ref → RefGood Good ref) (h : r.ChoiceBinding seed eOld) :
    (outgoingReindex rk r).ChoiceBinding seed eNew := by
  rcases r with ⟨ref0,par,src,fr,fe,nw,idx,ch,ce⟩
  cases ch with
  | none =>
    unfold Occurrence.ChoiceBinding
    cases src <;> trivial
  | some ref =>
    have hgr := hg ref rfl
    cases src <;> unfold Occurrence.ChoiceBinding at h ⊢ <;> try exact h.elim
    all_goals
      obtain ⟨i,hi,hm,hb⟩ := h
      exact ⟨i,hi,hm,historyBinding_reindex hlook hgr hb⟩

theorem dispatch_choiceBinding_reindex {r : Dispatch.Occurrence}
    (hg : ∀ ref, r.choice = some ref → RefGood Good ref) (h : r.ChoiceBinding seed eOld) :
    (dispatchReindex rk r).ChoiceBinding seed eNew := by
  rcases r with ⟨ref0,par,src,idx,ch,ce⟩
  cases ch with
  | none =>
    unfold Dispatch.Occurrence.ChoiceBinding
    cases src <;> trivial
  | some ref =>
    have hgr := hg ref rfl
    cases src <;> unfold Dispatch.Occurrence.ChoiceBinding at h ⊢ <;> try exact h.elim
    all_goals
      first
        | (obtain ⟨i,hi,hm,hb⟩ := h
           exact ⟨i,hi,hm,historyBinding_reindex hlook hgr hb⟩)
        | (unfold Dispatch.CbpExit.choiceBinding at h ⊢
           obtain ⟨i,hi,hm,hb⟩ := h
           exact ⟨i,hi,hm,historyBinding_reindex hlook hgr hb⟩)

theorem exit_choiceBinding_reindex {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) (frame : NativeFrame) {ref : EntryRef}
    (hgr : RefGood Good ref) (h : exit.choiceBinding frame ref seed eOld) :
    (SourceTransport.cbpExit rk exit).choiceBinding frame (ref.reindex rk) seed eNew := by
  unfold Dispatch.CbpExit.choiceBinding at h ⊢
  obtain ⟨i,hi,hm,hb⟩ := h
  exact ⟨i,hi,hm,historyBinding_reindex hlook hgr hb⟩

end Choice

section Registration

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  (hlt : ∀ m n, Good m → Good n → m < n → rk m < rk n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hx : Good (old.rank x)) (hy : new.rank y = rk (old.rank x))

include hlook hlt hx hy

/-- The choice references of a record. -/
def ChoiceRefsGood (Good : ℕ → Prop) : AuthSource code hcode hseed → Prop
  | .receiver _ _ => True
  | .selectStation _ choice => ∀ ref, choice = some ref → RefGood Good ref
  | .selectReturn _ choice => RefGood Good choice
  | .dispatch role => ∀ ref, role.choice = some ref → RefGood Good ref
  | .outgoing role => ∀ ref, role.choice = some ref → RefGood Good ref

theorem choiceBound_reindex {a : AuthSource code hcode hseed} (hg : ChoiceRefsGood Good a)
    (h : a.ChoiceBound old x) : (AuthSource.reindex rk a).ChoiceBound new y := by
  have hlook' : ∀ n, Good n → new.lookup (rk n) = old.lookup n := hlook
  cases a with
  | receiver => trivial
  | selectStation role choice =>
    change (SelectStationRole.reindex rk role).ChoiceBinding new y
        (choice.map (EntryRef.reindex rk))
    cases choice with
    | none => exact h
    | some ref =>
      have hgr : RefGood Good ref := hg ref rfl
      obtain ⟨i,hi,hm,hb,he⟩ := h
      exact ⟨i,hi,hm,historyBinding_reindex hlook' hgr hb,
        earlierOrSelf_reindex hlook hlt hx hy hgr he⟩
  | selectReturn role choice =>
    obtain ⟨hb,he⟩ := h
    exact ⟨exit_choiceBinding_reindex hlook' role.exit role.frame hg hb,
      earlier_reindex hlook hlt hx hy hg he⟩
  | dispatch role =>
    obtain ⟨href,hb,hc⟩ := h
    refine ⟨self_reindex hlook hlt hx hy href,dispatch_choiceBinding_reindex hlook' hg hb,?_⟩
    intro ref hr
    change role.choice.map (EntryRef.reindex rk) = some ref at hr
    cases hrc : role.choice with
    | none => rw [hrc] at hr; cases hr
    | some r0 =>
      rw [hrc] at hr
      cases hr
      rcases hc r0 hrc with he | he
      · exact Or.inl (earlier_reindex hlook hlt hx hy (hg r0 hrc) he)
      · exact Or.inr (congrArg (EntryRef.reindex rk) he)
  | outgoing role =>
    obtain ⟨href,hb,hc⟩ := h
    refine ⟨self_reindex hlook hlt hx hy href,outgoing_choiceBinding_reindex hlook' hg hb,?_⟩
    intro ref hr
    change role.choice.map (EntryRef.reindex rk) = some ref at hr
    cases hrc : role.choice with
    | none => rw [hrc] at hr; cases hr
    | some r0 =>
      rw [hrc] at hr
      cases hr
      rcases hc r0 hrc with he | he
      · exact Or.inl (earlier_reindex hlook hlt hx hy (hg r0 hrc) he)
      · exact Or.inr (congrArg (EntryRef.reindex rk) he)

/-- The receiver HEAD reference of a record, if any, is good. -/
def HeadGood (Good : ℕ → Prop) : AuthSource code hcode hseed → Prop
  | .receiver context _ => RefGood Good context.head
  | _ => True

theorem rootBound_reindex {a : AuthSource code hcode hseed} (hg : HeadGood Good a)
    (h : a.RootBound old x) : (AuthSource.reindex rk a).RootBound new y := by
  cases a with
  | receiver context role =>
    obtain ⟨⟨head,hhead,hle,hpos,htile⟩,hq⟩ := h
    have hgh : Good (old.rank head) := by
      have := hg
      change RefGood Good context.head at this
      rw [hhead] at this
      exact this
    have hl := hlook _ hgh
    rw [SourceHistory.lookup_rank] at hl
    obtain ⟨z,hz,zpos,ztile⟩ := lookup_some new hl
    refine ⟨⟨z,?_,?_,?_,?_⟩,?_⟩
    · change context.head.reindex rk = _
      rw [hhead,hz]
      rfl
    · rw [hz,hy]
      rcases Nat.lt_or_eq_of_le hle with hlt' | heq
      · exact (hlt _ _ hgh hx hlt').le
      · rw [heq]
    · rw [zpos,hpos]
      rfl
    · rw [ztile,htile]
      rfl
    · cases role with
      | q6 column index =>
        intro c0 i0
        have := hq c0 i0
        change context.head.reindex rk = _
        rw [this,hy]
        rfl
      | _ => trivial
  | _ => trivial

def registration_reindex (r : AuthRegistration old x)
    (hplace : new.placement y = old.placement x)
    (hc : ChoiceRefsGood Good r.source) (hh : HeadGood Good r.source) :
    AuthRegistration new y where
  source := AuthSource.reindex rk r.source
  node_eq := by rw [move_reindex,r.node_eq,hplace]
  choice_bound := choiceBound_reindex hlook hlt hx hy hc r.choice_bound
  root_bound := rootBound_reindex hlook hlt hx hy hh r.root_bound

end Registration

end

end Tile.Construction.Tower.BindingReindex


