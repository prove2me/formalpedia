-- Prove2me | Definitions.hex_ce.hex_46.Def_Tile_Construction_Tower_HseExtraction_grp
-- name    : Tile_Construction_Tower_HseExtraction_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-27T15:20:05.280462+00:00
-- url     : https://prove2.me/theorems/ce46b1f4-089d-5b11-8428-3b9121e5f241
-- title:
--   Tower.HseExtraction and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Tower.Levels`, `Tile.Construction.Tower.Rigid`, `Tile.Construction.Tower.Chronology`, `Tile.Construction.Tower.HseExtraction`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded). It imports the statement(s) of `Tile_Construction_Tower_LineageTransport_source_comp`, `Tile_Construction_Tower_LineageTransport_material_comp`, `Tile_Construction_Tower_Sites_TowerData_F_fin`, which must be Proved before it is published.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Levels.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Rigid.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Chronology.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/HseExtraction.lean

import Definitions.hex_78.hex_b9.Def_Tile_Construction_Tower_HseKeptMaterials
import Definitions.hex_06.hex_c1.Def_Tile_Construction_Platform_Semantics
import Definitions.hex_01.hex_57.Def_Tile_ATAM_OmegaReplay
import Theorems.hex_04.hex_d2.Thm_Tile_Construction_Tower_Sites_TowerData_F_fin

-- source: Tile.Construction.Tower.Levels
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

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

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- The level named by a stage tag. -/
def stageLvl : SourceMaterial.Stage code → ℕ
  | .receiver c _ => T.recvLvl c
  | .select data => T.hgt data.word.sender
  | .dispatch root _ => T.hgt root.word.sender
  | .outgoing context _ => T.hgt context.word.sender

theorem lvl_of_stage {s : AuthSource code hcode hseed} {t : SourceMaterial.Stage code}
    (h : SourceMaterial.stage s = some t) : T.lvl s = T.stageLvl t := by
  cases s with
  | receiver context role =>
    cases role <;> simp only [SourceMaterial.stage, Option.some.injEq, reduceCtorEq] at h <;>
      subst h <;> rfl
  | selectStation role choice =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl
  | selectReturn role choice =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl
  | dispatch role =>
    rcases role with ⟨ref,parent,source,index,choice,choiceEq⟩
    cases source <;> simp only [SourceMaterial.stage, Option.some.injEq] at h <;> subst h <;> rfl
  | outgoing role =>
    simp only [SourceMaterial.stage, Option.some.injEq] at h
    subst h
    rfl

theorem nonreceiver_of_choice {s : AuthSource code hcode hseed} {r : EntryRef}
    (h : choiceRef s = some r) :
    ∀ (c : ReceiverContext code) (role : ReceiverRole hcode hseed c), s ≠ .receiver c role := by
  rintro c role rfl
  simp [choiceRef] at h

theorem edge_lvl {N : ℕ} {ref : EntryRef} {z o : T.Occ N}
    (he : AuthSourceEdge ref (T.reg N z) (T.reg N o)) :
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N o) := by
  have hown := Tile.Construction.Tower.OwnerStable.ownerStable ref _ _ he
  have hcb := ((T.cs N).ancestry.registration z).choice_bound
  change (T.reg N z).ChoiceBound _ _ at hcb
  generalize hs : T.reg N z = s at he hown hcb
  generalize ho : T.reg N o = s' at he hown
  cases he
  case receiver context before after edge => exact le_refl _
  case receiverSelect context index after last word side parity frame column first =>
    rw [T.sender_le_of_afterClaim z hs trivial]
    change T.hgt context.receiver ≤ T.hgt after.word.sender
    rw [word]
    exact le_refl _
  case outgoingReceiver before context column index target last gate firstColumn first =>
    obtain ⟨href,-,-⟩ := hcb
    have hg : context.gate = .birth ((T.cs N).history.rank z) := gate.trans href
    rw [T.lvl_receiver_birth hg]
    change T.hgt before.source.context.word.sender ≤ _
    rw [← handoff_q6_sender target]
    exact le_max_right _ _
  all_goals
    rcases hown with h | ⟨_,_,_,_,h1,h2⟩
    · rw [T.lvl_nonreceiver (by intro c r hc; cases hc),
        T.lvl_nonreceiver (by intro c r hc; cases hc),h]
    · cases h2

theorem parent_lvl {N : ℕ} {z o : T.Occ N}
    (hp : ((T.cs N).raw.parent o).atom.ref = .birth (T.rk N z)) :
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N o) := by
  rcases (T.cs N).ancestry.source_edge o with hinit | ⟨q,hq,hedge⟩
  · exfalso
    change (T.reg N o).Initial _ _ at hinit
    rw [hp] at hinit
    rcases hr : T.reg N o with ⟨c,role⟩ | _ | _ | _ | _
    all_goals rw [hr] at hinit
    · cases role
      all_goals try exact hinit.elim
      obtain ⟨anchor,hrest⟩ := hinit
      have h1 := hrest.2.2.2.2.2.1
      have h2 := hrest.2.2.2.2.1
      rw [h2] at h1
      cases h1
    all_goals exact hinit.elim
  · have hzq : z = q := T.rk_injective (by
      have := hp.symm.trans hq
      injection this)
    subst hzq
    exact T.edge_lvl hedge

theorem atom_lvl {N : ℕ} {x : T.Occ N} {po : Position 2}
    (dc : DecoratedCommit (T.cs N).history x po)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (mem : dc.commit.witness.ContainsCell cell) {z : T.Occ N}
    (hz : (commitAtom dc cell mem).ref = .birth (T.rk N z)) :
    T.lvl (T.reg N z) ≤ T.hgt po := by
  obtain ⟨hpos,-⟩ := Tile.Construction.Tower.DecorationReindex.commitAtom_spec dc cell mem
  have hb := (commitAtom dc cell mem).bound
  rw [hz] at hb
  change (T.cs N).history.lookup ((T.cs N).history.rank z) = some _ at hb
  rw [SourceHistory.lookup_rank] at hb
  have hzpos : T.pos N z = (commitAtom dc cell mem).position := by
    have := congrArg (fun p => p.map Prod.fst) hb
    show ((T.cs N).history.placement z).position = _
    simpa using this
  have hm : cell ∈ dc.commit.witness.cells := by
    unfold ExactDecoderWitness.ContainsCell at mem; exact mem
  have sub := Tile.Construction.Invariant.ParentPresent.past_sub x dc.commit.past
  let w := Tile.Construction.Tower.WitnessTransfer.transferSub dc.commit.witness sub
  have uses : w.UsesOccurrence (T.cs N).history z := by
    refine ⟨cell,?_,hzpos.trans hpos⟩
    change cell ∈ (Tile.Construction.Tower.WitnessTransfer.transfer dc.commit.witness _).cells
    rw [Tile.Construction.Tower.WitnessTransfer.transfer_cells]
    exact hm
  have howner : (T.reg N z).owner = po := ((T.cs N).roots po _ w).2 z uses
  have hc : cell ∈ T.cellsOf po := by rw [← T.decoration_cells dc]; exact hm
  exact T.lvl_le_of_cell z hc (hzpos.trans hpos) howner

theorem choice_target {N : ℕ} (child : T.Occ N) {ref : EntryRef}
    (h : choiceRef (T.reg N child) = some ref) (x : T.Occ N) (hx : ref = .birth (T.rk N x)) :
    ∃ r, choiceRef (T.reg N x) = some r := by
  suffices key : ∀ k : Nat, ∀ child : T.Occ N, T.rk N child = k →
      ∀ ref, choiceRef (T.reg N child) = some ref → ref = .birth (T.rk N x) →
      ∃ r, choiceRef (T.reg N x) = some r from key _ child rfl ref h hx
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro child hk ref h hx
    have self : ref = .birth (T.rk N child) → ∃ r, choiceRef (T.reg N x) = some r := by
      intro hs
      have hr : T.rk N x = T.rk N child := EntryRef.birth.inj (hx.symm.trans hs)
      rw [T.rk_injective hr]
      exact ⟨ref,h⟩
    change choiceRef ((T.cs N).ancestry.registration child).source = some ref at h
    rcases (T.cs N).ancestry.source_edge child with hinit | ⟨parent,href,hedge⟩
    · rw [initial_choiceRef hinit] at h
      cases h
    · rcases edge_choice hedge h with hr | hr | ⟨hp,-⟩
      · exact self hr
      · exact self (ownRef_birth ((T.cs N).ancestry.registration child).choice_bound hr)
      · have hlt : T.rk N parent < T.rk N child := by
          have hearlier := ((T.cs N).raw.parent child).atom.earlier
          rw [href] at hearlier
          exact hearlier
        exact ih _ (hk ▸ hlt) parent rfl ref hp hx

theorem choice_lvl {N : ℕ} {z o : T.Occ N}
    (h : choiceRef (T.reg N o) = some (.birth (T.rk N z))) :
    T.lvl (T.reg N z) = T.lvl (T.reg N o) := by
  obtain ⟨r,hr⟩ := T.choice_target o h z rfl
  have hown := choice_owner (T.cs N).ancestry o h z rfl
  rw [T.lvl_nonreceiver (nonreceiver_of_choice hr),T.lvl_nonreceiver (nonreceiver_of_choice h)]
  exact congrArg T.hgt hown

theorem head_lvl {N : ℕ} {z o : T.Occ N} {c : ReceiverContext code}
    {role : ReceiverRole hcode hseed c} (hr : T.reg N o = .receiver c role)
    (hz : c.head = .birth (T.rk N z)) : T.lvl (T.reg N z) = T.lvl (T.reg N o) := by
  obtain ⟨hd,-,⟨col,idx,hq,-⟩,hh,-⟩ :=
    Tile.Construction.Progress.ReceiverIdentity.receiver_head_root (T.cs N).ancestry (show
      ((T.cs N).ancestry.registration o).source = .receiver c role from hr)
  have : hd = z := T.rk_injective (by
    have := hh.symm.trans hz
    injection this)
  subst this
  change T.reg N hd = _ at hq
  rw [hq,hr]
  rfl

theorem selected_lvl {N : ℕ} {z o : T.Occ N} {dsp : Dispatch.Occurrence}
    (hr : T.reg N o = .dispatch dsp) (hz : dsp.source.root.selected = .birth (T.rk N z)) :
    T.lvl (T.reg N z) = T.lvl (T.reg N o) := by
  obtain ⟨sel,-,role,-,-,hsel,-,-,hselreg,-,-,-,-,-,-,-,hsender,-⟩ :=
    (T.cs N).ancestry.selected_root o dsp hr
  have : sel = z := T.rk_injective (by
    have := hsel.symm.trans hz
    injection this)
  subst this
  change T.reg N sel = _ at hselreg
  rw [hselreg,hr]
  change T.hgt role.word.sender = T.hgt dsp.owner
  rw [hsender,Tile.Construction.Progress.OwnerDescent.dispatch_owner_root]

theorem entry_lvl {N : ℕ} {w : T.Occ N} {Tg : SourceMaterial.Stage code}
    (hT : SourceMaterial.stage (T.reg N w) = some Tg) :
    T.lvl (T.reg N ((T.cs N).materials.material w Tg hT).entry) = T.lvl (T.reg N w) := by
  have h1 : SourceMaterial.stage (T.reg N ((T.cs N).materials.material w Tg hT).entry) = some Tg :=
    ((T.cs N).materials.material w Tg hT).sameStage
  rw [T.lvl_of_stage h1,T.lvl_of_stage hT]

/-- A registered writer or auxiliary, or a birth atom of its Commit decoration. -/
def RegNeed {N : ℕ} {e : T.Occ N} {own : Position 2} {s : AuthSource code hcode hseed}
    (v : SourceMaterial.RegisteredEarlier (T.cs N).ancestry e own s) (z : T.Occ N) : Prop :=
  v.occurrence = z ∨ ∃ (dc : DecoratedCommit (T.cs N).history e s.owner)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (mem : dc.commit.witness.ContainsCell cell),
    v.decoration = .represented dc ∧ (commitAtom dc cell mem).ref = .birth (T.rk N z)

/-- What the record of `o` itself needs strictly earlier (or the entry, at or before). -/
def DNeed (N : ℕ) (z o : T.Occ N) : Prop :=
  ((T.cs N).raw.parent o).atom.ref = .birth (T.rk N z) ∨
  (∃ (q : T.Occ N) (hq : ((T.cs N).raw.parent o).atom.ref = .birth (T.rk N q))
    (dc : DecoratedCommit (T.cs N).history o (T.reg N q).owner)
    (cell : Blocks.Offset 3 (Tile.Construction.Model.Repr.blockScale code.tiles.length))
    (mem : dc.commit.witness.ContainsCell cell),
    (T.cs N).ancestry.represented_parent o q hq = .represented dc ∧
    (commitAtom dc cell mem).ref = .birth (T.rk N z)) ∨
  (choiceRef (T.reg N o) = some (.birth (T.rk N z)) ∧ z ≠ o) ∨
  (∃ (c : ReceiverContext code) (role : ReceiverRole hcode hseed c),
    T.reg N o = .receiver c role ∧ c.head = .birth (T.rk N z) ∧ z ≠ o) ∨
  (∃ dsp : Dispatch.Occurrence, T.reg N o = .dispatch dsp ∧
    dsp.source.root.selected = .birth (T.rk N z)) ∨
  (∃ (dsp : Dispatch.Occurrence) (final : SelectReturnRole) (lc : EntryRef),
    T.reg N o = .dispatch dsp ∧ T.reg N z = .selectReturn final lc ∧
    final.word.sender = dsp.source.root.word.sender ∧ T.rk N z < T.rk N o) ∨
  (∃ (Tg : SourceMaterial.Stage code) (hT : SourceMaterial.stage (T.reg N o) = some Tg),
    ((T.cs N).materials.material o Tg hT).entry = z ∧ z ≠ o)

/-- What the material of consumer `w` needs strictly before its entry `e`. -/
def CNeed (N : ℕ) (w z e : T.Occ N) : Prop :=
  ∃ (Tg : SourceMaterial.Stage code) (hT : SourceMaterial.stage (T.reg N w) = some Tg),
    ((T.cs N).materials.material w Tg hT).entry = e ∧
    ∃ i, (∃ src hs, T.RegNeed ((((T.cs N).materials.material w Tg hT).realized i).writer src hs)
        z) ∨
      (∃ src hs, T.RegNeed ((((T.cs N).materials.material w Tg hT).realized i).auxiliary src hs) z)

theorem earlierOrSelf_lt {N : ℕ} {z o : T.Occ N}
    (h : (T.cs N).history.Earlier (.birth (T.rk N z)) o ∨
      (EntryRef.birth (T.rk N z) : EntryRef) = .birth ((T.cs N).history.rank o))
    (hne : z ≠ o) : T.rk N z < T.rk N o := by
  rcases h with h | h
  · exact h
  · exact absurd (T.rk_injective (by injection h)) hne

theorem dneed_lt {N : ℕ} {z o : T.Occ N} (h : T.DNeed N z o) : T.rk N z < T.rk N o := by
  rcases h with h | ⟨q,hq,dc,cell,mem,-,h⟩ | ⟨h,hne⟩ | ⟨c,role,hr,hh,hne⟩ | ⟨dsp,hr,hs⟩ |
    ⟨-,-,-,-,-,-,h⟩ | ⟨Tg,hT,he,hne⟩
  · have := ((T.cs N).raw.parent o).atom.earlier
    rw [h] at this; exact this
  · have := (commitAtom dc cell mem).earlier
    rw [h] at this; exact this
  · have hb := ((T.cs N).ancestry.registration o).choice_bound
    change (T.reg N o).ChoiceBound _ _ at hb
    generalize T.reg N o = s at hb h
    cases s with
    | receiver => simp [choiceRef] at h
    | selectStation role choice =>
      simp only [choiceRef] at h
      subst h
      obtain ⟨i,-,hrest⟩ := hb
      exact T.earlierOrSelf_lt hrest.2.2 hne
    | selectReturn role choice =>
      simp only [choiceRef,Option.some.injEq] at h
      subst h
      exact hb.2
    | dispatch role =>
      rcases hb.2.2 _ h with hE | hE
      · exact hE
      · exact T.earlierOrSelf_lt (Or.inr (hE.trans hb.1)) hne
    | outgoing role =>
      rcases hb.2.2 _ h with hE | hE
      · exact hE
      · exact T.earlierOrSelf_lt (Or.inr (hE.trans hb.1)) hne
  · have hb := ((T.cs N).ancestry.registration o).root_bound
    change (T.reg N o).RootBound _ _ at hb
    rw [hr] at hb
    obtain ⟨⟨hd,hhd,hle,-⟩,-⟩ := hb
    have : hd = z := T.rk_injective (by
      have := hhd.symm.trans hh
      injection this)
    subst this
    rcases Nat.lt_or_eq_of_le hle with hl | hl
    · exact hl
    · exact absurd (T.rk_injective hl) hne
  · obtain ⟨sel,-,-,-,-,hsel,hearly,-⟩ := (T.cs N).ancestry.selected_root o dsp hr
    rw [hs] at hearly
    exact hearly
  · exact h
  · have hle := ((T.cs N).materials.material o Tg hT).at_or_before
    rw [he] at hle
    rcases Nat.lt_or_eq_of_le hle with hl | hl
    · exact hl
    · exact absurd (T.rk_injective hl) hne

theorem regNeed_lt {N : ℕ} {e : T.Occ N} {own : Position 2} {s : AuthSource code hcode hseed}
    {v : SourceMaterial.RegisteredEarlier (T.cs N).ancestry e own s} {z : T.Occ N}
    (h : T.RegNeed v z) : T.rk N z < T.rk N e := by
  rcases h with rfl | ⟨dc,cell,mem,-,h⟩
  · exact v.earlier
  · have := (commitAtom dc cell mem).earlier
    rw [h] at this; exact this

theorem cneed_lt {N : ℕ} {w z e : T.Occ N} (h : T.CNeed N w z e) : T.rk N z < T.rk N e := by
  obtain ⟨Tg,hT,he,i,⟨src,hs,h⟩ | ⟨src,hs,h⟩⟩ := h
  · have := T.regNeed_lt h; rw [he] at this; exact this
  · have := T.regNeed_lt h; rw [he] at this; exact this

theorem dneed_lvl {N : ℕ} {z o : T.Occ N} (h : T.DNeed N z o) :
    T.lvl (T.reg N z) ≤ T.lvl (T.reg N o) := by
  rcases h with h | ⟨q,hq,dc,cell,mem,hd,h⟩ | ⟨h,-⟩ | ⟨c,role,hr,hh,-⟩ | ⟨dsp,hr,hs⟩ |
    ⟨dsp,final,lc,hr,hz,hsend,-⟩ | ⟨Tg,hT,he,-⟩
  · exact T.parent_lvl h
  · exact le_trans (T.atom_lvl dc cell mem h)
      (le_trans (T.hgt_owner_le_lvl _) (T.parent_lvl hq))
  · exact (T.choice_lvl h).le
  · exact (T.head_lvl hr hh).le
  · exact (T.selected_lvl hr hs).le
  · rw [hz,hr]
    change T.hgt final.word.sender ≤ T.hgt dsp.owner
    rw [hsend,Tile.Construction.Progress.OwnerDescent.dispatch_owner_root]
  · rw [← he]; exact (T.entry_lvl hT).le

end TowerData

end

end Tile.Construction.Tower.Sites



end

-- source: Tile.Construction.Tower.Rigid
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.LineageTransport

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

def IsOutStation : SourcePiece → Prop
  | .outStation .. => True
  | _ => False

def IsCbpStation : Dispatch.SourcePiece → Prop
  | .cbpStation .. => True
  | _ => False

/-- OUT/CBP stations and SELECT stations before their choice. -/
def Unbound : AuthSource code hcode hseed → Prop
  | .outgoing r => r.choice = none ∧ IsOutStation r.source
  | .dispatch r => r.choice = none ∧ IsCbpStation r.source
  | .selectStation _ c => c = none
  | _ => False

/-- Not a receiver record. -/
def NonReceiver (s : AuthSource code hcode hseed) : Prop :=
  ∀ (c : ReceiverContext code) (r : ReceiverRole hcode hseed c), s ≠ .receiver c r

theorem nonReceiver_of_unbound {s : AuthSource code hcode hseed} (h : Unbound s) :
    NonReceiver s := by
  rintro c r rfl
  exact h

/-- An unbound parent has a nonreceiver child of its own owner. -/
theorem edge_unbound {ref : EntryRef} {a b : AuthSource code hcode hseed}
    (he : AuthSourceEdge ref a b) (hu : Unbound a) : a.owner = b.owner ∧ NonReceiver b := by
  have hown := Tile.Construction.Tower.OwnerStable.ownerStable ref a b he
  cases he with
  | receiver => exact hu.elim
  | receiverSelect => exact hu.elim
  | selectStation before after oldChoice newChoice edge choice =>
    refine ⟨?_,by rintro c r h; cases h⟩
    rcases hown with h | ⟨_,_,_,_,-,h⟩
    · exact h
    · cases h
  | selectReset => cases hu
  | selectReturn => exact hu.elim
  | selectDispatch => exact hu.elim
  | dispatch before after edge =>
    refine ⟨?_,by rintro c r h; cases h⟩
    rcases hown with h | ⟨_,_,_,_,-,h⟩
    · exact h
    · cases h
  | dispatchOutgoing before after edge =>
    refine ⟨?_,by rintro c r h; cases h⟩
    rcases hown with h | ⟨_,_,_,_,-,h⟩
    · exact h
    · cases h
  | outgoing before after edge =>
    refine ⟨?_,by rintro c r h; cases h⟩
    rcases hown with h | ⟨_,_,_,_,-,h⟩
    · exact h
    · cases h
  | outgoingReceiver before context column index target last gate firstColumn first =>
    exfalso
    obtain ⟨w,pass,p,hp,-⟩ := Tile.Construction.Invariant.ReceiverInput.handoff_q6 target
    have := hu.2
    rw [hp] at this
    exact this

namespace TowerData

variable (T : TowerData code hcode hseed)

theorem lvl_edge_unbound {ref : EntryRef} {a b : AuthSource code hcode hseed}
    (he : AuthSourceEdge ref a b) (hu : Unbound a) : T.lvl a = T.lvl b := by
  obtain ⟨hown,hnr⟩ := edge_unbound he hu
  rw [T.lvl_nonreceiver (nonReceiver_of_unbound hu),T.lvl_nonreceiver hnr,hown]

end TowerData

end

end Tile.Construction.Tower.Sites

open Tile.Construction.Tower.Sites in
#print axioms TowerData.lvl_edge_unbound



end

-- source: Tile.Construction.Tower.Chronology
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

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

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- The snapshot stage of level `m`. -/
def snapStage (m : ℕ) : ℕ := (T.F_fin m).toFinset.sup T.birth

/-- The snapshot stage of a site: that of its level. -/
def snap (p : Position 3) : ℕ := T.snapStage (T.M p)

end TowerData

end

end Tile.Construction.Tower.Sites



end

-- source: Tile.Construction.Tower.HseExtraction
section

set_option autoImplicit false

namespace Tile.Construction.Tower.HseExtraction

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.RecipeReindex Tile.Construction.Tower.HseKeep

open Tile.Construction.Tower.HseKeptAncestry Tile.Construction.Tower.HseKeptMaterials

open Tile.Construction.Tower.LineageTransport Tile.Construction.Platform.Semantics SourceMaterial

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

/-- The native seed lies in every producible state. -/
theorem seed_sub {S : (simulator code hcode hseed).State}
    (h : (simulator code hcode hseed).Producible S) {p : Position 3}
    {t : TileType 3 (GluePort String)} (hs : (simulator code hcode hseed).seed p = some t) :
    S.1 p = some t := by
  have hseed0 : ((simulator code hcode hseed).seedState).1 p = some t := by
    rw [seedState_raw]
    exact hs
  exact System.Produces.isSubconfiguration _ h p t hseed0

section Kept

variable {X : (simulator code hcode hseed).State} (cX : SourceCertificate code hcode hseed X)
  (K : KeptHistory cX.history (Keep cX))

/-- Every block decoded in `X` is decoded identically in the kept state. -/
theorem represented_kept :
    (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
        K.state.1 =
      (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
          X.1 := by
  funext q
  cases hq : (representation code hcode hseed).represented
      Tile.Construction.Encoding.GridLayout.slice X.1 q with
  | none =>
    cases hH : (representation code hcode hseed).represented
        Tile.Construction.Encoding.GridLayout.slice K.state.1 q with
    | none => rfl
    | some t =>
      have hX := Representation.represented_mono (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice K.state_le q t hH
      rw [hq] at hX
      cases hX
  | some t =>
    have hdec := hq
    rw [represented_eq_decode] at hdec
    obtain ⟨w⟩ := ExactDecoderWitness.nonempty_of_decode hdec
    have keep : ∀ cell ∈ w.cells, ∀ τ,
        Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) X.1
            (Tile.Construction.Encoding.GridLayout.slice.embed q) cell = some τ →
          Blocks.extract (Tile.Construction.Model.Repr.blockScale code.tiles.length) K.state.1
            (Tile.Construction.Encoding.GridLayout.slice.embed q) cell = some τ := by
      intro cell hcell τ hτ
      rw [Blocks.extract_apply] at hτ ⊢
      rcases seed_or_occurrence cX.history hτ with hs | ⟨o,hpos,htile⟩
      · exact seed_sub K.hist.producible hs
      · have ho : Keep cX o := by
          change Dec X (cX.ancestry.registration o).source.owner
          rw [(cX.roots q t w).2 o ⟨cell,hcell,hpos⟩]
          exact ⟨t,hq⟩
        have hn := K.hist.nodeAtFinal (K.occ o ho)
        rw [K.occ_placement,hpos,htile] at hn
        exact hn
    have hK := (Tile.Construction.Tower.WitnessTransfer.transfer w keep).decode
    rw [represented_eq_decode]
    exact hK

/-- The kept source certificate. -/
def certH (clean : CleanAndRootOwnership code hcode hseed) :
    SourceCertificate code hcode hseed K.state where
  history := K.hist
  raw := rawH cX K
  ancestry := ancH cX K
  materials := materialsH cX K
  roots := (clean K.state K.hist (rawH cX K) (ancH cX K) (materialsH cX K)).1

/-- The kept lineage certificate over `beta`. -/
def lineageH (clean : CleanAndRootOwnership code hcode hseed) {beta : (code.system hcode).State}
    (hrep : (representation code hcode hseed).represented
        Tile.Construction.Encoding.GridLayout.slice X.1 = beta.1) :
    LineageCertificate code hcode hseed K.state beta where
  toSourceCertificate := certH cX K clean
  decode_eq := by
    rw [represented_kept cX K,hrep]
  owner_decoded := by
    intro y
    obtain ⟨t,ht⟩ := K.src_keep y
    rw [hrep] at ht
    rw [← owner_reindex (rk cX) (cX.ancestry.registration (K.src y)).source] at ht
    exact ⟨t,ht⟩

end Kept

section Embedding

variable {G X : (simulator code hcode hseed).State} {alpha beta : (code.system hcode).State}
  (c : LineageCertificate code hcode hseed G alpha) (cX : SourceCertificate code hcode hseed X)
  (e : SourceEmbedding c.toSourceCertificate cX)
  (hαβ : (code.system hcode).Produces alpha beta)
  (hrep : (representation code hcode hseed).represented Tile.Construction.Encoding.GridLayout.slice
      X.1 = beta.1)
  (K : KeptHistory cX.history (Keep cX))

include hαβ hrep in
/-- The images of the old occurrences are kept: their owners are decoded
in `alpha`, hence in `beta`, which `X` represents. -/
theorem keepImg (o : c.history.NonseedOccurrence) : Keep cX (e.occurrence o) := by
  obtain ⟨t,ht⟩ := c.owner_decoded o
  refine ⟨t,?_⟩
  rw [Tile.Construction.Tower.OwnerTransport.source_owner _ (e.source o),hrep]
  exact System.Produces.isSubconfiguration _ hαβ _ _ ht

include hαβ hrep in
/-- The direct occurrence map `c → cH`. -/
def occE (o : c.history.NonseedOccurrence) : K.hist.NonseedOccurrence :=
  K.occ (e.occurrence o) (keepImg c cX e hαβ hrep o)

/-- A total extension of `K.occ`, defaulting to a given H occurrence. -/
def occT (d : K.hist.NonseedOccurrence) (x : cX.history.NonseedOccurrence) :
    K.hist.NonseedOccurrence :=
  if hx : Keep cX x then K.occ x hx else d

theorem occT_eq (d : K.hist.NonseedOccurrence) :
    ∀ x hx, occT cX K d x = K.occ x hx := by
  intro x hx
  unfold occT
  rw [dif_pos hx]

theorem occT_comp (d : K.hist.NonseedOccurrence) :
    occT cX K d ∘ e.occurrence = occE c cX e hαβ hrep K := by
  funext o
  exact occT_eq cX K d _ _

theorem src_occE (o : c.history.NonseedOccurrence) :
    K.src (occE c cX e hαβ hrep K o) = e.occurrence o :=
  K.src_occ _

include hαβ hrep in
/-- The direct embedding of the given certificate into the kept certificate. -/
def embH (clean : CleanAndRootOwnership code hcode hseed) :
    SourceEmbedding c.toSourceCertificate (certH cX K clean) where
  history := {
    rankMap := rk cX ∘ e.history.rankMap
    lookup_preserved := by
      intro n p t hn
      obtain ⟨z,hz,-,-⟩ := lookup_some c.history hn
      have hX := e.history.lookup_preserved n p t hn
      have hg : Good cX (e.history.rankMap n) :=
        ⟨e.occurrence z,by rw [e.rank_eq,hz],keepImg c cX e hαβ hrep z⟩
      change K.hist.lookup (rk cX (e.history.rankMap n)) = _
      rw [hlook cX K _ hg]
      exact hX }
  occurrence := occE c cX e hαβ hrep K
  rank_eq := by
    intro o
    change K.hist.rank (K.occ (e.occurrence o) _) = rk cX (e.history.rankMap (c.history.rank o))
    rw [K.occ_rank,e.rank_eq]
  node_eq := by
    intro o
    change K.hist.placement (K.occ (e.occurrence o) _) = c.history.placement o
    rw [K.occ_placement,e.node_eq]
  alias_eq := by
    intro o
    exact (alias_rel cX K _ _ (src_occE c cX e hαβ hrep K o)).trans (e.alias_eq o)
  source := by
    intro o
    exact source_comp e.history.rankMap (rk cX) _ _ _ (e.source o)
        (source_rel cX K _ _ (src_occE c cX e hαβ hrep K o))
  parent := by
    intro o
    exact atom_comp e.history.rankMap (rk cX) (e.parent o)
        (parent_rel cX K _ _ (src_occE c cX e hαβ hrep K o))
  direction := by
    intro o
    exact (direction_rel cX K _ _ (src_occE c cX e hαβ hrep K o)).trans (e.direction o)
  parent_occurrence := by
    intro o p hp
    have h1 := e.parent_occurrence o p hp
    change (cX.raw.parent (K.src (occE c cX e hαβ hrep K o))).atom.ref.reindex (rk cX) =
      .birth (K.hist.rank (K.occ (e.occurrence p) _))
    rw [src_occE,h1,K.occ_rank]
    rfl
  parent_decoration := by
    intro o p oldParent newParent
    have mid := e.parent_occurrence o p oldParent
    exact decoration_comp e.history.rankMap (rk cX) (e.parent_decoration o p oldParent mid)
      (parentDecoration_rel cX K _ _ _ _ (src_occE c cX e hαβ hrep K o)
        (src_occE c cX e hαβ hrep K p) mid newParent)
  material := by
    intro o T hst
    obtain ⟨T2,hst2,rel1⟩ := e.material o T hst
    have newStage : stage ((ancH cX K).registration (occE c cX e hαβ hrep K o)).source =
        some (Stage.reindex (rk cX) T2) := by
      rw [ancH_source,src_occE,stage_reindex,hst2]
      rfl
    refine ⟨Stage.reindex (rk cX) T2,newStage,?_⟩
    have rel2 := material_rel cX K (occT cX K (occE c cX e hαβ hrep K o))
      (occT_eq cX K _) (occE c cX e hαβ hrep K o) (e.occurrence o)
      (src_occE c cX e hαβ hrep K o) T2 hst2 _ newStage
    have rel := material_comp e.history.rankMap (rk cX) e.occurrence _ rel1 rel2
    rw [occT_comp] at rel
    exact rel

end Embedding

/-- HSE for the fixed lineage family, from relative extension and root ownership. -/
theorem hse_of (ext : RelativeExtension code hcode hseed)
    (clean : CleanAndRootOwnership code hcode hseed) :
    CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) := by
  intro G X alpha beta _ c hαβ hGX hrep
  obtain ⟨cX,⟨e⟩⟩ := ext c.toSourceCertificate hGX
  let K := keptHistory cX.history cX.raw (Keep cX) (parentClosed cX)
  have sub : Configuration.IsSubconfiguration G.1 K.state.1 := by
    intro p t h
    rcases seed_or_occurrence c.history h with hs | ⟨o,hpos,htile⟩
    · exact seed_sub K.hist.producible hs
    · have hn := K.hist.nodeAtFinal (occE c cX e hαβ hrep K o)
      change K.state.1 (K.hist.placement (K.occ (e.occurrence o) _)).position =
        some (K.hist.placement (K.occ (e.occurrence o) _)).tile at hn
      rw [K.occ_placement,e.node_eq,hpos,htile] at hn
      exact hn
  exact ⟨{
    core := K.state
    coreCertificate := lineageH cX K clean hrep
    before := (System.produces_iff_isSubconfiguration_of_producible _ c.history.producible
      K.hist.producible).mpr sub
    after := (System.produces_iff_isSubconfiguration_of_producible _ K.hist.producible
      cX.history.producible).mpr K.state_le
    preserves := embH c cX e hαβ hrep K clean }⟩

/-- The ledger field `hereditary_safe_extraction`, with its exact type. -/
theorem hereditary_safe_extraction :
    ∀ (certificate : Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Certificate),
      Tile.Construction.Passes.Out.OutgoingSource.PaperStatic.Valid certificate →
      Tile.Construction.Passes.Cbp.RawCbp.SourcePrefixCorrect →
          Tile.Construction.Passes.Cbp.InstalledContracts.InstalledHeaderFacts →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.LiveKeyTables →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.HeaderClosures →
      Tile.Construction.Platform.StaticContracts.InstalledCbp.ResidueAbsorption →
      Tile.Construction.Passes.Lift.LftCodebook.Codebook →
          Tile.Construction.Travel.RouteOK.TrvCodebook →
      ∀ (code : CanonicalTargetCode 2) (hcode : code.Valid)
        (_h1 : code.temperature = 1) (hseed : code.seed.length = 1),
      RelativeExtension code hcode hseed → CleanAndRootOwnership code hcode hseed →
      RepresentationCommitSound.CommitAttachable (representation code hcode hseed)
        Tile.Construction.Encoding.GridLayout.slice (simulator code hcode hseed)
            (code.system hcode) →
      CertifiedSteps.HSE (LineageCertificate code hcode hseed) (@LineageEmb code hcode hseed) :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ ext clean _ => hse_of ext clean

end

end Tile.Construction.Tower.HseExtraction



end


