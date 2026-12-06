-- Prove2me | Definitions.hex_0f.hex_de.Def_Tile_Construction_Tower_PullbackAncestry
-- name    : Tile_Construction_Tower_PullbackAncestry
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:20:57.316843+00:00
-- url     : https://prove2.me/theorems/0fde811a-7b4b-431e-9707-2dd711dbe0a1
-- title:
--   Tile.Construction.Tower.PullbackAncestry
-- statement:
--   # Identity reindexing of a record -/.
--
--   Definition layer of module `Tile.Construction.Tower.PullbackAncestry` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/PullbackAncestry.lean

import Definitions.hex_41.hex_72.Def_Tile_Construction_Tower_HseKeptAncestry

set_option autoImplicit false

namespace Tile.Construction.Tower.PullbackAncestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.BindingReindex Tile.Construction.Tower.DecorationReindex

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.AuthEdgeReindex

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

theorem selectStationRole_reindex_id (role : SelectStationRole) :
    SelectStationRole.reindex id role = role := by
  rcases role with ⟨⟨s,a,j,v,b⟩,side,odd,column,trace,slot,frame,frame_eq⟩
  cases a <;> rfl

theorem selectReturnRole_reindex_id (role : SelectReturnRole) :
    SelectReturnRole.reindex id role = role := by
  rcases role with ⟨⟨s,a,j,v,b⟩,side,odd,frame,frame_eq,exit,extra,index⟩
  cases a <;> rfl

theorem option_map_reindex_id (o : Option EntryRef) : o.map (EntryRef.reindex id) = o := by
  cases o with
  | none => rfl
  | some r => exact congrArg some (EntryRef.reindex_id r)

theorem dispatchOccurrence_ext {r s : Dispatch.Occurrence} (h1 : r.ref = s.ref)
    (h2 : r.parent = s.parent) (h3 : r.source = s.source) (h4 : r.index.val = s.index.val)
    (h5 : r.choice = s.choice) : r = s := by
  rcases r with ⟨ref,par,src,idx,ch,ce⟩
  rcases s with ⟨ref',par',src',idx',ch',ce'⟩
  simp only at h1 h2 h3 h4 h5
  subst h1 h2 h3 h5
  have : idx = idx' := Fin.ext h4
  subst this
  rfl

theorem outgoingOccurrence_ext {r s : Occurrence} (h1 : r.ref = s.ref)
    (h2 : r.parent = s.parent) (h3 : r.source = s.source) (h3' : r.frame = s.frame)
    (h4 : r.index.val = s.index.val) (h5 : r.choice = s.choice) : r = s := by
  rcases r with ⟨ref,par,src,fr,fe,nw,idx,ch,ce⟩
  rcases s with ⟨ref',par',src',fr',fe',nw',idx',ch',ce'⟩
  simp only at h1 h2 h3 h3' h4 h5
  subst h1 h2 h3 h3' h5
  have : idx = idx' := Fin.ext h4
  subst this
  rfl

theorem dispatchReindex_id (r : Dispatch.Occurrence) : dispatchReindex id r = r :=
  dispatchOccurrence_ext (EntryRef.reindex_id r.ref) (EntryRef.reindex_id r.parent)
    (Tile.Construction.Tower.LineageTransport.dispatchPiece_id r.source) rfl
        (option_map_reindex_id r.choice)

theorem outgoingReindex_id (r : Occurrence) : outgoingReindex id r = r :=
  outgoingOccurrence_ext (EntryRef.reindex_id r.ref) (EntryRef.reindex_id r.parent)
    (Tile.Construction.Tower.LineageTransport.outgoingPiece_id r.source) rfl rfl
        (option_map_reindex_id r.choice)

theorem receiver_reindex_id (context : ReceiverContext code)
    (role : ReceiverRole hcode hseed context) :
    (AuthSource.receiver (SourceTransport.receiverContext id context)
      (ReceiverRole.reindex id context role) : AuthSource code hcode hseed) =
      .receiver context role := by
  rcases context with ⟨rc,sd,⟨s,a,j,v,b⟩,gate,head,fields,we,se,sh,pe⟩
  cases a <;> cases gate <;> cases head <;> cases role <;> rfl

/-- Reindexing by the identity changes no record. -/
theorem authSource_reindex_id (a : AuthSource code hcode hseed) : AuthSource.reindex id a = a := by
  cases a with
  | receiver context role => exact receiver_reindex_id context role
  | selectStation role choice =>
    change AuthSource.selectStation (SelectStationRole.reindex id role)
      (choice.map (EntryRef.reindex id)) = _
    rw [selectStationRole_reindex_id,option_map_reindex_id]
  | selectReturn role choice =>
    change AuthSource.selectReturn (SelectReturnRole.reindex id role) (choice.reindex id) = _
    rw [selectReturnRole_reindex_id,EntryRef.reindex_id]
  | dispatch r =>
    change AuthSource.dispatch (dispatchReindex id r) = _
    rw [dispatchReindex_id]
  | outgoing r =>
    change AuthSource.outgoing (outgoingReindex id r) = _
    rw [outgoingReindex_id]

section Pullback

variable {Y : (simulator code hcode hseed).State} (B : SourceHistory code hcode hseed Y)

/-- One actual source of the record at `y`: a certificate, its occurrence `x`,
and a rank map preserving lookups and order on the ranks `≤ rank x`, which
sends `rank x` to `rank y`. -/
structure Src (y : B.NonseedOccurrence) where
  st : (simulator code hcode hseed).State
  Q : SourceCertificate code hcode hseed st
  x : Q.history.NonseedOccurrence
  rk : ℕ → ℕ
  hlook : ∀ n, n ≤ Q.history.rank x → B.lookup (rk n) = Q.history.lookup n
  hlt : ∀ m n, m ≤ Q.history.rank x → n ≤ Q.history.rank x → m < n → rk m < rk n
  hrank : B.rank y = rk (Q.history.rank x)

variable {B}

namespace Src

variable {y : B.NonseedOccurrence} (s : Src B y)

/-- The ranks of `s`'s history at or before `x`. -/
abbrev Good (n : ℕ) : Prop := n ≤ s.Q.history.rank s.x

theorem good_x : s.Good (s.Q.history.rank s.x) := le_refl _

theorem rk_le {m n : ℕ} (hm : s.Good m) (hn : s.Good n) (h : m ≤ n) : s.rk m ≤ s.rk n := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact (s.hlt m n hm hn h).le
  · rw [h]

theorem placement_eq : B.placement y = s.Q.history.placement s.x := by
  have h1 := SourceHistory.lookup_rank B y
  rw [s.hrank,s.hlook _ s.good_x,SourceHistory.lookup_rank] at h1
  simp only [Option.some.injEq,Prod.mk.injEq] at h1
  exact System.Placement.ext h1.1.symm h1.2.symm

theorem exists_occ {p : s.Q.history.NonseedOccurrence} (hp : s.Good (s.Q.history.rank p)) :
    ∃ z : B.NonseedOccurrence, B.rank z = s.rk (s.Q.history.rank p) := by
  have h := s.hlook _ hp
  rw [SourceHistory.lookup_rank] at h
  obtain ⟨z,hz,-,-⟩ := lookup_some B h
  exact ⟨z,hz⟩

/-- The `B` occurrence of a good occurrence of `s`'s history (`y` otherwise). -/
def toB (p : s.Q.history.NonseedOccurrence) : B.NonseedOccurrence :=
  if h : s.Good (s.Q.history.rank p) then choose (s.exists_occ h) else y

theorem toB_rank {p : s.Q.history.NonseedOccurrence} (hp : s.Good (s.Q.history.rank p)) :
    B.rank (s.toB p) = s.rk (s.Q.history.rank p) := by
  unfold toB
  rw [dif_pos hp]
  exact choose_spec (s.exists_occ hp)

theorem good_of_earlier {ref : EntryRef} (h : s.Q.history.Earlier ref s.x) :
    RefGood s.Good ref := by
  cases ref with
  | seed q => trivial
  | birth n => exact Nat.le_of_lt h

theorem good_of_earlierOrSelf {ref : EntryRef}
    (h : s.Q.history.Earlier ref s.x ∨ ref = .birth (s.Q.history.rank s.x)) :
    RefGood s.Good ref := by
  rcases h with h | h
  · exact s.good_of_earlier h
  · rw [h]
    exact le_refl _

theorem parent_good : RefGood s.Good (s.Q.raw.parent s.x).atom.ref :=
  s.good_of_earlier (s.Q.raw.parent s.x).atom.earlier

theorem choice_good : ChoiceRefsGood s.Good (s.Q.ancestry.registration s.x).source := by
  have hb := (s.Q.ancestry.registration s.x).choice_bound
  generalize (s.Q.ancestry.registration s.x).source = a at hb ⊢
  cases a with
  | receiver => trivial
  | selectStation role choice =>
    intro ref hr
    subst hr
    obtain ⟨i,-,hrest⟩ := hb
    exact s.good_of_earlierOrSelf hrest.2.2
  | selectReturn role choice => exact s.good_of_earlier hb.2
  | dispatch role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact s.good_of_earlier hE
    · exact s.good_of_earlierOrSelf (Or.inr (hE.trans hb.1))
  | outgoing role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact s.good_of_earlier hE
    · exact s.good_of_earlierOrSelf (Or.inr (hE.trans hb.1))

theorem head_good : HeadGood s.Good (s.Q.ancestry.registration s.x).source := by
  have hb := (s.Q.ancestry.registration s.x).root_bound
  generalize (s.Q.ancestry.registration s.x).source = a at hb ⊢
  cases a with
  | receiver context role =>
    obtain ⟨⟨head,hhead,hle,-⟩,-⟩ := hb
    change RefGood s.Good context.head
    rw [hhead]
    exact hle
  | _ => trivial

/-- Every Commit atom of a decoration at an occurrence `w` with `rank w ≤ rank x` is good. -/
theorem decoration_good {w : s.Q.history.NonseedOccurrence}
    (hw : s.Good (s.Q.history.rank w)) {po co : Position 2}
    (d : ParentDecoration s.Q.history w po co) :
    ∀ c, d = .represented c → ∀ cell member, RefGood s.Good (commitAtom c cell member).ref := by
  intro c _ cell member
  have he := (commitAtom c cell member).earlier
  generalize (commitAtom c cell member).ref = ref at he ⊢
  cases ref with
  | seed q => trivial
  | birth n => exact le_trans (Nat.le_of_lt he) hw

end Src

/-- A family of record sources, one per occurrence of `B`. -/
abbrev Family (B : SourceHistory code hcode hseed Y) := ∀ y : B.NonseedOccurrence, Src B y

/-- The pulled-back source value at `z`. -/
def srcB (src : Family B) (z : B.NonseedOccurrence) : AuthSource code hcode hseed :=
  AuthSource.reindex (src z).rk ((src z).Q.ancestry.registration (src z).x).source

/-- Cross-occurrence coherence of the pulled-back source values. -/
def Coherent (src : Family B) : Prop :=
  ∀ (y : B.NonseedOccurrence) (p : (src y).Q.history.NonseedOccurrence) (z : B.NonseedOccurrence),
    (src y).Good ((src y).Q.history.rank p) →
    B.rank z = (src y).rk ((src y).Q.history.rank p) →
    srcB src z = AuthSource.reindex (src y).rk ((src y).Q.ancestry.registration p).source

variable (src : Family B) (coh : Coherent src)

include coh in
theorem srcB_toB (y : B.NonseedOccurrence) {p : (src y).Q.history.NonseedOccurrence}
    (hp : (src y).Good ((src y).Q.history.rank p)) :
    srcB src ((src y).toB p) =
      AuthSource.reindex (src y).rk ((src y).Q.ancestry.registration p).source :=
  coh y p _ hp ((src y).toB_rank hp)

/-- The raw parent atom of `y`. -/
def parentAtom (y : B.NonseedOccurrence) : B.EarlierAtom y :=
  atom_reindex (src y).hlook (src y).hlt (src y).good_x (src y).hrank
    ((src y).Q.raw.parent (src y).x).atom (src y).parent_good

def rawG : RawSkeleton B where
  sourceAlias y := ⟨((src y).Q.raw.sourceAlias (src y).x).val,by
    rw [((src y).Q.raw.sourceAlias (src y).x).property,(src y).placement_eq]⟩
  parent y := {
    atom := parentAtom src y
    direction := ((src y).Q.raw.parent (src y).x).direction
    adjacent := by
      rw [(src y).placement_eq]
      exact ((src y).Q.raw.parent (src y).x).adjacent
    positive := by
      rw [(src y).placement_eq]
      exact ((src y).Q.raw.parent (src y).x).positive }

theorem rawG_ref (y : B.NonseedOccurrence) :
    ((rawG src).parent y).atom.ref =
      ((src y).Q.raw.parent (src y).x).atom.ref.reindex (src y).rk := rfl

/-- The registration of `y`, reindexed from that of `x`. -/
def regG (y : B.NonseedOccurrence) : AuthRegistration B y :=
  registration_reindex (src y).hlook (src y).hlt (src y).good_x (src y).hrank
    ((src y).Q.ancestry.registration (src y).x) (src y).placement_eq
    (src y).choice_good (src y).head_good

theorem regG_source (y : B.NonseedOccurrence) : (regG src y).source = srcB src y := by
  dsimp only [regG, registration_reindex, srcB]

include coh in
theorem selectedRootG (y : B.NonseedOccurrence) (d : Dispatch.Occurrence)
    (hd : (regG src y).source = .dispatch d) :
    SelectedRootBinding (regG src) y d.source.root := by
  change AuthSource.reindex (src y).rk ((src y).Q.ancestry.registration (src y).x).source =
    .dispatch d at hd
  rcases hs : ((src y).Q.ancestry.registration (src y).x).source with
    ⟨context,role⟩ | ⟨role,choice⟩ | ⟨role,choice⟩ | d0 | role
  all_goals rw [hs] at hd
  all_goals try (cases hd; done)
  change AuthSource.dispatch (dispatchReindex (src y).rk d0) = .dispatch d at hd
  cases hd
  obtain ⟨sel,term,role,final,lc,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,
    h18⟩ := (src y).Q.ancestry.selected_root (src y).x d0 hs
  have hsel : (src y).Good ((src y).Q.history.rank sel) := by
    rw [h1] at h2
    exact Nat.le_of_lt h2
  have hterm : (src y).Good ((src y).Q.history.rank term) := Nat.le_of_lt h3
  change SelectedRootBinding (regG src) y
    (SourceTransport.dispatchPiece (src y).rk d0.source).root
  rw [Tile.Construction.Tower.HseKeptAncestry.dispatchPiece_root]
  refine ⟨(src y).toB sel,(src y).toB term,SelectStationRole.reindex (src y).rk role,
    SelectReturnRole.reindex (src y).rk final,lc.reindex (src y).rk,?_,?_,?_,?_,?_,h6,?_,h8,h9,
    h10,h11,h12,h13,h14,h15,h16,h17,h18⟩
  · change d0.source.root.selected.reindex (src y).rk = _
    rw [h1,(src y).toB_rank hsel]
    rfl
  · change B.Earlier (d0.source.root.selected.reindex (src y).rk) y
    rw [h1] at h2 ⊢
    change (src y).Q.history.rank sel < (src y).Q.history.rank (src y).x at h2
    change (src y).rk ((src y).Q.history.rank sel) < B.rank y
    rw [(src y).hrank]
    exact (src y).hlt _ _ hsel (src y).good_x h2
  · change B.rank ((src y).toB term) < B.rank y
    change (src y).Q.history.rank term < (src y).Q.history.rank (src y).x at h3
    rw [(src y).toB_rank hterm,(src y).hrank]
    exact (src y).hlt _ _ hterm (src y).good_x h3
  · rw [regG_source,srcB_toB src coh y hsel,h4]
    rfl
  · rw [regG_source,srcB_toB src coh y hterm,h5]
    rfl
  · change role.word.reindex (src y).rk = final.word.reindex (src y).rk
    rw [h7]

/-- The source parent of `y`'s raw parent, when that parent is the birth `q`. -/
theorem parent_src (y q : B.NonseedOccurrence)
    (hq : ((rawG src).parent y).atom.ref = .birth (B.rank q)) :
    ∃ p : (src y).Q.history.NonseedOccurrence,
      ((src y).Q.raw.parent (src y).x).atom.ref = .birth ((src y).Q.history.rank p) ∧
      (src y).Good ((src y).Q.history.rank p) ∧
      B.rank q = (src y).rk ((src y).Q.history.rank p) := by
  have he := ((src y).Q.raw.parent (src y).x).atom.earlier
  rw [rawG_ref] at hq
  generalize ((src y).Q.raw.parent (src y).x).atom.ref = ref at he hq ⊢
  cases ref with
  | seed r => cases hq
  | birth n =>
    change n < (src y).Q.history.rank (src y).x at he
    obtain ⟨p,hp⟩ := Tile.Construction.Tower.HseKeep.exists_rank_of_lt (src y).Q.history he
    refine ⟨p,by rw [hp],by rw [hp]; exact Nat.le_of_lt he,?_⟩
    change EntryRef.birth ((src y).rk n) = _ at hq
    rw [hp]
    exact (EntryRef.birth.inj hq).symm

/-- The chosen source parent. -/
def parentOf (y q : B.NonseedOccurrence)
    (hq : ((rawG src).parent y).atom.ref = .birth (B.rank q)) :
    (src y).Q.history.NonseedOccurrence :=
  choose (parent_src src y q hq)

theorem parentOf_spec (y q : B.NonseedOccurrence)
    (hq : ((rawG src).parent y).atom.ref = .birth (B.rank q)) :
    ((src y).Q.raw.parent (src y).x).atom.ref =
        .birth ((src y).Q.history.rank (parentOf src y q hq)) ∧
      (src y).Good ((src y).Q.history.rank (parentOf src y q hq)) ∧
      B.rank q = (src y).rk ((src y).Q.history.rank (parentOf src y q hq)) :=
  choose_spec (parent_src src y q hq)

include coh in
theorem owner_srcB_q (y q : B.NonseedOccurrence)
    (hq : ((rawG src).parent y).atom.ref = .birth (B.rank q)) :
    ((src y).Q.ancestry.registration (parentOf src y q hq)).source.owner =
      (regG src q).source.owner := by
  rw [regG_source,coh y _ q (parentOf_spec src y q hq).2.1 (parentOf_spec src y q hq).2.2,
    owner_reindex]

def ancG : AuthenticatedAncestry (rawG src) where
  registration := regG src
  selected_root := selectedRootG src coh
  declared_parent y := by
    change (AuthSource.reindex (src y).rk ((src y).Q.ancestry.registration
        (src y).x).source).DeclaredParent
      (((src y).Q.raw.parent (src y).x).atom.ref.reindex (src y).rk)
    exact declaredParent_reindex _ ((src y).Q.ancestry.declared_parent (src y).x)
  source_edge y := by
    rcases (src y).Q.ancestry.source_edge (src y).x with hi | ⟨p,hp,he⟩
    · left
      have hi' := initial_reindex (src y).rk hi
      rw [(src y).hrank]
      exact hi'
    · right
      have hpg : (src y).Good ((src y).Q.history.rank p) := by
        have := ((src y).Q.raw.parent (src y).x).atom.earlier
        rw [hp] at this
        exact Nat.le_of_lt this
      refine ⟨(src y).toB p,?_,?_⟩
      · rw [rawG_ref,hp,(src y).toB_rank hpg]
        rfl
      · rw [regG_source,regG_source,srcB_toB src coh y hpg,(src y).hrank]
        exact authSourceEdge_reindex (src y).rk he
  represented_parent y q hq :=
    Tile.Construction.Tower.HseKeptAncestry.castDecoration (owner_srcB_q src coh y q hq)
        (owner_reindex _ _).symm
      (decoration_reindex (src y).hlook (src y).hlt (src y).good_x (src y).hrank
        ((src y).Q.ancestry.represented_parent (src y).x (parentOf src y q hq)
          (parentOf_spec src y q hq).1)
        ((src y).decoration_good (src y).good_x _))

theorem ancG_source (y : B.NonseedOccurrence) :
    ((ancG src coh).registration y).source = srcB src y :=
  regG_source src y

theorem parent_rel (y : B.NonseedOccurrence) :
    CertificateTransport.Atom (src y).rk ((src y).Q.raw.parent (src y).x).atom
      ((rawG src).parent y).atom :=
  atom_reindex_rel (src y).hlook (src y).hlt (src y).good_x (src y).hrank _ (src y).parent_good

theorem direction_rel (y : B.NonseedOccurrence) :
    ((rawG src).parent y).direction = ((src y).Q.raw.parent (src y).x).direction := rfl

theorem alias_rel (y : B.NonseedOccurrence) :
    ((rawG src).sourceAlias y).val = ((src y).Q.raw.sourceAlias (src y).x).val := rfl

theorem parentDecoration_rel (y q : B.NonseedOccurrence) (p : (src y).Q.history.NonseedOccurrence)
    (hp : ((src y).Q.raw.parent (src y).x).atom.ref = .birth ((src y).Q.history.rank p))
    (hq : ((rawG src).parent y).atom.ref = .birth (B.rank q)) :
    CertificateTransport.Decoration (src y).rk
      ((src y).Q.ancestry.represented_parent (src y).x p hp)
      ((ancG src coh).represented_parent y q hq) := by
  have e : parentOf src y q hq = p := by
    have h := (parentOf_spec src y q hq).1
    rw [hp] at h
    exact (Tile.Construction.Tower.KeptHistory.rank_injective' _ (EntryRef.birth.inj h)).symm
  subst e
  show CertificateTransport.Decoration _ _ (Tile.Construction.Tower.HseKeptAncestry.castDecoration _
      _ _)
  exact Tile.Construction.Tower.HseKeptAncestry.decoration_cast_rel _ _ _ _
    (decoration_reindex_rel (src y).hlook (src y).hlt (src y).good_x (src y).hrank _ _)

theorem parent_occurrence_rel (y : B.NonseedOccurrence) (p : (src y).Q.history.NonseedOccurrence)
    (hp : ((src y).Q.raw.parent (src y).x).atom.ref = .birth ((src y).Q.history.rank p)) :
    ((rawG src).parent y).atom.ref = .birth (B.rank ((src y).toB p)) := by
  have hpg : (src y).Good ((src y).Q.history.rank p) := by
    have := ((src y).Q.raw.parent (src y).x).atom.earlier
    rw [hp] at this
    exact Nat.le_of_lt this
  rw [rawG_ref,hp,(src y).toB_rank hpg]
  rfl

end Pullback

end

end Tile.Construction.Tower.PullbackAncestry


