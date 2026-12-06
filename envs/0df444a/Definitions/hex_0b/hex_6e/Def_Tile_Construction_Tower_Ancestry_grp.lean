-- Prove2me | Definitions.hex_0b.hex_6e.Def_Tile_Construction_Tower_Ancestry_grp
-- name    : Tile_Construction_Tower_Ancestry_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T21:58:46.049714+00:00
-- url     : https://prove2.me/theorems/0b6ec56e-3a37-40c9-b314-8864d80222cd
-- title:
--   Tower.Ancestry and 1 more modules
-- statement:
--   Definition layer of 2 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Tower.FrozenBirth`, `Tile.Construction.Tower.Ancestry`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/FrozenBirth.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Ancestry.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
import Definitions.hex_0f.hex_de.Def_Tile_Construction_Tower_PullbackAncestry

-- source: Tile.Construction.Tower.FrozenBirth
section

set_option autoImplicit false

namespace Tile.Construction.Tower.FrozenBirth

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness Tile.Construction.Tower.BirthChain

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

section Event

variable {seed : RawAssembly 3 (GluePort String)}
  {e e' : Nat → Option (Position 3 × TileType 3 (GluePort String))}
  (hm : ∀ n v, e n = some v → e' n = some v)

include hm

theorem historyBinding_mono {ref : EntryRef} {q : Position 3} {t : TileType 3 (GluePort String)}
    (h : HistoryBinding seed e ref q t) : HistoryBinding seed e' ref q t := by
  cases ref with
  | seed _ => exact h
  | birth n => exact hm n _ h

theorem outgoing_choiceBinding_mono {r : Occurrence} (h : r.ChoiceBinding seed e) :
    r.ChoiceBinding seed e' := by
  rcases r with ⟨ref0,par,src,fr,fe,nw,idx,ch,ce⟩
  cases ch with
  | none =>
    unfold Occurrence.ChoiceBinding
    cases src <;> trivial
  | some ref =>
    cases src <;> unfold Occurrence.ChoiceBinding at h ⊢ <;> try exact h.elim
    all_goals
      obtain ⟨i,hi,hmm,hb⟩ := h
      exact ⟨i,hi,hmm,historyBinding_mono hm hb⟩

theorem dispatch_choiceBinding_mono {r : Dispatch.Occurrence} (h : r.ChoiceBinding seed e) :
    r.ChoiceBinding seed e' := by
  rcases r with ⟨ref0,par,src,idx,ch,ce⟩
  cases ch with
  | none =>
    unfold Dispatch.Occurrence.ChoiceBinding
    cases src <;> trivial
  | some ref =>
    cases src <;> unfold Dispatch.Occurrence.ChoiceBinding at h ⊢ <;> try exact h.elim
    all_goals
      first
        | (obtain ⟨i,hi,hmm,hb⟩ := h
           exact ⟨i,hi,hmm,historyBinding_mono hm hb⟩)
        | (unfold Dispatch.CbpExit.choiceBinding at h ⊢
           obtain ⟨i,hi,hmm,hb⟩ := h
           exact ⟨i,hi,hmm,historyBinding_mono hm hb⟩)

theorem exit_choiceBinding_mono {word : WordVersion} {side : Fin 4} {odd : Bool} {start : Nat}
    (exit : Dispatch.CbpExit word side odd start) (frame : NativeFrame) {ref : EntryRef}
    (h : exit.choiceBinding frame ref seed e) : exit.choiceBinding frame ref seed e' := by
  unfold Dispatch.CbpExit.choiceBinding at h ⊢
  obtain ⟨i,hi,hmm,hb⟩ := h
  exact ⟨i,hi,hmm,historyBinding_mono hm hb⟩

end Event

/-- A birth rank with an occurrence in the old history. -/
def LookGood {X : (simulator code hcode hseed).State} (O : SourceHistory code hcode hseed X)
    (n : ℕ) : Prop :=
  ∃ v, O.lookup n = some v

section Hist

variable {X Y : (simulator code hcode hseed).State}
  {O : SourceHistory code hcode hseed X} {J : SourceHistory code hcode hseed Y}
  (hmono : ∀ n v, O.lookup n = some v → J.lookup n = some v)

include hmono in
theorem hlook (n : ℕ) (hn : LookGood O n) : J.lookup (id n) = O.lookup n := by
  obtain ⟨v, hv⟩ := hn
  rw [hv]
  exact hmono n v hv

omit hmono in
theorem hlt (m n : ℕ) (_ : LookGood O m) (_ : LookGood O n) (h : m < n) : id m < id n := h

omit hmono in
theorem good_rank (x : O.NonseedOccurrence) : LookGood O (O.rank x) := ⟨_, O.lookup_rank x⟩

omit hmono in
theorem atom_good {x : O.NonseedOccurrence} (a : O.EarlierAtom x) :
    RefGood (LookGood O) a.ref := by
  obtain ⟨ref, q, t, hb, -⟩ := a
  cases ref with
  | seed _ => trivial
  | birth n => exact ⟨_, hb⟩

variable {x : O.NonseedOccurrence} {y : J.NonseedOccurrence} (hrank : J.rank y = O.rank x)

include hrank in
omit hmono in
theorem earlier_mono {ref : EntryRef} (h : O.Earlier ref x) : J.Earlier ref y := by
  cases ref with
  | seed _ => trivial
  | birth n =>
    change n < J.rank y
    rw [hrank]
    exact h

include hmono hrank in
/-- The old earlier atom, as an earlier atom of the copy. -/
def atomT (a : O.EarlierAtom x) : J.EarlierAtom y where
  ref := a.ref
  position := a.position
  tile := a.tile
  bound := historyBinding_mono hmono a.bound
  earlier := earlier_mono hrank a.earlier

include hmono hrank in
theorem choiceBound_mono {s : AuthSource code hcode hseed} (h : s.ChoiceBound O x) :
    s.ChoiceBound J y := by
  cases s with
  | receiver => trivial
  | selectStation role choice =>
    cases choice with
    | none => exact h
    | some ref =>
      obtain ⟨i, hi, hmm, hb, he⟩ := h
      refine ⟨i, hi, hmm, historyBinding_mono hmono hb, ?_⟩
      rcases he with he | he
      · exact Or.inl (earlier_mono hrank he)
      · exact Or.inr (by rw [he, hrank])
  | selectReturn role choice =>
    obtain ⟨hb, he⟩ := h
    exact ⟨exit_choiceBinding_mono hmono role.exit role.frame hb, earlier_mono hrank he⟩
  | dispatch role =>
    obtain ⟨href, hb, hc⟩ := h
    refine ⟨by rw [hrank]; exact href, dispatch_choiceBinding_mono hmono hb, ?_⟩
    intro ref hr
    rcases hc ref hr with he | he
    · exact Or.inl (earlier_mono hrank he)
    · exact Or.inr he
  | outgoing role =>
    obtain ⟨href, hb, hc⟩ := h
    refine ⟨by rw [hrank]; exact href, outgoing_choiceBinding_mono hmono hb, ?_⟩
    intro ref hr
    rcases hc ref hr with he | he
    · exact Or.inl (earlier_mono hrank he)
    · exact Or.inr he

include hmono hrank in
theorem rootBound_mono {s : AuthSource code hcode hseed} (h : s.RootBound O x) :
    s.RootBound J y := by
  cases s with
  | receiver context role =>
    obtain ⟨⟨head, hhead, hle, hpos, htile⟩, hq⟩ := h
    have hl := hmono _ _ (O.lookup_rank head)
    obtain ⟨z, hz, zpos, ztile⟩ := lookup_some J hl
    refine ⟨⟨z, by rw [hhead, hz], by rw [hz, hrank]; exact hle, by rw [zpos, hpos],
      by rw [ztile, htile]⟩, ?_⟩
    cases role with
    | q6 column index =>
      intro c0 i0
      rw [hq c0 i0, hrank]
    | _ => trivial
  | _ => trivial

include hmono hrank in
/-- The old registration, copied literally (same source). -/
def regT (r : AuthRegistration O x) (hplace : J.placement y = O.placement x) :
    AuthRegistration J y where
  source := r.source
  node_eq := by rw [r.node_eq, hplace]
  choice_bound := choiceBound_mono hmono hrank r.choice_bound
  root_bound := rootBound_mono hmono hrank r.root_bound

include hmono hrank in
/-- The old parent decoration, at the copy (rank map `id`). -/
def decorationT {po co : Position 2} (d : ParentDecoration O x po co) :
    ParentDecoration J y po co :=
  Tile.Construction.Tower.DecorationReindex.decoration_reindex (rk := id) (Good := LookGood O)
      (hlook hmono) hlt
    (good_rank x) hrank d (fun _ _ _ _ => atom_good _)

include hmono hrank in
theorem decorationT_rel {po co : Position 2} (d : ParentDecoration O x po co) :
    CertificateTransport.Decoration id d (decorationT hmono hrank d) :=
  Tile.Construction.Tower.DecorationReindex.decoration_reindex_rel (rk := id) (Good := LookGood O)
      (hlook hmono) hlt
    (good_rank x) hrank d (fun _ _ _ _ => atom_good _)

end Hist

/-- Owner-changing cast of a parent decoration. -/
def castDecoration {Y : (simulator code hcode hseed).State}
    {hist : SourceHistory code hcode hseed Y} {y : hist.NonseedOccurrence}
    {po po' co co' : Position 2} (hp : po = po') (hc : co = co')
    (d : ParentDecoration hist y po co) : ParentDecoration hist y po' co' :=
  hp ▸ hc ▸ d

theorem decoration_cast_rel {X Y : (simulator code hcode hseed).State}
    {old : SourceHistory code hcode hseed X} {hist : SourceHistory code hcode hseed Y}
    {x : old.NonseedOccurrence} {y : hist.NonseedOccurrence} {f : ℕ → ℕ}
    {qo qc po po' co co' : Position 2} (hp : po = po') (hc : co = co')
    (d0 : ParentDecoration old x qo qc) (d : ParentDecoration hist y po co)
    (rel : CertificateTransport.Decoration f d0 d) :
    CertificateTransport.Decoration f d0 (castDecoration hp hc d) := by
  subst hp
  subst hc
  exact rel

theorem forall₂_source_id (l : List (AuthSource code hcode hseed)) :
    List.Forall₂ (SourceTransport.Source id) l l := by
  induction l with
  | nil => exact List.Forall₂.nil
  | cons a l ih => exact List.Forall₂.cons (Tile.Construction.Tower.LineageTransport.source_id a) ih

section Prefix

variable {G : (simulator code hcode hseed).State} {ps : List (simulator code hcode hseed).Placement}
  (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState ps G)
  (p : (simulator code hcode hseed).Placement)
  (enabled : (simulator code hcode hseed).CanAttach G p.position p.tile)

/-- The old finite history. -/
abbrev oldH : SourceHistory code hcode hseed G := .finite ps run

/-- The appended history `ps ++ [p]`. -/
abbrev newH : SourceHistory code hcode hseed
    ((simulator code hcode hseed).attachState G p.position p.tile enabled) :=
  .finite (ps ++ [p]) (System.PlacementRun.snoc (simulator code hcode hseed) run
    (placement := p) enabled rfl)

theorem lookup_old_lt {n : ℕ} {v : Position 3 × TileType 3 (GluePort String)}
    (h : (oldH run).lookup n = some v) : n < ps.length := by
  change ps[n]?.map (fun pl => (pl.position, pl.tile)) = some v at h
  by_contra hcon
  rw [List.getElem?_eq_none (Nat.le_of_not_lt hcon)] at h
  cases h

theorem hmonoP (n : ℕ) (v : Position 3 × TileType 3 (GluePort String))
    (h : (oldH run).lookup n = some v) : (newH run p enabled).lookup n = some v := by
  have hn := lookup_old_lt run h
  change (ps ++ [p])[n]?.map (fun pl => (pl.position, pl.tile)) = some v
  change ps[n]?.map (fun pl => (pl.position, pl.tile)) = some v at h
  rw [List.getElem?_append_left hn]
  exact h

/-- The copy of an old occurrence. -/
def ι (x : (oldH run).NonseedOccurrence) : (newH run p enabled).NonseedOccurrence :=
  (⟨(x : Fin ps.length).val, by simp; omega⟩ : Fin (ps ++ [p]).length)

/-- The old occurrence of a new occurrence of rank `< |ps|`. -/
def oldOf (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    (oldH run).NonseedOccurrence :=
  (⟨(y : Fin (ps ++ [p]).length).val, h⟩ : Fin ps.length)

/-- The new event, at rank `|ps|`. -/
def ν : (newH run p enabled).NonseedOccurrence :=
  (⟨ps.length, by simp⟩ : Fin (ps ++ [p]).length)

theorem rank_ν : (newH run p enabled).rank (ν run p enabled) = ps.length := by
  simp only [SourceHistory.rank, ν]

theorem placement_old (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    (newH run p enabled).placement y = (oldH run).placement (oldOf run p enabled y h) := by
  change (ps ++ [p]).get y = ps.get ⟨(y : Fin (ps ++ [p]).length).val, h⟩
  simp only [List.get_eq_getElem]
  exact List.getElem_append_left h

theorem eq_ν (y : (newH run p enabled).NonseedOccurrence)
    (h : ¬ (y : Fin (ps ++ [p]).length).val < ps.length) : ν run p enabled = y := by
  have hy := (y : Fin (ps ++ [p]).length).isLt
  simp only [List.length_append, List.length_singleton] at hy
  exact Fin.ext (by change ps.length = _; omega)

variable {run p enabled} (raw0 : RawSkeleton (oldH run)) (anc0 : AuthenticatedAncestry raw0)
  (mat0 : AuthenticatedMaterials anc0)

/-- The copied raw parent of an old occurrence. -/
def oldParent (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) : (newH run p enabled).PositiveParent y where
  atom := atomT (hmonoP run p enabled) (y := y) (x := oldOf run p enabled y h) rfl
    (raw0.parent (oldOf run p enabled y h)).atom
  direction := (raw0.parent (oldOf run p enabled y h)).direction
  adjacent := by
    rw [placement_old run p enabled y h]
    exact (raw0.parent (oldOf run p enabled y h)).adjacent
  positive := by
    rw [placement_old run p enabled y h]
    exact (raw0.parent (oldOf run p enabled y h)).positive

/-- The raw skeleton of the appended history: old aliases and parents copied, the new
event's chosen once. -/
def rawJ : RawSkeleton (newH run p enabled) where
  sourceAlias y :=
    if h : (y : Fin (ps ++ [p]).length).val < ps.length then
      ⟨(raw0.sourceAlias (oldOf run p enabled y h)).val, by
        rw [(raw0.sourceAlias (oldOf run p enabled y h)).property, placement_old run p enabled y h]⟩
    else sourceAliasOf (newH run p enabled) y
  parent y :=
    if h : (y : Fin (ps ++ [p]).length).val < ps.length then oldParent raw0 y h
    else Classical.choice (Tile.Construction.Tower.PositiveParent.positiveParentExists _
        (newH run p enabled) y)

theorem rawJ_parent_old (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    (rawJ raw0).parent y = oldParent raw0 y h := by
  unfold rawJ
  simp only [dif_pos h]

theorem rawJ_alias_old (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    ((rawJ raw0).sourceAlias y).val = (raw0.sourceAlias (oldOf run p enabled y h)).val := by
  unfold rawJ
  simp only [dif_pos h]

variable {raw0}

/-- The copied registration of an old occurrence. -/
def oldReg (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) : AuthRegistration (newH run p enabled) y :=
  regT (hmonoP run p enabled) (y := y) (x := oldOf run p enabled y h) rfl
    (anc0.registration (oldOf run p enabled y h)) (placement_old run p enabled y h)

/-- The source of a copied prior lookup. -/
theorem atLE_old_source (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) (a : (newH run p enabled).NonseedOccurrence)
    (ha : (newH run p enabled).rank a ≤ (newH run p enabled).rank y) :
    (atLE (fun c' (h' : (newH run p enabled).rank c' < (newH run p enabled).rank y) =>
        oldReg anc0 c' (lt_trans h' h)) (oldReg anc0 y h) a ha).source =
      (anc0.registration (oldOf run p enabled a (lt_of_le_of_lt ha h))).source := by
  unfold atLE
  split_ifs with hlt'
  · rfl
  · have e : a = y := rank_injective (le_antisymm ha (not_lt.mp hlt'))
    subst e
    rfl

include mat0 in
/-- **The copied records satisfy the corrected local data.** -/
theorem oldLD (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    LocalData (rawJ raw0) y
      (fun c' (h' : (newH run p enabled).rank c' < (newH run p enabled).rank y) =>
        oldReg anc0 c' (lt_trans h' h)) (oldReg anc0 y h) := by
  have hpar := rawJ_parent_old raw0 y h
  refine ⟨?_, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · -- prior root binding
    intro d hd
    obtain ⟨sel, term, role, final, lc, h1, h2, h3, h4, h5, rest⟩ :=
      anc0.selected_root (oldOf run p enabled y h) d hd
    have hs : (newH run p enabled).rank (ι run p enabled sel) < (newH run p enabled).rank y := by
      rw [h1] at h2; exact h2
    exact ⟨ι run p enabled sel, ι run p enabled term, role, final, lc, hs, h3, h1, h4, h5, rest⟩
  · -- declared parent
    rw [hpar]
    exact anc0.declared_parent (oldOf run p enabled y h)
  · -- seed parent: Initial
    intro a ha
    rw [hpar] at ha ⊢
    rcases anc0.source_edge (oldOf run p enabled y h) with hi | ⟨q, hq, -⟩
    · exact hi
    · change (raw0.parent (oldOf run p enabled y h)).atom.ref = _ at ha
      rw [hq] at ha; cases ha
  · -- birth parent: the copied source edge
    intro m hm
    rw [hpar] at hm
    change (raw0.parent (oldOf run p enabled y h)).atom.ref = _ at hm
    rcases anc0.source_edge (oldOf run p enabled y h) with hi | ⟨q, hq, hedge⟩
    · exfalso
      generalize (raw0.parent (oldOf run p enabled y h)).atom.ref = r at hi hm
      subst hm
      revert hi
      generalize (anc0.registration (oldOf run p enabled y h)).source = s
      intro hi
      cases s with
      | receiver context role =>
        cases role with
        | q6 c i =>
          obtain ⟨_, _, _, _, _, hgate, hpg, -⟩ := hi
          rw [hgate] at hpg; cases hpg
        | _ => exact hi.elim
      | _ => exact hi.elim
    · have hlt' : (newH run p enabled).rank (ι run p enabled q) < (newH run p enabled).rank y := by
        have he := (raw0.parent (oldOf run p enabled y h)).atom.earlier
        rw [hq] at he; exact he
      refine ⟨ι run p enabled q, hlt', ?_, hedge⟩
      rw [hq] at hm
      exact (Tile.Construction.Passes.Out.OutgoingSource.EntryRef.birth.inj hm)
  · -- parent decoration
    intro q hq href
    rw [hpar] at href
    change (raw0.parent (oldOf run p enabled y h)).atom.ref =
      .birth ((oldH run).rank (oldOf run p enabled q (lt_trans hq h))) at href
    exact ⟨decorationT (hmonoP run p enabled) (y := y) rfl
      (anc0.represented_parent (oldOf run p enabled y h) (oldOf run p enabled q (lt_trans hq h))
          href)⟩
  · -- prior-relative material
    intro target ht
    let m := mat0.material (oldOf run p enabled y h) target ht
    exact ⟨{
      entry := ι run p enabled m.entry
      at_or_before := m.at_or_before
      sameStage := (congrArg stage (atLE_old_source anc0 y h (ι run p enabled m.entry)
        m.at_or_before)).trans m.sameStage
      first := (congrArg IsEntry (atLE_old_source anc0 y h (ι run p enabled m.entry)
        m.at_or_before)).mpr m.first
      recipe := m.recipe
      realized := fun i =>
        { writer := fun s hs =>
            let r := (m.realized i).writer s hs
            { occurrence := ι run p enabled r.occurrence
              earlier := r.earlier
              source_eq := r.source_eq
              decoration := decorationT (hmonoP run p enabled) (y := ι run p enabled m.entry) rfl
                r.decoration }
          auxiliary := fun s hs =>
            let r := (m.realized i).auxiliary s hs
            { occurrence := ι run p enabled r.occurrence
              earlier := r.earlier
              source_eq := r.source_eq
              decoration := decorationT (hmonoP run p enabled) (y := ι run p enabled m.entry) rfl
                r.decoration } } }⟩

/-- The tower of the copied records, of height `|ps|`. -/
def oldTower : Tower (rawJ (p := p) (enabled := enabled) raw0) ps.length :=
  ⟨fun c' h' => oldReg anc0 c' h', fun c' h' => oldLD anc0 mat0 c' h'⟩

variable (hreg : Tile.Construction.Tower.BirthStep.SourceRegistration code hcode hseed)
  (hsender : Tile.Construction.Tower.BirthStep.SenderCommitB code hcode hseed)
  (hmat : Tile.Construction.Tower.BirthStep.MaterialStep code hcode hseed)

include hreg hsender hmat in
theorem newStep : ∃ reg : AuthRegistration (newH run p enabled) (ν run p enabled),
    LocalData (rawJ raw0) (ν run p enabled)
      (fun c' h' => (oldTower (p := p) (enabled := enabled) anc0 mat0).1 c'
        (rank_ν run p enabled ▸ h')) reg :=
  Tile.Construction.Tower.BirthStep.localStep_of hreg
      Tile.Construction.Tower.OwnerStable.ownerStable
    (Tile.Construction.Tower.BirthStep.crossOwnerDecoration_of_sender hsender) hmat
        (newH run p enabled) (rawJ raw0)
    ps.length (oldTower anc0 mat0) (ν run p enabled) (rank_ν run p enabled)

/-- The registration of the new event. -/
def newReg : AuthRegistration (newH run p enabled) (ν run p enabled) :=
  Classical.choose (newStep anc0 mat0 hreg hsender hmat)

/-- The registrations of the appended history: copies, and the new event's. -/
def regJ (y : (newH run p enabled).NonseedOccurrence) : AuthRegistration (newH run p enabled) y :=
  if h : (y : Fin (ps ++ [p]).length).val < ps.length then oldReg anc0 y h
  else eq_ν run p enabled y h ▸ newReg anc0 mat0 hreg hsender hmat

theorem regJ_old (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) :
    regJ anc0 mat0 hreg hsender hmat y = oldReg anc0 y h := by
  unfold regJ
  rw [dif_pos h]

theorem regJ_iota (x : (oldH run).NonseedOccurrence) :
    (regJ anc0 mat0 hreg hsender hmat (ι run p enabled x)).source =
      (anc0.registration x).source := by
  rw [regJ_old anc0 mat0 hreg hsender hmat (ι run p enabled x) (x : Fin ps.length).isLt]
  rfl

theorem regJ_ν : regJ anc0 mat0 hreg hsender hmat (ν run p enabled) =
    newReg anc0 mat0 hreg hsender hmat := by
  unfold regJ
  rw [dif_neg (show ¬ ((ν run p enabled : Fin (ps ++ [p]).length).val < ps.length) from
    lt_irrefl _)]

/-- **Local data at every occurrence of the appended history.** -/
theorem hLD (y : (newH run p enabled).NonseedOccurrence) :
    LocalData (rawJ raw0) y (fun a _ => regJ anc0 mat0 hreg hsender hmat a)
      (regJ anc0 mat0 hreg hsender hmat y) := by
  by_cases h : (y : Fin (ps ++ [p]).length).val < ps.length
  · have e : (fun (a : (newH run p enabled).NonseedOccurrence)
          (_ : (newH run p enabled).rank a < (newH run p enabled).rank y) =>
          regJ anc0 mat0 hreg hsender hmat a) =
        fun a ha => oldReg anc0 a (lt_trans ha h) := by
      funext a ha
      exact regJ_old anc0 mat0 hreg hsender hmat a (lt_trans ha h)
    rw [e, regJ_old anc0 mat0 hreg hsender hmat y h]
    exact oldLD anc0 mat0 y h
  · obtain rfl := eq_ν run p enabled y h
    have e : (fun (a : (newH run p enabled).NonseedOccurrence)
          (_ : (newH run p enabled).rank a < (newH run p enabled).rank (ν run p enabled)) =>
          regJ anc0 mat0 hreg hsender hmat a) =
        fun c' h' => (oldTower (p := p) (enabled := enabled) anc0 mat0).1 c'
          (rank_ν run p enabled ▸ h') := by
      funext a ha
      exact regJ_old anc0 mat0 hreg hsender hmat a ha
    rw [e, regJ_ν]
    exact Classical.choose_spec (newStep anc0 mat0 hreg hsender hmat)

/-- The parent decorations: the copied old decoration, or the new event's, chosen once. -/
def repJ (y q : (newH run p enabled).NonseedOccurrence)
    (hq : ((rawJ raw0).parent y).atom.ref = .birth ((newH run p enabled).rank q)) :
    ParentDecoration (newH run p enabled) y
      (regJ anc0 mat0 hreg hsender hmat q).source.owner
      (regJ anc0 mat0 hreg hsender hmat y).source.owner :=
  have hlt' : (newH run p enabled).rank q < (newH run p enabled).rank y := by
    have he := ((rawJ raw0).parent y).atom.earlier
    rw [hq] at he
    exact he
  if h : (y : Fin (ps ++ [p]).length).val < ps.length then
    have hqo : (q : Fin (ps ++ [p]).length).val < ps.length := lt_trans hlt' h
    have href : (raw0.parent (oldOf run p enabled y h)).atom.ref =
        .birth ((oldH run).rank (oldOf run p enabled q hqo)) := by
      have := hq
      rw [rawJ_parent_old raw0 y h] at this
      exact this
    castDecoration (by rw [regJ_old anc0 mat0 hreg hsender hmat q hqo]; rfl)
      (by rw [regJ_old anc0 mat0 hreg hsender hmat y h]; rfl)
      (decorationT (hmonoP run p enabled) (y := y) rfl
        (anc0.represented_parent (oldOf run p enabled y h) (oldOf run p enabled q hqo) href))
  else Classical.choice ((hLD anc0 mat0 hreg hsender hmat y).2.2.1 q hlt' hq)

/-- The ancestry of the appended history. -/
def ancJ : AuthenticatedAncestry (rawJ (p := p) (enabled := enabled) raw0) where
  registration := regJ anc0 mat0 hreg hsender hmat
  selected_root y d hd :=
    selectedRootBinding_of_prior ((hLD anc0 mat0 hreg hsender hmat y).1 d hd) ⟨fun _ _ => rfl, rfl⟩
  declared_parent y := (hLD anc0 mat0 hreg hsender hmat y).2.1.1
  source_edge y := by
    obtain ⟨-, hseedE, hbirth⟩ := (hLD anc0 mat0 hreg hsender hmat y).2.1
    cases href : ((rawJ raw0).parent y).atom.ref with
    | seed a =>
      have hi := hseedE a href
      rw [href] at hi
      exact Or.inl hi
    | birth m =>
      obtain ⟨parent, hp, hm, hedge⟩ := hbirth m href
      exact Or.inr ⟨parent, by rw [hm], hedge⟩
  represented_parent y q hq := repJ anc0 mat0 hreg hsender hmat y q hq

/-- A registered earlier writer, at its copy. -/
def regEarlierT {e : (oldH run).NonseedOccurrence} {own own' : Position 2}
    {s : AuthSource code hcode hseed} (r : RegisteredEarlier anc0 e own s) (ho : own = own') :
    RegisteredEarlier (ancJ anc0 mat0 hreg hsender hmat) (ι run p enabled e) own' s where
  occurrence := ι run p enabled r.occurrence
  source_eq := (regJ_iota anc0 mat0 hreg hsender hmat r.occurrence).trans r.source_eq
  earlier := r.earlier
  decoration := castDecoration rfl ho
    (decorationT (hmonoP run p enabled) (y := ι run p enabled e) rfl r.decoration)

/-- An old entry material, at the copy. -/
def entryT (y : (newH run p enabled).NonseedOccurrence)
    (h : (y : Fin (ps ++ [p]).length).val < ps.length) {T : Stage code}
    (m : EntryMaterial anc0 (oldOf run p enabled y h) T) :
    EntryMaterial (ancJ anc0 mat0 hreg hsender hmat) y T where
  entry := ι run p enabled m.entry
  sameStage := (congrArg stage (regJ_iota anc0 mat0 hreg hsender hmat m.entry)).trans m.sameStage
  first := (congrArg IsEntry (regJ_iota anc0 mat0 hreg hsender hmat m.entry)).mpr m.first
  at_or_before := m.at_or_before
  recipe := m.recipe
  realized i :=
    have ho : (anc0.registration (oldOf run p enabled y h)).source.owner =
        ((ancJ anc0 mat0 hreg hsender hmat).registration y).source.owner := by
      change _ = (regJ anc0 mat0 hreg hsender hmat y).source.owner
      rw [regJ_old anc0 mat0 hreg hsender hmat y h]; rfl
    { writer := fun s hs => regEarlierT anc0 mat0 hreg hsender hmat ((m.realized i).writer s hs) ho
      auxiliary := fun s hs =>
        regEarlierT anc0 mat0 hreg hsender hmat ((m.realized i).auxiliary s hs) ho }

/-- The materials of the appended history. -/
def matMaterial (y : (newH run p enabled).NonseedOccurrence) (T : Stage code)
    (hT : stage ((ancJ anc0 mat0 hreg hsender hmat).registration y).source = some T) :
    EntryMaterial (ancJ anc0 mat0 hreg hsender hmat) y T :=
  if h : (y : Fin (ps ++ [p]).length).val < ps.length then
    entryT anc0 mat0 hreg hsender hmat y h (mat0.material (oldOf run p enabled y h) T (by
      change stage (regJ anc0 mat0 hreg hsender hmat y).source = some T at hT
      rw [regJ_old anc0 mat0 hreg hsender hmat y h] at hT
      exact hT))
  else material_to_total (ancestry := ancJ anc0 mat0 hreg hsender hmat) ⟨fun _ _ => rfl, rfl⟩
    (Classical.choice ((hLD anc0 mat0 hreg hsender hmat y).2.2.2 T hT))

def matJ : AuthenticatedMaterials (ancJ (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat)
    where
  material := matMaterial anc0 mat0 hreg hsender hmat

theorem registered_rel {e : (oldH run).NonseedOccurrence} {own own' : Position 2}
    {s : AuthSource code hcode hseed} (r : RegisteredEarlier anc0 e own s) (ho : own = own') :
    CertificateTransport.Registered id (ι run p enabled) r
      (regEarlierT anc0 mat0 hreg hsender hmat r ho) :=
  ⟨rfl, Tile.Construction.Tower.LineageTransport.source_id s,
    decoration_cast_rel rfl ho _ _ (decorationT_rel (hmonoP run p enabled) rfl r.decoration)⟩

omit hreg hsender hmat in
theorem realized_rel_same {e : (oldH run).NonseedOccurrence}
    {e' : (newH run p enabled).NonseedOccurrence} {own own' : Position 2} {T : Stage code}
    {need : Need} {r : Recipe code hcode hseed T need}
        {anc' : AuthenticatedAncestry (rawJ (p := p) (enabled := enabled) raw0)}
    (before : Realized anc0 e own r) (after : Realized anc' e' own' r)
    (hw : ∀ s (hs : r.writer = some s) s' (hs' : r.writer = some s'),
      CertificateTransport.Registered id (ι run p enabled) (before.writer s hs)
          (after.writer s' hs'))
    (ha : ∀ s (hs : s ∈ r.auxiliary), ∃ (s' : AuthSource code hcode hseed) (hs' : s' ∈ r.auxiliary),
      CertificateTransport.Registered id (ι run p enabled) (before.auxiliary s hs)
        (after.auxiliary s' hs')) :
    CertificateTransport.Realized id (ι run p enabled) before after := by
  refine ⟨?_, forall₂_source_id _, hw, ha⟩
  cases r.writer with
  | none => trivial
  | some s => exact Tile.Construction.Tower.LineageTransport.source_id s

theorem material_rel (x : (oldH run).NonseedOccurrence) (T : Stage code)
    (oldStage : stage (anc0.registration x).source = some T)
    (newStage : stage ((ancJ anc0 mat0 hreg hsender hmat).registration
      (ι run p enabled x)).source = some T) :
    CertificateTransport.Material id (ι run p enabled) (mat0.material x T oldStage)
      (matMaterial anc0 mat0 hreg hsender hmat (ι run p enabled x) T newStage) := by
  unfold matMaterial
  rw [dif_pos (show ((ι run p enabled x : Fin (ps ++ [p]).length).val < ps.length) from
    (x : Fin ps.length).isLt)]
  refine ⟨rfl, rfl, ?_⟩
  intro oi ni heq
  obtain rfl : ni = oi := Fin.ext heq
  refine realized_rel_same anc0 _ _ ?_ ?_
  · intro oldSource oldWriter newSource newWriter
    obtain rfl : oldSource = newSource := Option.some.inj (oldWriter.symm.trans newWriter)
    exact registered_rel anc0 mat0 hreg hsender hmat _ _
  · intro oldSource oldMember
    exact ⟨oldSource, oldMember, registered_rel anc0 mat0 hreg hsender hmat _ _⟩

variable (roots0 : DecoderRootOwnership (oldH run) anc0.registration)
  (clean : CleanAndRootOwnership code hcode hseed)

/-- **The embedding of the given certificate into the appended one.** -/
def emb : SourceEmbedding (⟨oldH run, raw0, anc0, mat0, roots0⟩ :
    SourceCertificate code hcode hseed G)
    (Tile.Construction.Tower.FrozenBirthContract.packSource clean (newH run p enabled) (rawJ raw0)
      (ancJ anc0 mat0 hreg hsender hmat) (matJ anc0 mat0 hreg hsender hmat)) where
  history := ⟨id, fun n q t h => hmonoP run p enabled n (q, t) h⟩
  occurrence := ι run p enabled
  rank_eq _ := rfl
  node_eq x := placement_old run p enabled (ι run p enabled x) (x : Fin ps.length).isLt
  alias_eq x := rawJ_alias_old raw0 (ι run p enabled x) (x : Fin ps.length).isLt
  source x := by
    change SourceTransport.Source id _ (regJ anc0 mat0 hreg hsender hmat (ι run p enabled x)).source
    rw [regJ_iota]
    exact Tile.Construction.Tower.LineageTransport.source_id _
  parent x := by
    change CertificateTransport.Atom id _ ((rawJ raw0).parent (ι run p enabled x)).atom
    rw [rawJ_parent_old raw0 (ι run p enabled x) (x : Fin ps.length).isLt]
    exact ⟨(EntryRef.reindex_id _).symm, rfl, rfl⟩
  direction x := by
    change ((rawJ raw0).parent (ι run p enabled x)).direction = _
    rw [rawJ_parent_old raw0 (ι run p enabled x) (x : Fin ps.length).isLt]
    rfl
  parent_occurrence x q hq := by
    change ((rawJ raw0).parent (ι run p enabled x)).atom.ref = _
    rw [rawJ_parent_old raw0 (ι run p enabled x) (x : Fin ps.length).isLt]
    exact hq
  parent_decoration x q oldP newP := by
    change CertificateTransport.Decoration id _
      (repJ anc0 mat0 hreg hsender hmat (ι run p enabled x) (ι run p enabled q) newP)
    unfold repJ
    rw [dif_pos (show ((ι run p enabled x : Fin (ps ++ [p]).length).val < ps.length) from
      (x : Fin ps.length).isLt)]
    exact decoration_cast_rel _ _ _ _ (decorationT_rel (hmonoP run p enabled) rfl _)
  material x T oldStage :=
    have ns : stage ((ancJ (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat).registration
        (ι run p enabled x)).source = some T :=
      (congrArg stage (regJ_iota (p := p) (enabled := enabled) anc0 mat0 hreg hsender hmat x)).trans
        oldStage
    ⟨T, ns, material_rel anc0 mat0 hreg hsender hmat x T oldStage ns⟩

end Prefix

end

end Tile.Construction.Tower.FrozenBirth



end

-- source: Tile.Construction.Tower.Ancestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Ancestry

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Tower.KeptHistory Tile.Construction.Tower.BindingReindex

open Tile.Construction.Tower.DecorationReindex Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.BirthChain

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
  {finish : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed finish}

/-- `Nat.count p m = m` when `p` holds below `m`. -/
theorem count_eq_self (p : ℕ → Prop) [DecidablePred p] (m : ℕ) (h : ∀ k, k < m → p k) :
    Nat.count p m = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.count_succ, ih (fun k hk => h k (Nat.lt_succ_of_lt hk)),
      if_pos (h m (Nat.lt_succ_self m))]

section Prefix

variable (raw : RawSkeleton history) (n : ℕ)

/-- The occurrences below the tower height. -/
abbrev keep (x : history.NonseedOccurrence) : Prop := history.rank x < n

/-- Raw parents of occurrences below `n` are below `n`. -/
theorem parentClosed : ParentClosed history raw (keep n) := by
  intro child hc parent hp
  have he := (raw.parent child).atom.earlier
  rw [hp] at he
  exact lt_trans (show history.rank parent < history.rank child from he) hc

/-- The actual history of the occurrences of rank `< n`, in order. -/
def K : KeptHistory history (keep n) := keptHistory history raw (keep n) (parentClosed raw n)

theorem keepRank_of_lt {x : history.NonseedOccurrence} {m : ℕ} (hm : m < history.rank x)
    (hx : keep n x) : KeepRank history (keep n) m := by
  obtain ⟨z, hz⟩ := Tile.Construction.Tower.HseKeep.exists_rank_of_lt history hm
  exact ⟨z, hz, by change history.rank z < n; rw [hz]; exact lt_trans hm hx⟩

/-- The kept rank map is the identity: the kept ranks form an initial segment. -/
theorem rank_occ {x : history.NonseedOccurrence} (hx : keep n x) :
    (K raw n).hist.rank ((K raw n).occ x hx) = history.rank x := by
  rw [(K raw n).occ_rank]
  exact count_eq_self _ _ (fun k hk => keepRank_of_lt n hk hx)

theorem rank_src (y : (K raw n).hist.NonseedOccurrence) :
    (K raw n).hist.rank y = history.rank ((K raw n).src y) := by
  conv_lhs => rw [← (K raw n).occ_src y]
  exact rank_occ raw n ((K raw n).src_keep y)

/-- Lookups agree on the kept ranks (rank map `id`). -/
theorem hlook : ∀ m, KeepRank history (keep n) m →
    (K raw n).hist.lookup (id m) = history.lookup m := by
  rintro m ⟨x, rfl, hx⟩
  have e := (K raw n).lookup_occ hx
  rw [rank_occ raw n hx] at e
  exact e

theorem hlt : ∀ a b, KeepRank history (keep n) a → KeepRank history (keep n) b → a < b →
    id a < id b := fun _ _ _ _ h => h

theorem good_src (y : (K raw n).hist.NonseedOccurrence) :
    KeepRank history (keep n) (history.rank ((K raw n).src y)) :=
  ⟨_, rfl, (K raw n).src_keep y⟩

theorem hy (y : (K raw n).hist.NonseedOccurrence) :
    (K raw n).hist.rank y = id (history.rank ((K raw n).src y)) := rank_src raw n y

theorem good_of_le {c : history.NonseedOccurrence} (hc : keep n c) {ref : EntryRef}
    (hE : history.Earlier ref c ∨ ref = .birth (history.rank c)) :
    RefGood (KeepRank history (keep n)) ref := by
  cases ref with
  | seed q => trivial
  | birth m =>
    rcases hE with hE | hE
    · exact keepRank_of_lt n (show m < history.rank c from hE) hc
    · exact ⟨c, (EntryRef.birth.inj hE).symm, hc⟩

theorem parent_good {x : history.NonseedOccurrence} (hx : keep n x) :
    RefGood (KeepRank history (keep n)) (raw.parent x).atom.ref :=
  good_of_le n hx (Or.inl (raw.parent x).atom.earlier)

theorem atom_good {x : history.NonseedOccurrence} (hx : keep n x) (a : history.EarlierAtom x) :
    RefGood (KeepRank history (keep n)) a.ref :=
  good_of_le n hx (Or.inl a.earlier)

theorem decoration_good {x : history.NonseedOccurrence} (hx : keep n x) {po co : Position 2}
    (d : ParentDecoration history x po co) :
    ∀ c, d = .represented c → ∀ cell member,
      RefGood (KeepRank history (keep n)) (commitAtom c cell member).ref :=
  fun c _ cell member => atom_good n hx (commitAtom c cell member)

/-- Bound choice references of a registration below `n` are good. -/
theorem choice_good {x : history.NonseedOccurrence} (hx : keep n x)
    (r : AuthRegistration history x) : ChoiceRefsGood (KeepRank history (keep n)) r.source := by
  have hb := r.choice_bound
  generalize r.source = s at hb ⊢
  cases s with
  | receiver => trivial
  | selectStation role choice =>
    intro ref hr
    subst hr
    obtain ⟨i, -, hrest⟩ := hb
    exact good_of_le n hx hrest.2.2
  | selectReturn role choice => exact good_of_le n hx (Or.inl hb.2)
  | dispatch role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact good_of_le n hx (Or.inl hE)
    · exact good_of_le n hx (Or.inr (hE.trans hb.1))
  | outgoing role =>
    intro ref hr
    rcases hb.2.2 ref hr with hE | hE
    · exact good_of_le n hx (Or.inl hE)
    · exact good_of_le n hx (Or.inr (hE.trans hb.1))

/-- HEAD references of a receiver registration below `n` are good. -/
theorem head_good {x : history.NonseedOccurrence} (hx : keep n x)
    (r : AuthRegistration history x) : HeadGood (KeepRank history (keep n)) r.source := by
  have hb := r.root_bound
  rcases hs : r.source with ⟨context, role⟩ | ⟨role, choice⟩ | ⟨role, choice⟩ | role | role
  · rw [hs] at hb
    obtain ⟨⟨head, hhead, hle, -, -⟩, -⟩ := hb
    change RefGood (KeepRank history (keep n)) context.head
    rw [hhead]
    exact ⟨head, rfl, lt_of_le_of_lt hle hx⟩
  all_goals trivial

/-- The raw parent atom of `y`, that of `(K raw n).src y`. -/
def parentAtom (y : (K raw n).hist.NonseedOccurrence) : (K raw n).hist.EarlierAtom y :=
  atom_reindex (hlook raw n) (hlt n) (good_src raw n y) (hy raw n y)
    (raw.parent ((K raw n).src y)).atom (parent_good raw n ((K raw n).src_keep y))

def rawT : RawSkeleton (K raw n).hist where
  sourceAlias y := ⟨(raw.sourceAlias ((K raw n).src y)).val, by
    rw [(raw.sourceAlias ((K raw n).src y)).property, (K raw n).placement_src]⟩
  parent y := {
    atom := parentAtom raw n y
    direction := (raw.parent ((K raw n).src y)).direction
    adjacent := by
      rw [← (K raw n).placement_src y]
      exact (raw.parent ((K raw n).src y)).adjacent
    positive := by
      rw [← (K raw n).placement_src y]
      exact (raw.parent ((K raw n).src y)).positive }

theorem rawT_ref (y : (K raw n).hist.NonseedOccurrence) :
    ((rawT raw n).parent y).atom.ref = (raw.parent ((K raw n).src y)).atom.ref :=
  EntryRef.reindex_id _

variable (T : Tower raw n)

theorem reg_congr {x x' : history.NonseedOccurrence} (h : x = x') (hx : history.rank x < n)
    (hx' : history.rank x' < n) : (T.1 x hx).source = (T.1 x' hx').source := by
  subst h
  rfl

/-- The registration of `y`, the tower's registration of `(K raw n).src y`. -/
def regT (y : (K raw n).hist.NonseedOccurrence) : AuthRegistration (K raw n).hist y :=
  registration_reindex (hlook raw n) (hlt n) (good_src raw n y) (hy raw n y)
    (T.1 ((K raw n).src y) ((K raw n).src_keep y)) ((K raw n).placement_src y).symm
    (choice_good n ((K raw n).src_keep y) _) (head_good n ((K raw n).src_keep y) _)

/-- The prefix registration has literally the tower's source. -/
theorem regT_source (y : (K raw n).hist.NonseedOccurrence) :
    (regT raw n T y).source = (T.1 ((K raw n).src y) ((K raw n).src_keep y)).source :=
  Tile.Construction.Tower.PullbackAncestry.authSource_reindex_id _

/-- **The tower is a complete ancestry of the prefix history.** -/
def ancT : AuthenticatedAncestry (rawT raw n) where
  registration := regT raw n T
  selected_root y d hd := by
    rw [regT_source] at hd
    obtain ⟨sel, term, role, final, lc, hs, ht, hsel, hrs, hrt, rest⟩ :=
      (T.2 ((K raw n).src y) ((K raw n).src_keep y)).1 d hd
    have hsk : keep n sel := lt_trans hs ((K raw n).src_keep y)
    have htk : keep n term := lt_trans ht ((K raw n).src_keep y)
    refine ⟨(K raw n).occ sel hsk, (K raw n).occ term htk, role, final, lc, ?_, ?_, ?_, ?_, ?_,
      rest⟩
    · rw [hsel, rank_occ raw n hsk]
    · rw [hsel]
      change history.rank sel < (K raw n).hist.rank y
      rw [rank_src raw n y]
      exact hs
    · change (K raw n).hist.rank ((K raw n).occ term htk) < (K raw n).hist.rank y
      rw [rank_occ raw n htk, rank_src raw n y]
      exact ht
    · rw [regT_source, reg_congr raw n T ((K raw n).src_occ hsk) _ hsk]
      exact hrs
    · rw [regT_source, reg_congr raw n T ((K raw n).src_occ htk) _ htk]
      exact hrt
  declared_parent y := by
    rw [regT_source, rawT_ref]
    exact (T.2 ((K raw n).src y) ((K raw n).src_keep y)).2.1.1
  source_edge y := by
    have hE := (T.2 ((K raw n).src y) ((K raw n).src_keep y)).2.1
    rw [regT_source, rawT_ref]
    rcases href : (raw.parent ((K raw n).src y)).atom.ref with a | m
    · left
      have hi := hE.2.1 a href
      rw [href] at hi
      rw [rank_src raw n y]
      exact hi
    · right
      obtain ⟨p, hp, hpm, hedge⟩ := hE.2.2 m href
      have hpk : keep n p := lt_trans hp ((K raw n).src_keep y)
      refine ⟨(K raw n).occ p hpk, ?_, ?_⟩
      · rw [rank_occ raw n hpk, hpm]
      · rw [regT_source, reg_congr raw n T ((K raw n).src_occ hpk) _ hpk, rank_src raw n y]
        exact hedge
  represented_parent y q hq := by
    rw [rawT_ref, rank_src raw n q] at hq
    have hp : history.rank ((K raw n).src q) < history.rank ((K raw n).src y) := by
      have he := (raw.parent ((K raw n).src y)).atom.earlier
      rw [hq] at he
      exact he
    have hd := (T.2 ((K raw n).src y) ((K raw n).src_keep y)).2.2.1 ((K raw n).src q) hp hq
    let d := Classical.choice hd
    have d' := decoration_reindex (hlook raw n) (hlt n) (good_src raw n y) (hy raw n y) d
      (decoration_good n ((K raw n).src_keep y) d)
    rw [regT_source raw n T q, regT_source raw n T y]
    exact d'

theorem hlook' : ∀ m, (∃ z : (K raw n).hist.NonseedOccurrence, (K raw n).hist.rank z = m) →
    history.lookup (id m) = (K raw n).hist.lookup m := by
  rintro m ⟨z, rfl⟩
  rw [show id ((K raw n).hist.rank z) = history.rank ((K raw n).src z) from rank_src raw n z,
    SourceHistory.lookup_rank, SourceHistory.lookup_rank, (K raw n).placement_src]

theorem atom_good' {y : (K raw n).hist.NonseedOccurrence} (a : (K raw n).hist.EarlierAtom y) :
    RefGood (fun m => ∃ z : (K raw n).hist.NonseedOccurrence, (K raw n).hist.rank z = m) a.ref := by
  rcases hr : a.ref with q | m
  · trivial
  · have hb := a.bound
    rw [hr] at hb
    change (K raw n).hist.lookup m = some (a.position, a.tile) at hb
    obtain ⟨z, hz, -, -⟩ := lookup_some (K raw n).hist hb
    exact ⟨z, hz⟩

/-- A decorated Commit on the prefix history, at the original occurrence. -/
def commitBack {y : (K raw n).hist.NonseedOccurrence} {b : Position 2}
    (dc : DecoratedCommit (K raw n).hist y b) : DecoratedCommit history ((K raw n).src y) b :=
  commit_reindex (hlook' raw n) (fun _ _ _ _ h => h) ⟨y, rfl⟩ (rank_src raw n y).symm dc
    (fun cell member => atom_good' raw n (commitAtom dc cell member))

end Prefix

end

end Tile.Construction.Tower.Ancestry



end


