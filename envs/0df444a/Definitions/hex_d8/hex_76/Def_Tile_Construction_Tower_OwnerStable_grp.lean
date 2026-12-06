-- Prove2me | Definitions.hex_d8.hex_76.Def_Tile_Construction_Tower_OwnerStable_grp
-- name    : Tile_Construction_Tower_OwnerStable_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T20:48:29.080931+00:00
-- url     : https://prove2.me/theorems/d876cfbd-c635-4d20-a10e-2bb211862d9f
-- title:
--   Tower.OwnerStable and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Tower.Sites`, `Tile.Construction.Tower.PointedReindex`, `Tile.Construction.Tower.BirthStep`, `Tile.Construction.Tower.OwnerStable`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/Sites.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/PointedReindex.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/BirthStep.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/OwnerStable.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_80.hex_36.Def_Tile_Construction_Progress_ContextUnique_grp
import Definitions.hex_aa.hex_f2.Def_Tile_Construction_Tower_AdvanceCommit

-- source: Tile.Construction.Tower.Sites
section

set_option autoImplicit false

namespace Tile.Construction.Tower.Sites

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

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

/-- The data quantified by `CertifiedSteps.Tower` for the lineage certificate. -/
structure TowerData (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) where
  alpha : (code.system hcode).State
  run : (code.system hcode).OmegaSequence alpha
  source : (simulator code hcode hseed).State
  chain : (simulator code hcode hseed).FiniteBlockChain source
  cs : ∀ n, LineageCertificate code hcode hseed (chain.boundary n) (run.state n)
  es : ∀ n, LineageEmb (cs n) (cs (n+1))
  finish : (simulator code hcode hseed).State
  hfinish : finish.1 = chain.limitRaw

/-- Every actual occurrence sits at a nonseed site. -/
theorem history_nonseed {X : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed X) (o : history.NonseedOccurrence) :
    (simulator code hcode hseed).seed (history.placement o).position = none := by
  cases history with
  | finite placements run =>
    cases h : (simulator code hcode hseed).seed (placements.get o).position with
    | none => exact h
    | some t =>
      exfalso
      have hs : (simulator code hcode hseed).seedState.1 (placements.get o).position = some t := by
        rw [seedState_raw]; exact h
      exact run.position_ne_of_start_value _ hs (List.get_mem placements o) rfl
  | omega source trace finish_eq =>
    change Nat at o
    cases h : (simulator code hcode hseed).seed (trace.placement o).position with
    | none => exact h
    | some t =>
      exfalso
      have hs : (simulator code hcode hseed).seedState.1 (trace.placement o).position = some t := by
        rw [seedState_raw]; exact h
      have hmem : trace.placement o ∈ trace.prefixPlacements (o+1) := by
        unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
        exact List.mem_ofFn.mpr ⟨⟨o,Nat.lt_succ_self o⟩,rfl⟩
      exact (trace.prefixRun (o+1)).position_ne_of_start_value _ hs hmem rfl

namespace TowerData

variable (T : TowerData code hcode hseed)

/-- The supplied adjacent embedding, as a source embedding. -/
def emb (n : ℕ) :
    SourceEmbedding (T.cs n).toSourceCertificate (T.cs (n+1)).toSourceCertificate := T.es n

/-- The composite of `k` supplied embeddings from stage `n`. -/
def iter (n : ℕ) : (k : ℕ) →
    SourceEmbedding (T.cs n).toSourceCertificate (T.cs (n+k)).toSourceCertificate
  | 0 => sourceEmbeddingIdentity _
  | k+1 => sourceEmbeddingComposition (iter n k) (T.emb (n+k))

abbrev Occ (n : ℕ) : Type := (T.cs n).history.NonseedOccurrence

/-- The physical site of a stage occurrence. -/
def pos (n : ℕ) (o : T.Occ n) : Position 3 := ((T.cs n).history.placement o).position

/-- The registered source record of a stage occurrence. -/
def reg (n : ℕ) (o : T.Occ n) : AuthSource code hcode hseed :=
  ((T.cs n).ancestry.registration o).source

theorem iter_rank_succ (n k : ℕ) :
    (T.iter n (k+1)).history.rankMap =
      (T.emb (n+k)).history.rankMap ∘ (T.iter n k).history.rankMap := rfl

theorem iter_node (n k : ℕ) (o : T.Occ n) :
    (T.cs (n+k)).history.placement ((T.iter n k).occurrence o) = (T.cs n).history.placement o :=
  (T.iter n k).node_eq o

theorem iter_pos (n k : ℕ) (o : T.Occ n) :
    T.pos (n+k) ((T.iter n k).occurrence o) = T.pos n o := by
  unfold pos; rw [T.iter_node]

theorem emb_pos (n : ℕ) (o : T.Occ n) : T.pos (n+1) ((T.emb n).occurrence o) = T.pos n o := by
  unfold pos; rw [(T.emb n).node_eq]

theorem occ_eq {n : ℕ} {o o' : T.Occ n} (h : T.pos n o = T.pos n o') : o = o' :=
  Tile.Construction.Progress.ContextUnique.occurrence_eq_of_position _ h

theorem boundary_le_finish (n : ℕ) :
    Configuration.IsSubconfiguration (T.chain.boundary n).1 T.finish.1 := by
  rw [T.hfinish]
  exact T.chain.toOmegaChain.stage_le_limit n

theorem occ_present (n : ℕ) (o : T.Occ n) :
    (T.chain.boundary n).1 (T.pos n o) = some ((T.cs n).history.placement o).tile :=
  SourceHistory.nodeAtFinal _ o

theorem occ_final (n : ℕ) (o : T.Occ n) :
    T.finish.1 (T.pos n o) = some ((T.cs n).history.placement o).tile :=
  T.boundary_le_finish n _ _ (T.occ_present n o)

theorem occ_nonseed (n : ℕ) (o : T.Occ n) :
    (simulator code hcode hseed).seed (T.pos n o) = none :=
  history_nonseed _ o

/-- The occurrence of one site at a later stage is the composite image. -/
theorem iter_occ_of_pos (n k : ℕ) {o : T.Occ n} {o' : T.Occ (n+k)}
    (h : T.pos (n+k) o' = T.pos n o) : (T.iter n k).occurrence o = o' :=
  T.occ_eq ((T.iter_pos n k o).trans h.symm)

/-- A site occupied at a stage is occupied at every later stage, by the image. -/
theorem exists_later (n m : ℕ) (h : n ≤ m) (o : T.Occ n) : ∃ o' : T.Occ m, T.pos m o' =
    T.pos n o := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact ⟨(T.iter n k).occurrence o,T.iter_pos n k o⟩

/-- A site occupied by some stage occurrence. -/
def Present (p : Position 3) : Prop := ∃ n, ∃ o : T.Occ n, T.pos n o = p

/-- The first stage at which a present site is occupied (0 off the sites). -/
def birth (p : Position 3) : ℕ :=
  if h : T.Present p then Nat.find h else 0

theorem birth_spec {p : Position 3} (h : T.Present p) :
    ∃ o : T.Occ (T.birth p), T.pos (T.birth p) o = p := by
  unfold birth; rw [dif_pos h]; exact Nat.find_spec h

theorem birth_le {p : Position 3} {n : ℕ} (o : T.Occ n) (h : T.pos n o = p) : T.birth p ≤ n := by
  have hp : T.Present p := ⟨n,o,h⟩
  unfold birth; rw [dif_pos hp]; exact Nat.find_min' hp ⟨o,h⟩

/-- The occurrence at a present site in its birth stage. -/
def birthOcc {p : Position 3} (h : T.Present p) : T.Occ (T.birth p) :=
  Classical.choose (T.birth_spec h)

theorem birthOcc_pos {p : Position 3} (h : T.Present p) : T.pos (T.birth p) (T.birthOcc h) = p :=
  Classical.choose_spec (T.birth_spec h)

theorem present_pos (n : ℕ) (o : T.Occ n) : T.Present (T.pos n o) := ⟨n,o,rfl⟩

/-- A present site is occupied at stage `n` exactly from its birth stage on. -/
theorem exists_at {p : Position 3} (h : T.Present p) {n : ℕ} (hn : T.birth p ≤ n) :
    ∃ o : T.Occ n, T.pos n o = p := by
  obtain ⟨o',ho'⟩ := T.exists_later _ n hn (T.birthOcc h)
  exact ⟨o',ho'.trans (T.birthOcc_pos h)⟩

/-- The occurrence at a present site at a stage not before its birth. -/
def occAt {p : Position 3} (h : T.Present p) {n : ℕ} (hn : T.birth p ≤ n) : T.Occ n :=
  Classical.choose (T.exists_at h hn)

theorem occAt_pos {p : Position 3} (h : T.Present p) {n : ℕ} (hn : T.birth p ≤ n) :
    T.pos n (T.occAt h hn) = p :=
  Classical.choose_spec (T.exists_at h hn)

theorem source_iter (n k : ℕ) (o : T.Occ n) :
    SourceTransport.Source (T.iter n k).history.rankMap (T.reg n o)
      (T.reg (n+k) ((T.iter n k).occurrence o)) :=
  (T.iter n k).source o

/-- Records of one site at two stages: the later is a transport of the earlier. -/
theorem source_of_pos {n m : ℕ} (h : n ≤ m) (o : T.Occ n) (o' : T.Occ m)
    (hp : T.pos m o' = T.pos n o) :
    ∃ f : ℕ → ℕ, SourceTransport.Source f (T.reg n o) (T.reg m o') := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  refine ⟨(T.iter n k).history.rankMap,?_⟩
  rw [← T.iter_occ_of_pos n k hp]
  exact T.source_iter n k o

/-- A site's owner, read at any stage. -/
theorem owner_of_pos {n m : ℕ} (o : T.Occ n) (o' : T.Occ m) (hp : T.pos m o' = T.pos n o) :
    (T.reg m o').owner = (T.reg n o).owner := by
  rcases le_total n m with h | h
  · obtain ⟨f,hf⟩ := T.source_of_pos h o o' hp
    exact Tile.Construction.Tower.OwnerTransport.source_owner f hf
  · obtain ⟨f,hf⟩ := T.source_of_pos h o' o hp.symm
    exact (Tile.Construction.Tower.OwnerTransport.source_owner f hf).symm

/-- The stage-independent owner of a present site. -/
def owner (p : Position 3) : Position 2 :=
  if h : T.Present p then (T.reg (T.birth p) (T.birthOcc h)).owner else 0

theorem owner_pos (n : ℕ) (o : T.Occ n) : T.owner (T.pos n o) = (T.reg n o).owner := by
  have hp := T.present_pos n o
  unfold owner; rw [dif_pos hp]
  exact T.owner_of_pos o _ (T.birthOcc_pos hp)

/-- The five macroblocks of an owner's envelope. -/
def envelopeBlocks (b : Position 2) : Finset (Position 3) :=
  insert (Tile.Construction.Encoding.GridLayout.slice.embed b)
    (Finset.univ.image fun f : Fin 4 =>
      Tile.Construction.Encoding.GridLayout.slice.embed b +
          Tile.Construction.Chain.RetentionHome.vec (Tile.Construction.Chain.RetentionCommit.dirOf
          f))

end TowerData

end

end Tile.Construction.Tower.Sites



end

-- source: Tile.Construction.Tower.PointedReindex
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PointedReindex

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex Tile.Construction.Prefix.DecoderWitness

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

section MapA

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

theorem earlier_reindex {ref : EntryRef} (hg : Tile.Construction.Tower.BindingReindex.RefGood Good
    ref) (h : old.Earlier ref x) :
    new.Earlier (ref.reindex rk) y := by
  cases ref with
  | seed q => trivial
  | birth n =>
    change rk n < new.rank y
    rw [hy]
    exact hlt _ hg h

theorem self_reindex {ref : EntryRef} (h : ref = .birth (old.rank x)) :
    ref.reindex rk = .birth (new.rank y) := by
  rw [h,hy]
  rfl

theorem earlierOrSelf_reindex {ref : EntryRef} (hg :
    Tile.Construction.Tower.BindingReindex.RefGood Good ref)
    (h : old.Earlier ref x ∨ ref = .birth (old.rank x)) :
    new.Earlier (ref.reindex rk) y ∨ ref.reindex rk = .birth (new.rank y) := by
  rcases h with h | h
  · exact Or.inl (earlier_reindex hlook hlt hy hg h)
  · exact Or.inr (self_reindex hlook hlt hy h)

end MapA

section Registration

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

theorem choiceBound_reindex {a : AuthSource code hcode hseed}
    (hg : Tile.Construction.Tower.BindingReindex.ChoiceRefsGood Good a)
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
      have hgr : Tile.Construction.Tower.BindingReindex.RefGood Good ref := hg ref rfl
      obtain ⟨i,hi,hm,hb,he⟩ := h
      exact ⟨i,hi,hm,Tile.Construction.Tower.BindingReindex.historyBinding_reindex hlook' hgr hb,
        earlierOrSelf_reindex hlook hlt hy hgr he⟩
  | selectReturn role choice =>
    obtain ⟨hb,he⟩ := h
    exact ⟨Tile.Construction.Tower.BindingReindex.exit_choiceBinding_reindex hlook' role.exit
        role.frame hg hb,
      earlier_reindex hlook hlt hy hg he⟩
  | dispatch role =>
    obtain ⟨href,hb,hc⟩ := h
    refine
        ⟨self_reindex hlook hlt hy href,
        Tile.Construction.Tower.BindingReindex.dispatch_choiceBinding_reindex hlook' hg hb,?_⟩
    intro ref hr
    change role.choice.map (EntryRef.reindex rk) = some ref at hr
    cases hrc : role.choice with
    | none => rw [hrc] at hr; cases hr
    | some r0 =>
      rw [hrc] at hr
      cases hr
      rcases hc r0 hrc with he | he
      · exact Or.inl (earlier_reindex hlook hlt hy (hg r0 hrc) he)
      · exact Or.inr (congrArg (EntryRef.reindex rk) he)
  | outgoing role =>
    obtain ⟨href,hb,hc⟩ := h
    refine
        ⟨self_reindex hlook hlt hy href,
        Tile.Construction.Tower.BindingReindex.outgoing_choiceBinding_reindex hlook' hg hb,?_⟩
    intro ref hr
    change role.choice.map (EntryRef.reindex rk) = some ref at hr
    cases hrc : role.choice with
    | none => rw [hrc] at hr; cases hr
    | some r0 =>
      rw [hrc] at hr
      cases hr
      rcases hc r0 hrc with he | he
      · exact Or.inl (earlier_reindex hlook hlt hy (hg r0 hrc) he)
      · exact Or.inr (congrArg (EntryRef.reindex rk) he)

theorem rootBound_reindex {a : AuthSource code hcode hseed}
    (hg : Tile.Construction.Tower.BindingReindex.HeadGood Good a)
    (h : a.RootBound old x) : (AuthSource.reindex rk a).RootBound new y := by
  cases a with
  | receiver context role =>
    obtain ⟨⟨head,hhead,hle,hpos,htile⟩,hq⟩ := h
    have hgh : Good (old.rank head) := by
      have := hg
      change Tile.Construction.Tower.BindingReindex.RefGood Good context.head at this
      rw [hhead] at this
      exact this
    have hl := hlook _ hgh
    rw [SourceHistory.lookup_rank] at hl
    obtain ⟨z,hz,zpos,ztile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some new hl
    refine ⟨⟨z,?_,?_,?_,?_⟩,?_⟩
    · change context.head.reindex rk = _
      rw [hhead,hz]
      rfl
    · rw [hz,hy]
      rcases Nat.lt_or_eq_of_le hle with hlt' | heq
      · exact (hlt _ hgh hlt').le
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
    (hc : Tile.Construction.Tower.BindingReindex.ChoiceRefsGood Good r.source)
        (hh : Tile.Construction.Tower.BindingReindex.HeadGood Good r.source) :
    AuthRegistration new y where
  source := AuthSource.reindex rk r.source
  node_eq := by rw [move_reindex,r.node_eq,hplace]
  choice_bound := choiceBound_reindex hlook hlt hy hc r.choice_bound
  root_bound := rootBound_reindex hlook hlt hy hh r.root_bound

end Registration

section Deco

variable {X Y : (simulator code hcode hseed).State}
  {old : SourceHistory code hcode hseed X} {new : SourceHistory code hcode hseed Y}
  {rk : ℕ → ℕ} {Good : ℕ → Prop}
  (hlook : ∀ n, Good n → new.lookup (rk n) = old.lookup n)
  {x : old.NonseedOccurrence} {y : new.NonseedOccurrence}
  (hlt : ∀ m, Good m → m < old.rank x → rk m < rk (old.rank x))
  (hy : new.rank y = rk (old.rank x))

include hlook hlt hy

/-- A good earlier atom of `x`, as an earlier atom of `y`. -/
def atom_reindex (a : old.EarlierAtom x) (hg : Tile.Construction.Tower.BindingReindex.RefGood Good
    a.ref) : new.EarlierAtom y where
  ref := a.ref.reindex rk
  position := a.position
  tile := a.tile
  bound := Tile.Construction.Tower.BindingReindex.historyBinding_reindex hlook hg a.bound
  earlier := earlier_reindex hlook hlt hy hg a.earlier

theorem atom_reindex_rel (a : old.EarlierAtom x) (hg :
    Tile.Construction.Tower.BindingReindex.RefGood Good a.ref) :
    CertificateTransport.Atom rk a (atom_reindex hlook hlt hy a hg) := ⟨rfl,rfl,rfl⟩

/-- A good earlier atom of `x` is present in every finite past of `y`. -/
theorem atom_present (a : old.EarlierAtom x) (hg :
    Tile.Construction.Tower.BindingReindex.RefGood Good a.ref)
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
    obtain ⟨z,hz,zpos,ztile⟩ := Tile.Construction.Tower.BindingReindex.lookup_some new hl
    have hzy : new.rank z < new.rank y := by
      rw [hz,hy]
      exact hlt _ hgn he
    have hmem := Tile.Construction.Tower.KeptHistory.placement_mem_placementsBefore new hzy
    have := past.run.final_value_of_mem _ hmem
    rw [zpos,ztile] at this
    exact this

/-- A decorated Commit whose atoms are all good transfers to `y`. -/
def commit_reindex {owner : Position 2} (c : DecoratedCommit old x owner)
    (hg : ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood Good
        (commitAtom c cell member).ref) :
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
    obtain ⟨hpos,htile⟩ := Tile.Construction.Tower.DecorationReindex.commitAtom_spec c cell member
    unfold FullAtomAt EarlierCommit.raw at htile
    rw [Blocks.extract_apply] at hτ ⊢
    rw [hpos] at htile
    rw [htile] at hτ
    cases hτ
    have hp := atom_present hlook hlt hy (commitAtom c cell member) (hg cell member) past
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
    atom := fun cell m => atom_reindex hlook hlt hy (commitAtom c cell (mem cell m))
      (hg cell (mem cell m))
    position_eq := fun cell m => (Tile.Construction.Tower.DecorationReindex.commitAtom_spec c cell
                                    (mem cell m)).1
    tile_eq := fun cell m => by
      unfold FullAtomAt EarlierCommit.raw
      exact atom_present hlook hlt hy (commitAtom c cell (mem cell m))
        (hg cell (mem cell m)) past }

/-- A parent decoration whose Commit atoms are all good transfers to `y`. -/
def decoration_reindex {parentOwner childOwner : Position 2}
    (d : ParentDecoration old x parentOwner childOwner)
    (hg : ∀ c, d = .represented c → ∀ cell member, Tile.Construction.Tower.BindingReindex.RefGood
        Good (commitAtom c cell member).ref) :
    ParentDecoration new y parentOwner childOwner :=
  match d, hg with
  | .same e, _ => .same e
  | .represented c, hg => .represented (commit_reindex hlook hlt hy c (hg c rfl))

end Deco

end

end Tile.Construction.Tower.PointedReindex



end

-- source: Tile.Construction.Tower.BirthStep
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

namespace Tile.Construction.Tower.BirthStep

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

open Tile.Construction.Tower.BirthChain

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

export Tile.Construction.Tower.BirthChain (EdgeData)

/-- The registrations below an occurrence of rank `n`. -/
def prevOf {raw : RawSkeleton history} {n : Nat} (T : Tower raw n)
    (c : history.NonseedOccurrence) (hc : history.rank c = n) : Prior history c :=
  fun c' h' => T.1 c' (hc ▸ h')

/-- **OPEN** (E0–B4, B6, B7, and B5 at `selectDispatch`): F, M, PC, SeedGate, Q6FirstMove,
SeedFrame, Fresh/ReplaceSource, ChoiceTransfer, and P⁺-R (SelectCompletes, ActualSelectOutput,
WrittenPrefixChain, RootIdentity; S2's construction, `docs/r5-transport-proof.md` §4.4). -/
def SourceRegistration (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n),
    ∃ reg : AuthRegistration history c, EdgeData (raw := raw) (prevOf T c hc) reg ∧
      ∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
          reg.source = .dispatch d →
        SelectedRootBindingPrior (prevOf T c hc) d.source.root

/-- **OPEN, static** (B8, OwnerStable with HandoffSender): every source edge keeps the
owner, except an `outgoingReceiver` handoff. -/
def OwnerStable (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
      (s s' : AuthSource code hcode hseed),
    AuthSourceEdge ref s s' →
    s.owner = s'.owner ∨
    ∃ (before : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
        (context : ReceiverContext code)
      (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length),
      s = .outgoing before ∧ s' = .receiver context (.q6 column index)

/-- **OPEN, transport** (B8 at `outgoingReceiver`): P⁺1 and WitnessPersist. -/
def CrossOwnerDecoration (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c) (parent : history.NonseedOccurrence)
    (hp : history.rank parent < history.rank c)
    (before : Tile.Construction.Passes.Out.OutgoingSource.Occurrence)
        (context : ReceiverContext code)
    (column : Fin context.original.bits.length) (index : Fin (context.q6Moves column).length),
    (raw.parent c).atom.ref = .birth (history.rank parent) →
    (prevOf T c hc parent hp).source = .outgoing before →
    reg.source = .receiver context (.q6 column index) →
    AuthSourceEdge (code := code) (hcode := hcode) (hseed := hseed) (.birth (history.rank c))
      (.outgoing before) (.receiver context (.q6 column index)) →
    Nonempty (ParentDecoration history c before.owner context.receiver)

/-- **OPEN** (B9, prior-relative; review the source analysis §6.3): Lemma MC and its cover lemmas,
StageStable, PathAnc, CrossOwnerCarry, SeedEntryCut.  The material is named in the tower
below `c` (`MaterialPrior`), not in a total ancestry that is still being constructed. -/
def MaterialStep (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n)
    (reg : AuthRegistration history c),
    EdgeData (raw := raw) (prevOf T c hc) reg →
    (∀ d : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Occurrence,
        reg.source = .dispatch d →
      SelectedRootBindingPrior (prevOf T c hc) d.source.root) →
    ∀ target, stage reg.source = some target → Nonempty (MaterialPrior (prevOf T c hc) reg target)

/-- **Setting-B sender Commit** (review the source analysis §3, output (i) of the joint sender
induction on the corrected tower): every outgoing occurrence registered in a tower has, in its own
finite past, a decorated Commit of its owner block. -/
def SenderCommitB (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history)
    (n : Nat) (T : Tower raw n) (p : history.NonseedOccurrence) (hp : history.rank p < n)
    (o : Tile.Construction.Passes.Out.OutgoingSource.Occurrence),
    (T.1 p hp).source = .outgoing o → Nonempty (DecoratedCommit history p o.owner)

/-- **B8 at `outgoingReceiver`** from the setting-B sender Commit: the gate's Commit of the
sender block, advanced from the gate to the receiver's HEAD (`advanceCommit`). -/
theorem crossOwnerDecoration_of_sender (hsender : SenderCommitB code hcode hseed) :
    CrossOwnerDecoration code hcode hseed := by
  intro source history raw n T c hc reg parent hp before context column index hpar hbefore
    hreg hedge
  obtain ⟨dc⟩ := hsender source history raw n T parent (hc ▸ hp) before hbefore
  exact ⟨.represented (Tile.Construction.Tower.AdvanceCommit.advanceCommit hp dc)⟩

/-- **The local step from the named items.** -/
theorem localStep_of (hreg : SourceRegistration code hcode hseed)
    (hown : OwnerStable code hcode hseed) (hcross : CrossOwnerDecoration code hcode hseed)
    (hmat : MaterialStep code hcode hseed)
    {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) (raw : RawSkeleton history) :
    LocalStep raw := by
  intro n T c hc
  obtain ⟨reg, hedge, hsel⟩ := hreg source history raw n T c hc
  refine ⟨reg, hsel, hedge, ?_, hmat source history raw n T c hc reg hedge hsel⟩
  -- represented_parent (prior-relative)
  intro parent' hp' hpar'
  obtain ⟨parent, hp, hm, hedgeP⟩ := hedge.2.2 _ hpar'
  have heq : parent = parent' := rank_injective hm
  subst heq
  show Nonempty (ParentDecoration history c (prevOf T c hc parent hp).source.owner
    reg.source.owner)
  rcases hown _ _ _ hedgeP with howner | ⟨before, context, column, index, hs, hs'⟩
  · exact ⟨.same howner⟩
  · have hd := hcross source history raw n T c hc reg parent hp before context column index
      hpar' hs hs' (by rw [hs, hs'] at hedgeP; exact hedgeP)
    have e1 : (prevOf T c hc parent hp).source.owner = before.owner := by rw [hs]; rfl
    have e2 : reg.source.owner = context.receiver := by rw [hs']; rfl
    rw [e1, e2]
    exact hd

end Tile.Construction.Tower.BirthStep



end

-- source: Tile.Construction.Tower.OwnerStable
section

set_option autoImplicit false

namespace Tile.Construction.Tower.OwnerStable

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Progress.OwnerDescent

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- **OwnerStable.** -/
theorem ownerStable : Tile.Construction.Tower.BirthStep.OwnerStable code hcode hseed := by
  intro ref s s' hedge
  cases hedge with
  | receiver context before after edge => exact Or.inl rfl
  | receiverSelect context index after last word side parity frame column first =>
    left
    change context.receiver = after.word.sender
    rw [word]
    rfl
  | selectStation before after oldChoice newChoice edge choice =>
    left
    change before.word.sender = after.word.sender
    cases edge with
    | serial word => rw [word]
    | pending refinement next =>
      obtain ⟨word, -⟩ := refinement
      rw [word]
    | nextColumn word => rw [word]
  | selectReset before after choice edge =>
    left
    change before.word.sender = after.word.sender
    rw [edge.1]
  | selectReturn before after choice edge =>
    left
    change before.word.sender = after.word.sender
    rw [edge.1]
  | selectDispatch before choice after root phase column trace piece body last word sender =>
    left
    change before.word.sender = after.owner
    rw [dispatch_owner_root, piece]
    exact sender.symm
  | dispatch before after edge =>
    exact Or.inl (dispatch_successor_owner edge)
  | dispatchOutgoing before after edge =>
    exact Or.inl (dispatch_outgoing_owner edge)
  | outgoing before after edge =>
    exact Or.inl (outgoing_successor_owner edge)
  | outgoingReceiver before context column index target last gate firstColumn first =>
    exact Or.inr ⟨before, context, column, index, rfl, rfl⟩

end Tile.Construction.Tower.OwnerStable



end


