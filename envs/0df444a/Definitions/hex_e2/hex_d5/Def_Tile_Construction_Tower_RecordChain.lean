-- Prove2me | Definitions.hex_e2.hex_d5.Def_Tile_Construction_Tower_RecordChain
-- name    : Tile_Construction_Tower_RecordChain
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T22:11:49.201801+00:00
-- url     : https://prove2.me/theorems/e2d53f40-9667-50f3-8145-946208fe2051
-- title:
--   Tile.Construction.Tower.RecordChain
-- statement:
--   # Generic facts on one history -/.
--
--   Definition layer of module `Tile.Construction.Tower.RecordChain` from the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`: the module's definitions, structures and instances needed by the Theorem 1.3 nodes, with the small lemmas those definitions depend on, copied verbatim.
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/RecordChain.lean

import Definitions.hex_01.hex_9f.Def_Tile_Construction_Tower_PullbackMaterials

set_option autoImplicit false

namespace Tile.Construction.Tower.RecordChain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Passes.Out.OutgoingSource

open Tile.Construction.Tower.RecordReindex

open Tile.Construction.Tower.PullbackAncestry Tile.Construction.Tower.PullbackMaterials

open Tile.Construction.Tower.FrozenBirthContract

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

/-- The physical node of a placement. -/
def node (pl : (simulator code hcode hseed).Placement) :
    Position 3 × TileType 3 (GluePort String) := (pl.position,pl.tile)

theorem node_injective : Function.Injective (node (code := code) (hcode := hcode)
    (hseed := hseed)) := by
  intro a b h
  simp only [node,Prod.mk.injEq] at h
  exact System.Placement.ext h.1 h.2

section Hist

variable {X : (simulator code hcode hseed).State} (J : SourceHistory code hcode hseed X)

theorem exists_rank_of_le {y : J.NonseedOccurrence} {n : ℕ} (h : n ≤ J.rank y) :
    ∃ z : J.NonseedOccurrence, J.rank z = n := by
  rcases Nat.lt_or_eq_of_le h with h | h
  · exact Tile.Construction.Tower.HseKeep.exists_rank_of_lt J h
  · exact ⟨y,h.symm⟩

theorem lookup_rank' (z : J.NonseedOccurrence) : J.lookup (J.rank z) =
    some (node (J.placement z)) :=
  SourceHistory.lookup_rank J z

/-- An occurrence is enabled at its actual finite past. -/
theorem canAttach_past (y : J.NonseedOccurrence) (past : J.FinitePast y) :
    (simulator code hcode hseed).CanAttach past.state (J.placement y).position
      (J.placement y).tile := by
  cases J with
  | finite placements run =>
    change Fin placements.length at y
    obtain ⟨middle,lead,trail⟩ := run.splitAt (simulator code hcode hseed) y.val
      (Nat.le_of_lt y.isLt)
    have hm : middle = past.state := lead.final_unique _ past.run
    subst hm
    rw [List.drop_eq_getElem_cons y.isLt] at trail
    cases trail with
    | cons enabled tail =>
      change (simulator code hcode hseed).CanAttach past.state (placements.get y).position
        (placements.get y).tile
      rw [List.get_eq_getElem]
      exact enabled
  | omega source trace finish_eq =>
    change Nat at y
    have hm : source.state y = past.state := (trace.prefixRun y).final_unique _ past.run
    change (simulator code hcode hseed).CanAttach past.state (trace.placement y).position
      (trace.placement y).tile
    rw [← hm]
    exact trace.enabled y

theorem placementsBefore_length (y : J.NonseedOccurrence) :
    (J.placementsBefore y).length = J.rank y := by
  cases J with
  | finite placements run =>
    change (placements.take y.val).length = y.val
    rw [List.length_take]
    exact min_eq_left (Nat.le_of_lt y.isLt)
  | omega source trace finish_eq =>
    change Nat at y
    change (trace.prefixPlacements y).length = y
    unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
    simp

theorem placementsBefore_lookup (y : J.NonseedOccurrence) {n : ℕ} (hn : n < J.rank y) :
    ((J.placementsBefore y)[n]?).map node = J.lookup n := by
  cases J with
  | finite placements run =>
    have hn' : n < y.val := hn
    change ((placements.take y.val)[n]?).map node = placements[n]?.map _
    rw [List.getElem?_take_of_lt hn']
    rfl
  | omega source trace finish_eq =>
    change Nat at y
    change n < y at hn
    change ((trace.prefixPlacements y)[n]?).map node = some _
    unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
    have hl : n < (List.ofFn fun i : Fin y => trace.placement i.1).length := by simp [hn]
    rw [List.getElem?_eq_getElem hl,List.getElem_ofFn]
    rfl

/-- A list matching `J` below its length. -/
def Matches (L : List (simulator code hcode hseed).Placement) : Prop :=
  ∀ n, n < L.length → (L[n]?).map node = J.lookup n

theorem eq_placementsBefore {L : List (simulator code hcode hseed).Placement}
    (hm : Matches J L) (y : J.NonseedOccurrence) (hy : J.rank y = L.length) :
    L = J.placementsBefore y := by
  apply List.ext_getElem?
  intro n
  by_cases hn : n < L.length
  · apply Option.map_injective node_injective
    rw [hm n hn,placementsBefore_lookup J y (hy ▸ hn)]
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hn),List.getElem?_eq_none]
    rw [placementsBefore_length,hy]
    exact Nat.le_of_not_lt hn

theorem canAttach_of_matches {L : List (simulator code hcode hseed).Placement}
    {Z : (simulator code hcode hseed).State}
    (run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState L Z)
    (hm : Matches J L) (y : J.NonseedOccurrence) (hy : J.rank y = L.length) :
    (simulator code hcode hseed).CanAttach Z (J.placement y).position (J.placement y).tile := by
  have e := eq_placementsBefore J hm y hy
  subst e
  exact canAttach_past J y ⟨Z,run⟩

theorem matches_snoc {L : List (simulator code hcode hseed).Placement} (hm : Matches J L)
    (y : J.NonseedOccurrence) (hy : J.rank y = L.length) : Matches J (L ++ [J.placement y]) := by
  intro n hn
  rw [List.length_append,List.length_singleton] at hn
  rcases Nat.lt_succ_iff_lt_or_eq.mp hn with hn | hn
  · rw [List.getElem?_append_left hn]
    exact hm n hn
  · subst hn
    rw [List.getElem?_concat_length,← hy,lookup_rank']
    rfl

end Hist

variable (code hcode hseed) in
/-- Records on an actual finite seed prefix. -/
structure Stage where
  L : List (simulator code hcode hseed).Placement
  X : (simulator code hcode hseed).State
  run : (simulator code hcode hseed).PlacementRun (simulator code hcode hseed).seedState L X
  raw : RawSkeleton (SourceHistory.finite L run)
  anc : AuthenticatedAncestry raw
  mat : SourceMaterial.AuthenticatedMaterials anc

namespace Stage

/-- The prefix history. -/
abbrev hist (s : Stage code hcode hseed) : SourceHistory code hcode hseed s.X :=
  .finite s.L s.run

/-- Its certificate, with roots from the envelope consequence. -/
def cert (clean : CleanAndRootOwnership code hcode hseed) (s : Stage code hcode hseed) :
    SourceCertificate code hcode hseed s.X :=
  packSource clean s.hist s.raw s.anc s.mat

theorem empty_occ (child : (SourceHistory.finite [] (.nil _) :
    SourceHistory code hcode hseed (simulator code hcode hseed).seedState).NonseedOccurrence) :
    False := Fin.elim0 child

/-- The empty prefix of the native seed. -/
def empty : Stage code hcode hseed where
  L := []
  X := (simulator code hcode hseed).seedState
  run := .nil _
  raw := {
    sourceAlias := fun child => (empty_occ child).elim
    parent := fun child => (empty_occ child).elim }
  anc := {
    registration := fun child => (empty_occ child).elim
    selected_root := by intro child; exact (empty_occ child).elim
    declared_parent := by intro child; exact (empty_occ child).elim
    source_edge := by intro child; exact (empty_occ child).elim
    represented_parent := by intro child; exact (empty_occ child).elim }
  mat := { material := by intro child; exact (empty_occ child).elim }

end Stage

/-- The appended prefix history. -/
abbrev appendHist (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile) :
    SourceHistory code hcode hseed
      ((simulator code hcode hseed).attachState s.X p.position p.tile en) :=
  .finite (s.L ++ [p]) (System.PlacementRun.snoc (simulator code hcode hseed) s.run
    (placement := p) en rfl)

section Birth

variable (clean : CleanAndRootOwnership code hcode hseed)
  (birth : FrozenFiniteBirth code hcode hseed clean)

/-- The new birth, by the frozen one-birth export. -/
def birthStage (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile) :
        Stage code hcode hseed where
  L := s.L ++ [p]
  X := (simulator code hcode hseed).attachState s.X p.position p.tile en
  run := System.PlacementRun.snoc (simulator code hcode hseed) s.run (placement := p) en rfl
  raw := choose (birth (s.cert clean) s.L s.run rfl p en)
  anc := choose (choose_spec (birth (s.cert clean) s.L s.run rfl p en))
  mat := choose (choose_spec (choose_spec (birth (s.cert clean) s.L s.run rfl p en)))

theorem birthStage_source (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile)
    (i : ℕ) (hi : i < s.L.length) (hi' : i < (birthStage clean birth s p en).L.length) :
    ((birthStage clean birth s p en).anc.registration ⟨i,hi'⟩).source =
      (s.anc.registration ⟨i,hi⟩).source := by
  obtain ⟨e,hid,hsrc⟩ := choose_spec (choose_spec (choose_spec
      (birth (s.cert clean) s.L s.run rfl p en)))
  have hocc : e.occurrence ⟨i,hi⟩ = ⟨i,hi'⟩ := by
    apply Fin.ext
    have := e.rank_eq ⟨i,hi⟩
    rw [hid] at this
    exact this
  have := hsrc ⟨i,hi⟩
  rw [hocc] at this
  exact this

end Birth

variable (code hcode hseed) in
/-- A target history of the old certificate's endpoint extension: a lookup
embedding, an occurrence map with the embedding's ranks and the same
placements, preserving the old chronological order. -/
structure OrderedTarget {G : (simulator code hcode hseed).State}
    (c : SourceCertificate code hcode hseed G) (X : (simulator code hcode hseed).State) where
  J : SourceHistory code hcode hseed X
  h : c.history.Embedding J
  io : c.history.NonseedOccurrence → J.NonseedOccurrence
  hrank : ∀ o, J.rank (io o) = h.rankMap (c.history.rank o)
  hnode : ∀ o, J.placement (io o) = c.history.placement o
  horder : ∀ a b, c.history.rank a < c.history.rank b → J.rank (io a) < J.rank (io b)

section Copy

variable (clean : CleanAndRootOwnership code hcode hseed)
  (birth : FrozenFiniteBirth code hcode hseed clean)
  {G X : (simulator code hcode hseed).State} {c : SourceCertificate code hcode hseed G}
  (T : OrderedTarget code hcode hseed c X)

/-- The old rank map is strictly monotone on the ranks at or below an old occurrence. -/
theorem rk_strict (o : c.history.NonseedOccurrence) :
    ∀ m n, m ≤ c.history.rank o → n ≤ c.history.rank o → m < n →
      T.h.rankMap m < T.h.rankMap n := by
  intro m n _ hn hmn
  obtain ⟨a,ha⟩ := exists_rank_of_le c.history (le_trans (Nat.le_of_lt hmn) hn)
  obtain ⟨b,hb⟩ := exists_rank_of_le c.history hn
  have := T.horder a b (by rw [ha,hb]; exact hmn)
  rw [T.hrank,T.hrank,ha,hb] at this
  exact this

theorem io_injective {a b : c.history.NonseedOccurrence} (e : T.io a = T.io b) : a = b := by
  rcases lt_trichotomy (c.history.rank a) (c.history.rank b) with hl | hl | hl
  · have := T.horder a b hl
    rw [e] at this
    exact absurd this (lt_irrefl _)
  · exact Tile.Construction.Tower.KeptHistory.rank_injective' _ hl
  · have := T.horder b a hl
    rw [e] at this
    exact absurd this (lt_irrefl _)

/-- The hypotheses under which the old record of `o` is copied after `s`. -/
def CopyOK (s : Stage code hcode hseed) (o : c.history.NonseedOccurrence) : Prop :=
  s.L.length = T.h.rankMap (c.history.rank o) ∧
  (∀ n, n < c.history.rank o → s.hist.lookup (T.h.rankMap n) = c.history.lookup n) ∧
  (∀ p : c.history.NonseedOccurrence, c.history.rank p < c.history.rank o →
    ∀ hp : T.h.rankMap (c.history.rank p) < s.L.length,
      (s.anc.registration (⟨T.h.rankMap (c.history.rank p),hp⟩ : Fin s.L.length)).source =
        AuthSource.reindex T.h.rankMap (c.ancestry.registration p).source)

/-- The prefix source of a prefix occurrence (identity rank map). -/
def prevSrc (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile)
    (z : (appendHist s p en).NonseedOccurrence) (hz : (z : Fin (s.L ++ [p]).length).val <
        s.L.length) :
    Src (appendHist s p en) z where
  st := s.X
  Q := s.cert clean
  x := (⟨(z : Fin (s.L ++ [p]).length).val,hz⟩ : Fin s.L.length)
  rk := id
  hlook n hn := by
    change ((s.L ++ [p])[n]?).map node = (s.L[n]?).map node
    rw [List.getElem?_append_left (lt_of_le_of_lt hn hz)]
  hlt _ _ _ _ h := h
  hrank := rfl

/-- The old source of the new event (old rank map). -/
def oldSrc (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile)
    (o : c.history.NonseedOccurrence) (hc : CopyOK T s o) (hp : p = c.history.placement o)
    (z : (appendHist s p en).NonseedOccurrence)
    (hz : (z : Fin (s.L ++ [p]).length).val = s.L.length) :
    Src (appendHist s p en) z where
  st := G
  Q := c
  x := o
  rk := T.h.rankMap
  hlook n hn := by
    rcases Nat.lt_or_eq_of_le hn with hn | hn
    · have hfn : T.h.rankMap n < s.L.length := by
        rw [hc.1]
        exact rk_strict T o _ _ (Nat.le_of_lt hn) (le_refl _) hn
      have := hc.2.1 n hn
      change ((s.L ++ [p])[T.h.rankMap n]?).map node = _
      change (s.L[T.h.rankMap n]?).map node = _ at this
      rw [List.getElem?_append_left hfn]
      exact this
    · subst hn
      change ((s.L ++ [p])[T.h.rankMap (c.history.rank o)]?).map node = _
      rw [← hc.1,List.getElem?_concat_length,SourceHistory.lookup_rank,hp]
      rfl
  hlt := rk_strict T o
  hrank := by
    change (z : Fin (s.L ++ [p]).length).val = T.h.rankMap (c.history.rank o)
    rw [hz,hc.1]

theorem not_lt_eq (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (z : Fin (s.L ++ [p]).length) (hz : ¬ z.val < s.L.length) : z.val = s.L.length := by
  have h2 : (s.L ++ [p]).length = s.L.length + 1 := by simp
  have := z.isLt
  omega

/-- The source family of the copy step. -/
def copyFamily (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile)
    (o : c.history.NonseedOccurrence) (hc : CopyOK T s o) (hp : p = c.history.placement o) :
    Family (appendHist s p en) := fun z =>
  if hz : (z : Fin (s.L ++ [p]).length).val < s.L.length then prevSrc clean s p en z hz
  else oldSrc T s p en o hc hp z (not_lt_eq s p z hz)

section CopyFacts

variable (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
  (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile)
  (o : c.history.NonseedOccurrence) (hc : CopyOK T s o) (hp : p = c.history.placement o)

theorem copyFamily_prev (z : (appendHist s p en).NonseedOccurrence)
    (hz : (z : Fin (s.L ++ [p]).length).val < s.L.length) :
    copyFamily clean T s p en o hc hp z = prevSrc clean s p en z hz := dif_pos hz

theorem copyFamily_old (z : (appendHist s p en).NonseedOccurrence)
    (hz : ¬ (z : Fin (s.L ++ [p]).length).val < s.L.length) :
    copyFamily clean T s p en o hc hp z = oldSrc T s p en o hc hp z (not_lt_eq s p z hz) :=
  dif_neg hz

theorem srcB_prev (z : (appendHist s p en).NonseedOccurrence)
    (hz : (z : Fin (s.L ++ [p]).length).val < s.L.length) :
    srcB (copyFamily clean T s p en o hc hp) z =
      (s.anc.registration (⟨(z : Fin (s.L ++ [p]).length).val,hz⟩ : Fin s.L.length)).source := by
  unfold srcB
  rw [copyFamily_prev clean T s p en o hc hp z hz]
  exact authSource_reindex_id _

theorem srcB_old (z : (appendHist s p en).NonseedOccurrence)
    (hz : ¬ (z : Fin (s.L ++ [p]).length).val < s.L.length) :
    srcB (copyFamily clean T s p en o hc hp) z =
      AuthSource.reindex T.h.rankMap (c.ancestry.registration o).source := by
  unfold srcB
  rw [copyFamily_old clean T s p en o hc hp z hz]
  rfl

theorem copyCoherent : Coherent (copyFamily clean T s p en o hc hp) := by
  intro z q z' hg hz'
  by_cases hz : (z : Fin (s.L ++ [p]).length).val < s.L.length
  · revert q
    rw [copyFamily_prev clean T s p en o hc hp z hz]
    intro q hg hz'
    change (q : Fin s.L.length).val ≤ (z : Fin (s.L ++ [p]).length).val at hg
    change (z' : Fin (s.L ++ [p]).length).val = (q : Fin s.L.length).val at hz'
    have hlt : (z' : Fin (s.L ++ [p]).length).val < s.L.length := by
      rw [hz']
      exact lt_of_le_of_lt hg hz
    rw [srcB_prev clean T s p en o hc hp z' hlt]
    change _ = AuthSource.reindex id ((s.cert clean).ancestry.registration q).source
    rw [authSource_reindex_id]
    have e : (⟨(z' : Fin (s.L ++ [p]).length).val,hlt⟩ : Fin s.L.length) = q := Fin.ext hz'
    rw [e]
    rfl
  · revert q
    rw [copyFamily_old clean T s p en o hc hp z hz]
    intro q hg hz'
    change c.history.rank q ≤ c.history.rank o at hg
    change (z' : Fin (s.L ++ [p]).length).val = T.h.rankMap (c.history.rank q) at hz'
    rcases Nat.lt_or_eq_of_le hg with hlt | heq
    · have hfq : T.h.rankMap (c.history.rank q) < s.L.length := by
        rw [hc.1]
        exact rk_strict T o _ _ hg (le_refl _) hlt
      have hz'lt : (z' : Fin (s.L ++ [p]).length).val < s.L.length := by
        rw [hz']
        exact hfq
      rw [srcB_prev clean T s p en o hc hp z' hz'lt]
      have e : (⟨(z' : Fin (s.L ++ [p]).length).val,hz'lt⟩ : Fin s.L.length) =
          ⟨T.h.rankMap (c.history.rank q),hfq⟩ := Fin.ext hz'
      rw [e]
      exact hc.2.2 q hlt hfq
    · have e : o = q := (Tile.Construction.Tower.KeptHistory.rank_injective' _ heq).symm
      subst e
      have hn : ¬ (z' : Fin (s.L ++ [p]).length).val < s.L.length := by
        rw [hz',← hc.1]
        exact lt_irrefl _
      rw [srcB_old clean T s p en o hc hp z' hn]
      rfl

end CopyFacts

/-- The copy step: the prefix records and the old record of `o`, pulled back. -/
def copyStage (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile)
    (o : c.history.NonseedOccurrence) (hc : CopyOK T s o) (hp : p = c.history.placement o) :
    Stage code hcode hseed where
  L := s.L ++ [p]
  X := (simulator code hcode hseed).attachState s.X p.position p.tile en
  run := System.PlacementRun.snoc (simulator code hcode hseed) s.run (placement := p) en rfl
  raw := rawG (copyFamily clean T s p en o hc hp)
  anc := ancG (copyFamily clean T s p en o hc hp) (copyCoherent clean T s p en o hc hp)
  mat := materialsG (copyFamily clean T s p en o hc hp) (copyCoherent clean T s p en o hc hp)

theorem copyStage_source (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile)
    (o : c.history.NonseedOccurrence) (hc : CopyOK T s o) (hp : p = c.history.placement o)
    (i : ℕ) (hi : i < s.L.length) (hi' : i < (copyStage clean T s p en o hc hp).L.length) :
    ((copyStage clean T s p en o hc hp).anc.registration ⟨i,hi'⟩).source =
      (s.anc.registration ⟨i,hi⟩).source :=
  srcB_prev clean T s p en o hc hp ⟨i,hi'⟩ hi

/-- One step at the next event `y` of `J`. -/
def stepAt (s : Stage code hcode hseed) (y : T.J.NonseedOccurrence)
    (en : (simulator code hcode hseed).CanAttach s.X (T.J.placement y).position
      (T.J.placement y).tile) : Stage code hcode hseed :=
  if ho : ∃ o, T.io o = y ∧ CopyOK T s o then
    copyStage clean T s (T.J.placement y) en (choose ho) (choose_spec ho).2
      ((congrArg T.J.placement (choose_spec ho).1).symm.trans (T.hnode _))
  else birthStage clean birth s (T.J.placement y) en

/-- The next event of `J` after the prefix, when it exists and is enabled. -/
def NextEvent (s : Stage code hcode hseed) : Prop :=
  ∃ y : T.J.NonseedOccurrence, T.J.rank y = s.L.length ∧
    (simulator code hcode hseed).CanAttach s.X (T.J.placement y).position (T.J.placement y).tile

def step (s : Stage code hcode hseed) : Stage code hcode hseed :=
  if hk : NextEvent T s then stepAt clean birth T s (choose hk) (choose_spec hk).2 else s

/-- The chain of prefix certificates. -/
def chain : ℕ → Stage code hcode hseed
  | 0 => Stage.empty
  | k+1 => step clean birth T (chain k)

theorem chain_succ (k : ℕ) :
    chain clean birth T (k+1) = step clean birth T (chain clean birth T k) :=
  chain.eq_2 ..

theorem stepAt_congr (s : Stage code hcode hseed) {y y' : T.J.NonseedOccurrence} (e : y = y')
    (en : (simulator code hcode hseed).CanAttach s.X (T.J.placement y).position
      (T.J.placement y).tile)
    (en' : (simulator code hcode hseed).CanAttach s.X (T.J.placement y').position
      (T.J.placement y').tile) :
    stepAt clean birth T s y en = stepAt clean birth T s y' en' := by
  subst e
  rfl

theorem step_eq (s : Stage code hcode hseed) (y : T.J.NonseedOccurrence)
    (hy : T.J.rank y = s.L.length)
    (en : (simulator code hcode hseed).CanAttach s.X (T.J.placement y).position
      (T.J.placement y).tile) :
    step clean birth T s = stepAt clean birth T s y en := by
  have hk : NextEvent T s := ⟨y,hy,en⟩
  unfold step
  rw [dif_pos hk]
  apply stepAt_congr
  exact Tile.Construction.Tower.KeptHistory.rank_injective' _ ((choose_spec hk).1.trans hy.symm)

theorem step_none (s : Stage code hcode hseed) (hk : ¬ NextEvent T s) :
    step clean birth T s = s := dif_neg hk

theorem copyStage_congr (s : Stage code hcode hseed) (p : (simulator code hcode hseed).Placement)
    (en : (simulator code hcode hseed).CanAttach s.X p.position p.tile)
    {o o' : c.history.NonseedOccurrence} (e : o = o') (hc : CopyOK T s o) (hc' : CopyOK T s o')
    (hp : p = c.history.placement o) (hp' : p = c.history.placement o') :
    copyStage clean T s p en o hc hp = copyStage clean T s p en o' hc' hp' := by
  subst e
  rfl

theorem stepAt_old (s : Stage code hcode hseed) (y : T.J.NonseedOccurrence)
    (en : (simulator code hcode hseed).CanAttach s.X (T.J.placement y).position
      (T.J.placement y).tile)
    (o : c.history.NonseedOccurrence) (hyo : T.io o = y) (hc : CopyOK T s o) :
    stepAt clean birth T s y en =
      copyStage clean T s (T.J.placement y) en o hc
        ((congrArg T.J.placement hyo).symm.trans (T.hnode o)) := by
  have ho : ∃ o, T.io o = y ∧ CopyOK T s o := ⟨o,hyo,hc⟩
  unfold stepAt
  rw [dif_pos ho]
  apply copyStage_congr
  exact io_injective T ((choose_spec ho).1.trans hyo.symm)

theorem stepAt_cases (s : Stage code hcode hseed) (y : T.J.NonseedOccurrence)
    (en : (simulator code hcode hseed).CanAttach s.X (T.J.placement y).position
      (T.J.placement y).tile) :
    (∃ o hc hp, stepAt clean birth T s y en = copyStage clean T s (T.J.placement y) en o hc hp) ∨
      stepAt clean birth T s y en = birthStage clean birth s (T.J.placement y) en := by
  unfold stepAt
  by_cases ho : ∃ o, T.io o = y ∧ CopyOK T s o
  · rw [dif_pos ho]
    exact Or.inl ⟨_,_,_,rfl⟩
  · rw [dif_neg ho]
    exact Or.inr rfl

/-- Every real step appends the event's placement and keeps prefix sources. -/
theorem stepAt_facts (s : Stage code hcode hseed) (y : T.J.NonseedOccurrence)
    (en : (simulator code hcode hseed).CanAttach s.X (T.J.placement y).position
      (T.J.placement y).tile) :
    (stepAt clean birth T s y en).L = s.L ++ [T.J.placement y] ∧
    ∀ (i : ℕ) (hi : i < s.L.length) (hi' : i < (stepAt clean birth T s y en).L.length),
      ((stepAt clean birth T s y en).anc.registration ⟨i,hi'⟩).source =
        (s.anc.registration ⟨i,hi⟩).source := by
  generalize hS : stepAt clean birth T s y en = S
  rcases stepAt_cases clean birth T s y en with ⟨o,hc,hp,heq⟩ | heq
  · rw [heq] at hS
    subst hS
    exact ⟨rfl,copyStage_source clean T s _ en o hc hp⟩
  · rw [heq] at hS
    subst hS
    exact ⟨rfl,birthStage_source clean birth s _ en⟩

theorem step_cases (s : Stage code hcode hseed) :
    step clean birth T s = s ∨
      ∃ y : T.J.NonseedOccurrence, T.J.rank y = s.L.length ∧
        (step clean birth T s).L = s.L ++ [T.J.placement y] ∧
        ∀ (i : ℕ) (hi : i < s.L.length) (hi' : i < (step clean birth T s).L.length),
          ((step clean birth T s).anc.registration ⟨i,hi'⟩).source =
            (s.anc.registration ⟨i,hi⟩).source := by
  by_cases hk : NextEvent T s
  · right
    obtain ⟨y,hy,en⟩ := hk
    refine ⟨y,hy,?_⟩
    rw [step_eq clean birth T s y hy en]
    exact stepAt_facts clean birth T s y en
  · left
    exact step_none clean birth T s hk

/-- The chain grows by exactly one per step, or has stopped. -/
theorem chain_length_or_stop (k : ℕ) :
    (chain clean birth T k).L.length = k ∨ chain clean birth T (k+1) = chain clean birth T k := by
  induction k with
  | zero => exact Or.inl rfl
  | succ k ih =>
    rcases ih with ih | ih
    · rcases step_cases clean birth T (chain clean birth T k) with hs | ⟨y,_,hL,_⟩
      · right
        rw [chain_succ,chain_succ,hs,hs]
      · left
        rw [chain_succ,hL,List.length_append,ih]
        rfl
    · right
      calc chain clean birth T (k+1+1) = step clean birth T (chain clean birth T (k+1)) := rfl
        _ = step clean birth T (chain clean birth T k) := by rw [ih]
        _ = chain clean birth T (k+1) := rfl

/-- Prefix sources are literally those chosen at the occurrence's own step. -/
theorem source_stable (k : ℕ) (i : ℕ) (hi : i < (chain clean birth T k).L.length) :
    ∃ hi' : i < (chain clean birth T (i+1)).L.length,
      ((chain clean birth T k).anc.registration ⟨i,hi⟩).source =
        ((chain clean birth T (i+1)).anc.registration ⟨i,hi'⟩).source := by
  induction k with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ k ih =>
    rcases step_cases clean birth T (chain clean birth T k) with hs | ⟨y,_,hL,hsrc⟩
    · have e : chain clean birth T (k+1) = chain clean birth T k := hs
      revert hi
      rw [e]
      exact ih
    · by_cases hlt : i < (chain clean birth T k).L.length
      · obtain ⟨hi',h'⟩ := ih hlt
        refine ⟨hi',?_⟩
        rw [← h']
        exact hsrc i hlt hi
      · have hlen : (chain clean birth T (k+1)).L.length = (chain clean birth T k).L.length +
          1 := by
          change (step clean birth T (chain clean birth T k)).L.length = _
          rw [hL,List.length_append]
          rfl
        have hieq : i = (chain clean birth T k).L.length := by
          have := hi
          rw [hlen] at this
          omega
        rcases chain_length_or_stop clean birth T k with hk | hk
        · have hik : i + 1 = k + 1 := by rw [hieq,hk]
          have key : ∀ j (hj : j = k+1) (hi' : i < (chain clean birth T j).L.length),
              ((chain clean birth T (k+1)).anc.registration ⟨i,hi⟩).source =
                ((chain clean birth T j).anc.registration ⟨i,hi'⟩).source := by
            intro j hj hi'
            subst hj
            rfl
          exact ⟨hik ▸ hi,key (i+1) hik _⟩
        · exfalso
          have : (chain clean birth T (k+1)).L.length = (chain clean birth T k).L.length := by
              rw [hk]
          omega

end Copy

end

end Tile.Construction.Tower.RecordChain


