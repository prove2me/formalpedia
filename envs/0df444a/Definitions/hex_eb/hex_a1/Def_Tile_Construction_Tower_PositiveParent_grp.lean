-- Prove2me | Definitions.hex_eb.hex_a1.Def_Tile_Construction_Tower_PositiveParent_grp
-- name    : Tile_Construction_Tower_PositiveParent_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T15:38:15.67443+00:00
-- url     : https://prove2.me/theorems/eba1648f-02a9-426f-a365-bd7adcaa9dfe
-- title:
--   Tower.PositiveParent and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Tower.KeptHistory`, `Tile.Construction.Tower.BirthChain`, `Tile.Construction.Tower.EntryAncestry`, `Tile.Construction.Tower.PositiveParent`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/KeptHistory.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/BirthChain.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/EntryAncestry.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/PositiveParent.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_f6.hex_87.Def_Tile_Construction_Invariant_FirstDecodeReduced_grp

-- source: Tile.Construction.Tower.KeptHistory
section

set_option autoImplicit false

namespace Tile.Construction.Tower.KeptHistory

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Passes.Cbp.Adm0 Tile.Construction.Tower.KeptTrace

open Tile.ATAM.System Tile.ATAM.System.OmegaCausalProjection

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

/-- `nth p j`, for `j < count p N`, is a `p`-time below `N`. -/
theorem nth_spec_of_lt_count (p : ℕ → Prop) {N j : ℕ} (hj : j < Nat.count p N) :
    Nat.nth p j < N ∧ p (Nat.nth p j) := by
  have hL := filter_range_eq p N
  have hmem : Nat.nth p j ∈ (List.range N).filter (fun m => decide (p m)) := by
    rw [hL]
    exact List.mem_map_of_mem (List.mem_range.mpr hj)
  rw [List.mem_filter] at hmem
  exact ⟨List.mem_range.mp hmem.1,of_decide_eq_true hmem.2⟩

/-- `count p (nth p j) = j` for `j < count p N`. -/
theorem count_nth_of_lt_count (p : ℕ → Prop) {N j : ℕ} (hj : j < Nat.count p N) :
    Nat.count p (Nat.nth p j) = j := by
  have hL := filter_range_eq p N
  have hnd : ((List.range (Nat.count p N)).map (Nat.nth p)).Nodup := by
    rw [← hL]
    exact List.nodup_range.filter _
  obtain ⟨hlt,hp⟩ := nth_spec_of_lt_count p hj
  have hc : Nat.count p (Nat.nth p j) < Nat.count p N := Nat.count_strict_mono hp hlt
  exact List.inj_on_of_nodup_map hnd (List.mem_range.mpr hc) (List.mem_range.mpr hj)
    (Nat.nth_count hp)

section Generic

variable {X : (simulator code hcode hseed).State}

/-- Every final cell is a seed cell or the site of an occurrence. -/
theorem seed_or_occurrence (history : SourceHistory code hcode hseed X)
    {p : Position 3} {t : TileType 3 (GluePort String)} (h : X.1 p = some t) :
    (simulator code hcode hseed).seed p = some t ∨
      ∃ o : history.NonseedOccurrence,
        (history.placement o).position = p ∧ (history.placement o).tile = t := by
  cases history with
  | finite placements run =>
    rcases run.start_value_or_exists_placement _ h with hstart | ⟨pl,hmem,hpos,htile⟩
    · left
      rw [← seedState_raw]
      exact hstart
    · obtain ⟨i,hi⟩ := List.mem_iff_get.mp hmem
      right
      refine ⟨i,?_,?_⟩
      · change (placements.get i).position = p
        rw [hi]
        exact hpos
      · change (placements.get i).tile = t
        rw [hi]
        exact htile
  | omega src trace finish_eq =>
    rw [← finish_eq,System.OmegaSequence.limitState_val] at h
    obtain ⟨stage,hstage⟩ := (src.limitRaw_eq_some_iff (simulator code hcode hseed) p t).mp h
    rcases (trace.prefixRun stage).start_value_or_exists_placement _ hstage with
      hstart | ⟨pl,hmem,hpos,htile⟩
    · left; rw [← seedState_raw]; exact hstart
    · unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements at hmem
      obtain ⟨i,hi⟩ := List.mem_ofFn.mp hmem
      right
      refine ⟨(i.val : Nat),?_,?_⟩
      · change (trace.placement i.val).position = p
        rw [hi]; exact hpos
      · change (trace.placement i.val).tile = t
        rw [hi]; exact htile

/-- A strictly earlier occurrence is placed in the finite past. -/
theorem placement_mem_placementsBefore (history : SourceHistory code hcode hseed X)
    {a b : history.NonseedOccurrence} (h : history.rank a < history.rank b) :
    history.placement a ∈ history.placementsBefore b := by
  cases history with
  | finite placements run =>
    change placements.get a ∈ placements.take b.val
    have ha : a.val < (placements.take b.val).length := by
      rw [List.length_take]
      exact lt_min h a.isLt
    rw [List.mem_iff_getElem]
    exact ⟨a.val,ha,by simp only [List.getElem_take]; rfl⟩
  | omega source trace finish_eq =>
    change trace.placement a ∈ trace.prefixPlacements b
    unfold OmegaPlacementTrace.prefixPlacements
    exact List.mem_ofFn.mpr ⟨⟨a,h⟩,rfl⟩

end Generic

section Kept

variable {X : (simulator code hcode hseed).State} (history : SourceHistory code hcode hseed X)

/-- Kept birth ranks. -/
def KeepRank (keep : history.NonseedOccurrence → Prop) (n : ℕ) : Prop :=
  ∃ x : history.NonseedOccurrence, history.rank x = n ∧ keep x

/-- Closure of a kept set under raw birth parents. -/
def ParentClosed (raw : RawSkeleton history) (keep : history.NonseedOccurrence → Prop) : Prop :=
  ∀ child, keep child → ∀ parent : history.NonseedOccurrence,
    (raw.parent child).atom.ref = .birth (history.rank parent) → keep parent

/-- An actual source history of the kept occurrences, in their original order. -/
structure KeptHistory (keep : history.NonseedOccurrence → Prop) where
  state : (simulator code hcode hseed).State
  hist : SourceHistory code hcode hseed state
  occ : ∀ x, keep x → hist.NonseedOccurrence
  occ_rank : ∀ x hx, hist.rank (occ x hx) = Nat.count (KeepRank history keep) (history.rank x)
  occ_placement : ∀ x hx, hist.placement (occ x hx) = history.placement x
  src : hist.NonseedOccurrence → history.NonseedOccurrence
  src_keep : ∀ y, keep (src y)
  occ_src : ∀ y, occ (src y) (src_keep y) = y

end Kept

section Support

theorem threshold_of_parent {X : (simulator code hcode hseed).State}
    {history : SourceHistory code hcode hseed X} {child : history.NonseedOccurrence}
    (pp : history.PositiveParent child) :
    ThresholdRouteStep (simulator code hcode hseed).temperature
      (simulator code hcode hseed).glue.interactionLaw (pp.atom.position,pp.atom.tile)
      ((history.placement child).position,(history.placement child).tile) := by
  refine ⟨pp.direction,pp.adjacent,?_⟩
  rw [Tile.Construction.Platform.Construction.simulator_temperature]
  exact pp.positive

theorem finite_edge {X : (simulator code hcode hseed).State}
    {placements : List (simulator code hcode hseed).Placement}
    {run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements X}
    (child : (SourceHistory.finite placements run).NonseedOccurrence)
    (pp : (SourceHistory.finite placements run).PositiveParent child) :
    ∃ edge : (simulator code hcode hseed).CertifiedSupportEdge
        (simulator code hcode hseed).seedState placements child,
      ∀ o, edge.parent.occurrence? = some o → pp.atom.ref = .birth o.val := by
  have hthr := threshold_of_parent pp
  rcases hr : pp.atom.ref with q | n
  · have hb := pp.atom.bound
    rw [hr] at hb
    obtain ⟨hq,hseedq⟩ := hb
    refine ⟨⟨.initial (pp.atom.position,pp.atom.tile) ?_,hthr⟩,?_⟩
    · rw [seedState_raw,← hq]
      exact hseedq
    · intro o ho
      simp [PlacementSupportParent.occurrence?] at ho
  · have hb := pp.atom.bound
    rw [hr] at hb
    have he := pp.atom.earlier
    rw [hr] at he
    change (placements[n]?.map fun pl => (pl.position,pl.tile)) =
      some (pp.atom.position,pp.atom.tile) at hb
    have hn : n < placements.length := by
      by_contra hcon
      rw [List.getElem?_eq_none (Nat.le_of_not_lt hcon)] at hb
      cases hb
    rw [List.getElem?_eq_getElem hn] at hb
    simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hb
    refine ⟨⟨.prior ⟨n,hn⟩ he,?_⟩,?_⟩
    · change ThresholdRouteStep _ _ ((placements.get ⟨n,hn⟩).position,
        (placements.get ⟨n,hn⟩).tile) _
      rw [List.get_eq_getElem,hb.1,hb.2]
      exact hthr
    · intro o ho
      simp only [PlacementSupportParent.occurrence?,Option.some.injEq] at ho
      rw [← ho]

theorem omega_edge {X : (simulator code hcode hseed).State}
    {source : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState}
    {trace : OmegaPlacementTrace (simulator code hcode hseed) source}
    {finish_eq : source.limitState (simulator code hcode hseed) = X}
    (child : (SourceHistory.omega source trace finish_eq).NonseedOccurrence)
    (pp : (SourceHistory.omega source trace finish_eq).PositiveParent child) :
    ∃ edge : OmegaCertifiedSupportEdge trace child,
      ∀ o, edge.parent.occurrence? = some o → pp.atom.ref = .birth o := by
  have hthr := threshold_of_parent pp
  rcases hr : pp.atom.ref with q | n
  · have hb := pp.atom.bound
    rw [hr] at hb
    obtain ⟨hq,hseedq⟩ := hb
    refine ⟨⟨.initial (pp.atom.position,pp.atom.tile) ?_,hthr⟩,?_⟩
    · rw [seedState_raw,← hq]
      exact hseedq
    · intro o ho
      simp [OmegaSupportParent.occurrence?] at ho
  · have hb := pp.atom.bound
    rw [hr] at hb
    have he := pp.atom.earlier
    rw [hr] at he
    change some ((trace.placement n).position,(trace.placement n).tile) =
      some (pp.atom.position,pp.atom.tile) at hb
    simp only [Option.some.injEq,Prod.mk.injEq] at hb
    refine ⟨⟨.prior n he,?_⟩,?_⟩
    · change ThresholdRouteStep _ _ ((trace.placement n).position,(trace.placement n).tile) _
      rw [hb.1,hb.2]
      exact hthr
    · intro o ho
      simp only [OmegaSupportParent.occurrence?,Option.some.injEq] at ho
      rw [← ho]

end Support

section Construct

variable {X : (simulator code hcode hseed).State}

/-- Finite source history. -/
def finiteKept {placements : List (simulator code hcode hseed).Placement}
    (run : (simulator code hcode hseed).PlacementRun
      (simulator code hcode hseed).seedState placements X)
    (raw : RawSkeleton (SourceHistory.finite placements run))
    (keep : (SourceHistory.finite placements run).NonseedOccurrence → Prop)
    (closed : ParentClosed (SourceHistory.finite placements run) raw keep) :
    KeptHistory (SourceHistory.finite placements run) keep := by
  let S := simulator code hcode hseed
  let keepF : Finset (S.PlacementOccurrence placements) :=
    @Finset.filter _ (fun o : S.PlacementOccurrence placements => keep o)
      (Classical.decPred _) Finset.univ
  let edge := fun c => finite_edge (run := run) c (raw.parent c)
  let cert : S.PlacementDependencyCertificate run :=
    { support := ⟨fun c => Classical.choose (edge c)⟩
      SemanticPredecessor := fun _ _ => False
      semantic_before := fun h => h.elim }
  have hclosed : cert.SupportClosed keepF := by
    intro parent child hsup hchild
    have hspec := Classical.choose_spec (edge child) parent hsup
    simp only [keepF,Finset.mem_filter,Finset.mem_univ,true_and] at hchild ⊢
    exact closed child hchild parent hspec
  let sandwich := Classical.choice
    (run.exists_finiteCausalSandwich_of_supportClosed S cert keepF hclosed)
  have hkeep : keepNat placements keepF =
      KeepRank (SourceHistory.finite placements run) keep := by
    funext n
    apply propext
    constructor
    · rintro ⟨h,hm⟩
      simp only [keepF,Finset.mem_filter,Finset.mem_univ,true_and] at hm
      exact ⟨⟨n,h⟩,rfl,hm⟩
    · rintro ⟨x,rfl,hx⟩
      refine ⟨x.isLt,?_⟩
      simp only [keepF,Finset.mem_filter,Finset.mem_univ,true_and]
      exact hx
  have hlen := length_retainedPlacements placements keepF
  rw [hkeep] at hlen
  have hcount : ∀ x : S.PlacementOccurrence placements, keep x →
      Nat.count (KeepRank (SourceHistory.finite placements run) keep) x.val <
        (S.retainedPlacements placements keepF).length := by
    intro x hx
    rw [hlen]
    exact Nat.count_strict_mono ⟨x,rfl,hx⟩ x.isLt
  have hsrc : ∀ y : Fin (S.retainedPlacements placements keepF).length,
      Nat.nth (KeepRank (SourceHistory.finite placements run) keep) y.val < placements.length ∧
        KeepRank (SourceHistory.finite placements run) keep
          (Nat.nth (KeepRank (SourceHistory.finite placements run) keep) y.val) := by
    intro y
    exact nth_spec_of_lt_count _ (lt_of_lt_of_eq y.isLt hlen)
  exact {
    state := sandwich.core
    hist := .finite (S.retainedPlacements placements keepF) sandwich.retainedRun
    occ := fun x hx => ⟨_,hcount x hx⟩
    occ_rank := fun x hx => rfl
    occ_placement := by
      intro x hx
      change (S.retainedPlacements placements keepF).get ⟨_,hcount x hx⟩ = placements.get x
      have hj : Nat.count (keepNat placements keepF) x.val <
          Nat.count (keepNat placements keepF) placements.length := by
        rw [hkeep]
        rw [← hlen]
        exact hcount x hx
      have e := getElem?_retainedPlacements placements keepF _ hj
      have hnth : Nat.nth (keepNat placements keepF)
          (Nat.count (keepNat placements keepF) x.val) = x.val := by
        rw [hkeep]
        exact Nat.nth_count ⟨x,rfl,hx⟩
      rw [hnth] at e
      rw [hkeep] at e
      rw [List.getElem?_eq_getElem (hcount x hx),List.getElem?_eq_getElem x.isLt] at e
      exact Option.some.inj e
    src := fun y => ⟨_,(hsrc y).1⟩
    src_keep := by
      intro y
      obtain ⟨x,hxr,hx⟩ := (hsrc y).2
      have : x = ⟨_,(hsrc y).1⟩ := Fin.ext hxr
      rw [← this]
      exact hx
    occ_src := by
      intro y
      apply Fin.ext
      change Nat.count _ (Nat.nth _ y.val) = y.val
      exact count_nth_of_lt_count _ (lt_of_lt_of_eq y.isLt hlen) }

/-- Omega source history (finitely many kept births give a finite history). -/
def omegaKept
    {source : (simulator code hcode hseed).OmegaSequence (simulator code hcode hseed).seedState}
    {trace : OmegaPlacementTrace (simulator code hcode hseed) source}
    {finish_eq : source.limitState (simulator code hcode hseed) = X}
    (raw : RawSkeleton (SourceHistory.omega source trace finish_eq))
    (keep : (SourceHistory.omega source trace finish_eq).NonseedOccurrence → Prop)
    (closed : ParentClosed (SourceHistory.omega source trace finish_eq) raw keep) :
    KeptHistory (SourceHistory.omega source trace finish_eq) keep := by
  let S := simulator code hcode hseed
  let keepN : ℕ → Prop := KeepRank (SourceHistory.omega source trace finish_eq) keep
  have hkN : ∀ n : ℕ, keepN n ↔ keep n := fun n =>
    ⟨fun ⟨x,hx,hk⟩ => hx ▸ hk,fun hk => ⟨n,rfl,hk⟩⟩
  let edge := fun c => omega_edge (finish_eq := finish_eq) c (raw.parent c)
  let cert : OmegaPlacementDependencyCertificate trace :=
    { physical := ⟨fun c => Classical.choose (edge c)⟩
      SemanticPredecessor := fun _ _ => False
      semantic_before := fun h => h.elim }
  have hclosed : cert.DownwardClosed keepN := by
    intro parent child hpred hchild
    rcases hpred with hsup | hsem
    · exact (hkN parent).mpr
        (closed child ((hkN child).mp hchild) parent (Classical.choose_spec (edge child) parent
            hsup))
    · exact hsem.elim
  by_cases hinf : (Set.ofPred keepN).Infinite
  · exact {
      state := (keptSequence trace cert keepN hclosed hinf).limitState S
      hist := .omega (keptSequence trace cert keepN hclosed hinf)
        (keptTrace trace cert keepN hclosed hinf) rfl
      occ := fun x _ => Nat.count keepN x
      occ_rank := fun x _ => rfl
      occ_placement := fun x hx => by
        change trace.placement (Nat.nth keepN (Nat.count keepN x)) = trace.placement x
        rw [Nat.nth_count ((hkN x).mpr hx)]
      src := fun y => Nat.nth keepN y
      src_keep := fun y => (hkN _).mp (Nat.nth_mem_of_infinite hinf y)
      occ_src := fun y => Nat.count_nth_of_infinite hinf y }
  · have hfin : (Set.ofPred keepN).Finite := Set.not_infinite.mp hinf
    let N := Classical.choose (finite_kept_bound keepN hfin)
    have hN : ∀ n, keepN n → n < N := Classical.choose_spec (finite_kept_bound keepN hfin)
    let L := (List.range (Nat.count keepN N)).map fun j => trace.placement (Nat.nth keepN j)
    have hL : L.length = Nat.count keepN N := by simp only [L,List.length_map,List.length_range]
    have hcount : ∀ x, keep x → Nat.count keepN x < L.length := by
      intro x hx
      rw [hL]
      exact Nat.count_strict_mono ((hkN x).mpr hx) (hN x ((hkN x).mpr hx))
    exact {
      state := prefixCore trace cert keepN hclosed N
      hist := .finite L (finiteRun trace cert keepN hclosed N)
      occ := fun x hx => ⟨Nat.count keepN x,hcount x hx⟩
      occ_rank := fun x hx => rfl
      occ_placement := fun x hx => by
        change L.get ⟨_,hcount x hx⟩ = trace.placement x
        simp only [L,List.get_eq_getElem,List.getElem_map,List.getElem_range]
        rw [Nat.nth_count ((hkN x).mpr hx)]
      src := fun y => Nat.nth keepN y.val
      src_keep := fun y => (hkN _).mp (nth_spec_of_lt_count keepN (lt_of_lt_of_eq y.isLt hL)).2
      occ_src := fun y => Fin.ext (count_nth_of_lt_count keepN (lt_of_lt_of_eq y.isLt hL)) }

/-- The kept sub-history of any source history. -/
def keptHistory (history : SourceHistory code hcode hseed X) (raw : RawSkeleton history)
    (keep : history.NonseedOccurrence → Prop) (closed : ParentClosed history raw keep) :
    KeptHistory history keep := by
  cases history with
  | finite placements run => exact finiteKept run raw keep closed
  | omega source trace finish_eq => exact omegaKept raw keep closed

end Construct

theorem rank_injective' {X : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed X) {a b : history.NonseedOccurrence}
    (h : history.rank a = history.rank b) : a = b := by
  cases history with
  | finite placements run => exact Fin.ext h
  | omega source trace finish_eq => exact h

namespace KeptHistory

variable {X : (simulator code hcode hseed).State} {history : SourceHistory code hcode hseed X}
  {keep : history.NonseedOccurrence → Prop} (K : KeptHistory history keep)

theorem rank_lt {x y : history.NonseedOccurrence} (hx : keep x) (hy : keep y)
    (h : history.rank x < history.rank y) : K.hist.rank (K.occ x hx) <
        K.hist.rank (K.occ y hy) := by
  rw [K.occ_rank,K.occ_rank]
  exact Nat.count_strict_mono ⟨x,rfl,hx⟩ h

theorem src_occ {x : history.NonseedOccurrence} (hx : keep x) : K.src (K.occ x hx) = x := by
  have e := congrArg K.hist.rank (K.occ_src (K.occ x hx))
  rw [K.occ_rank,K.occ_rank] at e
  exact rank_injective' history
    (Nat.count_injective ⟨_,rfl,K.src_keep _⟩ ⟨x,rfl,hx⟩ e)

theorem lookup_occ {x : history.NonseedOccurrence} (hx : keep x) :
    K.hist.lookup (K.hist.rank (K.occ x hx)) = history.lookup (history.rank x) := by
  rw [SourceHistory.lookup_rank,SourceHistory.lookup_rank,K.occ_placement]

theorem placement_src (y : K.hist.NonseedOccurrence) :
    history.placement (K.src y) = K.hist.placement y := by
  rw [← K.occ_placement (K.src y) (K.src_keep y),K.occ_src]

/-- H is a subassembly of X. -/
theorem state_le : Configuration.IsSubconfiguration K.state.1 X.1 := by
  intro p t h
  rcases seed_or_occurrence K.hist h with hs | ⟨o,hpos,htile⟩
  · have hseed0 : ((simulator code hcode hseed).seedState).1 p = some t := by
      rw [seedState_raw]
      exact hs
    exact System.Produces.isSubconfiguration _ history.producible p t hseed0
  · have := SourceHistory.nodeAtFinal history (K.src o)
    rw [K.placement_src,hpos,htile] at this
    exact this

end KeptHistory

end

end Tile.Construction.Tower.KeptHistory



end

-- source: Tile.Construction.Tower.BirthChain
section

set_option autoImplicit false

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.E
  Tile.Construction.Passes.Delay.DepositRepairStock.N

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] Tile.Construction.Platform.Construction.simulator
  Tile.Construction.Platform.Construction.codeData

namespace Tile.Construction.Tower.BirthChain

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.DecoderWitness

open Tile.Construction.Prefix.Source Tile.Construction.Passes.Cbp.Adm0

open Tile.Construction.Passes.Cbp.Adm0.SourceMaterial

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish}

/-- Registrations of the occurrences strictly earlier than `c`. -/
abbrev Prior (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) : Type :=
  ∀ c' : history.NonseedOccurrence, history.rank c' < history.rank c → AuthRegistration history c'

/-- A total registration function extending `prev` below `c` and `reg` at `c`. -/
def Agrees {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c)
    (R : ∀ c' : history.NonseedOccurrence, AuthRegistration history c') : Prop :=
  (∀ c' (h : history.rank c' < history.rank c), R c' = prev c' h) ∧ R c = reg

/-- Ranks identify occurrences. -/
theorem rank_injective {a b : history.NonseedOccurrence}
    (h : history.rank a = history.rank b) : a = b := by
  cases history with
  | finite placements run =>
    change Fin placements.length at a b
    exact Fin.ext h
  | omega source trace finish_eq =>
    exact h

/-- The edge data of a registration of `c`, split by the parent reference: the declared parent;
the seed `Initial` entry when the parent is the seed; the source edge from the parent's prior
registration when the parent is a birth. -/
def EdgeData {raw : RawSkeleton history} {c : history.NonseedOccurrence}
    (prev : Prior history c) (reg : AuthRegistration history c) : Prop :=
  reg.source.DeclaredParent (raw.parent c).atom.ref ∧
  (∀ a, (raw.parent c).atom.ref = .seed a →
    reg.source.Initial (raw.parent c).atom.ref (.birth (history.rank c))) ∧
  (∀ m, (raw.parent c).atom.ref = .birth m →
    ∃ (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c),
      history.rank parent = m ∧
      AuthSourceEdge (.birth (history.rank c)) (prev parent hp).source reg.source)

/-- `SelectedRootBinding` at `c` with the two registration lookups taken from the prior
registrations: the SELECT TAKE station `selected` and the SELECT return `terminal` are
strictly earlier than `c`, and the remaining clauses are those of `SelectedRootBinding`. -/
def SelectedRootBindingPrior {c : history.NonseedOccurrence} (prev : Prior history c)
    (root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root) : Prop :=
  ∃ (selected terminal : history.NonseedOccurrence) (role : SelectStationRole)
    (final : SelectReturnRole) (lastChoice : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
    (hs : history.rank selected < history.rank c) (ht : history.rank terminal < history.rank c),
    root.selected = .birth (history.rank selected) ∧
    (prev selected hs).source = .selectStation role (some root.selected) ∧
    (prev terminal ht).source = .selectReturn final lastChoice ∧
    role.IsTake ∧ role.word = final.word ∧
    role.trace.writtenPrefix ++ [role.trace.row.bp] <+: final.exit.output ∧
    root.word.bits = final.exit.output ∧ final.extra = false ∧
    final.index.val+1 = final.moves.length ∧
    role.word.sender = root.word.sender ∧ role.side = root.side ∧
    role.odd = root.parity ∧ role.frame = root.frame ∧
    final.side = root.side ∧ final.odd = root.parity ∧ final.frame = root.frame

/-- The prior binding gives the binding against every agreeing total registration. -/
theorem selectedRootBinding_of_prior {c : history.NonseedOccurrence} {prev : Prior history c}
    {reg : AuthRegistration history c}
    {R : ∀ c' : history.NonseedOccurrence, AuthRegistration history c'}
    {root : Tile.Construction.Passes.Out.OutgoingSource.Dispatch.Root}
    (h : SelectedRootBindingPrior prev root) (hR : Agrees prev reg R) :
    SelectedRootBinding R c root := by
  obtain ⟨selected, terminal, role, final, lastChoice, hs, ht, hsel, hrs, hrt, rest⟩ := h
  refine ⟨selected, terminal, role, final, lastChoice, hsel, ?_, ht, ?_, ?_, rest⟩
  · rw [hsel]; exact hs
  · rw [hR.1 selected hs]; exact hrs
  · rw [hR.1 terminal ht]; exact hrt

/-- The registration of an occurrence at or before `c`: from `prev` strictly below `c`, and
`reg` at `c` itself (ranks identify occurrences). -/
def atLE {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (a : history.NonseedOccurrence)
    (ha : history.rank a ≤ history.rank c) : AuthRegistration history a :=
  if h : history.rank a < history.rank c then prev a h
  else (rank_injective (le_antisymm ha (not_lt.mp h))).symm ▸ reg

/-- One realized writer or auxiliary source of a material entry, named directly in `prev`:
an occurrence strictly before the entry whose prior registration has that source, with its
owner decoration against the consumer's owner (the fields of `RegisteredEarlier`). -/
structure EarlierPrior {c : history.NonseedOccurrence} (prev : Prior history c)
    (entry : history.NonseedOccurrence) (he : history.rank entry ≤ history.rank c)
    (owner : Position 2) (s : AuthSource code hcode hseed) where
  occurrence : history.NonseedOccurrence
  earlier : history.rank occurrence < history.rank entry
  source_eq : (prev occurrence (lt_of_lt_of_le earlier he)).source = s
  decoration : ParentDecoration history entry s.owner owner

/-- `Realized` with every writer and auxiliary named in `prev`. -/
structure RealizedPrior {c : history.NonseedOccurrence} (prev : Prior history c)
    (entry : history.NonseedOccurrence) (he : history.rank entry ≤ history.rank c)
    (owner : Position 2) {target : Stage code} {need : Need}
    (recipe : Recipe code hcode hseed target need) where
  writer : ∀ s, recipe.writer = some s → EarlierPrior prev entry he owner s
  auxiliary : ∀ s ∈ recipe.auxiliary, EarlierPrior prev entry he owner s

/-- All fields of `EntryMaterial` at `c`, relative to `prev` and `reg`, with no ancestry
parameter: an entry at or before `c` of the same stage, a recipe for every need, and every
writer/auxiliary of every recipe realized strictly before the entry. -/
structure MaterialPrior {c : history.NonseedOccurrence} (prev : Prior history c)
    (reg : AuthRegistration history c) (target : Stage code) where
  entry : history.NonseedOccurrence
  at_or_before : history.rank entry ≤ history.rank c
  sameStage : stage (atLE prev reg entry at_or_before).source = some target
  first : IsEntry (atLE prev reg entry at_or_before).source
  recipe : ∀ i : Fin (needs hcode hseed target).length,
    Recipe code hcode hseed target ((needs hcode hseed target).get i)
  realized : ∀ i, RealizedPrior prev entry at_or_before reg.source.owner (recipe i)

theorem atLE_eq {c : history.NonseedOccurrence} {prev : Prior history c}
    {reg : AuthRegistration history c}
    {R : ∀ c' : history.NonseedOccurrence, AuthRegistration history c'}
    (hR : Agrees prev reg R) (a : history.NonseedOccurrence)
    (ha : history.rank a ≤ history.rank c) : atLE prev reg a ha = R a := by
  unfold atLE
  split_ifs with h
  · exact (hR.1 a h).symm
  · have e : a = c := rank_injective (le_antisymm ha (not_lt.mp h))
    subst e
    exact hR.2.symm

/-- A prior writer is a registered earlier writer of every agreeing ancestry. -/
def earlierPrior_to_total {raw : RawSkeleton history} {ancestry : AuthenticatedAncestry raw}
    {c : history.NonseedOccurrence} {prev : Prior history c} {reg : AuthRegistration history c}
    {entry : history.NonseedOccurrence} {he : history.rank entry ≤ history.rank c}
    {s : AuthSource code hcode hseed}
    (hR : Agrees prev reg ancestry.registration)
    (w : EarlierPrior prev entry he reg.source.owner s) :
    RegisteredEarlier ancestry entry (ancestry.registration c).source.owner s where
  occurrence := w.occurrence
  source_eq := by
    rw [hR.1 w.occurrence (lt_of_lt_of_le w.earlier he)]
    exact w.source_eq
  earlier := w.earlier
  decoration := by rw [hR.2]; exact w.decoration

/-- **A prior material is the `EntryMaterial` of every agreeing ancestry.** -/
def material_to_total {raw : RawSkeleton history} {ancestry : AuthenticatedAncestry raw}
    {c : history.NonseedOccurrence} {prev : Prior history c} {reg : AuthRegistration history c}
    {target : Stage code} (hR : Agrees prev reg ancestry.registration)
    (m : MaterialPrior prev reg target) : EntryMaterial ancestry c target where
  entry := m.entry
  sameStage := by rw [← atLE_eq hR m.entry m.at_or_before]; exact m.sameStage
  first := by rw [← atLE_eq hR m.entry m.at_or_before]; exact m.first
  at_or_before := m.at_or_before
  recipe := m.recipe
  realized i :=
    { writer := fun s hs => earlierPrior_to_total hR ((m.realized i).writer s hs)
      auxiliary := fun s hs => earlierPrior_to_total hR ((m.realized i).auxiliary s hs) }

/-- Everything the records say at `c`, relative to earlier registrations (a proposition;
decorations and materials under `Nonempty`).  No clause mentions a total registration: the
prior root binding at a `dispatch` source, `EdgeData`, the parent decoration against the
parent's prior registration, and a prior-relative material at every stage. -/
def LocalData (raw : RawSkeleton history) (c : history.NonseedOccurrence)
    (prev : Prior history c) (reg : AuthRegistration history c) : Prop :=
  (∀ dispatch, reg.source = .dispatch dispatch →
    SelectedRootBindingPrior prev dispatch.source.root) ∧
  EdgeData (raw := raw) prev reg ∧
  (∀ (parent : history.NonseedOccurrence) (hp : history.rank parent < history.rank c),
    (raw.parent c).atom.ref = .birth (history.rank parent) →
    Nonempty (ParentDecoration history c (prev parent hp).source.owner reg.source.owner)) ∧
  (∀ target, SourceMaterial.stage reg.source = some target →
    Nonempty (MaterialPrior prev reg target))

/-- Restriction of a prior family to an earlier occurrence. -/
def restrict {n : Nat}
    (reg : ∀ c : history.NonseedOccurrence, history.rank c < n → AuthRegistration history c)
    (c : history.NonseedOccurrence) (h : history.rank c < n) : Prior history c :=
  fun c' h' => reg c' (lt_trans h' h)

/-- Registrations of every occurrence of rank `< n`, each with its local data. -/
def Tower (raw : RawSkeleton history) (n : Nat) :=
  {reg : ∀ c : history.NonseedOccurrence, history.rank c < n → AuthRegistration history c //
    ∀ c (h : history.rank c < n), LocalData raw c (restrict reg c h) (reg c h)}

/-- The empty tower. -/
def Tower.zero (raw : RawSkeleton history) : Tower raw 0 :=
  ⟨fun _ h => absurd h (Nat.not_lt_zero _), fun _ h => absurd h (Nat.not_lt_zero _)⟩

/-- One-rank extension agreeing below `n`. -/
def Extends (raw : RawSkeleton history) : Prop :=
  ∀ n (T : Tower raw n), ∃ T' : Tower raw (n+1),
    ∀ c (h : history.rank c < n), T'.1 c (Nat.lt_succ_of_lt h) = T.1 c h

/-- The local step: at every occurrence of rank `n`, on top of a tower of height `n`. -/
def LocalStep (raw : RawSkeleton history) : Prop :=
  ∀ n (T : Tower raw n) (c : history.NonseedOccurrence) (hc : history.rank c = n),
    ∃ reg : AuthRegistration history c, LocalData raw c (fun c' h' => T.1 c' (hc ▸ h')) reg

/-- The tower chain. -/
noncomputable def tower (raw : RawSkeleton history) (hext : Extends raw) :
    ∀ n, Tower raw n
  | 0 => Tower.zero raw
  | n+1 => Classical.choose (hext n (tower raw hext n))

theorem tower_succ (raw : RawSkeleton history) (hext : Extends raw) (n : Nat)
    (c : history.NonseedOccurrence) (h : history.rank c < n) :
    (tower raw hext (n+1)).1 c (Nat.lt_succ_of_lt h) = (tower raw hext n).1 c h :=
  Classical.choose_spec (hext n (tower raw hext n)) c h

/-- Coherence of the chain. -/
theorem coherent (raw : RawSkeleton history) (hext : Extends raw) (m : Nat) :
    ∀ n (hmn : m ≤ n) (c : history.NonseedOccurrence) (h : history.rank c < m),
      (tower raw hext n).1 c (lt_of_lt_of_le h hmn) = (tower raw hext m).1 c h := by
  intro n hmn
  induction n, hmn using Nat.le_induction with
  | base => intro c h; rfl
  | succ n hmn ih =>
    intro c h
    rw [tower_succ raw hext n c (lt_of_lt_of_le h hmn)]
    exact ih c h

/-- The glued registration. -/
noncomputable def glued (raw : RawSkeleton history) (hext : Extends raw)
    (c : history.NonseedOccurrence) : AuthRegistration history c :=
  (tower raw hext (history.rank c + 1)).1 c (Nat.lt_succ_self _)

theorem glued_prior (raw : RawSkeleton history) (hext : Extends raw)
    (c : history.NonseedOccurrence) :
    restrict (tower raw hext (history.rank c + 1)).1 c (Nat.lt_succ_self _) =
      fun c' _ => glued raw hext c' := by
  funext c' h'
  exact coherent raw hext (history.rank c' + 1) (history.rank c + 1) (by omega) c'
    (Nat.lt_succ_self _)

/-- Local data at every occurrence, relative to the glued registration. -/
theorem glued_data (raw : RawSkeleton history) (hext : Extends raw)
    (c : history.NonseedOccurrence) :
    LocalData raw c (fun c' _ => glued raw hext c') (glued raw hext c) := by
  have h := (tower raw hext (history.rank c + 1)).2 c (Nat.lt_succ_self _)
  rw [glued_prior raw hext c] at h
  exact h

theorem agrees_glued (raw : RawSkeleton history) (hext : Extends raw)
    (c : history.NonseedOccurrence) :
    Agrees (fun c' _ => glued raw hext c') (glued raw hext c) (glued raw hext) :=
  ⟨fun _ _ => rfl, rfl⟩

/-- The glued ancestry. -/
noncomputable def gluedAncestry (raw : RawSkeleton history) (hext : Extends raw) :
    AuthenticatedAncestry raw where
  registration := glued raw hext
  selected_root c d hd :=
    selectedRootBinding_of_prior ((glued_data raw hext c).1 d hd) (agrees_glued raw hext c)
  declared_parent c := (glued_data raw hext c).2.1.1
  source_edge c := by
    obtain ⟨-, hseedE, hbirth⟩ := (glued_data raw hext c).2.1
    cases href : (raw.parent c).atom.ref with
    | seed a =>
      have hi := hseedE a href
      rw [href] at hi
      exact Or.inl hi
    | birth m =>
      obtain ⟨parent, hp, hm, hedge⟩ := hbirth m href
      exact Or.inr ⟨parent, by rw [hm], hedge⟩
  represented_parent c p hp :=
    Classical.choice (by
      obtain ⟨parent, hlt, hm, -⟩ := (glued_data raw hext c).2.1.2.2 _ hp
      have heq : parent = p := rank_injective hm
      subst heq
      exact (glued_data raw hext c).2.2.1 parent hlt hp)

/-- The glued materials. -/
noncomputable def gluedMaterials (raw : RawSkeleton history) (hext : Extends raw) :
    SourceMaterial.AuthenticatedMaterials (gluedAncestry raw hext) where
  material c target h :=
    material_to_total (ancestry := gluedAncestry raw hext) (agrees_glued raw hext c)
      (Classical.choice ((glued_data raw hext c).2.2.2 target h))

/-- Every occurrence carries a source alias (the stock membership of its tile). -/
theorem sourceAlias_nonempty (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) :
    Nonempty {a : PhysicalAlias // aliasTile a = (history.placement c).tile} := by
  have ht := history.placement_mem c
  obtain ⟨a, ha⟩ := (mem_stock_iff_alias _).mp ht
  exact ⟨⟨a, ha⟩⟩

noncomputable def sourceAliasOf (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) :
    {a : PhysicalAlias // aliasTile a = (history.placement c).tile} :=
  Classical.choice (sourceAlias_nonempty history c)

/-- **OPEN [OS] PP** (`docs/r5-sender-fibre-proof.md` §2.2 E1): positive-parent existence. -/
def PositiveParentExists (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) : Prop :=
  ∀ (source : (simulator code hcode hseed).State)
    (history : SourceHistory code hcode hseed source) (c : history.NonseedOccurrence),
    Nonempty (history.PositiveParent c)

/-- The raw skeleton from positive-parent existence. -/
noncomputable def rawOf (hPP : PositiveParentExists code hcode hseed)
    {source : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed source) : RawSkeleton history where
  sourceAlias := sourceAliasOf history
  parent c := Classical.choice (hPP source history c)

end Tile.Construction.Tower.BirthChain



end

-- source: Tile.Construction.Tower.EntryAncestry
section

set_option autoImplicit false

namespace Tile.Construction.Tower.EntryAncestry

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Tower.BirthChain

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}
  {history : SourceHistory code hcode hseed finish} {raw : RawSkeleton history} {n : Nat}

/-- `s` is the source of a registration of the tower `T`. -/
def Reg (T : Tower raw n) (s : AuthSource code hcode hseed) : Prop :=
  ∃ (a : history.NonseedOccurrence) (ha : history.rank a < n), (T.1 a ha).source = s

section Receiver

variable {ctx : ReceiverContext code}

/-- The phase key: Q6, CHAIN, PROBE row `r` (`2+2r`), RESET row `r` (`3+2r`), APEX, claim,
RET, C′/D′. -/
def rPhase : ReceiverRole hcode hseed ctx → Nat
  | .q6 _ _ => 0
  | .chain _ => 1
  | .probe r _ => 2 + 2 * r.val
  | .reset r _ => 3 + 2 * r.val
  | .apex _ => 2 * ctx.height + 3
  | .claim => 2 * ctx.height + 4
  | .ret _ => 2 * ctx.height + 5
  | .cd _ => 2 * ctx.height + 6

/-- The column key (Q6 only). -/
def rCol : ReceiverRole hcode hseed ctx → Nat
  | .q6 c _ => c.val
  | _ => 0

/-- The index key. -/
def rIdx : ReceiverRole hcode hseed ctx → Nat
  | .q6 _ i => i.val
  | .chain i => i.val
  | .probe _ i => i.val
  | .reset _ i => i.val
  | .apex i => i.val
  | .claim => 0
  | .ret i => i.val
  | .cd i => i.val

/-- The lexicographic source order of the receiver roles of one context. -/
def RBefore (R' R : ReceiverRole hcode hseed ctx) : Prop :=
  rPhase R' < rPhase R ∨
    (rPhase R' = rPhase R ∧ (rCol R' < rCol R ∨ (rCol R' = rCol R ∧ rIdx R' < rIdx R)))

end Receiver

end

end Tile.Construction.Tower.EntryAncestry



end

-- source: Tile.Construction.Tower.PositiveParent
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PositiveParent

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History Tile.Construction.Prefix.Source

open Tile.Construction.Invariant.ParentPresent

attribute [local irreducible] Tile.Construction.Family.Inventory.stock
    Tile.Construction.Labels.Inventory.r5Inventory
  Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam
      Tile.Construction.Passes.Delay.DepositRepairStock.starInventory

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}
  {finish : (simulator code hcode hseed).State}

/-- A placement of the finite past is an earlier rank of the same history. -/
theorem lookup_of_mem_before (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) {pl : (simulator code hcode hseed).Placement}
    (hmem : pl ∈ history.placementsBefore c) :
    ∃ m, m < history.rank c ∧ history.lookup m = some (pl.position, pl.tile) := by
  cases history with
  | finite placements run =>
    change Fin placements.length at c
    change pl ∈ placements.take c.val at hmem
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hmem
    have hlen : (placements.take c.val).length = c.val := by
      rw [List.length_take]; exact Nat.min_eq_left (Nat.le_of_lt c.isLt)
    have hic : i < c.val := hlen ▸ hi
    refine ⟨i, hic, ?_⟩
    change placements[i]?.map (fun pl => (pl.position, pl.tile)) = some (pl.position, pl.tile)
    rw [List.getElem_take] at hget
    rw [List.getElem?_eq_getElem (lt_trans hic c.isLt), hget]
    rfl
  | omega source trace finish_eq =>
    change Nat at c
    change pl ∈ List.ofFn (fun i : Fin c => trace.placement i.1) at hmem
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp hmem
    refine ⟨i.1, i.2, ?_⟩
    change some ((trace.placement i.1).position, (trace.placement i.1).tile) = _
    rw [hi]

/-- **Lemma PP.** -/
theorem positiveParent_nonempty (history : SourceHistory code hcode hseed finish)
    (c : history.NonseedOccurrence) : Nonempty (history.PositiveParent c) := by
  obtain ⟨past⟩ := history.finitePast_nonempty c
  have hattach := past_canAttach c past
  obtain ⟨direction, neighbour, hnb, hpos⟩ :=
    (simulator code hcode hseed).exists_supporting_neighbour hattach
  rcases past.run.start_value_or_exists_placement (simulator code hcode hseed) hnb with
    hseedv | ⟨pl, hmem, hplpos, hpltile⟩
  · refine ⟨⟨⟨.seed (Position.translate direction.step (history.placement c).position),
      Position.translate direction.step (history.placement c).position, neighbour,
      ⟨rfl, hseedv⟩, trivial⟩, direction, rfl, hpos⟩⟩
  · obtain ⟨m, hm, hlook⟩ := lookup_of_mem_before history c hmem
    rw [hplpos, hpltile] at hlook
    exact ⟨⟨⟨.birth m, Position.translate direction.step (history.placement c).position,
      neighbour, hlook, hm⟩, direction, rfl, hpos⟩⟩

/-- `Tile.Construction.Tower.BirthChain.PositiveParentExists` holds. -/
theorem positiveParentExists : Tile.Construction.Tower.BirthChain.PositiveParentExists code hcode
    hseed :=
  fun _ history c => positiveParent_nonempty history c

end Tile.Construction.Tower.PositiveParent



end


