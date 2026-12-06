-- Prove2me | Definitions.hex_25.hex_ea.Def_Tile_Construction_Tower_PredSeams_grp
-- name    : Tile_Construction_Tower_PredSeams_grp
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:29:41.024351+00:00
-- url     : https://prove2.me/theorems/25ea3808-b54c-4102-bcf2-12195e30b0ca
-- title:
--   Tower.PredSeams and 3 more modules
-- statement:
--   Definition layer of 4 consecutive source modules of the Lean formalization of Meunier, Patitz, Summers, Theyssier, Winslow and Woods, *Intrinsic universality in tile self-assembly requires cooperation* (SODA 2014, arXiv:1304.1679), repository commit `d6ffe97ae`, grouped into one file (each module in its own `section`, in import order): `Tile.Construction.Tower.EAvoid`, `Tile.Construction.Tower.KeptTrace`, `Tile.Construction.Tower.History`, `Tile.Construction.Tower.PredSeams`. It contains the definitions, structures and instances of these modules that the Theorem 1.3 nodes need, with the small lemmas those definitions depend on, copied verbatim (`private` dropped, tactic macros expanded).
-- source:
--   https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/EAvoid.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/KeptTrace.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/History.lean; https://github.com/xiangyazi24/tile/blob/d6ffe97ae92271b4bee0373237cfb894f9c05b6a/Tile/Construction/Tower/PredSeams.lean

/-
Copyright (c) 2026 Xiang Huang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xiang Huang
-/

import Definitions.hex_e7.hex_b7.Def_Tile_ATAM_OmegaCausalProjection
import Definitions.hex_26.hex_65.Def_Tile_Construction_Passes_Out_OutgoingSource

-- source: Tile.Construction.Tower.EAvoid
section

set_option autoImplicit false

namespace Tile.Construction.Tower.EAvoid

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.TreeStock

open Tile.Construction.Passes.Delay.DepositRepairStock

attribute [local irreducible] Tile.Construction.Labels.Inventory.r5Inventory
    Tile.Construction.FrameZero.ApexSeamRepair.r5InventorySeam

attribute [local irreducible] Tile.Construction.Passes.Delay.DepositRepairLabels.oldStock
  Tile.Construction.Passes.Delay.DepositRepairLabels.oldStrings
      Tile.Construction.Passes.Delay.DepositRepairLabels.oldLengths
      Tile.Construction.Passes.Delay.DepositRepairLabels.M

attribute [local irreducible] E N starInventory

/-- The head shape of a DELAY spelling. -/
def DelayHead (s : String) : Prop :=
  s.toList[0]? = some 'U' ∨ s.toList[7]? = some 'r' ∨ s.toList[7]? = some 'e' ∨
    s.toList[7]? = some 'g' ∨ s.toList[7]? = some 'n'

end Tile.Construction.Tower.EAvoid



end

-- source: Tile.Construction.Tower.KeptTrace
section

set_option autoImplicit false

namespace Tile.Construction.Tower.KeptTrace

open Tile.ATAM Tile.ATAM.System Tile.ATAM.System.OmegaCausalProjection

open Classical

noncomputable section

variable {d : ℕ} {Label : Type*} [DecidableEq Label] {S : System d Label}

/-- The kept times below `n`, in increasing order, are `nth keep j` for `j < count keep n`. -/
theorem filter_range_eq (p : ℕ → Prop) (n : ℕ) :
    (List.range n).filter (fun m => decide (p m)) =
      (List.range (Nat.count p n)).map (Nat.nth p) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ,List.filter_append,ih,Nat.count_succ]
    by_cases h : p n
    · simp only [h,decide_true,List.filter_cons_of_pos,List.filter_nil,if_true]
      rw [List.range_succ,List.map_append,List.map_singleton,Nat.nth_count h]
    · simp [h]

theorem map_ofFn_fin_val (n : ℕ) :
    List.map Fin.val (List.ofFn fun i : Fin n => i) = List.range n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [List.ofFn_succ']
      simp only [List.map_append, List.map_singleton,
        Fin.val_last, List.concat_eq_append, List.range_succ]
      have hcast :
          List.map (@Fin.val (n + 1))
              (List.ofFn fun i : Fin n => i.castSucc) =
            List.map (@Fin.val n) (List.ofFn fun i : Fin n => i) := by
        rw [List.ofFn_comp']
        simp only [List.map_map]
        apply List.map_congr_left
        intro i hi
        exact Fin.val_castSucc i
      rw [hcast]
      exact congrArg (fun values => values ++ [n]) ih

section Finite

variable (placements : List S.Placement) (keep : Finset (S.PlacementOccurrence placements))

/-- The kept source times of a finite run, as a predicate on `ℕ`. -/
def keepNat (n : ℕ) : Prop := ∃ h : n < placements.length, (⟨n,h⟩ : Fin placements.length) ∈ keep

/-- The retained occurrences of a finite run, by their source indices. -/
theorem retained_vals :
    ((List.ofFn fun i : Fin placements.length => i).filter
        (fun o => decide (o ∈ keep))).map Fin.val =
      (List.range placements.length).filter (fun n => decide (keepNat placements keep n)) := by
  rw [← map_ofFn_fin_val placements.length,List.filter_map]
  congr 1
  apply List.filter_congr
  intro o _
  simp only [Function.comp,keepNat]
  apply decide_eq_decide.mpr
  exact ⟨fun h => ⟨o.isLt,h⟩,fun ⟨_,h⟩ => h⟩

theorem retainedPlacements_def :
    S.retainedPlacements placements keep =
      ((List.ofFn fun i : Fin placements.length => i).filter
        (fun o => decide (o ∈ keep))).map (fun o => placements.get o) := rfl

theorem length_retainedPlacements :
    (S.retainedPlacements placements keep).length =
      Nat.count (keepNat placements keep) placements.length := by
  rw [retainedPlacements_def,List.length_map]
  have := congrArg List.length (retained_vals placements keep)
  rw [List.length_map,filter_range_eq,List.length_map,List.length_range] at this
  exact this

/-- The `j`th retained placement is the source placement at time `nth keep j`. -/
theorem getElem?_retainedPlacements (j : ℕ)
    (hj : j < Nat.count (keepNat placements keep) placements.length) :
    (S.retainedPlacements placements keep)[j]? =
      placements[Nat.nth (keepNat placements keep) j]? := by
  have hlen := length_retainedPlacements placements keep
  have hj' : j < (S.retainedPlacements placements keep).length := hlen ▸ hj
  rw [List.getElem?_eq_getElem hj']
  have hvals := retained_vals placements keep
  rw [filter_range_eq] at hvals
  set F := (List.ofFn fun i : Fin placements.length => i).filter (fun o => decide (o ∈ keep))
  have hF : j < F.length := by
    rw [retainedPlacements_def,List.length_map] at hj'
    exact hj'
  have hval : (F[j]'hF).val = Nat.nth (keepNat placements keep) j := by
    have e := congrArg (fun l => l[j]?) hvals
    rw [List.getElem?_map,List.getElem?_eq_getElem hF,List.getElem?_map,
      List.getElem?_range hj] at e
    simpa using e
  have hget : (S.retainedPlacements placements keep)[j]'hj' = placements.get (F[j]'hF) := by
    simp only [retainedPlacements_def,List.getElem_map,F]
  rw [hget,← hval,List.get_eq_getElem,List.getElem?_eq_getElem (F[j]'hF).isLt]

end Finite

section Omega

variable {start : S.State} {source : S.OmegaSequence start}
  (trace : OmegaPlacementTrace S source)
  (certificate : OmegaPlacementDependencyCertificate trace)
  (keep : ℕ → Prop) (hclosed : certificate.DownwardClosed keep)

theorem retained_eq_nth (n : ℕ) :
    OmegaCausalProjection.retainedPlacements trace keep n =
      (List.range (Nat.count keep n)).map (fun j => trace.placement (Nat.nth keep j)) := by
  unfold OmegaCausalProjection.retainedPlacements
  change ((List.range n).filter (fun m => decide (keep m))).map trace.placement = _
  rw [filter_range_eq,List.map_map]
  rfl

/-- The last placement of a snoc run is enabled at the preceding state and
produces exactly the final state. -/
theorem snoc_attach {first middle finish : S.State} {xs : List S.Placement}
    {placement : S.Placement} (left : S.PlacementRun first xs middle)
    (right : S.PlacementRun first (xs ++ [placement]) finish) :
    ∃ enabled : S.CanAttach middle placement.position placement.tile,
      finish = S.attachState middle placement.position placement.tile enabled := by
  rcases right.splitAppend S xs [placement] with ⟨split,leading,suffix⟩
  have hsplit : split = middle := leading.final_unique S left
  subst split
  cases suffix with
  | @cons _ _ _ _ enabled tail =>
    exact ⟨enabled,((PlacementRun.nil_iff S _ _).mp tail)⟩

/-- The retained prefix core after `j` kept events. -/
def keptState (j : ℕ) : S.State :=
  prefixCore trace certificate keep hclosed (Nat.nth keep j)

theorem keptRun (hinf : (Set.ofPred keep).Infinite) (j : ℕ) :
    S.PlacementRun start ((List.range j).map fun i => trace.placement (Nat.nth keep i))
      (keptState trace certificate keep hclosed j) := by
  have run := prefixCore_retainedRun trace certificate keep hclosed (Nat.nth keep j)
  rw [retained_eq_nth,Nat.count_nth_of_infinite hinf] at run
  exact run

theorem keptState_zero (hinf : (Set.ofPred keep).Infinite) :
    keptState trace certificate keep hclosed 0 = start := by
  have run := keptRun trace certificate keep hclosed hinf 0
  simp only [List.range_zero,List.map_nil] at run
  exact (PlacementRun.nil_iff S _ _).mp run

theorem keptStep (hinf : (Set.ofPred keep).Infinite) (j : ℕ) :
    ∃ enabled : S.CanAttach (keptState trace certificate keep hclosed j)
        (trace.placement (Nat.nth keep j)).position (trace.placement (Nat.nth keep j)).tile,
      keptState trace certificate keep hclosed (j+1) =
        S.attachState (keptState trace certificate keep hclosed j)
          (trace.placement (Nat.nth keep j)).position
          (trace.placement (Nat.nth keep j)).tile enabled := by
  have right := keptRun trace certificate keep hclosed hinf (j+1)
  rw [List.range_succ,List.map_append,List.map_singleton] at right
  exact snoc_attach (keptRun trace certificate keep hclosed hinf j) right

/-- The retained omega sequence of an infinitely kept trace. -/
def keptSequence (hinf : (Set.ofPred keep).Infinite) : S.OmegaSequence start where
  state := keptState trace certificate keep hclosed
  start := keptState_zero trace certificate keep hclosed hinf
  step j := by
    obtain ⟨enabled,heq⟩ := keptStep trace certificate keep hclosed hinf j
    rw [heq]
    exact S.canAttach_oneStep _ _ _ enabled

/-- Its fixed placement trace is the source trace at the kept times. -/
def keptTrace (hinf : (Set.ofPred keep).Infinite) :
    OmegaPlacementTrace S (keptSequence trace certificate keep hclosed hinf) where
  placement j := trace.placement (Nat.nth keep j)
  enabled j := Classical.choose (keptStep trace certificate keep hclosed hinf j)
  state_succ j := Classical.choose_spec (keptStep trace certificate keep hclosed hinf j)

/-- With finitely many kept events, one retained prefix core carries them all. -/
theorem finite_kept_bound (hfin : (Set.ofPred keep).Finite) :
    ∃ N : ℕ, ∀ n, keep n → n < N := by
  obtain ⟨M,hM⟩ := hfin.bddAbove
  exact ⟨M+1,fun n hn => Nat.lt_succ_of_le (hM hn)⟩

theorem finiteRun (N : ℕ) :
    S.PlacementRun start
      ((List.range (Nat.count keep N)).map fun j => trace.placement (Nat.nth keep j))
      (prefixCore trace certificate keep hclosed N) := by
  have run := prefixCore_retainedRun trace certificate keep hclosed N
  rw [retained_eq_nth] at run
  exact run

end Omega

end

end Tile.Construction.Tower.KeptTrace



end

-- source: Tile.Construction.Tower.History
section

set_option autoImplicit false

namespace Tile.Construction.Tower.History

open Tile.ATAM Tile.Geometry Tile.Blocks Tile.Simulation

universe u

noncomputable section

/-- The fixed repaired data of M1/M2 §0.1, `docs/r5-m1m2-proof.md:11–39`. -/
abbrev data (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) := Tile.Construction.Platform.Construction.codeData code hcode
        hseed 0 []

/-- The paper simulator S*, with its exact new stock and unchanged native seed. -/
abbrev simulator (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) := Tile.Construction.Platform.Construction.simulator code hcode
        hseed 0 []

/-- The paper prime representation R' on the fixed native scale. -/
abbrev representation (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) := Tile.Construction.Platform.Construction.representation code
        hcode hseed 0 []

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

/-- The physical alias substrate of CP30 `GLOBAL-ORIENTATION-PROOF.md`,
“Actual joined carrier and dependency ledger”. These are complete-function
presentations, before the causal role refinement (in particular, LEG face roles). -/
abbrev PhysicalAlias := Σ f : Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.Fam,
  (Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.family f).Index

/-- The exact installed six-face function presented by one inventory alias. -/
def aliasTile (a : PhysicalAlias) : TileType 3 (GluePort String) :=
  (Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.family a.1).gen a.2

/-- Every physical alias is a member of the repaired installed stock. -/
theorem aliasTile_mem (a : PhysicalAlias) :
    aliasTile a ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock :=
  Tile.Construction.Family.Inventory.mem_stock_iff_gen.mpr ⟨a.1,a.2,rfl⟩

/-- Every installed complete function retains an actual source generator alias.
No quotient or choice of a predecessor direction is made here. -/
theorem mem_stock_iff_alias (t : TileType 3 (GluePort String)) :
    t ∈ Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock ↔ ∃ a : PhysicalAlias,
        aliasTile a = t := by
  constructor
  · intro h
    obtain ⟨f,i,hi⟩ := Tile.Construction.Family.Inventory.mem_stock_iff_gen.mp h
    exact ⟨⟨f,i⟩,hi⟩
  · rintro ⟨a,rfl⟩
    exact aliasTile_mem a

/-- One actual seed history of the repaired simulator, finite or omega.
The omega presentation fixes its placement trace once; finite prefixes do not
choose new placements for its chronological occurrences. M3 §1 clause 1. -/
inductive SourceHistory (code : CanonicalTargetCode 2) (hcode : code.Valid)
    (hseed : code.seed.length = 1) (finish : (simulator code hcode hseed).State) where
  | finite (placements : List (simulator code hcode hseed).Placement)
      (run : (simulator code hcode hseed).PlacementRun
        (simulator code hcode hseed).seedState placements finish)
  | omega (source : (simulator code hcode hseed).OmegaSequence
        (simulator code hcode hseed).seedState)
      (trace : System.OmegaCausalProjection.OmegaPlacementTrace
        (simulator code hcode hseed) source)
      (finish_eq : source.limitState (simulator code hcode hseed) = finish)

namespace SourceHistory

variable {code : CanonicalTargetCode 2} {hcode : code.Valid}
  {hseed : code.seed.length = 1} {finish : (simulator code hcode hseed).State}

/-- Noninitial identities are precisely the actual history's existing indices. -/
def NonseedOccurrence (history : SourceHistory code hcode hseed finish) : Type :=
  match history with
  | .finite placements _ => (simulator code hcode hseed).PlacementOccurrence placements
  | .omega _ _ _ => Nat

/-- The physical placement attached to one noninitial chronological identity. -/
def placement (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) : (simulator code hcode hseed).Placement :=
  match history with
  | .finite _ _ => o.placement
  | .omega _ trace _ => trace.placement o

/-- Birth rank belongs to the chosen history, not to a tile value or owner. -/
def rank (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) : Nat :=
  match history with
  | .finite _ _ => o.val
  | .omega _ _ _ => o

/-- A history witness implies genuine seed producibility, including omega. -/
theorem producible (history : SourceHistory code hcode hseed finish) :
    (simulator code hcode hseed).Producible finish := by
  cases history with
  | finite placements run => exact Or.inl (run.toFiniteProduces (simulator code hcode hseed))
  | omega source trace finish_eq => exact Or.inr ⟨source,finish_eq⟩

/-- Conversely, every paper-facing producible state has an actual history
presentation. No finite-support restriction is added. -/
theorem nonempty_of_producible
    (h : (simulator code hcode hseed).Producible finish) :
    Nonempty (SourceHistory code hcode hseed finish) := by
  rcases h with hfinite | ⟨source,hsource⟩
  · obtain ⟨placements,run⟩ := System.PlacementRun.exists_of_finiteProduces
      (simulator code hcode hseed) hfinite
    exact ⟨.finite placements run⟩
  · exact ⟨.omega source
      (System.OmegaCausalProjection.OmegaPlacementTrace.ofOmega source) hsource⟩

/-- Every actual nonseed placement uses the exact repaired stock. -/
theorem placement_mem (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) :
    (history.placement o).tile ∈
        Tile.Construction.Passes.Delay.DepositRepairStock.starInventory.stock := by
  rw [← Tile.Construction.Platform.Construction.simulator_stock code hcode hseed 0 []]
  cases history with
  | finite placements run => exact run.tile_mem _ (List.get_mem placements o)
  | omega source trace finish_eq => exact (trace.enabled o).1

/-- A rank lookup preserves the actual finite/omega placement presentation.
Finite out-of-range ranks have no occurrence. This is the chronology adapter
for source-module birth references, not an interpretation of arbitrary names. -/
def lookup (history : SourceHistory code hcode hseed finish) (n : Nat) :
    Option (Position 3 × TileType 3 (GluePort String)) :=
  match history with
  | .finite placements _ => placements[n]?.map fun pl => (pl.position,pl.tile)
  | .omega _ trace _ => some ((trace.placement n).position,(trace.placement n).tile)

/-- A chosen nonseed occurrence is found at exactly its source birth rank. -/
theorem lookup_rank (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) :
    history.lookup (history.rank o) =
      some ((history.placement o).position,(history.placement o).tile) := by
  cases history with
  | finite placements run =>
    change Fin placements.length at o
    change placements[o.val]?.map (fun pl => (pl.position,pl.tile)) =
      some ((placements.get o).position,(placements.get o).tile)
    rw [List.getElem?_eq_getElem o.isLt,List.get_eq_getElem]
    rfl
  | omega source trace finish_eq => rfl

/-- The whole physical node of every nonseed occurrence is present in the
exact final assembly. Omega occurrences use their actual finite prefix and
immutability into the union, with no stabilization premise. -/
theorem nodeAtFinal (history : SourceHistory code hcode hseed finish)
    (o : history.NonseedOccurrence) :
    finish.1 (history.placement o).position = some (history.placement o).tile := by
  cases history with
  | finite placements run =>
    exact run.final_value_of_mem _ (List.get_mem placements o)
  | omega source trace finish_eq =>
    change Nat at o
    have hmem : trace.placement o ∈ trace.prefixPlacements (o+1) := by
      unfold System.OmegaCausalProjection.OmegaPlacementTrace.prefixPlacements
      exact List.mem_ofFn.mpr ⟨⟨o,Nat.lt_succ_self o⟩,rfl⟩
    have hstage := (trace.prefixRun (o+1)).final_value_of_mem
      (simulator code hcode hseed) hmem
    have hlimit : (source.limitState (simulator code hcode hseed)).1
        (trace.placement o).position = some (trace.placement o).tile := by
      simpa only [System.OmegaSequence.limitState_val] using
        source.stage_le_limitRaw (simulator code hcode hseed) (o+1) _ _ hstage
    change finish.1 (trace.placement o).position = some (trace.placement o).tile
    rw [← finish_eq]
    exact hlimit

/-- The actual finite chronological prefix strictly before this birth.
For an omega history this is its fixed placement trace, not a separately
chosen production of a smaller assembly. M3 §1, clauses 1 and 4. -/
def placementsBefore (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) : List (simulator code hcode hseed).Placement :=
  match history with
  | .finite placements _ => placements.take child.val
  | .omega _ trace _ => trace.prefixPlacements child

/-- A finite past is a replay of precisely the earlier occurrences of the
chosen history. Its state is unique even when enabledness has many proofs. -/
structure FinitePast (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) where
  state : (simulator code hcode hseed).State
  run : (simulator code hcode hseed).PlacementRun
    (simulator code hcode hseed).seedState (history.placementsBefore child) state

/-- Every birth, also in an omega production, has its actual finite past. -/
theorem finitePast_nonempty (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) : Nonempty (history.FinitePast child) := by
  cases history with
  | finite placements run =>
    change Fin placements.length at child
    obtain ⟨state,leading,trailing⟩ := run.splitAt (simulator code hcode hseed)
      child.val (Nat.le_of_lt child.isLt)
    exact ⟨⟨state,leading⟩⟩
  | omega source trace finish_eq =>
    change Nat at child
    exact ⟨⟨source.state child,trace.prefixRun child⟩⟩

/-- The source module's scalar reference is interpreted by this one
history's actual seed and birth lookup. No source ownership is asserted. -/
def Binds (history : SourceHistory code hcode hseed finish)
    (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef) (position : Position 3)
    (tile : TileType 3 (GluePort String)) : Prop :=
  Tile.Construction.Passes.Out.OutgoingSource.HistoryBinding (simulator code hcode hseed).seed
    history.lookup ref position tile

/-- Initial atoms precede every noninitial birth; other references must
name a strictly smaller rank of this same history. Extension certificates
transport ranks by their occurrence embedding, rather than freezing them. -/
def Earlier (history : SourceHistory code hcode hseed finish)
    (ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef)
        (child : history.NonseedOccurrence) : Prop :=
  match ref with
  | .seed _ => True
  | .birth rank => rank < history.rank child

/-- A reference to a genuinely earlier full physical atom. The reference
does not carry a presumed semantic owner or a represented-parent premise. -/
structure EarlierAtom (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) where
  ref : Tile.Construction.Passes.Out.OutgoingSource.EntryRef
  position : Position 3
  tile : TileType 3 (GluePort String)
  bound : history.Binds ref position tile
  earlier : history.Earlier ref child

/-- The chosen physical parent is an actual earlier atom and a positive
bond at the child's declared incoming face. A semantic cross-owner Commit
is deliberately not a field of this raw physical relation. M3 §1 clause 1. -/
structure PositiveParent (history : SourceHistory code hcode hseed finish)
    (child : history.NonseedOccurrence) where
  atom : history.EarlierAtom child
  direction : Direction 3
  adjacent : Position.translate direction.step (history.placement child).position = atom.position
  positive : 0 < bondStrength (simulator code hcode hseed).glue.interactionLaw
    (history.placement child).tile atom.tile direction

/-- Rescheduling retains actual occurrence nodes. It need not preserve
comparisons between unrelated absolute birth ranks. The separate lineage
extension relation preserves each required parent/material dependency.
Initial references stay at their literal sites. M3 §§4.3 and 5. -/
structure Embedding {other : (simulator code hcode hseed).State}
    (history : SourceHistory code hcode hseed finish)
    (nextHistory : SourceHistory code hcode hseed other) where
  rankMap : Nat → Nat
  lookup_preserved : ∀ n position tile, history.lookup n = some (position,tile) →
    nextHistory.lookup (rankMap n) = some (position,tile)

end SourceHistory

end

end Tile.Construction.Tower.History



end

-- source: Tile.Construction.Tower.PredSeams
section

set_option autoImplicit false

namespace Tile.Construction.Tower.PredSeams

open Tile.ATAM Tile.Geometry Tile.Simulation

open Tile.Construction.Tower.History

open Tile.Construction.Passes.Out.OutgoingSource

open Tile.Checker.TreeStock (pos)

noncomputable section

variable {code : CanonicalTargetCode 2} {hcode : code.Valid} {hseed : code.seed.length = 1}

/-- A handoff into odd Q6 is TDN pass 11's route; its target frame is the `(0,17,-7)` shift. -/
theorem handoff_q6_frame {piece : SourcePiece} {frame : NativeFrame} {word : WordVersion}
    {parity : Bool} {frame' : NativeFrame}
    (h : piece.handoff frame = some (.q6 word parity frame')) :
    ∃ (w : WordVersion) (pass : Fin 12) (p : Bool),
      piece = .tdnRoute w pass p ∧ frame' = frame.shift (pos 0 17 (-7)) := by
  cases piece with
  | tdnRoute w pass p =>
      refine ⟨w, pass, p, rfl, ?_⟩
      simp only [SourcePiece.handoff] at h
      split at h
      · simp at h
      · simp only [Option.some.injEq, HandoffTarget.q6.injEq] at h
        exact h.2.2.symm
  | travelRoute w p mode key live =>
      simp only [SourcePiece.handoff, Tile.Construction.Passes.Out.OutgoingSource.travelReceiver]
          at h
      split at h <;> simp at h
  | delayNew run deposit =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | tdmRoute w pass mode p =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | copy w p pass mode =>
      simp only [SourcePiece.handoff] at h
      split at h <;> simp at h
  | _ => simp [SourcePiece.handoff] at h

end

end Tile.Construction.Tower.PredSeams



end


