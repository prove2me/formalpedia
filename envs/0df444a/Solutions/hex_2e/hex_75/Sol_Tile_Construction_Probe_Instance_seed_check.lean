-- Prove2me | solution 1 for Tile.Construction.Probe.Instance.seed_check
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-11-25T09:22:12.451603+00:00
-- url     : https://prove2.me/submissions/551557fd-411f-45f7-9b00-1d7be25ed7f6

import Definitions.hex_b7.hex_da.Def_Tile_Construction_Seed_TreeKeyed
import Definitions.hex_28.hex_dd.Def_Tile_Construction_Probe_InstanceEarly

set_option autoImplicit false
set_option relaxedAutoImplicit false

-- source: Tile.Checker.FiniteSeedCertificate
section

namespace Tile

namespace Checker

namespace FiniteSeed

open Tile.ATAM

variable {d : ℕ} {Label : Type*} [DecidableEq Label]

namespace Manifest

omit [DecidableEq Label] in
/-- A member of a coordinate-injective manifest is materialized at its named
position with its exact tile value. -/
theorem raw_apply_of_mem_of_position_nodup
    {manifest : Manifest d Label} {cell : SeedCell d Label}
    (hcell : cell ∈ manifest)
    (hnodup : (manifest.map SeedCell.position).Nodup) :
    manifest.raw cell.position = some cell.tile := by
  induction manifest with
  | nil => simp at hcell
  | cons head tail ih =>
      simp only [List.mem_cons] at hcell
      simp only [List.map_cons, List.nodup_cons] at hnodup
      rw [raw]
      rcases hcell with rfl | htail
      · exact Configuration.place_same _ _ _
      · have hne : cell.position ≠ head.position := by
          intro equality
          apply hnodup.1
          rw [← equality]
          exact List.mem_map_of_mem htail
        rw [Configuration.place_of_ne _ _ hne]
        exact ih htail hnodup.2

end Manifest

end FiniteSeed

end Checker

end Tile



end

-- source: Tile.Construction.Prefix.ReaderInstance
section

set_option autoImplicit false

set_option Elab.async false

namespace Tile.Construction.Prefix.ReaderInstance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader

open Tile.Construction.Prefix.ReaderWord (qrun)

theorem manifestOf_positions (L : List (Position 3 × Nat)) :
    (manifestOf L).map SeedCell.position = L.map Prod.fst := by
  simp [manifestOf, Function.comp_def]

theorem tileOf_mem (i : Nat) (h : i < stock.count) : tileOf i ∈ tileSet :=
  (Tile.Checker.TreeStock.Stock.mem_tileSet_iff (s := stock) (N := labelCount) _).2 ⟨i, h, rfl⟩

/-- A seed with distinct positions, stock rows and a checked bonded spanning
tree passes the whole seed certificate. -/
theorem seedCheck_of (L : List (Position 3 × Nat)) (parents : List (ParentStep 3))
    (hnodup : (L.map Prod.fst).Nodup)
    (hrows : L.all (fun e => decide (e.2 < stock.count)) = true)
    (htree : treeOKB (physics labelCount).interactionLaw (manifestOf L) (treeOf L parents) = true) :
    seedGraphCheckB (physics labelCount) tileSet (manifestOf L) (treeOf L parents) = true := by
  have hpos : ((manifestOf L).map SeedCell.position).Nodup := by
    rw [manifestOf_positions]
    exact hnodup
  have hvc : Manifest.valueConsistentB (manifestOf L) = true := by
    rw [Manifest.valueConsistentB_eq_true_iff]
    intro first hfirst second hsecond heq
    rw [List.inj_on_of_nodup_map hpos hfirst hsecond heq]
  have htiles : Manifest.tilesInB tileSet (manifestOf L) = true := by
    rw [Manifest.tilesInB_eq_true_iff]
    intro cell hcell
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hcell
    have h := List.all_eq_true.mp hrows e he
    exact tileOf_mem _ (by simpa using h)
  simp only [seedGraphCheckB, Bool.and_eq_true]
  exact ⟨⟨hvc, htiles⟩, htree⟩

theorem raw_value (L : List (Position 3 × Nat)) (hnodup : (L.map Prod.fst).Nodup)
    (e : Position 3 × Nat) (he : e ∈ L) :
    Manifest.raw (manifestOf L) e.1 = some (tileOf e.2) := by
  have hpos : ((manifestOf L).map SeedCell.position).Nodup := by
    rw [manifestOf_positions]
    exact hnodup
  have hm : (⟨e.1, tileOf e.2⟩ : SeedCell 3 Label) ∈ manifestOf L :=
    List.mem_map.mpr ⟨e, he, rfl⟩
  exact Manifest.raw_apply_of_mem_of_position_nodup hm hpos

theorem cellKey_inj {p q : Position 3} (h : cellKey p = cellKey q) : p = q := by
  simp only [cellKey, Prod.mk.injEq] at h
  obtain ⟨h0, h1, h2⟩ := h
  funext a
  fin_cases a
  · exact h0
  · exact h1
  · exact h2

end Tile.Construction.Prefix.ReaderInstance



end

-- source: Tile.Construction.Seed.TreeKeyed
section

set_option autoImplicit false

namespace Tile.Construction.Seed.TreeKeyed

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed

open Tile.Checker.TreeStock

open Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.PrefixReader

open Tile.Construction.Prefix.ReaderInstance (manifestOf treeOf raw_value cellKey_inj manifestOf_positions)

theorem lookupKey_mem {k : ℤ × ℤ × ℤ} :
    ∀ {done : List ((ℤ × ℤ × ℤ) × Nat)} {r : Nat}, lookupKey k done = some r → (k, r) ∈ done
  | [], _, h => by simp [lookupKey] at h
  | e :: es, r, h => by
      unfold lookupKey at h
      split_ifs at h with he
      · cases h
        rw [← he]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (lookupKey_mem h)

/-- **Soundness of the keyed walk**: it is the walk of `treeOKB`, whenever the
walked triples name seen cells with their tiles and every remaining cell carries
its tile. -/
theorem walkKeyB_sound (law : Model.InteractionLaw (GluePort Label))
    (raw : RawAssembly 3 (GluePort Label)) :
    ∀ (rest : List (Position 3 × Nat)) (parents : List (ParentStep 3))
      (done : List ((ℤ × ℤ × ℤ) × Nat)) (seen : Finset (Position 3)),
      (∀ e ∈ done, ∃ q ∈ seen, cellKey q = e.1 ∧ raw q = some (tileOf e.2)) →
      (∀ c ∈ rest, raw c.1 = some (tileOf c.2)) →
      walkKeyB law done rest parents = true →
      walkOKB law raw seen (rest.map Prod.fst) parents = true
  | [], [], _, _, _, _, _ => rfl
  | [], _ :: _, _, _, _, _, h => by simp [walkKeyB] at h
  | _ :: _, [], _, _, _, _, h => by simp [walkKeyB] at h
  | c :: cs, s :: ss, done, seen, hd, hr, h => by
      simp only [walkKeyB, Bool.and_eq_true] at h
      obtain ⟨h1, h2⟩ := h
      cases hl : lookupKey (cellKey s.parent) done with
      | none =>
          rw [hl] at h1
          exact absurd h1 Bool.false_ne_true
      | some rp =>
          rw [hl] at h1
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
          obtain ⟨hpos, hbond⟩ := h1
          obtain ⟨q, hq, hqk, hqraw⟩ := hd _ (lookupKey_mem hl)
          have hqp : q = s.parent := cellKey_inj hqk
          subst hqp
          have hc := hr c List.mem_cons_self
          show (parentStepOKB law raw seen c.1 s &&
            walkOKB law raw (insert c.1 seen) (cs.map Prod.fst) ss) = true
          rw [Bool.and_eq_true]
          refine ⟨(parentStepOKB_eq_true_iff law raw seen c.1 s).mpr
            ⟨_, _, hqraw, hc, ⟨hq, cellKey_inj hpos⟩, hbond⟩, ?_⟩
          refine walkKeyB_sound law raw cs ss _ _ ?_
            (fun c' hc' => hr c' (List.mem_cons_of_mem _ hc')) h2
          intro e he
          rcases List.mem_cons.mp he with rfl | he
          · exact ⟨c.1, Finset.mem_insert_self _ _, rfl, hc⟩
          · obtain ⟨q, hq, h1, h2⟩ := hd e he
            exact ⟨q, Finset.mem_insert_of_mem hq, h1, h2⟩

/-- **The spanning-tree check from the keyed walk.** -/
theorem treeOKB_keyed (L : List (Position 3 × Nat)) (parents : List (ParentStep 3))
    (hne : L ≠ []) (hnodup : (L.map Prod.fst).Nodup)
    (hwalk : walkKeyB (physics labelCount).interactionLaw
      ((L.take 1).map fun e => (cellKey e.1, e.2)) L.tail parents = true) :
    treeOKB (physics labelCount).interactionLaw (manifestOf L) (treeOf L parents) = true := by
  obtain ⟨r, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
  have hraw : ∀ c ∈ r :: rest, Manifest.raw (manifestOf (r :: rest)) c.1 = some (tileOf c.2) :=
    fun c hc => raw_value _ hnodup c hc
  unfold treeOKB
  show (decide ((r :: rest).map Prod.fst).Nodup &&
      decide (((r :: rest).map Prod.fst).toFinset = (manifestOf (r :: rest)).supportFinset) &&
      decide (Manifest.raw (manifestOf (r :: rest)) r.1 ≠ none) &&
      walkOKB (physics labelCount).interactionLaw (Manifest.raw (manifestOf (r :: rest))) {r.1}
        (rest.map Prod.fst) parents) = true
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨hnodup, ?_⟩, ?_⟩, ?_⟩
  · rw [Manifest.supportFinset, manifestOf_positions]
  · rw [hraw r List.mem_cons_self]
    exact Option.some_ne_none _
  · refine walkKeyB_sound _ _ rest parents _ _ ?_ (fun c hc => hraw c (List.mem_cons_of_mem _ hc))
      hwalk
    intro e he
    simp only [List.take_succ_cons, List.take_zero, List.map_cons, List.map_nil,
      List.mem_singleton] at he
    subst he
    exact ⟨r.1, Finset.mem_singleton_self _, rfl, hraw r List.mem_cons_self⟩

theorem mem_bget {k : Key} : ∀ {B : List (ℤ × List Key)} {i : ℤ},
    k ∈ bget B i → ∃ b ∈ B, b.1 = i ∧ k ∈ b.2
  | [], _, h => by simp [bget] at h
  | b :: bs, i, h => by
      unfold bget at h
      split_ifs at h with hb
      · exact ⟨b, List.mem_cons_self, hb, h⟩
      · obtain ⟨b', hb', h1, h2⟩ := mem_bget h
        exact ⟨b', List.mem_cons_of_mem _ hb', h1, h2⟩

/-- A list is duplicate-free when each of its blocks is. -/
theorem nodup_of_blocks {α β : Type} [DecidableEq α] [DecidableEq β] (f : α → β) (L : List α)
    (h : ∀ a ∈ L, (L.filter (fun x => decide (f x = f a))).Nodup) : L.Nodup := by
  rw [List.nodup_iff_count_le_one]
  intro a
  by_cases ha : a ∈ L
  · have h1 := List.nodup_iff_count_le_one.mp (h a ha) a
    rwa [List.count_filter (by simp)] at h1
  · rw [List.count_eq_zero.mpr ha]
    omega

/-- **The keys of a checked index are distinct.** -/
theorem keys_nodup {B : List (ℤ × List Key)} {keys : List Key} (h : indexCheckB B keys = true) :
    keys.Nodup := by
  have h' := h
  simp only [indexCheckB, Bool.and_eq_true, List.all_eq_true] at h'
  refine nodup_of_blocks bucketOf keys fun k hk => ?_
  obtain ⟨b, hb, hbk, -⟩ := mem_bget (of_decide_eq_true (h'.1 k hk))
  have h2 := (h'.2 b hb).1
  rw [decide_eq_true_eq, hbk] at h2
  exact h2

theorem nodup_of_keys {L : List (Position 3 × Nat)} {keys : List Key}
    (hk : L.map (fun c => cellKey c.1) = keys) (hn : keys.Nodup) : (L.map Prod.fst).Nodup := by
  refine List.Nodup.of_map cellKey ?_
  rw [List.map_map]
  rw [← hk] at hn
  exact hn

end Tile.Construction.Seed.TreeKeyed



end

-- source: Tile.Construction.Probe.Instance
section

set_option autoImplicit false

namespace Tile.Construction.Probe.Instance

open Tile.ATAM Tile.Geometry Tile.Checker.FiniteSingletonTrace Tile.Checker.FiniteSeed

open Tile.Checker.TreeStock

open Tile.Construction.Passes.Driver Tile.Construction.Prefix.Q6serGen

open Tile.Construction.Prefix.PrefixReader (tileOf)

open Tile.Construction.Probe.Word

open Tile.Construction.Prefix.ReaderInstance (manifestOf treeOf seedCheck_of cellKey_inj)

open Tile.Construction.Seed.TreeKeyed

theorem probeKeys_eq : probeSeedCells.map (fun c => cellKey c.1) = probeSeedKeys := by
  decide +kernel

theorem probeIndex_check : indexCheckB probeSeedIndex probeSeedKeys = true := by
  decide +kernel

theorem seed_gate : (probeSeedGate, gateRow) ∈ probeSeedCells := by
  have h : probeSeedCells.head? = some (probeSeedGate, gateRow) := rfl
  exact List.mem_of_mem_head? h

theorem seed_nodup : (probeSeedCells.map Prod.fst).Nodup :=
  nodup_of_keys probeKeys_eq (keys_nodup probeIndex_check)

theorem seed_rows : probeSeedCells.all (fun e => decide (e.2 < stock.count)) = true := by
  decide +kernel

/-- The spanning tree of the seed, checked on coordinate triples. -/
theorem seed_walk : walkKeyB (physics labelCount).interactionLaw
    ((probeSeedCells.take 1).map fun e => (cellKey e.1, e.2)) probeSeedCells.tail
    probeSeedParents = true := by
  decide +kernel

/-- The seed certificate: stock rows, distinct cells, a bonded spanning tree. -/
theorem seed_check_proof :
    seedGraphCheckB (physics labelCount) tileSet (manifestOf probeSeedCells)
      (treeOf probeSeedCells probeSeedParents) = true :=
  seedCheck_of _ _ seed_nodup seed_rows
    (treeOKB_keyed _ _ (List.ne_nil_of_mem seed_gate) seed_nodup seed_walk)

end Tile.Construction.Probe.Instance



end

section
open Tile in
open Tile.Construction in
open Tile.Construction.Probe in
open Tile.Construction.Probe.Instance in
open Tile.ATAM in
open Tile.Geometry in
open Tile.Checker.FiniteSingletonTrace in
open Tile.Checker.FiniteSeed in
open Tile.Checker.TreeStock in
open Tile.Construction.Passes.Driver in
open Tile.Construction.Prefix.Q6serGen in
open Tile.Construction.Prefix.PrefixReader (tileOf) in
open Tile.Construction.Probe.Word in
open Tile.Construction.Prefix.ReaderInstance (manifestOf treeOf) in
theorem solution :
    seedGraphCheckB (physics labelCount) tileSet (manifestOf probeSeedCells)
      (treeOf probeSeedCells probeSeedParents) = true :=
  @Tile.Construction.Probe.Instance.seed_check_proof
end
