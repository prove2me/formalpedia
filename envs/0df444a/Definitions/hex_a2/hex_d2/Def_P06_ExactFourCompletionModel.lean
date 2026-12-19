-- Prove2me | Definitions.hex_a2.hex_d2.Def_P06_ExactFourCompletionModel
-- name    : P06_ExactFourCompletionModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T15:03:37.519125+00:00
-- url     : https://prove2.me/theorems/a2d2289c-f2f7-5f02-afa6-9b0584731499
-- title:
--   Exact-four completion with indexed old occurrences
-- statement:
--   A namespaced profile-indexed IndexedOldStub type, proved bijection from flattened deficit positions to (old variable, local occurrence index), pair/singleton mixed clause encodings with fresh labels in Fin F, F>0-guarded completion data, the concrete formulas, and every proposition name referenced by the formal statement. Imports the public cyclic residual model P06_CyclicResidualPadding; occurrence-owner helper proofs are local and do not import a theorem module. Solution contains proofs only.
-- source:
--   P06-12:20261217T225851Z:01

import Definitions.hex_8d.hex_aa.Def_P06_CyclicResidualPadding
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

namespace P06ExactFourCompletion

abbrev IndexedOldStub (profile : List Nat) :=
  Σ v : Fin profile.length, Fin (profile.get v)

structure OldStubPositionWitness (profile : List Nat) (p : Nat) where
  indexed : IndexedOldStub profile
  block : OldStubBlock
  blockMem : block ∈ oldStubBlocks profile
  ownerEq : block.varId = indexed.1.val
  indexedOwner : indexed.1.val = oldStubOwner profile p
  sizeEq : profile.get indexed.1 = block.size
  positionEq : p = block.start + indexed.2.val

theorem old_stub_blocks_profile_from (profile : List Nat)
    (start varId : Nat) :
    (oldStubBlocksFrom profile start varId).map
      (fun b => (b.varId, b.size)) =
      (profile.zipIdx varId).map (fun (d, i) => (i, d)) := by
  induction profile generalizing start varId with
  | nil => rfl
  | cons d ds ih =>
      simp only [oldStubBlocksFrom, List.map_cons, List.zipIdx_cons, List.map_cons]
      congr 1
      exact ih (start + d) (varId + 1)
private theorem list_find?_some_of_exists {α : Type} (l : List α) (pred : α → Bool)
    (hex : ∃ a, a ∈ l ∧ pred a = true) :
    ∃ a, l.find? pred = some a ∧ pred a = true := by
  induction l with
  | nil => simp at hex
  | cons x xs ih =>
      cases hpx : pred x with
      | true => exact ⟨x, by simp [List.find?, hpx], hpx⟩
      | false =>
          have htail : ∃ a, a ∈ xs ∧ pred a = true := by
            rcases hex with ⟨a, ha, hp⟩
            simp only [List.mem_cons] at ha
            rcases ha with hax | ha
            · subst a
              simp [hpx] at hp
            · exact ⟨a, ha, hp⟩
          obtain ⟨a, hfind, hpa⟩ := ih htail
          exact ⟨a, by simp [List.find?, hpx, hfind], hpa⟩

private theorem local_old_stub_blocks_cover_interval (deficits : List Nat)
    (start varId p : Nat) (hStart : start ≤ p)
    (hEnd : p < start + deficits.sum) :
    ∃ b, b ∈ oldStubBlocksFrom deficits start varId ∧
      ∃ k, k < b.size ∧ p = b.start + k := by
  induction deficits generalizing start varId p with
  | nil =>
      simp at hEnd
      omega
  | cons d ds ih =>
      simp only [List.sum_cons] at hEnd
      by_cases hHead : p < start + d
      · refine ⟨⟨varId, start, d⟩, ?_, p - start, ?_, ?_⟩
        · simp [oldStubBlocksFrom]
        · change p - start < d
          exact (Nat.sub_lt_iff_lt_add hStart).2 (by omega)
        · calc
            p = (p - start) + start := (Nat.sub_add_cancel hStart).symm
            _ = start + (p - start) := Nat.add_comm _ _
      · have hTailStart : start + d ≤ p := by omega
        have hTailEnd : p < (start + d) + ds.sum := by omega
        obtain ⟨b, hb, k, hk, hpos⟩ :=
          ih (start + d) (varId + 1) p hTailStart hTailEnd
        refine ⟨b, ?_, k, hk, hpos⟩
        simp [oldStubBlocksFrom, hb]

private theorem local_stub_block_membership (b : OldStubBlock) (v p : Nat) :
    (v, p) ∈ stubsOfBlock b ↔
      v = b.varId ∧ ∃ k, k < b.size ∧ p = b.start + k := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨k, hk, heq⟩
    have hk' : k < b.size := List.mem_range.mp hk
    simp only [Prod.mk.injEq] at heq
    exact ⟨heq.1.symm, k, hk', heq.2.symm⟩
  · rintro ⟨rfl, k, hk, rfl⟩
    apply List.mem_map.mpr
    exact ⟨k, List.mem_range.mpr hk, rfl⟩

private theorem local_old_block_varId_ge (deficits : List Nat) (start varId : Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocksFrom deficits start varId) :
    varId ≤ b.varId := by
  induction deficits generalizing start varId b with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hmem : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      rcases hmem with hhead | htail
      · subst b
        exact Nat.le_refl _
      · have h := ih (start + d) (varId + 1) b htail
        omega

private theorem local_old_block_varId_unique (deficits : List Nat) (start varId : Nat)
    (b c : OldStubBlock)
    (hb : b ∈ oldStubBlocksFrom deficits start varId)
    (hc : c ∈ oldStubBlocksFrom deficits start varId)
    (hvar : b.varId = c.varId) : b = c := by
  induction deficits generalizing start varId b c with
  | nil => simp [oldStubBlocksFrom] at hb
  | cons d ds ih =>
      have hbCases : b = ⟨varId, start, d⟩ ∨
          b ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hb
      have hcCases : c = ⟨varId, start, d⟩ ∨
          c ∈ oldStubBlocksFrom ds (start + d) (varId + 1) := by
        simpa [oldStubBlocksFrom] using hc
      rcases hbCases with hbHead | hbTail
      · rcases hcCases with hcHead | hcTail
        · rw [hbHead, hcHead]
        · subst b
          have hge := local_old_block_varId_ge ds (start + d) (varId + 1) c hcTail
          have hvar' : varId = c.varId := by simpa using hvar
          omega
      · rcases hcCases with hcHead | hcTail
        · subst c
          have hge := local_old_block_varId_ge ds (start + d) (varId + 1) b hbTail
          have hvar' : b.varId = varId := by simpa using hvar
          omega
        · exact ih (start + d) (varId + 1) b c hbTail hcTail hvar

theorem old_stub_block_size_eq_indexed_deficit (profile : List Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocks profile) :
    ∃ h : b.varId < profile.length, profile[b.varId] = b.size := by
  have hprofile := old_stub_blocks_profile_from profile 0 0
  have hmem : (b.varId, b.size) ∈
      (profile.zipIdx 0).map (fun (d, i) => (i, d)) := by
    rw [← hprofile]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  rcases List.mem_map.mp hmem with ⟨⟨d, i⟩, hzip, heq⟩
  have hindex := List.mem_zipIdx hzip
  have hpair : i = b.varId ∧ d = b.size := by simpa using heq
  rcases hpair with ⟨hi, hd⟩
  subst i
  subst d
  have hlt : b.varId < profile.length := by omega
  have hget : profile[b.varId] = b.size := by
    simpa using hindex.2.2.symm
  exact ⟨hlt, hget⟩

private theorem local_old_stub_owner_mem (deficits : List Nat) (p : Nat)
    (hp : p < deficits.sum) :
    (oldStubOwner deficits p, p) ∈ oldStubsByBlock deficits := by
  obtain ⟨b, hb, k, hk, hpos⟩ :=
    local_old_stub_blocks_cover_interval deficits 0 0 p (by omega) (by simpa using hp)
  have hbStart : b.start ≤ p := by omega
  have hbEnd : p < b.start + b.size := by omega
  let pred : OldStubBlock → Bool := fun c =>
    decide (c.start ≤ p ∧ p < c.start + c.size)
  obtain ⟨c, hfind, hc⟩ := list_find?_some_of_exists
    (oldStubBlocks deficits) pred ⟨b, hb, by simp [pred, hbStart, hbEnd]⟩
  have howner : oldStubOwner deficits p = c.varId := by
    change (((oldStubBlocks deficits).find? pred).getD ⟨0, 0, 0⟩).varId = c.varId
    rw [hfind]
    rfl
  have hce : c.start ≤ p ∧ p < c.start + c.size := of_decide_eq_true hc
  have hk' : p - c.start < c.size := by omega
  have hpos' : p = c.start + (p - c.start) := by omega
  rw [howner]
  apply List.mem_flatMap.mpr
  refine ⟨c, ?_, ?_⟩
  · exact List.mem_of_find?_eq_some hfind
  · exact (local_stub_block_membership c c.varId p).2
      ⟨rfl, p - c.start, hk', hpos'⟩
theorem old_stub_position_witness_exists (profile : List Nat) (p : Nat)
    (hp : p < profile.sum) :
    ∃ x : IndexedOldStub profile × OldStubBlock,
      x.2 ∈ oldStubBlocks profile ∧
      x.2.varId = x.1.1.val ∧
      x.1.1.val = oldStubOwner profile p ∧
      profile.get x.1.1 = x.2.size ∧
      p = x.2.start + x.1.2.val := by
  rcases List.mem_flatMap.mp (local_old_stub_owner_mem profile p hp) with ⟨b, hb, hstub⟩
  rcases (local_stub_block_membership b (oldStubOwner profile p) p).1 hstub with
    ⟨hvar, k, hk, hpos⟩
  obtain ⟨hbvar, hsize⟩ := old_stub_block_size_eq_indexed_deficit profile b hb
  let v : Fin profile.length := ⟨b.varId, hbvar⟩
  have hvOwner : v.val = oldStubOwner profile p := hvar.symm
  have hsize' : profile.get v = b.size := by simpa [v] using hsize
  have hk' : k < profile.get v := by rw [hsize']; exact hk
  let stub : IndexedOldStub profile := ⟨v, ⟨k, hk'⟩⟩
  exact ⟨(stub, b), hb, rfl, by simpa [stub] using hvOwner,
    hsize', by simpa [stub] using hpos⟩

noncomputable def oldStubPositionWitness (profile : List Nat) (p : Nat)
    (hp : p < profile.sum) : OldStubPositionWitness profile p := by
  classical
  let x := Classical.choose (old_stub_position_witness_exists profile p hp)
  have hx := Classical.choose_spec (old_stub_position_witness_exists profile p hp)
  exact ⟨x.1, x.2, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

noncomputable def indexedOldStubAt (profile : List Nat) (p : Fin profile.sum) :
    IndexedOldStub profile :=
  (oldStubPositionWitness profile p.val p.isLt).indexed

theorem indexedOldStubAt_owner (profile : List Nat) (p : Fin profile.sum) :
    (indexedOldStubAt profile p).1.val = oldStubOwner profile p.val := by
  exact (oldStubPositionWitness profile p.val p.isLt).indexedOwner


theorem indexedOldStubAt_injective (profile : List Nat) :
    Function.Injective (indexedOldStubAt profile) := by
  intro p q heq
  have hOwner := congrArg (fun s : IndexedOldStub profile => s.1.val) heq
  have hLocal := congrArg (fun s : IndexedOldStub profile => s.2.val) heq
  let wp := oldStubPositionWitness profile p.val p.isLt
  let wq := oldStubPositionWitness profile q.val q.isLt
  have hblockVar : wp.block.varId = wq.block.varId := by
    calc
      wp.block.varId = wp.indexed.1.val := wp.ownerEq
      _ = wq.indexed.1.val := hOwner
      _ = wq.block.varId := wq.ownerEq.symm
  have hblocks : wp.block = wq.block :=
    local_old_block_varId_unique profile 0 0 wp.block wq.block wp.blockMem wq.blockMem hblockVar
  have hlocalEq : wp.indexed.2.val = wq.indexed.2.val := by
    change wp.indexed.2.val = wq.indexed.2.val at hLocal
    exact hLocal
  apply Fin.ext
  calc
    p.val = wp.block.start + wp.indexed.2.val := wp.positionEq
    _ = wq.block.start + wq.indexed.2.val := by rw [hblocks, hlocalEq]
    _ = q.val := wq.positionEq.symm

theorem indexedOldStubAt_card (profile : List Nat) :
    Fintype.card (IndexedOldStub profile) = profile.sum := by
  classical
  simp [IndexedOldStub]

theorem indexedOldStubAt_bijective (profile : List Nat) :
    Function.Bijective (indexedOldStubAt profile) := by
  classical
  apply (Fintype.bijective_iff_injective_and_card (indexedOldStubAt profile)).mpr
  exact     ⟨indexedOldStubAt_injective profile,
    by simp [indexedOldStubAt_card]⟩

def forgetIndexedStubLiteral {profile : List Nat} {F : Nat} :
    Sum (IndexedOldStub profile) (Fin F) → Sum Nat Nat
  | .inl stub => .inl stub.1.val
  | .inr fresh => .inr fresh.val

def forgetIndexedClause {profile : List Nat} {F : Nat} :
    List (Sum (IndexedOldStub profile) (Fin F)) → List (Sum Nat Nat) :=
  List.map forgetIndexedStubLiteral

abbrev PositionPair (profile : List Nat) := Fin profile.sum × Fin profile.sum

noncomputable def indexedMixedPairFamily (profile : List Nat) (F : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile)) :
    List (List (Sum (IndexedOldStub profile) (Fin F))) :=
  (pairs.zipIdx).map (fun (pair, i) =>
    [Sum.inl (indexedOldStubAt profile pair.1),
     Sum.inl (indexedOldStubAt profile pair.2),
     Sum.inr ⟨i % F, Nat.mod_lt i hF⟩])

noncomputable def indexedMixedSingletonFamily (profile : List Nat) (F P : Nat)
    (hF : 0 < F) (singletons : List (Fin profile.sum)) :
    List (List (Sum (IndexedOldStub profile) (Fin F))) :=
  (singletons.zipIdx).map (fun (p, j) =>
    [Sum.inl (indexedOldStubAt profile p),
     Sum.inr ⟨(P + 2 * j) % F, Nat.mod_lt _ hF⟩,
     Sum.inr ⟨(P + 2 * j + 1) % F, Nat.mod_lt _ hF⟩])

noncomputable def indexedMixedFamily (profile : List Nat) (F P : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile))
    (singletons : List (Fin profile.sum)) :
    List (List (Sum (IndexedOldStub profile) (Fin F))) :=
  indexedMixedPairFamily profile F hF pairs ++
    indexedMixedSingletonFamily profile F P hF singletons

def forgetIndexedFamily {profile : List Nat} {F : Nat} :
    List (List (Sum (IndexedOldStub profile) (Fin F))) → List (List (Sum Nat Nat)) :=
  List.map forgetIndexedClause

noncomputable def positionalMixedPairFamily (profile : List Nat) (F : Nat)
    (pairs : List (PositionPair profile)) : List (List (Sum Nat Nat)) :=
  (pairs.zipIdx).map (fun (pair, i) =>
    [Sum.inl (oldStubOwner profile pair.1.val),
     Sum.inl (oldStubOwner profile pair.2.val),
     Sum.inr (i % F)])

noncomputable def positionalMixedSingletonFamily (profile : List Nat) (F P : Nat)
    (singletons : List (Fin profile.sum)) : List (List (Sum Nat Nat)) :=
  (singletons.zipIdx).map (fun (p, j) =>
    [Sum.inl (oldStubOwner profile p.val),
     Sum.inr ((P + 2 * j) % F),
     Sum.inr ((P + 2 * j + 1) % F)])

noncomputable def positionalMixedFamily (profile : List Nat) (F P : Nat)
    (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum)) :
    List (List (Sum Nat Nat)) :=
  positionalMixedPairFamily profile F pairs ++
    positionalMixedSingletonFamily profile F P singletons

theorem indexedMixedFamily_forget (profile : List Nat) (F P : Nat)
    (hF : 0 < F) (pairs : List (PositionPair profile))
    (singletons : List (Fin profile.sum)) :
    forgetIndexedFamily (indexedMixedFamily profile F P hF pairs singletons) =
      positionalMixedFamily profile F P pairs singletons := by
  unfold forgetIndexedFamily indexedMixedFamily indexedMixedPairFamily
    indexedMixedSingletonFamily positionalMixedFamily positionalMixedPairFamily
  rw [List.map_append, List.map_map, List.map_map]
  congr 1
  · apply List.map_congr_left
    intro x hx
    rcases x with ⟨pair, i⟩
    simp [forgetIndexedClause, forgetIndexedStubLiteral, indexedOldStubAt_owner]
  · apply List.map_congr_left
    intro x hx
    rcases x with ⟨p, j⟩
    simp [forgetIndexedClause, forgetIndexedStubLiteral, indexedOldStubAt_owner]

/-- Build the mixed-slot family and attach its residual all-fresh buckets.
The positive-F hypothesis prevents constructing labels with modulo zero. -/
noncomputable def completeFormula (profile : List Nat) (F P H L : Nat) (hF : 0 < F)
    (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum)) :
    List (List (Sum Nat Nat)) :=
  forgetIndexedFamily (indexedMixedFamily profile F P hF pairs singletons) ++
    residualFreshOnlyClauseFamily F H L

def usedOldStubPositions {profile : List Nat}
    (pairs : List (PositionPair profile)) (singletons : List (Fin profile.sum)) : List Nat :=
  pairs.flatMap (fun pair => [pair.1.val, pair.2.val]) ++ singletons.map Fin.val

def zeroFreshCompletion (_profile : List Nat) : List (List (Sum Nat Nat)) := []

def pairs111 : List (PositionPair [1, 1, 1]) :=
  [((⟨0, by decide⟩ : Fin 3), (⟨2, by decide⟩ : Fin 3))]

def singles111 : List (Fin [1, 1, 1].sum) := [⟨1, by decide⟩]

def pairs141 : List (PositionPair [1, 4, 1]) :=
  [((⟨0, by decide⟩ : Fin 6), (⟨1, by decide⟩ : Fin 6)),
   ((⟨5, by decide⟩ : Fin 6), (⟨2, by decide⟩ : Fin 6))]

def singles141 : List (Fin [1, 4, 1].sum) :=
  [⟨3, by decide⟩, ⟨4, by decide⟩]

def pairs00 : List (PositionPair [0, 0]) := []
def singles00 : List (Fin [0, 0].sum) := []

noncomputable def formula111 : List (List (Sum Nat Nat)) :=
  completeFormula [1, 1, 1] 3 1 3 3 (by decide) pairs111 singles111

noncomputable def formula141 : List (List (Sum Nat Nat)) :=
  completeFormula [1, 4, 1] 3 2 6 2 (by decide) pairs141 singles141

noncomputable def formula00 : List (List (Sum Nat Nat)) :=
  completeFormula [0, 0] 3 0 0 4 (by decide) pairs00 singles00

def UsedPositionsPartitionClaim : Prop :=
    List.Perm (usedOldStubPositions pairs111 singles111) (List.range 3) ∧
    List.Perm (usedOldStubPositions pairs141 singles141) (List.range 6) ∧
    List.Perm (usedOldStubPositions pairs00 singles00) (List.range 0)

def BucketExamplesClaim : Prop :=
    (residualFreshOnlyClauseFamily 3 3 3).length = 3 ∧
    (∀ c, c ∈ residualFreshOnlyClauseFamily 3 3 3 → c.length = 3 ∧ c.Nodup) ∧
    (residualFreshOnlyClauseFamily 3 6 2).length = 2 ∧
    (∀ c, c ∈ residualFreshOnlyClauseFamily 3 6 2 → c.length = 3 ∧ c.Nodup) ∧
    (residualFreshOnlyClauseFamily 3 0 4).length = 4 ∧
    (∀ c, c ∈ residualFreshOnlyClauseFamily 3 0 4 → c.length = 3 ∧ c.Nodup)

/-- The first candidate optimum has an odd residual count L=1. -/
def OddLExampleClaim : Prop :=
    (let D : Nat := ([4, 4, 4, 4, 4, 3] : List Nat).sum
     let M : Nat := min (D / 2) (D - 4)
     let H : Nat := 2 * D - 3 * M
     let L : Nat := (4 * 4 - H) / 3
     D = 23 ∧ M = 11 ∧ H = 13 ∧ L = 1 ∧ L % 2 = 1 ∧
       H + 3 * L = 4 * 4) ∧
    residualFreshOnlyClauseFamily 4 13 1 =
      [[Sum.inr 1, Sum.inr 2, Sum.inr 3]] ∧
    (residualFreshOnlyClauseFamily 4 13 1).length = 1 ∧
    (∀ c, c ∈ residualFreshOnlyClauseFamily 4 13 1 →
      c.length = 3 ∧ c.Nodup)

def OddLMinimalClaim : Prop :=
    (let D : Nat := ([4, 4, 4, 4, 4, 3] : List Nat).sum
     let M : Nat := min (D / 2) (D - 4)
     let H : Nat := 2 * D - 3 * M
     H = 13 ∧ 3 ≤ 4 ∧ H ≤ 4 * 4 ∧ (D + 4) % 3 = 0 ∧
       (∀ F, 3 ≤ F → H ≤ 4 * F → 4 ≤ F))

def OddL3ExampleClaim : Prop :=
    (let D : Nat := ([3, 3, 3, 2] : List Nat).sum
     let M : Nat := min (D / 2) (D - 3)
     let H : Nat := 2 * D - 3 * M
     D = 11 ∧ M = 5 ∧ H = 7 ∧ 3 ≤ 4 ∧ H ≤ 4 * 4 ∧
       (D + 4) % 3 = 0 ∧
       (∀ F, 3 ≤ F → H ≤ 4 * F → (D + F) % 3 = 0 → 4 ≤ F)) ∧
    residualFreshOnlyClauseFamily 4 7 3 =
      [[Sum.inr 0, Sum.inr 1, Sum.inr 3],
       [Sum.inr 0, Sum.inr 2, Sum.inr 3],
       [Sum.inr 1, Sum.inr 2, Sum.inr 3]] ∧
    (residualFreshOnlyClauseFamily 4 7 3).length = 3 ∧
    (∀ c, c ∈ residualFreshOnlyClauseFamily 4 7 3 →
      c.length = 3 ∧ c.Nodup)

def OddLProfilesMaximaClaim : Prop :=
    4 ∈ ([4, 4, 4, 4, 4, 3] : List Nat) ∧
    (∀ d, d ∈ ([4, 4, 4, 4, 4, 3] : List Nat) → d ≤ 4) ∧
    3 ∈ ([3, 3, 3, 2] : List Nat) ∧
    (∀ d, d ∈ ([3, 3, 3, 2] : List Nat) → d ≤ 3)

def Completion111Claim : Prop :=
    (∀ v : Fin [1, 1, 1].length,
      formula111.flatten.count (Sum.inl v.val) = [1, 1, 1].get v) ∧
    (∀ v : Fin 3, formula111.flatten.count (Sum.inr v.val) = 4) ∧
    (∀ c, c ∈ formula111 → c.length = 3 ∧ c.Nodup) ∧
    Function.Bijective (indexedOldStubAt [1, 1, 1])

def Completion141Claim : Prop :=
    (∀ v : Fin [1, 4, 1].length,
      formula141.flatten.count (Sum.inl v.val) = [1, 4, 1].get v) ∧
    (∀ v : Fin 3, formula141.flatten.count (Sum.inr v.val) = 4) ∧
    (∀ c, c ∈ formula141 → c.length = 3 ∧ c.Nodup) ∧
    Function.Bijective (indexedOldStubAt [1, 4, 1])

def Completion00Claim : Prop :=
    (∀ v : Fin [0, 0].length,
      formula00.flatten.count (Sum.inl v.val) = [0, 0].get v) ∧
    (∀ v : Fin 3, formula00.flatten.count (Sum.inr v.val) = 4) ∧
    (∀ c, c ∈ formula00 → c.length = 3 ∧ c.Nodup) ∧
    Function.Bijective (indexedOldStubAt [0, 0])

def InfeasibleF1Claim : Prop :=
    ¬ (∃ P S Q : Nat,
      3 = 2 * P + S ∧ 4 = P + 2 * S + 3 * Q ∧ S = 0 ∧ Q = 0) ∧
    ¬ (∃ P S Q : Nat,
      6 = 2 * P + S ∧ 4 = P + 2 * S + 3 * Q ∧ S = 0 ∧ Q = 0) ∧
    ¬ (∃ P S Q : Nat,
      0 = 2 * P + S ∧ 4 = P + 2 * S + 3 * Q ∧ S = 0 ∧ Q = 0)

def F0CountClassClaim : Prop :=
    ∀ D : Nat,
      (∃ P S Q : Nat, D = 2 * P + S ∧ 0 = P + 2 * S + 3 * Q) ↔ D = 0

def F1CountClassClaim : Prop :=
    ∀ D M : Nat,
      (∃ P S Q : Nat,
        D = 2 * P + S ∧ 4 = P + 2 * S + 3 * Q ∧
        S = 0 ∧ Q = 0 ∧ P ≤ M) ↔ D = 8 ∧ 4 ≤ M

def F2CountClassClaim : Prop :=
    ∀ D M : Nat, 2 * M ≤ D →
      ((∃ P S Q : Nat,
        D = 2 * P + S ∧ 8 = P + 2 * S + 3 * Q ∧
        Q = 0 ∧ P ≤ M) ↔
      ∃ P : Nat, 3 * P + 8 = 2 * D ∧ P ≤ M)

def InfeasibleF2Claim : Prop :=
    ¬ (∃ P S Q : Nat, 3 = 2 * P + S ∧ 8 = P + 2 * S + 3 * Q ∧ Q = 0) ∧
    ¬ (∃ P S Q : Nat, 6 = 2 * P + S ∧ 8 = P + 2 * S + 3 * Q ∧ Q = 0) ∧
    ¬ (∃ P S Q : Nat, 0 = 2 * P + S ∧ 8 = P + 2 * S + 3 * Q ∧ Q = 0)

def FreshEdgeObstructionClaim : Prop :=
    (∀ a b : Fin 1,
      ¬ ([Sum.inr a, Sum.inr b] : List (Sum Nat (Fin 1))).Nodup) ∧
    (∀ a b c : Fin 2,
      ¬ ([Sum.inr a, Sum.inr b, Sum.inr c] :
        List (Sum Nat (Fin 2))).Nodup) ∧
    IsEmpty (Fin 0)

def InfeasibleF0Claim : Prop :=
    zeroFreshCompletion [0, 0] = [] ∧
    (∃ v : Fin 0, True) = False ∧
    ¬ (∃ P S Q : Nat, 3 = 2 * P + S ∧ 0 = P + 2 * S + 3 * Q) ∧
    ¬ (∃ P S Q : Nat, 6 = 2 * P + S ∧ 0 = P + 2 * S + 3 * Q)

def EmptyProfileF0Claim : Prop :=
    zeroFreshCompletion [0, 0] = [] ∧
    (∀ v : Fin [0, 0].length,
      (zeroFreshCompletion [0, 0]).flatten.count (Sum.inl v.val) = [0, 0].get v) ∧
    (∀ v : Fin 0, (zeroFreshCompletion [0, 0]).flatten.count (Sum.inr v.val) = 4)

end P06ExactFourCompletion


