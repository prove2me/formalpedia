-- Prove2me | Definitions.hex_f8.hex_93.Def_P06_BalancedIndexedStubPairingModel
-- name    : P06_BalancedIndexedStubPairingModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T17:33:56.918718+00:00
-- url     : https://prove2.me/theorems/f8936ba9-ee19-55d2-b33b-c7a4d92d0e44
-- title:
--   Balanced indexed occurrence pairing model
-- statement:
--   A finite deficit profile's concatenated positions are bijected with original-index/local-slot occurrences. The model records each occurrence's owning contiguous block and defines the actual indexed endpoints selected by the balanced antipodal schedule.
-- source:
--   Continuation of the verified old-stub pairing model; the balanced positional schedule is transported to actual original-index/local-slot occurrences.

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Algebra.BigOperators.Fin

namespace P06BalancedIndexedPairing

/-- One contiguous block of old occurrences in the concatenated profile. -/
structure OldStubBlock where
  varId : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def oldStubBlocksFrom : List Nat → Nat → Nat → List OldStubBlock
  | [], _, _ => []
  | deficit :: deficits, start, varId =>
      ⟨varId, start, deficit⟩ :: oldStubBlocksFrom deficits (start + deficit) (varId + 1)

def oldStubBlocks (profile : List Nat) : List OldStubBlock :=
  oldStubBlocksFrom profile 0 0

def stubsOfBlock (b : OldStubBlock) : List (Nat × Nat) :=
  (List.range b.size).map (fun k => (b.varId, b.start + k))

def oldStubsByBlock (profile : List Nat) : List (Nat × Nat) :=
  (oldStubBlocks profile).flatMap stubsOfBlock

theorem old_stub_blocks_cover_interval (profile : List Nat)
    (start varId p : Nat) (hStart : start ≤ p)
    (hEnd : p < start + profile.sum) :
    ∃ b, b ∈ oldStubBlocksFrom profile start varId ∧
      ∃ k, k < b.size ∧ p = b.start + k := by
  induction profile generalizing start varId p with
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

theorem stub_block_membership (b : OldStubBlock) (v p : Nat) :
    (v, p) ∈ stubsOfBlock b ↔
      v = b.varId ∧ ∃ k, k < b.size ∧ p = b.start + k := by
  constructor
  · intro h
    rcases List.mem_map.mp h with ⟨k, hk, heq⟩
    have hk' : k < b.size := List.mem_range.mp hk
    simp only [Prod.mk.injEq] at heq
    exact ⟨heq.1.symm, k, hk', heq.2.symm⟩
  · rintro ⟨rfl, k, hk, rfl⟩
    exact List.mem_map.mpr ⟨k, List.mem_range.mpr hk, rfl⟩

theorem old_stubs_by_block_cover (profile : List Nat) (p : Nat)
    (hp : p < profile.sum) :
    ∃ varId, (varId, p) ∈ oldStubsByBlock profile := by
  obtain ⟨b, hb, k, hk, hpos⟩ :=
    old_stub_blocks_cover_interval profile 0 0 p (by omega) (by simpa using hp)
  have hstub : (b.varId, p) ∈ stubsOfBlock b :=
    (stub_block_membership b b.varId p).2 ⟨rfl, k, hk, hpos⟩
  exact ⟨b.varId, List.mem_flatMap.mpr ⟨b, hb, hstub⟩⟩

theorem old_block_varId_ge (profile : List Nat) (start varId : Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocksFrom profile start varId) :
    varId ≤ b.varId := by
  induction profile generalizing start varId b with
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

theorem old_block_varId_unique (profile : List Nat) (start varId : Nat)
    (b c : OldStubBlock)
    (hb : b ∈ oldStubBlocksFrom profile start varId)
    (hc : c ∈ oldStubBlocksFrom profile start varId)
    (hvar : b.varId = c.varId) : b = c := by
  induction profile generalizing start varId b c with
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
          have hge := old_block_varId_ge ds (start + d) (varId + 1) c hcTail
          have hvar' : varId = c.varId := by simpa using hvar
          omega
      · rcases hcCases with hcHead | hcTail
        · subst c
          have hge := old_block_varId_ge ds (start + d) (varId + 1) b hbTail
          have hvar' : b.varId = varId := by simpa using hvar
          omega
        · exact ih (start + d) (varId + 1) b c hbTail hcTail hvar

theorem same_old_variable_stubs_share_block (profile : List Nat)
    (varId p q : Nat)
    (hp : (varId, p) ∈ oldStubsByBlock profile)
    (hq : (varId, q) ∈ oldStubsByBlock profile) :
    ∃ b, b ∈ oldStubBlocks profile ∧
      ∃ kp kq, kp < b.size ∧ kq < b.size ∧
        p = b.start + kp ∧ q = b.start + kq := by
  change (varId, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks profile) at hp
  change (varId, q) ∈ List.flatMap stubsOfBlock (oldStubBlocks profile) at hq
  rcases List.mem_flatMap.mp hp with ⟨b, hb, hbp⟩
  rcases List.mem_flatMap.mp hq with ⟨c, hc, hcq⟩
  rcases (stub_block_membership b varId p).1 hbp with ⟨hvb, kp, hkp, hposp⟩
  rcases (stub_block_membership c varId q).1 hcq with ⟨hvc, kq, hkq, hposq⟩
  have hbc : b.varId = c.varId := hvb.symm.trans hvc
  have hEq : b = c := old_block_varId_unique profile 0 0 b c hb hc hbc
  subst c
  exact ⟨b, hb, kp, kq, hkp, hkq, hposp, hposq⟩

theorem separated_stub_positions_have_different_variables
    (profile : List Nat) (d left right offset : Nat)
    (hMax : ∀ b, b ∈ oldStubBlocks profile → b.size ≤ d)
    (hSep : left + offset ≤ right) (hOffset : d ≤ offset) :
    ∀ varId, ¬ ((varId, left) ∈ oldStubsByBlock profile ∧
      (varId, right) ∈ oldStubsByBlock profile) := by
  intro varId hSame
  obtain ⟨b, hb, kleft, kright, hkleft, hkr, hleft, hright⟩ :=
    same_old_variable_stubs_share_block profile varId left right hSame.1 hSame.2
  have hlen : b.size ≤ offset := Nat.le_trans (hMax b hb) hOffset
  have hleftStart : b.start ≤ left := by omega
  have hleftEnd : left < b.start + b.size := by omega
  have hrightStart : b.start ≤ right := by omega
  have hrightEnd : right < b.start + b.size := by omega
  omega

noncomputable def oldStubOwner (profile : List Nat) (p : Nat) : Nat :=
  if hp : p < profile.sum then
    Classical.choose (old_stubs_by_block_cover profile p hp)
  else 0

theorem old_stub_owner_mem (profile : List Nat) (p : Nat)
    (hp : p < profile.sum) :
    (oldStubOwner profile p, p) ∈ oldStubsByBlock profile := by
  simp only [oldStubOwner, dif_pos hp]
  exact Classical.choose_spec (old_stubs_by_block_cover profile p hp)

theorem old_stub_owner_separated_positions_distinct
    (profile : List Nat) (d left right offset : Nat)
    (hMax : ∀ b, b ∈ oldStubBlocks profile → b.size ≤ d)
    (hSep : left + offset ≤ right) (hOffset : d ≤ offset)
    (hLeft : left < profile.sum) (hRight : right < profile.sum) :
    oldStubOwner profile left ≠ oldStubOwner profile right := by
  have hleftMem := old_stub_owner_mem profile left hLeft
  have hrightMem := old_stub_owner_mem profile right hRight
  intro heq
  have hright' : (oldStubOwner profile left, right) ∈ oldStubsByBlock profile := by
    rw [heq]
    exact hrightMem
  exact separated_stub_positions_have_different_variables profile d left right
    offset hMax hSep hOffset (oldStubOwner profile left) ⟨hleftMem, hright'⟩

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
  have hget : profile[b.varId] = b.size := by simpa using hindex.2.2.symm
  exact ⟨hlt, hget⟩

/-- Original profile-indexed occurrence stubs; the second coordinate is the
local occurrence slot inside the indicated profile group. -/
abbrev IndexedOldStub (profile : List Nat) :=
  Σ v : Fin profile.length, Fin (profile.get v)

structure PositionIndexedStubWitness (profile : List Nat) (p : Nat) where
  indexed : IndexedOldStub profile
  block : OldStubBlock
  blockMem : block ∈ oldStubBlocks profile
  ownerEq : block.varId = indexed.1.val
  indexedOwner : indexed.1.val = oldStubOwner profile p
  sizeEq : profile.get indexed.1 = block.size
  positionEq : p = block.start + indexed.2.val

private theorem position_indexed_stub_witness_exists (profile : List Nat)
    (p : Nat) (hp : p < profile.sum) :
    ∃ x : IndexedOldStub profile × OldStubBlock,
      x.2 ∈ oldStubBlocks profile ∧
      x.2.varId = x.1.1.val ∧
      x.1.1.val = oldStubOwner profile p ∧
      profile.get x.1.1 = x.2.size ∧
      p = x.2.start + x.1.2.val := by
  rcases List.mem_flatMap.mp (old_stub_owner_mem profile p hp) with ⟨b, hb, hstub⟩
  rcases (stub_block_membership b (oldStubOwner profile p) p).1 hstub with
    ⟨hvar, k, hk, hpos⟩
  obtain ⟨hbvar, hsize⟩ := old_stub_block_size_eq_indexed_deficit profile b hb
  let v : Fin profile.length := ⟨b.varId, hbvar⟩
  have hvOwner : v.val = oldStubOwner profile p := hvar.symm
  have hsize' : profile.get v = b.size := by simpa [v] using hsize
  have hk' : k < profile.get v := by rw [hsize']; exact hk
  let stub : IndexedOldStub profile := ⟨v, ⟨k, hk'⟩⟩
  exact ⟨(stub, b), hb, rfl, by simpa [stub] using hvOwner,
    hsize', by simpa [stub] using hpos⟩

noncomputable def positionIndexedStubWitness (profile : List Nat) (p : Nat)
    (hp : p < profile.sum) : PositionIndexedStubWitness profile p := by
  classical
  let x := Classical.choose (position_indexed_stub_witness_exists profile p hp)
  have hx := Classical.choose_spec (position_indexed_stub_witness_exists profile p hp)
  exact ⟨x.1, x.2, hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2⟩

noncomputable def indexedOldStubAt (profile : List Nat) (p : Fin profile.sum) :
    IndexedOldStub profile :=
  (positionIndexedStubWitness profile p.val p.isLt).indexed

theorem indexedOldStubAt_owner (profile : List Nat) (p : Fin profile.sum) :
    (indexedOldStubAt profile p).1.val = oldStubOwner profile p.val :=
  (positionIndexedStubWitness profile p.val p.isLt).indexedOwner

theorem indexedOldStubAt_injective (profile : List Nat) :
    Function.Injective (indexedOldStubAt profile) := by
  intro p q heq
  have hOwner := congrArg (fun s : IndexedOldStub profile => s.1.val) heq
  have hLocal := congrArg (fun s : IndexedOldStub profile => s.2.val) heq
  let wp := positionIndexedStubWitness profile p.val p.isLt
  let wq := positionIndexedStubWitness profile q.val q.isLt
  have hblockVar : wp.block.varId = wq.block.varId := by
    calc
      wp.block.varId = wp.indexed.1.val := wp.ownerEq
      _ = wq.indexed.1.val := hOwner
      _ = wq.block.varId := wq.ownerEq.symm
  have hblocks : wp.block = wq.block :=
    old_block_varId_unique profile 0 0 wp.block wq.block wp.blockMem wq.blockMem hblockVar
  have hlocalEq : wp.indexed.2.val = wq.indexed.2.val := hLocal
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
  exact ⟨indexedOldStubAt_injective profile, by simp⟩

noncomputable def positionIndexedStubEquiv (profile : List Nat) :
    Fin profile.sum ≃ IndexedOldStub profile :=
  Equiv.ofBijective (indexedOldStubAt profile)
    (indexedOldStubAt_bijective profile)

noncomputable def balancedIndexedPair (profile : List Nat) (D P : Nat)
    (hD : D = profile.sum) (hP : P ≤ D / 2) (i : Fin P) :
    IndexedOldStub profile × IndexedOldStub profile := by
  have hleft : i.val < profile.sum := by omega
  have hright : i.val + (D + 1) / 2 < profile.sum := by omega
  exact (indexedOldStubAt profile ⟨i.val, hleft⟩,
    indexedOldStubAt profile ⟨i.val + (D + 1) / 2, hright⟩)

def balancedPairRight (D i : Nat) : Nat := i + (D + 1) / 2

theorem antipodal_old_stub_pair_schedule
    (profile : List Nat) (D d P : Nat)
    (hD : D = profile.sum) (hP : P ≤ D / 2)
    (hMax : ∀ n, n ∈ profile → n ≤ d)
    (hBalanced : d ≤ (D + 1) / 2) :
    (∀ i, i < P →
      i < D ∧ i + (D + 1) / 2 < D ∧
      oldStubOwner profile i ≠ oldStubOwner profile (i + (D + 1) / 2)) ∧
    (∀ i j, i < P → j < P → i ≠ j →
      i ≠ j + (D + 1) / 2 ∧ i + (D + 1) / 2 ≠ j) ∧
    (∀ i j, i < P → j < P →
      ((i, i + (D + 1) / 2) = (j, j + (D + 1) / 2) ↔ i = j)) := by
  have hBlockMax : ∀ b, b ∈ oldStubBlocks profile → b.size ≤ d := by
    intro b hb
    obtain ⟨hbound, hsize⟩ := old_stub_block_size_eq_indexed_deficit profile b hb
    have hmem : b.size ∈ profile := by
      rw [← hsize]
      exact List.get_mem profile ⟨b.varId, hbound⟩
    exact hMax b.size hmem
  refine ⟨?_, ?_, ?_⟩
  · intro i hi
    have hleft : i < profile.sum := by simpa [hD] using (show i < D by omega)
    have hright : i + (D + 1) / 2 < profile.sum := by
      simpa [hD] using (show i + (D + 1) / 2 < D by omega)
    have hdiff := old_stub_owner_separated_positions_distinct profile d i
      (i + (D + 1) / 2) ((D + 1) / 2) hBlockMax (by omega) (by omega)
      hleft hright
    exact ⟨by omega, by omega, hdiff⟩
  · intro i j hi hj hij
    constructor <;> omega
  · intro i j hi hj
    constructor
    · intro heq
      exact (Prod.mk.inj heq).1
    · intro hEq
      subst j
      rfl

end P06BalancedIndexedPairing


