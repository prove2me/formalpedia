-- Prove2me | Definitions.hex_b5.hex_16.Def_P06_ExactFourIndexedStubBridgeModel
-- name    : P06_ExactFourIndexedStubBridgeModel
-- status  : Definition
-- author  : @hao jia
-- created : 2026-12-18T13:42:53.023754+00:00
-- url     : https://prove2.me/theorems/b5163ffe-fa10-559a-b8a8-5e7b9981883c
-- title:
--   Exact-four indexed old-stub bridge model
-- statement:
--   The source's flattened contiguous old-stub positions and chosen owner, indexed old stubs with local occurrence coordinates, a proved position-to-index bijection, balanced antipodal positions, and indexed/positional mixed-pair clause encodings.
-- source:
--   P06 exact-four candidate, ProveStaging/execute-exact-four/ExactFourGap.lean, plus the publicly released optimal old-stub pairing theorem f7836daf-f459-579e-87f8-6b512fcfaa44.

import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin

structure OldStubBlock where
  varId : Nat
  start : Nat
  size : Nat
  deriving DecidableEq, Repr

def oldStubBlocksFrom : List Nat → Nat → Nat → List OldStubBlock
  | [], _, _ => []
  | deficit :: deficits, start, varId =>
      ⟨varId, start, deficit⟩ :: oldStubBlocksFrom deficits (start + deficit) (varId + 1)

def oldStubBlocks (deficits : List Nat) : List OldStubBlock :=
  oldStubBlocksFrom deficits 0 0

def stubsOfBlock (b : OldStubBlock) : List (Nat × Nat) :=
  (List.range b.size).map (fun k => (b.varId, b.start + k))

def oldStubsByBlock (deficits : List Nat) : List (Nat × Nat) :=
  (oldStubBlocks deficits).flatMap stubsOfBlock

theorem old_stub_blocks_cover_interval (deficits : List Nat)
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
    apply List.mem_map.mpr
    exact ⟨k, List.mem_range.mpr hk, rfl⟩

theorem old_stubs_by_block_cover (deficits : List Nat) (p : Nat)
    (hp : p < deficits.sum) :
    ∃ varId, (varId, p) ∈ oldStubsByBlock deficits := by
  obtain ⟨b, hb, k, hk, hpos⟩ :=
    old_stub_blocks_cover_interval deficits 0 0 p (by omega) (by simpa using hp)
  have hstub : (b.varId, p) ∈ stubsOfBlock b :=
    (stub_block_membership b b.varId p).2 ⟨rfl, k, hk, hpos⟩
  exact ⟨b.varId, List.mem_flatMap.mpr ⟨b, hb, hstub⟩⟩

theorem old_block_varId_ge (deficits : List Nat) (start varId : Nat)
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

theorem old_block_varId_unique (deficits : List Nat) (start varId : Nat)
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
          have hge := old_block_varId_ge ds (start + d) (varId + 1) c hcTail
          have hvar' : varId = c.varId := by simpa using hvar
          omega
      · rcases hcCases with hcHead | hcTail
        · subst c
          have hge := old_block_varId_ge ds (start + d) (varId + 1) b hbTail
          have hvar' : b.varId = varId := by simpa using hvar
          omega
        · exact ih (start + d) (varId + 1) b c hbTail hcTail hvar

theorem old_stub_block_start_ge (deficits : List Nat) (start varId : Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocksFrom deficits start varId) :
    start ≤ b.start := by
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

theorem old_stub_blocks_overlap_same (deficits : List Nat)
    (start varId : Nat) (b c : OldStubBlock) (p : Nat)
    (hb : b ∈ oldStubBlocksFrom deficits start varId)
    (hc : c ∈ oldStubBlocksFrom deficits start varId)
    (hbp : b.start ≤ p ∧ p < b.start + b.size)
    (hcp : c.start ≤ p ∧ p < c.start + c.size) :
    b = c := by
  induction deficits generalizing start varId b c p with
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
          change start ≤ p ∧ p < start + d at hbp
          have hstart := old_stub_block_start_ge ds (start + d) (varId + 1) c hcTail
          omega
      · rcases hcCases with hcHead | hcTail
        · subst c
          change start ≤ p ∧ p < start + d at hcp
          have hstart := old_stub_block_start_ge ds (start + d) (varId + 1) b hbTail
          omega
        · exact ih (start + d) (varId + 1) b c p hbTail hcTail hbp hcp

noncomputable def oldStubOwner (deficits : List Nat) (p : Nat) : Nat :=
  if hp : p < deficits.sum then
    Classical.choose (old_stubs_by_block_cover deficits p hp)
  else 0

theorem old_stub_owner_mem (deficits : List Nat) (p : Nat)
    (hp : p < deficits.sum) :
    (oldStubOwner deficits p, p) ∈ oldStubsByBlock deficits := by
  simp only [oldStubOwner, dif_pos hp]
  exact Classical.choose_spec (old_stubs_by_block_cover deficits p hp)
theorem old_stub_owner_unique (deficits : List Nat) (v w p : Nat)
    (hv : (v, p) ∈ oldStubsByBlock deficits)
    (hw : (w, p) ∈ oldStubsByBlock deficits) : v = w := by
  change (v, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hv
  change (w, p) ∈ List.flatMap stubsOfBlock (oldStubBlocks deficits) at hw
  rcases List.mem_flatMap.mp hv with ⟨b, hb, hvp⟩
  rcases List.mem_flatMap.mp hw with ⟨c, hc, hwp⟩
  rcases (stub_block_membership b v p).1 hvp with ⟨hvb, kb, hkb, hposb⟩
  rcases (stub_block_membership c w p).1 hwp with ⟨hwc, kc, hkc, hposc⟩
  have hbe : b.start ≤ p ∧ p < b.start + b.size := by omega
  have hce : c.start ≤ p ∧ p < c.start + c.size := by omega
  have hbc : b = c :=
    old_stub_blocks_overlap_same deficits 0 0 b c p hb hc hbe hce
  subst c
  exact hvb.trans hwc.symm

theorem old_stub_blocks_profile_from (deficits : List Nat)
    (start varId : Nat) :
    (oldStubBlocksFrom deficits start varId).map
      (fun b => (b.varId, b.size)) =
      (deficits.zipIdx varId).map (fun (d, i) => (i, d)) := by
  induction deficits generalizing start varId with
  | nil => rfl
  | cons d ds ih =>
      simp only [oldStubBlocksFrom, List.map_cons, List.zipIdx_cons, List.map_cons]
      congr 1
      exact ih (start + d) (varId + 1)

theorem old_stub_block_size_eq_indexed_deficit (deficits : List Nat)
    (b : OldStubBlock) (hb : b ∈ oldStubBlocks deficits) :
    ∃ h : b.varId < deficits.length, deficits[b.varId] = b.size := by
  have hprofile := old_stub_blocks_profile_from deficits 0 0
  have hmem : (b.varId, b.size) ∈
      (deficits.zipIdx 0).map (fun (d, i) => (i, d)) := by
    rw [← hprofile]
    exact List.mem_map.mpr ⟨b, hb, rfl⟩
  rcases List.mem_map.mp hmem with ⟨⟨d, i⟩, hzip, heq⟩
  have hindex := List.mem_zipIdx hzip
  have hpair : i = b.varId ∧ d = b.size := by simpa using heq
  rcases hpair with ⟨hi, hd⟩
  subst i
  subst d
  have hlt : b.varId < deficits.length := by omega
  have hget : deficits[b.varId] = b.size := by
    simpa using hindex.2.2.symm
  exact ⟨hlt, hget⟩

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

theorem old_stub_position_witness_exists (profile : List Nat) (p : Nat)
    (hp : p < profile.sum) :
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
  have hselected : v.val = oldStubOwner profile p := hvOwner
  exact ⟨(stub, b), hb, rfl, by simpa [stub] using hselected,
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
  let w := oldStubPositionWitness profile p.val p.isLt
  exact w.indexedOwner

theorem indexedOldStubAt_position_data (profile : List Nat) (p : Fin profile.sum) :
    ∃ b, b ∈ oldStubBlocks profile ∧
      b.varId = (indexedOldStubAt profile p).1.val ∧
      (indexedOldStubAt profile p).2.val < b.size ∧
      p.val = b.start + (indexedOldStubAt profile p).2.val := by
  let w := oldStubPositionWitness profile p.val p.isLt
  refine ⟨w.block, w.blockMem, w.ownerEq, ?_, ?_⟩
  · change (w.indexed).2.val < w.block.size
    rw [← w.sizeEq]
    exact (w.indexed).2.isLt
  · change p.val = w.block.start + (w.indexed).2.val
    exact w.positionEq

theorem indexedOldStubAt_injective (profile : List Nat) :
    Function.Injective (indexedOldStubAt profile) := by
  intro p q heq
  have hOwner := congrArg (fun s : IndexedOldStub profile => s.1.val) heq
  have hLocal := congrArg (fun s : IndexedOldStub profile => s.2.val) heq
  let wp := oldStubPositionWitness profile p.val p.isLt
  let wq := oldStubPositionWitness profile q.val q.isLt
  have hwp := wp.positionEq
  have hwq := wq.positionEq
  have hblockVar : wp.block.varId = wq.block.varId := by
    calc
      wp.block.varId = wp.indexed.1.val := wp.ownerEq
      _ = wq.indexed.1.val := hOwner
      _ = wq.block.varId := wq.ownerEq.symm
  have hblocks : wp.block = wq.block :=
    old_block_varId_unique profile 0 0 wp.block wq.block wp.blockMem wq.blockMem hblockVar
  have hlocalEq : wp.indexed.2.val = wq.indexed.2.val := by
    change wp.indexed.2.val = wq.indexed.2.val at hLocal
    exact hLocal
  apply Fin.ext
  calc
    p.val = wp.block.start + wp.indexed.2.val := wp.positionEq
    _ = wq.block.start + wq.indexed.2.val := by rw [hblocks, hlocalEq]
    _ = q.val := wq.positionEq.symm

theorem indexed_old_stub_card_eq_sum (profile : List Nat) :
    Fintype.card (IndexedOldStub profile) = profile.sum := by
  classical
  simp [IndexedOldStub]

def forgetIndexedStubLiteral {profile : List Nat} :
    Sum (IndexedOldStub profile) Nat → Sum Nat Nat
  | .inl stub => .inl stub.1.val
  | .inr fresh => .inr fresh

noncomputable def positionalPairClause (profile : List Nat) (F : Nat)
    (pair : Nat × Nat) (clauseIndex : Nat) : List (Sum Nat Nat) :=
  [Sum.inl (oldStubOwner profile pair.1),
   Sum.inl (oldStubOwner profile pair.2),
   Sum.inr (clauseIndex % F)]

def indexedPairClause {profile : List Nat} (F : Nat)
    (pair : IndexedOldStub profile × IndexedOldStub profile)
    (clauseIndex : Nat) : List (Sum (IndexedOldStub profile) Nat) :=
  [Sum.inl pair.1, Sum.inl pair.2, Sum.inr (clauseIndex % F)]

def forgetIndexedClause {profile : List Nat} :
    List (Sum (IndexedOldStub profile) Nat) → List (Sum Nat Nat) :=
  List.map forgetIndexedStubLiteral
noncomputable def indexedPairFromPositions {profile : List Nat} {P : Nat}
    (positions : Fin P → Fin profile.sum × Fin profile.sum)
    (i : Fin P) : IndexedOldStub profile × IndexedOldStub profile :=
  (indexedOldStubAt profile (positions i).1,
   indexedOldStubAt profile (positions i).2)

noncomputable def balancedPositionPair {profile : List Nat} {P : Nat}
    (hP : P ≤ profile.sum / 2) (i : Fin P) :
    Fin profile.sum × Fin profile.sum :=
  (⟨i.val, by omega⟩,
   ⟨i.val + (profile.sum + 1) / 2, by omega⟩)

noncomputable def indexedBalancedPair {profile : List Nat} {P : Nat}
    (hP : P ≤ profile.sum / 2) (i : Fin P) :
    IndexedOldStub profile × IndexedOldStub profile :=
  indexedPairFromPositions (balancedPositionPair hP) i
noncomputable def indexedOldStubFiberEquiv (profile : List Nat)
    (v : Fin profile.length) :
    {s : IndexedOldStub profile // s.1 = v} ≃ Fin (profile.get v) where
  toFun s := Fin.cast (congrArg (fun u : Fin profile.length => profile.get u) s.property)
    s.1.2
  invFun k := ⟨⟨v, k⟩, rfl⟩
  left_inv s := by
    rcases s with ⟨⟨v', k⟩, hv⟩
    cases hv
    rfl
  right_inv k := rfl
noncomputable def indexedPairClauseFamily {profile : List Nat} {P : Nat}
    (F : Nat) (positions : Fin P → Fin profile.sum × Fin profile.sum) :
    List (List (Sum (IndexedOldStub profile) Nat)) :=
  (List.finRange P).map (fun i =>
    indexedPairClause F (indexedPairFromPositions positions i) i.val)

noncomputable def positionalPairClauseFamily {profile : List Nat} {P : Nat}
    (F : Nat) (positions : Fin P → Fin profile.sum × Fin profile.sum) :
    List (List (Sum Nat Nat)) :=
  (List.finRange P).map (fun i =>
    positionalPairClause profile F
      ((positions i).1.val, (positions i).2.val) i.val)


