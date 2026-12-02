-- Prove2me | Definitions.hex_f1.hex_46.Def_CountingLinExt33_DeadlineDPRAMTrie
-- name    : CountingLinExt33_DeadlineDPRAMTrie
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T14:05:33.009624+00:00
-- url     : https://prove2.me/theorems/f14649dd-a2e6-5fa5-babb-7cd59b970fb0
-- title:
--   RAM trie-upsert Hoare proof for deadline DP
-- statement:
--   Proves the Hoare triple for the $(n+1)$-ary trie and linked-list state upsert subroutine (`progTrieUpsert`) used to store reachable states of the weighted deadline DP.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
import Definitions.hex_37.hex_31.Def_CountingLinExt33_DeadlineDPAlgo
import Definitions.hex_23.hex_0a.Def_CountingLinExt33_DeadlineDPRAM
import Definitions.hex_f5.hex_63.Def_CountingLinExt33_DeadlineDPRAMCore

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Trie Upsert & Augmented Closure Hoare Proofs (`DeadlineDPRAMTrie`)

Proves:
1. `hoare_trieUpsert` for `progTrieUpsert`
2. `hoare_buildAugAndClose` for `progBuildAugAndClose`
-/

namespace DeadlineDPRAM

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP
open scoped Classical BigOperators

/-! ## Section 1: `hoare_trieUpsert` -/

/-- Memory preservation predicate for `progTrieUpsert`:
    all registers `< 29` except `rHeap, rNxtHead`, all outer loop counters `rI, rIRem, 50..63`,
    and all static/previous-layer memory `64 ≤ a < heapStart`. -/
def UpsertFrame (heapStart : ℕ) (m0 m : ℕ → ℕ) : Prop :=
  (∀ r, r < 29 → r ≠ rHeap → r ≠ rNxtHead → m r = m0 r) ∧
  (∀ r, r = rI ∨ r = rIRem ∨ (50 ≤ r ∧ r < 64) → m r = m0 r) ∧
  (∀ a, 64 ≤ a → a < heapStart → m a = m0 a)

lemma upsertFrame_refl (heapStart : ℕ) (m : ℕ → ℕ) : UpsertFrame heapStart m m :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl⟩

lemma upsertFrame_trans {heapStart : ℕ} {m0 m1 m2 : ℕ → ℕ}
    (h1 : UpsertFrame heapStart m0 m1) (h2 : UpsertFrame heapStart m1 m2) :
    UpsertFrame heapStart m0 m2 :=
  ⟨fun r hlt h1' h2' => (h2.1 r hlt h1' h2').trans (h1.1 r hlt h1' h2'),
   fun r hr => (h2.2.1 r hr).trans (h1.2.1 r hr),
   fun a h1' h2' => (h2.2.2 a h1' h2').trans (h1.2.2 a h1' h2')⟩

lemma upsertFrame_update_scratch {heapStart : ℕ} (hhs : 64 ≤ heapStart) {m0 m : ℕ → ℕ}
    (hfr : UpsertFrame heapStart m0 m) {x v : ℕ}
    (hx : x = rHeap ∨ x = rNxtHead ∨ x = rTriePtr ∨ (32 ≤ x ∧ x ≤ 49) ∨ heapStart ≤ x) :
    UpsertFrame heapStart m0 (Function.update m x v) := by
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrHeap : rHeap = 17 := rfl; have hrNxt : rNxtHead = 23 := rfl; have hrPtr : rTriePtr = 29 := rfl
  refine ⟨fun r hlt h1 h2 => ?_, fun r hr => ?_, fun a h1 h2 => ?_⟩
  · rw [Function.update_of_ne (by rcases hx with h | h | h | h | h <;> omega)]; exact hfr.1 r hlt h1 h2
  · rw [Function.update_of_ne (by rcases hr with h | h | h <;> rcases hx with hx | hx | hx | hx | hx <;> omega)]
    exact hfr.2.1 r hr
  · rw [Function.update_of_ne (by rcases hx with h | h | h | h | h <;> omega)]; exact hfr.2.2 a h1 h2

lemma staticInv_of_upsertFrame {n heapStart : ℕ} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    {m0 m : ℕ → ℕ} (hs : StaticInv n R B m0) (hhs : heapBase n ≤ heapStart)
    (hmB : MemB n m) (hfr : UpsertFrame heapStart m0 m) :
    StaticInv n R B m := by
  apply staticInv_frame hs hmB
  · intro r hr
    rcases hr with ⟨hr16, _, _⟩ | rfl
    · exact hfr.1 r (by omega) (by unfold rHeap; omega) (by unfold rNxtHead; omega)
    · exact hfr.2.1 r2N (by right; right; unfold r2N; omega)
  · intro a h1 h2
    have hlt : a < heapStart := by
      unfold baseAct at h2; unfold heapBase at hhs
      have : 2 * n * n = n * n + n * n := by ring
      omega
    exact hfr.2.2 a (by unfold baseR at h1; exact h1) hlt

/-- Helper: allocating a fresh zeroed trie node at `newNode = m rHeap` and linking `m (ptr + kd) := newNode`
    preserves `TrieListInv` (with `slack` increased by `n + 1`). -/
private lemma trieListInv_alloc_internal {n heapStart slack d ptr kd : ℕ}
    {tbl : DPState n → ℕ} {keys : List (DPState n)} {addrOf : DPState n → ℕ}
    {nodes : Finset ℕ} {nodeDepth : ℕ → ℕ} {m m' : ℕ → ℕ}
    (hTL : TrieListInv n heapStart slack tbl keys addrOf nodes nodeDepth m)
    (hd : d < 2 * n) (hkd : kd ≤ n)
    (hptr_mem : ptr ∈ nodes) (hptr_dep : nodeDepth ptr = d) (hzero : m (ptr + kd) = 0)
    (hnew : let newNode := m rHeap
      m' rHeap = newNode + (n + 1) ∧
      m' rTrieRoot = m rTrieRoot ∧
      m' rNxtHead = m rNxtHead ∧
      m' (ptr + kd) = newNode ∧
      (∀ c ≤ n, m' (newNode + c) = 0) ∧
      (∀ a, heapStart ≤ a → a < newNode → a ≠ ptr + kd → m' a = m a)) :
    let newNode := m rHeap
    TrieListInv n heapStart (slack + (n + 1)) tbl keys addrOf
      (insert newNode nodes) (Function.update nodeDepth newNode (d + 1)) m' := by
  intro newNode
  rcases hnew with ⟨hHeap', hRoot', hNxt', hLink', hZeroNew, hPres⟩
  have hptr_b := hTL.nodes_bounds ptr hptr_mem
  have hnew_not_mem : newNode ∉ nodes := fun hm => by
    have := (hTL.nodes_bounds newNode hm).2.1; omega
  have hptr_ne_new : ptr ≠ newNode := fun h => hnew_not_mem (h ▸ hptr_mem)
  -- Helper: any address in an old record is `< newNode` and `≠ ptr + kd`
  have hrec_eq : ∀ s ∈ keys, ∀ off < 2 * n + 3, m' (addrOf s + off) = m (addrOf s + off) := by
    intro s hs off hoff
    have hrb := hTL.rec_bounds s hs
    have hdj := hTL.rec_node_disj s hs ptr hptr_mem
    exact hPres _ (by omega) (by omega) (by omega)
  -- Helper: any address in an old node other than `(ptr, kd)` is unchanged
  have hnode_eq : ∀ p ∈ nodes, ∀ c ≤ n, (p ≠ ptr ∨ c ≠ kd) → m' (p + c) = m (p + c) := by
    intro p hp c hc hne
    have hpb := hTL.nodes_bounds p hp
    have haddr_ne : p + c ≠ ptr + kd := by
      by_cases hpp : p = ptr
      · subst hpp; rcases hne with h | h
        · exact absurd rfl h
        · omega
      · have := hTL.nodes_disj p hp ptr hptr_mem hpp; omega
    exact hPres _ (by omega) (by omega) haddr_ne
  refine {
    heapStart_ge := hTL.heapStart_ge
    heap_ge := by have := hTL.heap_ge; omega
    heap_le := by have := hTL.heap_le; omega
    keys_nodup := hTL.keys_nodup
    keys_iff := hTL.keys_iff
    root_mem := by rw [hRoot']; exact Finset.mem_insert_of_mem hTL.root_mem
    root_depth := by
      rw [hRoot']
      have hne : m rTrieRoot ≠ newNode := fun h => hnew_not_mem (h ▸ hTL.root_mem)
      rw [Function.update_of_ne hne, hTL.root_depth]
    nodes_bounds := fun p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · refine ⟨by have := hTL.heap_ge; omega, by omega, by simp; omega⟩
      · have hne : p ≠ newNode := fun h => hnew_not_mem (h ▸ hp')
        have hpb := hTL.nodes_bounds p hp'
        rw [Function.update_of_ne hne]
        exact ⟨hpb.1, by omega, hpb.2.2⟩
    nodes_disj := fun p₁ hp₁ p₂ hp₂ hne => by
      rcases Finset.mem_insert.mp hp₁ with rfl | hp₁' <;>
      rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
      · exact absurd rfl hne
      · right; exact (hTL.nodes_bounds p₂ hp₂').2.1
      · left; exact (hTL.nodes_bounds p₁ hp₁').2.1
      · exact hTL.nodes_disj p₁ hp₁' p₂ hp₂' hne
    rec_bounds := fun s hs => by
      have := hTL.rec_bounds s hs; exact ⟨this.1, by omega⟩
    rec_disj := hTL.rec_disj
    rec_node_disj := fun s hs p hp => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · left; exact (hTL.rec_bounds s hs).2
      · exact hTL.rec_node_disj s hs p hp'
    list_head := by
      have hhead := hTL.list_head
      cases keys with
      | nil => rw [hNxt']; exact hhead
      | cons s _ => rw [hNxt']; exact hhead
    list_links := fun idx hidx => by
      have := hrec_eq keys[idx] (List.getElem_mem hidx) 0 (by omega)
      simpa using this.trans (hTL.list_links idx hidx)
    rec_weight := fun s hs => (hrec_eq s hs 1 (by omega)).trans (hTL.rec_weight s hs)
    rec_key := fun s hs j hj => by
      have := hrec_eq s hs (2 + j) (by omega)
      rw [show addrOf s + 2 + j = addrOf s + (2 + j) by omega]
      exact this.trans (by rw [← Nat.add_assoc]; exact hTL.rec_key s hs j hj)
    trie_child := fun p hp hdep c hc => by
      rcases Finset.mem_insert.mp hp with rfl | hp'
      · left; exact hZeroNew c hc
      · have hne : p ≠ newNode := fun h => hnew_not_mem (h ▸ hp')
        rw [Function.update_of_ne hne] at hdep ⊢
        by_cases hpc : p = ptr ∧ c = kd
        · rcases hpc with ⟨rfl, rfl⟩
          right; rw [hLink']
          exact ⟨Finset.mem_insert_self _ _, by rw [Function.update_self, hptr_dep]⟩
        · have heq := hnode_eq p hp' c hc (not_and_or.mp hpc)
          rw [heq]
          rcases hTL.trie_child p hp' hdep c hc with h0 | ⟨hm, hd'⟩
          · exact Or.inl h0
          · right
            have hne2 : m (p + c) ≠ newNode := fun h => hnew_not_mem (h ▸ hm)
            exact ⟨Finset.mem_insert_of_mem hm, by rw [Function.update_of_ne hne2, hd']⟩
    trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ hnz heq => by
      rcases Finset.mem_insert.mp hp₁ with rfl | hp₁'
      · exact absurd (hZeroNew c₁ hc₁) hnz
      rcases Finset.mem_insert.mp hp₂ with rfl | hp₂'
      · rw [hZeroNew c₂ hc₂] at heq; exact absurd heq hnz
      have hne1 : p₁ ≠ newNode := fun h => hnew_not_mem (h ▸ hp₁')
      have hne2 : p₂ ≠ newNode := fun h => hnew_not_mem (h ▸ hp₂')
      rw [Function.update_of_ne hne1] at hd₁
      rw [Function.update_of_ne hne2] at hd₂
      by_cases h1 : p₁ = ptr ∧ c₁ = kd <;> by_cases h2 : p₂ = ptr ∧ c₂ = kd
      · exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩
      · exfalso
        rcases h1 with ⟨rfl, rfl⟩
        rw [hLink', hnode_eq p₂ hp₂' c₂ hc₂ (not_and_or.mp h2)] at heq
        rcases hTL.trie_child p₂ hp₂' hd₂ c₂ hc₂ with h0 | ⟨hm, _⟩
        · have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega
        · rw [← heq] at hm; exact hnew_not_mem hm
      · exfalso
        rcases h2 with ⟨rfl, rfl⟩
        rw [hLink', hnode_eq p₁ hp₁' c₁ hc₁ (not_and_or.mp h1)] at heq
        rcases hTL.trie_child p₁ hp₁' hd₁ c₁ hc₁ with h0 | ⟨hm, _⟩
        · have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega
        · rw [heq] at hm; exact hnew_not_mem hm
      · have he1 := hnode_eq p₁ hp₁' c₁ hc₁ (not_and_or.mp h1)
        have he2 := hnode_eq p₂ hp₂' c₂ hc₂ (not_and_or.mp h2)
        rw [he1] at hnz heq; rw [he2] at heq
        exact hTL.trie_inj p₁ hp₁' p₂ hp₂' hd₁ hd₂ c₁ hc₁ c₂ hc₂ hnz heq
    trie_leaf := fun s => by
      rw [hRoot', ← hTL.trie_leaf s]
      suffices hmain : ∀ j ≤ 2 * n + 1,
          (trieWalk m (m rTrieRoot) (stateKey s) j ≠ 0 ∧
            trieWalk m' (m rTrieRoot) (stateKey s) j = trieWalk m (m rTrieRoot) (stateKey s) j) ∨
          (trieWalk m (m rTrieRoot) (stateKey s) j = 0 ∧
            (trieWalk m' (m rTrieRoot) (stateKey s) j = 0 ∨
             (j = d + 1 ∧ trieWalk m' (m rTrieRoot) (stateKey s) j = newNode))) by
        rcases hmain (2 * n + 1) le_rfl with ⟨_, heq⟩ | ⟨h0, h0' | ⟨heqd, _⟩⟩
        · exact heq
        · rw [h0, h0']
        · omega
      intro j
      induction j with
      | zero =>
        intro _
        left
        have hnz : m rTrieRoot ≠ 0 := by
          have := (hTL.nodes_bounds _ hTL.root_mem).1; have := hTL.heapStart_ge; have := heapBase_ge n; omega
        exact ⟨hnz, rfl⟩
      | succ j ih =>
        intro hj
        rcases ih (by omega) with ⟨hnz, heq⟩ | ⟨h0, h0' | ⟨hjd, hnew_eq⟩⟩
        · have hj_le : j ≤ 2 * n := by omega
          rcases trieWalk_step_mem hTL (stateKey s) (fun l _ => stateKey_le s l) j hj_le with h0m | ⟨hpm, hdm⟩
          · exact absurd h0m hnz
          by_cases hhit : trieWalk m (m rTrieRoot) (stateKey s) j = ptr ∧ stateKey s j = kd
          · right
            have hjd' : j = d := by rw [← hdm, hhit.1, hptr_dep]
            have hw1 : trieWalk m (m rTrieRoot) (stateKey s) (j + 1) = 0 := by
              dsimp only [trieWalk]; rw [if_neg hnz, hhit.1, hhit.2, hzero]
            have hw2 : trieWalk m' (m rTrieRoot) (stateKey s) (j + 1) = newNode := by
              dsimp only [trieWalk]; rw [heq, if_neg hnz, hhit.1, hhit.2, hLink']
            exact ⟨hw1, Or.inr ⟨by omega, hw2⟩⟩
          · have hstep_eq : m' (trieWalk m (m rTrieRoot) (stateKey s) j + stateKey s j) =
                m (trieWalk m (m rTrieRoot) (stateKey s) j + stateKey s j) :=
              hnode_eq _ hpm (stateKey s j) (stateKey_le s j) (not_and_or.mp hhit)
            have hw1 : trieWalk m (m rTrieRoot) (stateKey s) (j + 1) =
                m (trieWalk m (m rTrieRoot) (stateKey s) j + stateKey s j) := by
              dsimp only [trieWalk]; simp only [hnz, ↓reduceIte]
            have hw2 : trieWalk m' (m rTrieRoot) (stateKey s) (j + 1) =
                m (trieWalk m (m rTrieRoot) (stateKey s) j + stateKey s j) := by
              dsimp only [trieWalk]; simp only [heq, hnz, ↓reduceIte, hstep_eq]
            by_cases hnxt0 : m (trieWalk m (m rTrieRoot) (stateKey s) j + stateKey s j) = 0
            · exact Or.inr ⟨hw1.trans hnxt0, Or.inl (hw2.trans hnxt0)⟩
            · exact Or.inl ⟨by rw [hw1]; exact hnxt0, hw2.trans hw1.symm⟩
        · right
          have hw1 : trieWalk m (m rTrieRoot) (stateKey s) (j + 1) = 0 := by
            dsimp only [trieWalk]; simp only [h0, ↓reduceIte]
          have hw2 : trieWalk m' (m rTrieRoot) (stateKey s) (j + 1) = 0 := by
            dsimp only [trieWalk]; simp only [h0', ↓reduceIte]
          exact ⟨hw1, Or.inl hw2⟩
        · right
          have hnew_nz : newNode ≠ 0 := by
            have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega
          have hw1 : trieWalk m (m rTrieRoot) (stateKey s) (j + 1) = 0 := by
            dsimp only [trieWalk]; simp only [h0, ↓reduceIte]
          have hw2 : trieWalk m' (m rTrieRoot) (stateKey s) (j + 1) = 0 := by
            dsimp only [trieWalk]; rw [hnew_eq, if_neg hnew_nz, hZeroNew _ (stateKey_le s j)]
          exact ⟨hw1, Or.inl hw2⟩
  }

/-- Internal walk + allocation loop of `progTrieUpsert` (`d = 0 .. 2*n - 1`). -/
private def trieWalkLoop : Stmt :=
  .forRange rZ r1 rJ rJRem r2N
    (.seqs [
      .arrayLoad rT0 rBaseKey rJ rT1,
      .arrayLoad rT2 rTriePtr rT0 rT3,
      .ifZero rZ rT2
        (.seqs [
          .mov rZ rT2 rHeap,
          stmtZeroBlock rHeap rNp1 rK rKRem rT4,
          .add rHeap rHeap rNp1,
          .arrayStore rTriePtr rT0 rT2 rT4
        ])
        .nop,
      .mov rZ rTriePtr rT2
    ])

private lemma hoare_trieWalkLoop {P : List Instr} {base n heapStart : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    {tbl : DPState n → ℕ} {keys : List (DPState n)} {addrOf : DPState n → ℕ}
    {nodes : Finset ℕ} {nodeDepth : ℕ → ℕ} {t : DPState n} {m0 : ℕ → ℕ}
    (hbl : base + 40 ≤ valBound n)
    (hheap_cap : heapStart + (n + 1) + (keys.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) ≤ valBound n) :
    Hoare P base (valBound n) trieWalkLoop
      (fun m => StaticInv n R B m ∧
        TrieListInv n heapStart 0 tbl keys addrOf nodes nodeDepth m ∧
        m rTriePtr = m rTrieRoot ∧
        (∀ d < 2 * n + 1, m (baseKey n + d) = stateKey t d) ∧
        ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧
        ∃ nodes' nodeDepth',
          TrieListInv n heapStart (if t ∈ keys then 0 else 2 * n * (n + 1)) tbl keys addrOf nodes' nodeDepth' m ∧
          m rTriePtr ∈ nodes' ∧ nodeDepth' (m rTriePtr) = 2 * n ∧
          m rTriePtr = trieWalk m (m rTrieRoot) (stateKey t) (2 * n) ∧
          UpsertFrame heapStart m0 m)
      (12 * n * n + 60 * n + 10) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNp1 : rNp1 = 4 := rfl; have hrBK : rBaseKey = 15 := rfl; have hrHeap : rHeap = 17 := rfl
  have hrNxt : rNxtHead = 23 := rfl; have hrRoot : rTrieRoot = 24 := rfl; have hrPtr : rTriePtr = 29 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrK : rK = 34 := rfl; have hrKRem : rKRem = 35 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT2 : rT2 = 38 := rfl; have hrT3 : rT3 = 39 := rfl; have hrT4 : rT4 = 40 := rfl
  have hr2N : r2N = 54 := rfl
  have h2n_le : 2 * n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hfor := Hoare.forRange (P := P) (base := base) (rZ := rZ) (r1 := r1)
    (idx := rJ) (rem := rJRem) (lim := r2N) (B := valBound n) (N := 2 * n)
    (stepCap := 6 * n + 24)
    (body := .seqs [
      .arrayLoad rT0 rBaseKey rJ rT1,
      .arrayLoad rT2 rTriePtr rT0 rT3,
      .ifZero rZ rT2
        (.seqs [
          .mov rZ rT2 rHeap,
          stmtZeroBlock rHeap rNp1 rK rKRem rT4,
          .add rHeap rHeap rNp1,
          .arrayStore rTriePtr rT0 rT2 rT4
        ])
        .nop,
      .mov rZ rTriePtr rT2
    ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) h2n_le
    (by simp [stmtZeroBlock, Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun d m => StaticInv n R B m ∧
      (∃ nodes' nodeDepth',
        TrieListInv n heapStart (if t ∈ keys then 0 else d * (n + 1)) tbl keys addrOf nodes' nodeDepth' m ∧
        m rTriePtr ∈ nodes' ∧ nodeDepth' (m rTriePtr) = d ∧
        m rTriePtr = trieWalk m (m rTrieRoot) (stateKey t) d) ∧
      (∀ l < 2 * n + 1, m (baseKey n + l) = stateKey t l) ∧
      UpsertFrame heapStart m0 m)
    (hInv_init := fun m ⟨hSt, ⟨nd, dep, hTL, hpm, hpd, hpw⟩, hkey, hfr⟩ _ _ _ => by
      have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
      have hmB' : MemB n (Function.update (Function.update m rJ 0) rJRem (2 * n)) :=
        memB_update (memB_update hSt.memB (by omega)) h2n_le
      have hfr' := upsertFrame_update_scratch (x := rJRem) (v := 2 * n) hhs64
        (upsertFrame_update_scratch (x := rJ) (v := 0) hhs64 hfr (by right; right; right; left; exact ⟨by omega, by omega⟩))
        (by right; right; right; left; exact ⟨by omega, by omega⟩)
      have hfr_step := upsertFrame_update_scratch (x := rJRem) (v := 2 * n) hhs64
        (upsertFrame_update_scratch (x := rJ) (v := 0) hhs64 (upsertFrame_refl heapStart m) (by right; right; right; left; exact ⟨by omega, by omega⟩))
        (by right; right; right; left; exact ⟨by omega, by omega⟩)
      have hheq : ∀ a, (a < 30 ∨ 64 ≤ a) → Function.update (Function.update m rJ 0) rJRem (2 * n) a = m a :=
        fun a ha => by rw [Function.update_of_ne (by rcases ha with h | h <;> omega), Function.update_of_ne (by rcases ha with h | h <;> omega)]
      refine ⟨staticInv_of_upsertFrame hSt hTL.heapStart_ge hmB' hfr_step,
        ⟨nd, dep, ?_, ?_, ?_, ?_⟩,
        fun l hl => by rw [hheq _ (by right; unfold baseKey; omega)]; exact hkey l hl, hfr'⟩
      · exact {
          heapStart_ge := hTL.heapStart_ge
          heap_ge := by rw [hheq _ (by left; omega)]; exact hTL.heap_ge
          heap_le := by rw [hheq _ (by left; omega)]; exact hTL.heap_le
          keys_nodup := hTL.keys_nodup
          keys_iff := hTL.keys_iff
          root_mem := by rw [hheq _ (by left; omega)]; exact hTL.root_mem
          root_depth := by rw [hheq _ (by left; omega)]; exact hTL.root_depth
          nodes_bounds := fun p hp => by rw [hheq _ (by left; omega)]; exact hTL.nodes_bounds p hp
          nodes_disj := hTL.nodes_disj
          rec_bounds := fun s hs => by rw [hheq _ (by left; omega)]; exact hTL.rec_bounds s hs
          rec_disj := hTL.rec_disj
          rec_node_disj := hTL.rec_node_disj
          list_head := by
            have hlh := hTL.list_head
            cases keys <;> simpa [hheq rNxtHead (by left; omega)] using hlh
          list_links := fun idx hidx => by
            have := (hTL.rec_bounds keys[idx] (List.getElem_mem hidx)).1
            have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega)]; exact hTL.list_links idx hidx
          rec_weight := fun s hs => by
            have := (hTL.rec_bounds s hs).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega)]; exact hTL.rec_weight s hs
          rec_key := fun s hs l hl => by
            have := (hTL.rec_bounds s hs).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega)]; exact hTL.rec_key s hs l hl
          trie_child := fun p hp hdp c hc => by
            have := (hTL.nodes_bounds p hp).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega)]; exact hTL.trie_child p hp hdp c hc
          trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
            have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1
            have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega), hheq _ (by right; omega)]
            exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
          trie_leaf := fun s => by
            rw [hheq _ (by left; omega), ← hTL.trie_leaf s]
            exact trieWalk_congr _ fun j hj hnz => by
              have hle : j ≤ 2 * n := by omega
              rcases trieWalk_step_mem hTL (stateKey s) (fun l _ => stateKey_le s l) j hle with h0 | ⟨hm, _⟩
              · exact absurd h0 hnz
              · have := (hTL.nodes_bounds _ hm).1; have := hTL.heapStart_ge; have := heapBase_ge n
                exact hheq _ (by right; omega)
        }
      · rw [hheq _ (by left; omega)]; exact hpm
      · rw [hheq _ (by left; omega)]; exact hpd
      · rw [hheq _ (by left; omega), hheq _ (by left; omega)]; exact hpw)
    (hInv_step := fun d hd m ⟨hSt, ⟨nd, dep, hTL, hpm, hpd, hpw⟩, hkey, hfr⟩ _ _ _ _ => by
      have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
      have hmB' : MemB n (Function.update (Function.update m rJ (d + 1)) rJRem (2 * n - d - 1)) :=
        memB_update (memB_update hSt.memB (by omega)) (by omega)
      have hfr' := upsertFrame_update_scratch (x := rJRem) (v := 2 * n - d - 1) hhs64
        (upsertFrame_update_scratch (x := rJ) (v := d + 1) hhs64 hfr (by right; right; right; left; exact ⟨by omega, by omega⟩))
        (by right; right; right; left; exact ⟨by omega, by omega⟩)
      have hheq : ∀ a, (a < 30 ∨ 64 ≤ a) → Function.update (Function.update m rJ (d + 1)) rJRem (2 * n - d - 1) a = m a :=
        fun a ha => by rw [Function.update_of_ne (by rcases ha with h | h <;> omega), Function.update_of_ne (by rcases ha with h | h <;> omega)]
      refine ⟨staticInv_of_upsertFrame hSt hTL.heapStart_ge hmB'
        (upsertFrame_update_scratch (x := rJRem) (v := 2 * n - d - 1) hhs64
          (upsertFrame_update_scratch (x := rJ) (v := d + 1) hhs64 (upsertFrame_refl heapStart m) (by right; right; right; left; exact ⟨by omega, by omega⟩))
          (by right; right; right; left; exact ⟨by omega, by omega⟩)),
        ⟨nd, dep, ?_, ?_, ?_, ?_⟩,
        fun l hl => by rw [hheq _ (by right; unfold baseKey; omega)]; exact hkey l hl, hfr'⟩
      · exact {
          heapStart_ge := hTL.heapStart_ge
          heap_ge := by rw [hheq _ (by left; omega)]; exact hTL.heap_ge
          heap_le := by rw [hheq _ (by left; omega)]; exact hTL.heap_le
          keys_nodup := hTL.keys_nodup
          keys_iff := hTL.keys_iff
          root_mem := by rw [hheq _ (by left; omega)]; exact hTL.root_mem
          root_depth := by rw [hheq _ (by left; omega)]; exact hTL.root_depth
          nodes_bounds := fun p hp => by rw [hheq _ (by left; omega)]; exact hTL.nodes_bounds p hp
          nodes_disj := hTL.nodes_disj
          rec_bounds := fun s hs => by rw [hheq _ (by left; omega)]; exact hTL.rec_bounds s hs
          rec_disj := hTL.rec_disj
          rec_node_disj := hTL.rec_node_disj
          list_head := by
            have hlh := hTL.list_head
            cases keys <;> simpa [hheq rNxtHead (by left; omega)] using hlh
          list_links := fun idx hidx => by
            have := (hTL.rec_bounds keys[idx] (List.getElem_mem hidx)).1
            have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega)]; exact hTL.list_links idx hidx
          rec_weight := fun s hs => by
            have := (hTL.rec_bounds s hs).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega)]; exact hTL.rec_weight s hs
          rec_key := fun s hs l hl => by
            have := (hTL.rec_bounds s hs).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega)]; exact hTL.rec_key s hs l hl
          trie_child := fun p hp hdp c hc => by
            have := (hTL.nodes_bounds p hp).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega)]; exact hTL.trie_child p hp hdp c hc
          trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
            have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1
            have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; omega), hheq _ (by right; omega)]
            exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
          trie_leaf := fun s => by
            rw [hheq _ (by left; omega), ← hTL.trie_leaf s]
            exact trieWalk_congr _ fun j hj hnz => by
              have hle : j ≤ 2 * n := by omega
              rcases trieWalk_step_mem hTL (stateKey s) (fun l _ => stateKey_le s l) j hle with h0 | ⟨hm, _⟩
              · exact absurd h0 hnz
              · have := (hTL.nodes_bounds _ hm).1; have := hTL.heapStart_ge; have := heapBase_ge n
                exact hheq _ (by right; omega)
        }
      · rw [hheq _ (by left; omega)]; exact hpm
      · rw [hheq _ (by left; omega)]; exact hpd
      · rw [hheq _ (by left; omega), hheq _ (by left; omega), hpw]
        exact (trieWalk_congr _ fun j hj hnz => by
          have hle : j ≤ 2 * n := by omega
          rcases trieWalk_step_mem hTL (stateKey t) (fun l _ => stateKey_le t l) j hle with h0 | ⟨hm, _⟩
          · exact absurd h0 hnz
          · have := (hTL.nodes_bounds _ hm).1; have := hTL.heapStart_ge; have := heapBase_ge n
            exact hheq _ (by right; omega)).symm)
    (hbody := fun d hd hc m ⟨⟨hSt, ⟨nd, dep, hTL, hpm, hpd, hpw⟩, hkey, hfr⟩, hmJ, hmJR, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hc
      let ptr := m rTriePtr
      let kd := stateKey t d
      have hkd : kd ≤ n := stateKey_le t d
      have hptr_b := hTL.nodes_bounds ptr hpm
      have hptr_nz : ptr ≠ 0 := by have := hTL.heapStart_ge; have := heapBase_ge n; omega
      have hheap_le_B : m rHeap + (n + 1) ≤ valBound n := by
        have htl := hTL.heap_le
        have hmul1 : (keys.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) =
            keys.length * (2 * n * (n + 1) + (2 * n + 3)) + 2 * n * (n + 1) + (2 * n + 3) := by ring
        have hdmul : (d + 1) * (n + 1) ≤ 2 * n * (n + 1) := Nat.mul_le_mul_right (n + 1) hd
        have hdmul' : d * (n + 1) + (n + 1) = (d + 1) * (n + 1) := by ring
        split_ifs at htl <;> omega
      -- Step 1: arrayLoad rT0 rBaseKey rJ rT1
      have hbk_le : baseKey n + d ≤ valBound n := by
        have hv := valBound_ge_heapBase n; unfold baseKey; unfold heapBase at hv; omega
      have e1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hc.seq_left
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hSt.rBK_eq]; have hv := valBound_ge_heapBase n; unfold baseKey; unfold heapBase at hv; omega)
        (by rw [hmJ]; omega) (by rw [hSt.rBK_eq, hmJ]; exact hbk_le)
        (hSt.memB _) (by rw [hSt.rBK_eq, hmJ]; unfold baseKey; omega)
      rw [hSt.rBK_eq, hmJ, hkey d (by omega)] at e1
      let m₁ := Function.update (Function.update m rT1 (baseKey n + d)) rT0 kd
      have hm1B : MemB n m₁ := memB_update (memB_update hSt.memB hbk_le) (by omega)
      have hm1_eq : ∀ r, r ≠ rT0 → r ≠ rT1 → m₁ r = m r := fun r h1 h2 => by
        dsimp only [m₁]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      -- Step 2: arrayLoad rT2 rTriePtr rT0 rT3
      have hptk_le : ptr + kd ≤ valBound n := by omega
      have hptk_ge : 64 ≤ ptr + kd := by have := hTL.heapStart_ge; have := heapBase_ge n; omega
      have e2 := Exec.arrayLoad (P := P) (B := valBound n) (m := m₁)
        (by simpa [Nat.add_assoc, arrayLoad_len] using hc.seq_right.seq_left)
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hm1_eq _ (by omega) (by omega)]; exact hSt.memB _)
        (by simp [m₁]; omega)
        (by rw [hm1_eq _ (by omega) (by omega)]; simp only [m₁, Function.update_self]; exact hptk_le)
        (hm1B _) (by rw [hm1_eq _ (by omega) (by omega)]; simp only [m₁, Function.update_self]; omega)
      have hm1_ptr : m₁ rTriePtr = ptr := hm1_eq _ (by omega) (by omega)
      have hm1_t0 : m₁ rT0 = kd := by simp [m₁]
      have hm1_ch : m₁ (ptr + kd) = m (ptr + kd) := hm1_eq _ (by omega) (by omega)
      rw [hm1_ptr, hm1_t0, hm1_ch] at e2
      let m₂ := Function.update (Function.update m₁ rT3 (ptr + kd)) rT2 (m (ptr + kd))
      have hm2B : MemB n m₂ := memB_update (memB_update hm1B hptk_le) (hSt.memB _)
      have hm2_eq : ∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → m₂ r = m r := fun r h1 h2 h3 h4 => by
        dsimp only [m₂]; rw [Function.update_of_ne h3, Function.update_of_ne h4, hm1_eq r h1 h2]
      -- Step 3: ifZero rZ rT2 (allocate new node) nop
      have hc_if : Contains P (base + 3 + 4) (.ifZero rZ rT2
          (.seqs [.mov rZ rT2 rHeap, stmtZeroBlock rHeap rNp1 rK rKRem rT4, .add rHeap rHeap rNp1, .arrayStore rTriePtr rT0 rT2 rT4]) .nop) := by
        simpa [Nat.add_assoc, arrayLoad_len, Stmt.seqs] using hc.seq_right.seq_right.seq_left
      by_cases hch0 : m (ptr + kd) = 0
      · -- Must have `t ∉ keys`!
        have ht_not_mem : t ∉ keys := by
          intro hmem
          have hleaf := hTL.trie_leaf t
          simp only [hmem, ↓reduceIte] at hleaf
          have hrec_nz : addrOf t ≠ 0 := by
            have := (hTL.rec_bounds t hmem).1; have := hTL.heapStart_ge; have := heapBase_ge n; omega
          have hstep0 : trieWalk m (m rTrieRoot) (stateKey t) (d + 1) = 0 := by
            dsimp only [trieWalk]; rw [← hpw, if_neg hptr_nz, hch0]
          have hprop0 : ∀ j, d + 1 ≤ j → trieWalk m (m rTrieRoot) (stateKey t) j = 0 := by
            intro j hj
            induction j with
            | zero => omega
            | succ j ihj =>
              by_cases hjeq : j + 1 = d + 1
              · rw [hjeq]; exact hstep0
              · simp only [trieWalk, ihj (by omega), ↓reduceIte]
          have := hprop0 (2 * n + 1) (by omega)
          omega
        -- Execute allocation branch
        have hc_th := hc_if.ifZero_then
        simp only [Stmt.seqs] at hc_th
        let newNode := m rHeap
        -- 3a: mov rT2 rHeap
        have ea1 := Exec.mov (P := P) (B := valBound n) (m := m₂) hc_th.seq_left
          (by omega) (by omega) (by omega)
          (by rw [hm2_eq _ (by omega) (by omega) (by omega) (by omega), hmZ])
          (by rw [hm2_eq _ (by omega) (by omega) (by omega) (by omega)]; omega)
        rw [hm2_eq rHeap (by omega) (by omega) (by omega) (by omega)] at ea1
        let ma1 := Function.update m₂ rT2 newNode
        have hma1B : MemB n ma1 := memB_update hm2B (by omega)
        -- 3b: stmtZeroBlock rHeap rNp1 rK rKRem rT4
        have hzb := hoare_zeroBlock (P := P) (base := base + 3 + 4 + 2 + 0 + 1) (n := n)
          (baseReg := rHeap) (lenReg := rNp1) (idx := rK) (rem := rKRem) (tmp := rT4)
          (N := n + 1) (baseAddr := newNode) (m0 := ma1)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega)
          (by omega)
        rcases hzb (by simpa [Nat.add_assoc, mov_len, Stmt.len] using hc_th.seq_right.seq_left) ma1
          ⟨hma1B,
            by dsimp only [ma1]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega) (by omega) (by omega), hmZ],
            by dsimp only [ma1]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega) (by omega) (by omega), hm1],
            by dsimp only [ma1]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega) (by omega) (by omega)],
            by dsimp only [ma1]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega) (by omega) (by omega), hSt.rNp1_eq],
            fun _ => rfl⟩ with
          ⟨ma2, t_zb, ht_zb, hea2, hma2B, hma2Z, hma21, hma2H, hma2Np1, hma2Zero, hma2Fr⟩
        -- 3c: add rHeap rHeap rNp1
        have ea3 := Exec.add (P := P) (B := valBound n) (m := ma2)
          (by simpa [Nat.add_assoc, mov_len, stmtZeroBlock, forRange_len, Stmt.len] using hc_th.seq_right.seq_right.seq_left)
          (by omega) (by omega) (by omega) (hma2B _) (hma2B _)
        rw [hma2H, hma2Np1] at ea3
        let ma3 := Function.update ma2 rHeap (newNode + (n + 1))
        have hma3B : MemB n ma3 := memB_update hma2B (by omega)
        -- 3d: arrayStore rTriePtr rT0 rT2 rT4
        have hma3_ptr : ma3 rTriePtr = ptr := by
          dsimp only [ma3]; rw [Function.update_of_ne (by omega)]
          rw [hma2Fr _ (by omega) (by omega) (by omega) (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega)]
          dsimp only [ma1]; rw [Function.update_of_ne (by omega), hm2_eq _ (by omega) (by omega) (by omega) (by omega)]
        have hma3_t0 : ma3 rT0 = kd := by
          dsimp only [ma3]; rw [Function.update_of_ne (by omega)]
          rw [hma2Fr _ (by omega) (by omega) (by omega) (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega)]
          simp [ma1, m₂, m₁]
        have hma3_t2 : ma3 rT2 = newNode := by
          dsimp only [ma3]; rw [Function.update_of_ne (by omega)]
          rw [hma2Fr _ (by omega) (by omega) (by omega) (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega)]
          simp [ma1]
        have ea4 := Exec.arrayStore (P := P) (B := valBound n) (m := ma3)
          (by simpa [Nat.add_assoc, mov_len, stmtZeroBlock, forRange_len, Stmt.len] using hc_th.seq_right.seq_right.seq_right)
          (by omega) (by omega) (by omega) (by omega) (by decide)
          (by rw [hma3_ptr]; omega) (by rw [hma3_t0]; omega) (by rw [hma3_t2]; omega)
          (by rw [hma3_ptr, hma3_t0]; exact hptk_le)
        rw [hma3_ptr, hma3_t0, hma3_t2] at ea4
        let ma4 := Function.update (Function.update ma3 rT4 (ptr + kd)) (ptr + kd) newNode
        have hma4B : MemB n ma4 := memB_update (memB_update hma3B hptk_le) (by omega)
        have hif := Exec.ifZero_true (B := valBound n) (m := m₂) hc_if (by omega)
          (by simp [Stmt.len]; omega)
          (by simp [m₂, hch0])
          (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using ea1.seq (hea2.seq (ea3.seq ea4)))
        -- Step 4: mov rTriePtr rT2
        have hma4_Z : ma4 rZ = 0 := by dsimp only [ma4, ma3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hma2Z]
        have hma4_t2 : ma4 rT2 = newNode := by dsimp only [ma4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hma3_t2]
        have e4 := Exec.mov (P := P) (B := valBound n) (m := ma4)
          (by simpa [Nat.add_assoc, arrayLoad_len, stmtZeroBlock, Stmt.seqs, Stmt.len] using hc.seq_right.seq_right.seq_right)
          (by omega) (by omega) (by omega) hma4_Z (by rw [hma4_t2]; omega)
        rw [hma4_t2] at e4
        let m_end := Function.update ma4 rTriePtr newNode
        have hmendB : MemB n m_end := memB_update hma4B (by omega)
        -- Frame preservation for `m_end`
        have hpres_low : ∀ a, a ≠ rHeap → a ≠ rTriePtr → a ≠ rK → a ≠ rKRem →
            a ≠ rT0 → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 → a ≠ rT4 →
            a ≠ ptr + kd → (a < newNode ∨ newNode + (n + 1) ≤ a) → m_end a = m a := by
          intro a h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 hout
          dsimp only [m_end, ma4, ma3]
          rw [Function.update_of_ne h2, Function.update_of_ne h10, Function.update_of_ne h9,
              Function.update_of_ne h1, hma2Fr a h3 h4 h9 hout]
          dsimp only [ma1]; rw [Function.update_of_ne h7, hm2_eq a h5 h6 h7 h8]
        have hfr_end : UpsertFrame heapStart m0 m_end := by
          refine upsertFrame_trans hfr ⟨fun r hlt h1 h2 => ?_, fun r hr => ?_, fun a h1 h2 => ?_⟩
          · exact hpres_low r h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega)
          · exact hpres_low r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; rcases hr with h | h | h <;> omega)
          · exact hpres_low a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by left; have := hTL.heap_ge; omega)
        have hTL' := trieListInv_alloc_internal (m' := m_end)
          (by simpa [ht_not_mem] using hTL) hd hkd hpm hpd hch0
          ⟨by dsimp only [m_end, ma4, ma3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
           hpres_low rTrieRoot (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega),
           hpres_low rNxtHead (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega),
           by dsimp only [m_end, ma4]; rw [Function.update_of_ne (by omega), Function.update_self],
           fun c hc => by
             dsimp only [m_end, ma4, ma3]
             have hne1 : newNode + c ≠ rTriePtr := by have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega
             have hne2 : newNode + c ≠ ptr + kd := by omega
             have hne3 : newNode + c ≠ rT4 := by have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega
             have hne4 : newNode + c ≠ rHeap := by have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega
             rw [Function.update_of_ne hne1, Function.update_of_ne hne2, Function.update_of_ne hne3, Function.update_of_ne hne4]
             exact hma2Zero c (by omega),
           fun a h1 h2 h3 => hpres_low a (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
             (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
             (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
             (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
             (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
             (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
             (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
             (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
             (by have := hTL.heapStart_ge; have := heapBase_ge n; omega) h3 (by left; omega)⟩
        have hTL'' : TrieListInv n heapStart (if t ∈ keys then 0 else (d + 1) * (n + 1)) tbl keys addrOf
            (insert newNode nd) (Function.update dep newNode (d + 1)) m_end := by
          simpa [ht_not_mem, show d * (n + 1) + (n + 1) = (d + 1) * (n + 1) by ring] using hTL'
        have hwalk_d : trieWalk m_end (m_end rTrieRoot) (stateKey t) d = ptr := by
          have hrt : m_end rTrieRoot = m rTrieRoot :=
            hpres_low rTrieRoot (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega)
          rw [hrt, show ptr = trieWalk m (m rTrieRoot) (stateKey t) d from hpw]
          exact trieWalk_congr d fun j hj hnz => by
            rcases trieWalk_step_mem hTL (stateKey t) (fun l _ => stateKey_le t l) j (by omega) with h0 | ⟨hjm, hjd⟩
            · exact absurd h0 hnz
            · have hjb := hTL.nodes_bounds _ hjm
              have hne_pt : trieWalk m (m rTrieRoot) (stateKey t) j ≠ ptr := fun h => by rw [h] at hjd; change dep (m rTriePtr) = j at hjd; omega
              have hne_pk : trieWalk m (m rTrieRoot) (stateKey t) j + stateKey t j ≠ ptr + kd := by
                have := hTL.nodes_disj _ hjm ptr hpm hne_pt; have := stateKey_le t j; omega
              exact hpres_low _ (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
                (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
                (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
                (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
                (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
                (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
                (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
                (by have := hTL.heapStart_ge; have := heapBase_ge n; omega)
                (by have := hTL.heapStart_ge; have := heapBase_ge n; omega) hne_pk (by left; have := stateKey_le t j; omega)
        have hseq := e1.seq (e2.seq (hif.seq e4))
        refine ⟨m_end, 2 + (2 + (1 + (1 + (t_zb + (1 + 2))) + 1)), by omega,
          by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hseq,
          ⟨staticInv_of_upsertFrame hSt hTL.heapStart_ge hmendB (upsertFrame_trans (upsertFrame_refl heapStart m)
            ⟨fun r hlt h1 h2 => hpres_low r h1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega),
             fun r hr => hpres_low r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
              (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; rcases hr with h | h | h <;> omega),
             fun a h1 h2 => hpres_low a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by omega) (by left; have := hTL.heap_ge; omega)⟩),
            ⟨insert newNode nd, Function.update dep newNode (d + 1), hTL'',
              by simp [m_end], by simp [m_end],
              by simp only [trieWalk, hwalk_d, hptr_nz, ↓reduceIte, m_end, Function.update_self];
                 dsimp only [ma4]; rw [Function.update_of_ne (by omega), Function.update_self]⟩,
            fun l hl => by
              have hlt_hs : baseKey n + l < heapStart := by have := hTL.heapStart_ge; unfold baseKey heapBase at *; omega
              have hbk64 : 64 ≤ baseKey n := by unfold baseKey; omega
              rw [hpres_low _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
                (by omega) (by left; have := hTL.heap_ge; omega), hkey l hl],
            hfr_end⟩,
          by rw [hpres_low rJ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega), hmJ],
          by rw [hpres_low rJRem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega), hmJR],
          by dsimp only [m_end]; rw [Function.update_of_ne (by omega), hma4_Z],
          by rw [hpres_low r1 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
              (by left; have := hTL.heap_ge; have := hTL.heapStart_ge; have := heapBase_ge n; omega), hm1]⟩
      · -- `child = m (ptr + kd) ≠ 0`: no allocation, just follow child!
        rcases hTL.trie_child ptr hpm (by rw [hpd]; omega) kd hkd with h0 | ⟨hch_mem, hch_dep⟩
        · exact absurd h0 hch0
        have hm2Z : m₂ rZ = 0 := by rw [hm2_eq _ (by omega) (by omega) (by omega) (by omega), hmZ]
        have hif := Exec.ifZero_false (B := valBound n) (m := m₂) hc_if (by omega) (by omega)
          (by simp [stmtZeroBlock, Stmt.seqs, Stmt.len]; omega)
          (by simp [m₂, hch0]) (hm2B _) hm2Z Exec.nop
        have hm2_t2 : m₂ rT2 = m (ptr + kd) := by simp [m₂]
        have e4 := Exec.mov (P := P) (B := valBound n) (m := m₂)
          (by simpa [Nat.add_assoc, arrayLoad_len, stmtZeroBlock, Stmt.seqs, Stmt.len] using hc.seq_right.seq_right.seq_right)
          (by omega) (by omega) (by omega) hm2Z (by rw [hm2_t2]; exact hSt.memB _)
        rw [hm2_t2] at e4
        let m_end := Function.update m₂ rTriePtr (m (ptr + kd))
        have hmendB : MemB n m_end := memB_update hm2B (hSt.memB _)
        have hheq : ∀ a, (a < 29 ∨ a = rJ ∨ a = rJRem ∨ 50 ≤ a) → m_end a = m a := fun a ha => by
          dsimp only [m_end]
          rw [Function.update_of_ne (by rcases ha with h | h | h | h <;> omega),
              hm2_eq a (by rcases ha with h | h | h | h <;> omega)
                (by rcases ha with h | h | h | h <;> omega)
                (by rcases ha with h | h | h | h <;> omega)
                (by rcases ha with h | h | h | h <;> omega)]
        have hTL' : TrieListInv n heapStart (if t ∈ keys then 0 else (d + 1) * (n + 1)) tbl keys addrOf nd dep m_end := {
          heapStart_ge := hTL.heapStart_ge
          heap_ge := by rw [hheq _ (by left; omega)]; exact hTL.heap_ge
          heap_le := by
            rw [hheq _ (by left; omega)]
            have h1 := hTL.heap_le
            have h2 : d * (n + 1) ≤ (d + 1) * (n + 1) := Nat.mul_le_mul_right _ (Nat.le_succ d)
            split_ifs at h1 ⊢ <;> omega
          keys_nodup := hTL.keys_nodup
          keys_iff := hTL.keys_iff
          root_mem := by rw [hheq _ (by left; omega)]; exact hTL.root_mem
          root_depth := by rw [hheq _ (by left; omega)]; exact hTL.root_depth
          nodes_bounds := fun p hp => by rw [hheq _ (by left; omega)]; exact hTL.nodes_bounds p hp
          nodes_disj := hTL.nodes_disj
          rec_bounds := fun s hs => by rw [hheq _ (by left; omega)]; exact hTL.rec_bounds s hs
          rec_disj := hTL.rec_disj
          rec_node_disj := hTL.rec_node_disj
          list_head := by
            have hlh := hTL.list_head
            cases keys <;> simpa [hheq rNxtHead (by left; omega)] using hlh
          list_links := fun idx hidx => by
            have := (hTL.rec_bounds keys[idx] (List.getElem_mem hidx)).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; right; right; omega)]; exact hTL.list_links idx hidx
          rec_weight := fun s hs => by
            have := (hTL.rec_bounds s hs).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; right; right; omega)]; exact hTL.rec_weight s hs
          rec_key := fun s hs l hl => by
            have := (hTL.rec_bounds s hs).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; right; right; omega)]; exact hTL.rec_key s hs l hl
          trie_child := fun p hp hdp c hc => by
            have := (hTL.nodes_bounds p hp).1; have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; right; right; omega)]; exact hTL.trie_child p hp hdp c hc
          trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
            have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1
            have := hTL.heapStart_ge; have := heapBase_ge n
            rw [hheq _ (by right; right; right; omega), hheq _ (by right; right; right; omega)]
            exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
          trie_leaf := fun s => by
            rw [hheq _ (by left; omega), ← hTL.trie_leaf s]
            exact trieWalk_congr _ fun j hj hnz => by
              rcases trieWalk_step_mem hTL (stateKey s) (fun l _ => stateKey_le s l) j (by omega) with h0 | ⟨hm, _⟩
              · exact absurd h0 hnz
              · have := (hTL.nodes_bounds _ hm).1; have := hTL.heapStart_ge; have := heapBase_ge n
                exact hheq _ (by right; right; right; omega)
        }
        have hfr_end' : UpsertFrame heapStart m0 m_end := by
          refine upsertFrame_trans hfr ⟨fun r hlt _ _ => hheq r (by left; omega), fun r hr => ?_, fun a h1 _ => hheq a (by right; right; right; omega)⟩
          dsimp only [m_end]; rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega)]
          exact hm2_eq r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
            (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
        have hwalk_d : trieWalk m_end (m_end rTrieRoot) (stateKey t) d = ptr := by
          rw [hheq rTrieRoot (by left; omega), show ptr = trieWalk m (m rTrieRoot) (stateKey t) d from hpw]
          exact trieWalk_congr d fun j hj hnz => by
            rcases trieWalk_step_mem hTL (stateKey t) (fun l _ => stateKey_le t l) j (by omega) with h0 | ⟨hm, _⟩
            · exact absurd h0 hnz
            · have := (hTL.nodes_bounds _ hm).1; have := hTL.heapStart_ge; have := heapBase_ge n
              exact hheq _ (by right; right; right; omega)
        have hseq := e1.seq (e2.seq (hif.seq e4))
        refine ⟨m_end, 2 + (2 + (1 + 0 + 1 + 1)), by omega,
          by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hseq,
          ⟨staticInv_of_upsertFrame hSt hTL.heapStart_ge hmendB (upsertFrame_trans (upsertFrame_refl heapStart m)
            ⟨fun r hlt _ _ => hheq r (by left; omega), fun r hr => by
              dsimp only [m_end]; rw [Function.update_of_ne (by rcases hr with h | h | h <;> omega)]
              exact hm2_eq r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
                (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega),
             fun a h1 _ => hheq a (by right; right; right; omega)⟩),
            ⟨nd, dep, hTL', by simp [m_end, hch_mem], by simp only [m_end, Function.update_self, hch_dep]; exact congrArg (· + 1) hpd,
              by simp only [trieWalk, hwalk_d, hptr_nz, ↓reduceIte, m_end, Function.update_self]
                 exact (hheq (ptr + kd) (by right; right; right; omega)).symm⟩,
            fun l hl => by rw [hheq _ (by right; right; right; unfold baseKey; omega), hkey l hl],
            hfr_end'⟩,
          by rw [hheq rJ (by right; left; rfl), hmJ],
          by rw [hheq rJRem (by right; right; left; rfl), hmJR],
          by rw [hheq rZ (by left; omega), hmZ],
          by rw [hheq r1 (by left; omega), hm1]⟩)
  exact hfor.weaken
    (fun m ⟨hSt, hTL, hptr, hkey, h0⟩ =>
      ⟨⟨hSt, ⟨nodes, nodeDepth, by simpa using hTL, by rw [hptr]; exact hTL.root_mem,
        by rw [hptr]; exact hTL.root_depth, hptr⟩, hkey,
        ⟨fun r _ _ _ => h0 r, fun r _ => h0 r, fun a _ _ => h0 a⟩⟩,
        hSt.r2N_eq, hSt.rZ_eq, hSt.r1_eq⟩)
    (fun m ⟨⟨hSt, ⟨nd, dep, hTL, hpm, hpd, hpw⟩, _, hfr⟩, _, _, _, _⟩ =>
      ⟨hSt, nd, dep, hTL, hpm, hpd, hpw, hfr⟩)
    (by
      have : 2 * n * (6 * n + 24 + 4) = 12 * n * n + 56 * n := by ring
      omega)

/-- Helper: allocating a new record at `recAddr = m rHeap` and linking `m' (ptr + klast) := recAddr`
    preserves `TrieListInv` and resets `slack` to `0`. -/
private lemma trieListInv_alloc_record {n heapStart ptr : ℕ}
    {tbl : DPState n → ℕ} {keys : List (DPState n)} {addrOf : DPState n → ℕ}
    {nd : Finset ℕ} {dep : ℕ → ℕ} {t : DPState n} {w : ℕ} {m m' : ℕ → ℕ}
    (hTL : TrieListInv n heapStart (2 * n * (n + 1)) tbl keys addrOf nd dep m)
    (hmem : t ∉ keys) (hw_pos : 0 < w)
    (hpm : ptr ∈ nd) (hpd : dep ptr = 2 * n)
    (hpw : ptr = trieWalk m (m rTrieRoot) (stateKey t) (2 * n))
    (hnew : let recAddr := m rHeap; let klast := stateKey t (2 * n)
      m' rHeap = recAddr + (2 * n + 3) ∧
      m' rTrieRoot = m rTrieRoot ∧
      m' rNxtHead = recAddr ∧
      m' recAddr = m rNxtHead ∧
      m' (recAddr + 1) = w ∧
      (∀ l < 2 * n + 1, m' (recAddr + 2 + l) = stateKey t l) ∧
      m' (ptr + klast) = recAddr ∧
      (∀ a, heapStart ≤ a → a < recAddr → a ≠ ptr + klast → m' a = m a)) :
    let recAddr := m rHeap
    TrieListInv n heapStart 0 (Function.update tbl t (tbl t + w)) (t :: keys)
      (Function.update addrOf t recAddr) nd dep m' := by
  intro recAddr
  let klast := stateKey t (2 * n)
  have hklast : klast ≤ n := stateKey_le t (2 * n)
  rcases hnew with ⟨hH, hrt, hNxt, hLink, hW, hKey, hLeaf, hPres⟩
  have htbl_t0 : tbl t = 0 := by
    by_contra hne; exact hmem ((hTL.keys_iff t).2 (Nat.pos_of_ne_zero hne))
  have hrec_ge : heapStart ≤ recAddr := by have := hTL.heap_ge; omega
  have hptr_b := hTL.nodes_bounds ptr hpm
  have hptr_nz : ptr ≠ 0 := by have := hTL.heapStart_ge; have := heapBase_ge n; omega
  exact {
    heapStart_ge := hTL.heapStart_ge
    heap_ge := by have := hTL.heap_ge; omega
    heap_le := by
      have h1 := hTL.heap_le
      have h2 : (keys.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) =
          keys.length * (2 * n * (n + 1) + (2 * n + 3)) + 2 * n * (n + 1) + (2 * n + 3) := by ring
      simp only [List.length_cons, Nat.add_zero]
      omega
    keys_nodup := List.nodup_cons.2 ⟨hmem, hTL.keys_nodup⟩
    keys_iff := fun s => by
      by_cases hst : s = t
      · subst hst; simp [hw_pos]
      · rw [Function.update_of_ne hst]; simp [hst, hTL.keys_iff s]
    root_mem := by rw [hrt]; exact hTL.root_mem
    root_depth := by rw [hrt]; exact hTL.root_depth
    nodes_bounds := fun p hp => by have := hTL.nodes_bounds p hp; exact ⟨this.1, by omega, this.2.2⟩
    nodes_disj := hTL.nodes_disj
    rec_bounds := fun s hs => by
      by_cases hst : s = t
      · subst hst; simp only [Function.update_self]; exact ⟨hrec_ge, by omega⟩
      · simp only [List.mem_cons, hst, false_or] at hs
        rw [Function.update_of_ne hst]
        have := hTL.rec_bounds s hs; exact ⟨this.1, by omega⟩
    rec_disj := fun s₁ hs₁ s₂ hs₂ hne => by
      by_cases h1 : s₁ = t
      · subst h1
        have h2 : s₂ ≠ s₁ := hne.symm
        simp only [List.mem_cons, h2, false_or] at hs₂
        rw [Function.update_self, Function.update_of_ne h2]
        right; exact (hTL.rec_bounds s₂ hs₂).2
      · by_cases h2 : s₂ = t
        · subst h2
          simp only [List.mem_cons, h1, false_or] at hs₁
          rw [Function.update_self, Function.update_of_ne h1]
          left; exact (hTL.rec_bounds s₁ hs₁).2
        · simp only [List.mem_cons, h1, h2, false_or] at hs₁ hs₂
          rw [Function.update_of_ne h1, Function.update_of_ne h2]
          exact hTL.rec_disj s₁ hs₁ s₂ hs₂ hne
    rec_node_disj := fun s hs p hp => by
      have hpb := hTL.nodes_bounds p hp
      by_cases hst : s = t
      · subst hst; rw [Function.update_self]; right; exact hpb.2.1
      · simp only [List.mem_cons, hst, false_or] at hs
        rw [Function.update_of_ne hst]; exact hTL.rec_node_disj s hs p hp
    list_head := by simp only [Function.update_self]; exact hNxt
    list_links := fun idx hidx => by
      cases idx with
      | zero =>
        simp only [List.getElem_cons_zero, Function.update_self]
        cases keys with
        | nil =>
          simp only [List.length_cons, List.length_nil, Nat.lt_irrefl, ↓reduceDIte]
          exact hLink.trans hTL.list_head
        | cons k ks' =>
          simp only [List.length_cons, Nat.zero_add, List.getElem_cons_succ, List.getElem_cons_zero]
          have hkt : k ≠ t := fun h => hmem (by simp [h])
          rw [Function.update_of_ne hkt]
          exact hLink.trans hTL.list_head
      | succ idx' =>
        have hidx' : idx' < keys.length := by simpa using hidx
        have hne_t : keys[idx'] ≠ t := fun h => hmem (h ▸ List.getElem_mem hidx')
        have hrb_i := hTL.rec_bounds keys[idx'] (List.getElem_mem hidx')
        have hdj_p := hTL.rec_node_disj keys[idx'] (List.getElem_mem hidx') ptr hpm
        simp only [List.getElem_cons_succ, Function.update_of_ne hne_t]
        rw [hPres _ hrb_i.1 (by omega) (by omega)]
        have hll := hTL.list_links idx' hidx'
        by_cases hnxt : idx' + 1 < keys.length
        · have hne_t2 : keys[idx' + 1] ≠ t := fun h => hmem (h ▸ List.getElem_mem hnxt)
          simp only [List.length_cons, Nat.add_lt_add_iff_right, hnxt, ↓reduceDIte,
            Function.update_of_ne hne_t2] at hll ⊢
          exact hll
        · simp only [List.length_cons, Nat.add_lt_add_iff_right, hnxt, ↓reduceDIte] at hll ⊢
          exact hll
    rec_weight := fun s hs => by
      by_cases hst : s = t
      · subst hst; simp only [Function.update_self, htbl_t0, Nat.zero_add]; exact hW
      · simp only [List.mem_cons, hst, false_or] at hs
        have hrb_s := hTL.rec_bounds s hs
        have hdj_p := hTL.rec_node_disj s hs ptr hpm
        rw [Function.update_of_ne hst, Function.update_of_ne hst, hPres _ (by omega) (by omega) (by omega)]
        exact hTL.rec_weight s hs
    rec_key := fun s hs l hl => by
      by_cases hst : s = t
      · subst hst; simp only [Function.update_self]; exact hKey l hl
      · simp only [List.mem_cons, hst, false_or] at hs
        have hrb_s := hTL.rec_bounds s hs
        have hdj_p := hTL.rec_node_disj s hs ptr hpm
        rw [Function.update_of_ne hst, hPres _ (by omega) (by omega) (by omega)]
        exact hTL.rec_key s hs l hl
    trie_child := fun p hp hdp c hc => by
      have hpb := hTL.nodes_bounds p hp
      have hne_pk : p + c ≠ ptr + klast := by
        have hne_p : p ≠ ptr := fun h => by rw [h, hpd] at hdp; omega
        have := hTL.nodes_disj p hp ptr hpm hne_p; omega
      rw [hPres _ (by omega) (by omega) hne_pk]
      exact hTL.trie_child p hp hdp c hc
    trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
      have hpb₁ := hTL.nodes_bounds p₁ hp₁; have hpb₂ := hTL.nodes_bounds p₂ hp₂
      have hne₁ : p₁ + c₁ ≠ ptr + klast := by
        have hne_p : p₁ ≠ ptr := fun h => by rw [h, hpd] at hd₁; omega
        have := hTL.nodes_disj p₁ hp₁ ptr hpm hne_p; omega
      have hne₂ : p₂ + c₂ ≠ ptr + klast := by
        have hne_p : p₂ ≠ ptr := fun h => by rw [h, hpd] at hd₂; omega
        have := hTL.nodes_disj p₂ hp₂ ptr hpm hne_p; omega
      rw [hPres _ (by omega) (by omega) hne₁, hPres _ (by omega) (by omega) hne₂]
      exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
    trie_leaf := fun s => by
      have hwalk_2n : trieWalk m' (m' rTrieRoot) (stateKey s) (2 * n) =
          trieWalk m (m rTrieRoot) (stateKey s) (2 * n) := by
        rw [hrt]
        exact trieWalk_congr (2 * n) fun j hj hnz => by
          rcases trieWalk_step_mem hTL (stateKey s) (fun l _ => stateKey_le s l) j (by omega) with h0 | ⟨hm, hjd⟩
          · exact absurd h0 hnz
          · have hpb := hTL.nodes_bounds _ hm
            have hne_p : trieWalk m (m rTrieRoot) (stateKey s) j ≠ ptr := fun h => by rw [h, hpd] at hjd; omega
            have hdj := hTL.nodes_disj _ hm ptr hpm hne_p
            have := stateKey_le s j
            exact hPres _ (by omega) (by omega) (by omega)
      by_cases hst : s = t
      · subst hst
        simp only [List.mem_cons, true_or, ↓reduceIte, Function.update_self]
        dsimp only [trieWalk]
        rw [hwalk_2n, ← hpw, if_neg hptr_nz]
        exact hLeaf
      · simp only [List.mem_cons, hst, false_or, Function.update_of_ne hst]
        rw [← hTL.trie_leaf s]
        dsimp only [trieWalk]
        rw [hwalk_2n]
        by_cases h0 : trieWalk m (m rTrieRoot) (stateKey s) (2 * n) = 0
        · simp [h0]
        · rw [if_neg h0, if_neg h0]
          rcases trieWalk_step_mem hTL (stateKey s) (fun l _ => stateKey_le s l) (2 * n) le_rfl with h0' | ⟨hm, _⟩
          · exact absurd h0' h0
          · have hpb := hTL.nodes_bounds _ hm
            have hne_pk : trieWalk m (m rTrieRoot) (stateKey s) (2 * n) + stateKey s (2 * n) ≠ ptr + klast := by
              intro heq
              by_cases hpeq : trieWalk m (m rTrieRoot) (stateKey s) (2 * n) = ptr
              · have hkeq : stateKey s (2 * n) = klast := by omega
                have hprefix := trieWalk_inj hTL (stateKey s) (stateKey t)
                  (fun l _ => stateKey_le s l) (fun l _ => stateKey_le t l) (2 * n) le_rfl
                  (by rw [hpeq]; exact hptr_nz) (by rw [hpeq, hpw])
                have hall : ∀ d < 2 * n + 1, stateKey s d = stateKey t d := fun d hd => by
                  by_cases hlt : d < 2 * n
                  · exact hprefix d hlt
                  · have : d = 2 * n := by omega
                    rw [this]; exact hkeq
                exact hst (stateKey_inj hall)
              · have hdj := hTL.nodes_disj _ hm ptr hpm hpeq
                have := stateKey_le s (2 * n); omega
            have := stateKey_le s (2 * n)
            exact hPres _ (by omega) (by omega) hne_pk
  }

set_option maxHeartbeats 2000000 in
/-- Full Hoare spec for `progTrieUpsert`: upserts key `t` (stored at `baseKey n`) with positive
    weight `w = m rAddW` into the `(n + 1)`-ary trie / linked list. -/
theorem hoare_trieUpsert {P : List Instr} {base n heapStart : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    {tbl : DPState n → ℕ} {keys : List (DPState n)} {addrOf : DPState n → ℕ}
    {nodes : Finset ℕ} {nodeDepth : ℕ → ℕ} {t : DPState n} {w : ℕ} {m0 : ℕ → ℕ}
    (hbl : base + 70 ≤ valBound n)
    (hw_pos : 0 < w) (hw_sum : tbl t + w ≤ valBound n)
    (hheap_cap : heapStart + (n + 1) + (keys.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) ≤ valBound n) :
    Hoare P base (valBound n) progTrieUpsert
      (fun m => StaticInv n R B m ∧
        TrieListInv n heapStart 0 tbl keys addrOf nodes nodeDepth m ∧
        m rAddW = w ∧
        (∀ d < 2 * n + 1, m (baseKey n + d) = stateKey t d) ∧
        ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧
        ∃ keys' addrOf' nodes' nodeDepth',
          keys' = (if t ∈ keys then keys else t :: keys) ∧
          TrieListInv n heapStart 0 (Function.update tbl t (tbl t + w)) keys' addrOf' nodes' nodeDepth' m ∧
          UpsertFrame heapStart m0 m)
      (12 * n * n + 80 * n + 50) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNp1 : rNp1 = 4 := rfl; have hrBK : rBaseKey = 15 := rfl; have hrHeap : rHeap = 17 := rfl
  have hrNxt : rNxtHead = 23 := rfl; have hrRoot : rTrieRoot = 24 := rfl
  have hrAddW : rAddW = 28 := rfl; have hrPtr : rTriePtr = 29 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrK : rK = 34 := rfl; have hrKRem : rKRem = 35 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT2 : rT2 = 38 := rfl; have hrT3 : rT3 = 39 := rfl
  have hrT4 : rT4 = 40 := rfl; have hrT5 : rT5 = 41 := rfl
  have hr2N : r2N = 54 := rfl; have hrKL : rKeyLen = 5 := rfl; have hrRW : rRecW = 6 := rfl
  intro hc m ⟨hSt, hTL, hmW, hkey, hm0⟩
  have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
  have hbk64 : 64 ≤ baseKey n := by unfold baseKey; omega
  have hbk_lt : ∀ l < 2 * n + 1, baseKey n + l < heapStart := fun l hl => by
    have := hTL.heapStart_ge; unfold baseKey heapBase at *; omega
  -- Step 1: mov rZ rTriePtr rTrieRoot
  simp only [progTrieUpsert, Stmt.seqs] at hc
  have e1 := Exec.mov (P := P) (B := valBound n) (m := m) hc.seq_left
    (by omega) (by omega) (by omega) hSt.rZ_eq (hSt.memB _)
  let m1 := Function.update m rTriePtr (m rTrieRoot)
  have hm1B : MemB n m1 := memB_update hSt.memB (hSt.memB _)
  have hfr1 : UpsertFrame heapStart m0 m1 := by
    have hfr0 : UpsertFrame heapStart m0 m := ⟨fun r _ _ _ => hm0 r, fun r _ => hm0 r, fun a _ _ => hm0 a⟩
    exact upsertFrame_update_scratch (x := rTriePtr) (v := m rTrieRoot) hhs64 hfr0 (by right; right; left; rfl)
  have hfr1_self : UpsertFrame heapStart m m1 :=
    upsertFrame_update_scratch (x := rTriePtr) (v := m rTrieRoot) hhs64 (upsertFrame_refl heapStart m) (by right; right; left; rfl)
  have hSt1 : StaticInv n R B m1 := staticInv_of_upsertFrame hSt hTL.heapStart_ge hm1B hfr1_self
  have hTL1 : TrieListInv n heapStart 0 tbl keys addrOf nodes nodeDepth m1 := {
    heapStart_ge := hTL.heapStart_ge
    heap_ge := by simp only [m1, Function.update_of_ne (by omega : rHeap ≠ rTriePtr)]; exact hTL.heap_ge
    heap_le := by simp only [m1, Function.update_of_ne (by omega : rHeap ≠ rTriePtr)]; exact hTL.heap_le
    keys_nodup := hTL.keys_nodup
    keys_iff := hTL.keys_iff
    root_mem := by simp only [m1, Function.update_of_ne (by omega : rTrieRoot ≠ rTriePtr)]; exact hTL.root_mem
    root_depth := by simp only [m1, Function.update_of_ne (by omega : rTrieRoot ≠ rTriePtr)]; exact hTL.root_depth
    nodes_bounds := fun p hp => by simp only [m1, Function.update_of_ne (by omega : rHeap ≠ rTriePtr)]; exact hTL.nodes_bounds p hp
    nodes_disj := hTL.nodes_disj
    rec_bounds := fun s hs => by simp only [m1, Function.update_of_ne (by omega : rHeap ≠ rTriePtr)]; exact hTL.rec_bounds s hs
    rec_disj := hTL.rec_disj
    rec_node_disj := hTL.rec_node_disj
    list_head := by have hlh := hTL.list_head; cases keys <;> simpa [m1, Function.update_of_ne (by omega : rNxtHead ≠ rTriePtr)] using hlh
    list_links := fun idx hidx => by
      have := (hTL.rec_bounds keys[idx] (List.getElem_mem hidx)).1
      simp only [m1, Function.update_of_ne (by omega : addrOf keys[idx] ≠ rTriePtr)]
      exact hTL.list_links idx hidx
    rec_weight := fun s hs => by
      have := (hTL.rec_bounds s hs).1
      simp only [m1, Function.update_of_ne (by omega : addrOf s + 1 ≠ rTriePtr)]
      exact hTL.rec_weight s hs
    rec_key := fun s hs l hl => by
      have := (hTL.rec_bounds s hs).1
      simp only [m1, Function.update_of_ne (by omega : addrOf s + 2 + l ≠ rTriePtr)]
      exact hTL.rec_key s hs l hl
    trie_child := fun p hp hdp c hc => by
      have := (hTL.nodes_bounds p hp).1
      simp only [m1, Function.update_of_ne (by omega : p + c ≠ rTriePtr)]
      exact hTL.trie_child p hp hdp c hc
    trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
      have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1
      simp only [m1, Function.update_of_ne (by omega : p₁ + c₁ ≠ rTriePtr), Function.update_of_ne (by omega : p₂ + c₂ ≠ rTriePtr)]
      exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
    trie_leaf := fun s => by
      simp only [m1, Function.update_of_ne (by omega : rTrieRoot ≠ rTriePtr)]
      rw [← hTL.trie_leaf s]
      exact trieWalk_congr _ fun j hj hnz => by
        rcases trieWalk_step_mem hTL (stateKey s) (fun l _ => stateKey_le s l) j (by omega) with h0 | ⟨hm, _⟩
        · exact absurd h0 hnz
        · have := (hTL.nodes_bounds _ hm).1
          exact Function.update_of_ne (by omega) _ _
  }
  -- Step 2: trieWalkLoop
  have hwalk := hoare_trieWalkLoop (P := P) (base := base + 1) (n := n) (heapStart := heapStart)
    (R := R) (B := B) (tbl := tbl) (keys := keys) (addrOf := addrOf)
    (nodes := nodes) (nodeDepth := nodeDepth) (t := t) (m0 := m1)
    (by omega) hheap_cap
  rcases hwalk (by simpa [trieWalkLoop, Stmt.seqs, mov_len, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_left) m1
    ⟨hSt1, hTL1, by simp [m1],
     fun d hd => by simp only [m1, Function.update_of_ne (by omega : baseKey n + d ≠ rTriePtr)]; exact hkey d hd,
     fun _ => rfl⟩ with
    ⟨m2, t_w, ht_w, ew, hSt2, nd, dep, hTL2, hpm2, hpd2, hpw2, hfr2⟩
  have hfr_m0_m2 : UpsertFrame heapStart m0 m2 := upsertFrame_trans hfr1 hfr2
  have hm2W : m2 rAddW = w := by rw [hfr_m0_m2.1 rAddW (by omega) (by omega) (by omega), ← hm0, hmW]
  have hkey2 : ∀ d < 2 * n + 1, m2 (baseKey n + d) = stateKey t d := fun d hd => by
    rw [hfr_m0_m2.2.2 (baseKey n + d) (by omega) (hbk_lt d hd), ← hm0, hkey d hd]
  -- Step 3: arrayLoad rT0 rBaseKey r2N rT1
  let ptr := m2 rTriePtr
  let klast := stateKey t (2 * n)
  have hklast : klast ≤ n := stateKey_le t (2 * n)
  have hptr_b := hTL2.nodes_bounds ptr hpm2
  have hptr_nz : ptr ≠ 0 := by omega
  have hbk2n_le : baseKey n + 2 * n ≤ valBound n := by have := hbk_lt (2 * n) (by omega); omega
  have hc_rest := hc.seq_right.seq_right
  have e3 := Exec.arrayLoad (P := P) (B := valBound n) (m := m2)
    (by simpa [trieWalkLoop, stmtZeroBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_rest.seq_left)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hSt2.rBK_eq]; unfold baseKey; have := valBound_ge_heapBase n; unfold heapBase at this; omega)
    (by rw [hSt2.r2N_eq]; omega)
    (by rw [hSt2.rBK_eq, hSt2.r2N_eq]; exact hbk2n_le)
    (hSt2.memB _) (by rw [hSt2.rBK_eq, hSt2.r2N_eq]; omega)
  rw [hSt2.rBK_eq, hSt2.r2N_eq, hkey2 (2 * n) (by omega)] at e3
  let m3 := Function.update (Function.update m2 rT1 (baseKey n + 2 * n)) rT0 klast
  have hm3B : MemB n m3 := memB_update (memB_update hSt2.memB hbk2n_le) (by omega)
  have hm3_eq : ∀ r, r ≠ rT0 → r ≠ rT1 → m3 r = m2 r := fun r h1 h2 => by
    dsimp only [m3]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
  -- Step 4: arrayLoad rT2 rTriePtr rT0 rT3
  have hheap2_le_B : m2 rHeap ≤ valBound n := by
    have h1 := hTL2.heap_le
    have h2 : (keys.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) =
        keys.length * (2 * n * (n + 1) + (2 * n + 3)) + 2 * n * (n + 1) + (2 * n + 3) := by ring
    split_ifs at h1 <;> omega
  have hptk_le : ptr + klast ≤ valBound n := by omega
  have e4 := Exec.arrayLoad (P := P) (B := valBound n) (m := m3)
    (by simpa [trieWalkLoop, stmtZeroBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_rest.seq_right.seq_left)
    (by omega) (by omega) (by omega) (by omega)
    (by rw [hm3_eq _ (by omega) (by omega)]; exact hSt2.memB _)
    (by simp [m3]; omega)
    (by rw [hm3_eq _ (by omega) (by omega)]; simp only [m3, Function.update_self]; exact hptk_le)
    (hm3B _) (by rw [hm3_eq _ (by omega) (by omega)]; simp only [m3, Function.update_self]; omega)
  have hm3_ptr : m3 rTriePtr = ptr := hm3_eq _ (by omega) (by omega)
  have hm3_t0 : m3 rT0 = klast := by simp [m3]
  have hm3_ch : m3 (ptr + klast) = m2 (ptr + klast) := hm3_eq _ (by omega) (by omega)
  rw [hm3_ptr, hm3_t0, hm3_ch] at e4
  let m4 := Function.update (Function.update m3 rT3 (ptr + klast)) rT2 (m2 (ptr + klast))
  have hm4B : MemB n m4 := memB_update (memB_update hm3B hptk_le) (hSt2.memB _)
  have hm4_eq : ∀ r, r ≠ rT0 → r ≠ rT1 → r ≠ rT2 → r ≠ rT3 → m4 r = m2 r := fun r h1 h2 h3 h4 => by
    dsimp only [m4]; rw [Function.update_of_ne h3, Function.update_of_ne h4, hm3_eq r h1 h2]
  -- Leaf characterization: `m2 (ptr + klast) = if t ∈ keys then addrOf t else 0`
  have hleaf_val : m2 (ptr + klast) = if t ∈ keys then addrOf t else 0 := by
    have htl := hTL2.trie_leaf t
    have hstep : trieWalk m2 (m2 rTrieRoot) (stateKey t) (2 * n + 1) = m2 (ptr + klast) := by
      dsimp only [trieWalk]; rw [← hpw2, if_neg hptr_nz]
    rw [← hstep, htl]
  -- Step 5: ifZero rZ rT2 (allocate new record) (update existing record)
  have hc_if := hc_rest.seq_right.seq_right
  by_cases hmem : t ∈ keys
  · -- Existing record: `m2 (ptr + klast) = addrOf t ≠ 0`
    have hrec_eq : m2 (ptr + klast) = addrOf t := by simpa [hmem] using hleaf_val
    have hrb := hTL2.rec_bounds t hmem
    have hrec_nz : addrOf t ≠ 0 := by omega
    have hc_el := hc_if.ifZero_else
    -- 5e1: add rT3 rT2 r1
    have hrec1_le : addrOf t + 1 ≤ valBound n := by omega
    have ee1 := Exec.add (P := P) (B := valBound n) (m := m4) hc_el.seq_left
      (by omega) (by omega) (by omega)
      (by simp [m4, hrec_eq]; omega)
      (by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), hSt2.r1_eq]; omega)
    rw [show m4 rT2 = addrOf t by simp [m4, hrec_eq],
        show m4 r1 = 1 by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), hSt2.r1_eq]] at ee1
    let me1 := Function.update m4 rT3 (addrOf t + 1)
    have hme1B : MemB n me1 := memB_update hm4B hrec1_le
    -- 5e2: load rT4 rT3
    have hme1_w : me1 (addrOf t + 1) = tbl t := by
      dsimp only [me1]; rw [Function.update_of_ne (by omega), hm4_eq _ (by omega) (by omega) (by omega) (by omega)]
      exact hTL2.rec_weight t hmem
    have ee2 := Exec.load (P := P) (B := valBound n) (m := me1) hc_el.seq_right.seq_left
      (by omega) (by omega) (by simp [me1]; exact hrec1_le)
      (by rw [show me1 rT3 = addrOf t + 1 by simp [me1], hme1_w]; omega)
    rw [show me1 rT3 = addrOf t + 1 by simp [me1], hme1_w] at ee2
    let me2 := Function.update me1 rT4 (tbl t)
    have hme2B : MemB n me2 := memB_update hme1B (by omega)
    -- 5e3: add rT4 rT4 rAddW
    have hme2_W : me2 rAddW = w := by
      dsimp only [me2, me1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hm4_eq _ (by omega) (by omega) (by omega) (by omega), hm2W]
    have ee3 := Exec.add (P := P) (B := valBound n) (m := me2) hc_el.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega) (by simp [me2]; omega) (by rw [hme2_W]; omega)
    rw [show me2 rT4 = tbl t by simp [me2], hme2_W] at ee3
    let me3 := Function.update me2 rT4 (tbl t + w)
    have hme3B : MemB n me3 := memB_update hme2B hw_sum
    -- 5e4: store rT3 rT4
    have hme3_t3 : me3 rT3 = addrOf t + 1 := by
      dsimp only [me3, me2, me1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self]
    have ee4 := Exec.store (P := P) (B := valBound n) (m := me3) hc_el.seq_right.seq_right.seq_right
      (by omega) (by omega) (by rw [hme3_t3]; exact hrec1_le) (by simp [me3]; exact hw_sum)
    rw [hme3_t3, show me3 rT4 = tbl t + w by simp [me3]] at ee4
    let m_end := Function.update me3 (addrOf t + 1) (tbl t + w)
    have hmendB : MemB n m_end := memB_update hme3B hw_sum
    have hpres : ∀ a, a ≠ rT0 → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 → a ≠ rT4 → a ≠ addrOf t + 1 → m_end a = m2 a := by
      intro a h0 h1 h2 h3 h4 h5
      dsimp only [m_end, me3, me2, me1]
      rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h4,
          Function.update_of_ne h3, hm4_eq a h0 h1 h2 h3]
    have hmendZ : m_end rZ = 0 := by rw [hpres rZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt2.rZ_eq]
    have hif := Exec.ifZero_false (B := valBound n) (m := m4) (m' := m_end)
      (by simpa [trieWalkLoop, stmtZeroBlock, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_if)
      (by omega) (by omega) (by simp [Stmt.len]; omega)
      (by simp [m4, hrec_eq, hrec_nz]) (hm4B _) hmendZ
      (by simpa [stmtZeroBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using ee1.seq (ee2.seq (ee3.seq ee4)))
    have hfr_2e : UpsertFrame heapStart m2 m_end :=
      ⟨fun r hlt _ _ => hpres r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
       fun r hr => hpres r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
         (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
         (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega),
       fun a h1 h2 => hpres a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩
    have hTL_end : TrieListInv n heapStart 0 (Function.update tbl t (tbl t + w)) keys addrOf nd dep m_end := {
      heapStart_ge := hTL2.heapStart_ge
      heap_ge := by rw [hpres rHeap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hTL2.heap_ge
      heap_le := by rw [hpres rHeap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; simpa [hmem] using hTL2.heap_le
      keys_nodup := hTL2.keys_nodup
      keys_iff := fun s => by
        by_cases hst : s = t
        · subst hst; simp [hmem, hw_pos]
        · rw [Function.update_of_ne hst]; exact hTL2.keys_iff s
      root_mem := by rw [hpres rTrieRoot (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hTL2.root_mem
      root_depth := by rw [hpres rTrieRoot (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hTL2.root_depth
      nodes_bounds := fun p hp => by rw [hpres rHeap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hTL2.nodes_bounds p hp
      nodes_disj := hTL2.nodes_disj
      rec_bounds := fun s hs => by rw [hpres rHeap (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hTL2.rec_bounds s hs
      rec_disj := hTL2.rec_disj
      rec_node_disj := hTL2.rec_node_disj
      list_head := by have hlh := hTL2.list_head; cases keys <;> simpa [hpres rNxtHead (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)] using hlh
      list_links := fun idx hidx => by
        have hrb_i := hTL2.rec_bounds keys[idx] (List.getElem_mem hidx)
        have hne : addrOf keys[idx] ≠ addrOf t + 1 := by
          by_cases heq : keys[idx] = t
          · rw [heq]; omega
          · have := hTL2.rec_disj keys[idx] (List.getElem_mem hidx) t hmem heq; omega
        rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) hne]
        exact hTL2.list_links idx hidx
      rec_weight := fun s hs => by
        by_cases hst : s = t
        · subst hst; simp [m_end]
        · have hrb_s := hTL2.rec_bounds s hs
          have hdj := hTL2.rec_disj s hs t hmem hst
          rw [Function.update_of_ne hst, hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hTL2.rec_weight s hs
      rec_key := fun s hs l hl => by
        have hrb_s := hTL2.rec_bounds s hs
        have hne : addrOf s + 2 + l ≠ addrOf t + 1 := by
          by_cases hst : s = t
          · rw [hst]; omega
          · have := hTL2.rec_disj s hs t hmem hst; omega
        rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) hne]
        exact hTL2.rec_key s hs l hl
      trie_child := fun p hp hdp c hc => by
        have hpb := hTL2.nodes_bounds p hp
        have hdj := hTL2.rec_node_disj t hmem p hp
        rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hTL2.trie_child p hp hdp c hc
      trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
        have hpb₁ := hTL2.nodes_bounds p₁ hp₁; have hpb₂ := hTL2.nodes_bounds p₂ hp₂
        have hdj₁ := hTL2.rec_node_disj t hmem p₁ hp₁; have hdj₂ := hTL2.rec_node_disj t hmem p₂ hp₂
        rw [hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hTL2.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
      trie_leaf := fun s => by
        rw [hpres rTrieRoot (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), ← hTL2.trie_leaf s]
        exact trieWalk_congr _ fun j hj hnz => by
          rcases trieWalk_step_mem hTL2 (stateKey s) (fun l _ => stateKey_le s l) j (by omega) with h0 | ⟨hm, _⟩
          · exact absurd h0 hnz
          · have hpb := hTL2.nodes_bounds _ hm
            have hdj := hTL2.rec_node_disj t hmem _ hm
            have := stateKey_le s j
            exact hpres _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    }
    have hseq := e1.seq (ew.seq (e3.seq (e4.seq hif)))
    exact ⟨m_end, 1 + (t_w + (2 + (2 + (1 + (1 + (1 + (1 + 1))) + 1)))), by omega,
      by simpa [progTrieUpsert, trieWalkLoop, stmtZeroBlock, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hseq,
      staticInv_of_upsertFrame hSt2 hTL2.heapStart_ge hmendB hfr_2e,
      keys, addrOf, nd, dep, by simp [hmem], hTL_end, upsertFrame_trans hfr_m0_m2 hfr_2e⟩
  · -- New record: `m2 (ptr + klast) = 0`, allocate at `rec = m2 rHeap`
    have hrec_z : m2 (ptr + klast) = 0 := by simpa [hmem] using hleaf_val
    have htbl_t0 : tbl t = 0 := by
      by_contra hne; exact hmem ((hTL2.keys_iff t).2 (Nat.pos_of_ne_zero hne))
    have hheap_le2 : m2 rHeap ≤ heapStart + (n + 1) + keys.length * (2 * n * (n + 1) + (2 * n + 3)) + 2 * n * (n + 1) := by
      simpa [hmem] using hTL2.heap_le
    let recAddr := m2 rHeap
    have hrec_ge : heapStart ≤ recAddr := by have := hTL2.heap_ge; omega
    have hrec_end_le : recAddr + (2 * n + 3) ≤ heapStart + (n + 1) + (keys.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) := by
      have : (keys.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) =
          keys.length * (2 * n * (n + 1) + (2 * n + 3)) + 2 * n * (n + 1) + (2 * n + 3) := by ring
      omega
    have hrec_B : recAddr + (2 * n + 3) ≤ valBound n := le_trans hrec_end_le hheap_cap
    have hc_th := hc_if.ifZero_then
    -- 5t1: mov rZ rT2 rHeap
    have hm4Z : m4 rZ = 0 := by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), hSt2.rZ_eq]
    have et1 := Exec.mov (P := P) (B := valBound n) (m := m4) hc_th.seq_left
      (by omega) (by omega) (by omega) hm4Z (by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega)]; omega)
    rw [hm4_eq rHeap (by omega) (by omega) (by omega) (by omega)] at et1
    let mt1 := Function.update m4 rT2 recAddr
    have hmt1B : MemB n mt1 := memB_update hm4B (by omega)
    -- 5t2: store rT2 rNxtHead
    have hmt1_nxt : mt1 rNxtHead = m2 rNxtHead := by
      dsimp only [mt1]; rw [Function.update_of_ne (by omega), hm4_eq _ (by omega) (by omega) (by omega) (by omega)]
    have et2 := Exec.store (P := P) (B := valBound n) (m := mt1) hc_th.seq_right.seq_left
      (by omega) (by omega) (by simp [mt1]; omega) (by rw [hmt1_nxt]; exact hSt2.memB _)
    rw [show mt1 rT2 = recAddr by simp [mt1], hmt1_nxt] at et2
    let mt2 := Function.update mt1 recAddr (m2 rNxtHead)
    have hmt2B : MemB n mt2 := memB_update hmt1B (hSt2.memB _)
    -- 5t3: add rT3 rT2 r1
    have hmt2_t2 : mt2 rT2 = recAddr := by dsimp only [mt2, mt1]; rw [Function.update_of_ne (by omega), Function.update_self]
    have hmt2_1 : mt2 r1 = 1 := by
      dsimp only [mt2, mt1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hm4_eq _ (by omega) (by omega) (by omega) (by omega), hSt2.r1_eq]
    have et3 := Exec.add (P := P) (B := valBound n) (m := mt2) hc_th.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega) (by rw [hmt2_t2]; omega) (by rw [hmt2_1]; omega)
    rw [hmt2_t2, hmt2_1] at et3
    let mt3 := Function.update mt2 rT3 (recAddr + 1)
    have hmt3B : MemB n mt3 := memB_update hmt2B (by omega)
    -- 5t4: store rT3 rAddW
    have hmt3_W : mt3 rAddW = w := by
      dsimp only [mt3, mt2, mt1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm4_eq _ (by omega) (by omega) (by omega) (by omega), hm2W]
    have et4 := Exec.store (P := P) (B := valBound n) (m := mt3) hc_th.seq_right.seq_right.seq_right.seq_left
      (by omega) (by omega) (by simp [mt3]; omega) (by rw [hmt3_W]; omega)
    rw [show mt3 rT3 = recAddr + 1 by simp [mt3], hmt3_W] at et4
    let mt4 := Function.update mt3 (recAddr + 1) w
    have hmt4B : MemB n mt4 := memB_update hmt3B (by omega)
    -- 5t5: add rT3 rT3 r1
    have hmt4_t3 : mt4 rT3 = recAddr + 1 := by dsimp only [mt4, mt3]; rw [Function.update_of_ne (by omega), Function.update_self]
    have hmt4_1 : mt4 r1 = 1 := by dsimp only [mt4, mt3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmt2_1]
    have et5 := Exec.add (P := P) (B := valBound n) (m := mt4) hc_th.seq_right.seq_right.seq_right.seq_right.seq_left
      (by omega) (by omega) (by omega) (by rw [hmt4_t3]; omega) (by rw [hmt4_1]; omega)
    rw [hmt4_t3, hmt4_1] at et5
    let mt5 := Function.update mt4 rT3 (recAddr + 1 + 1)
    have hmt5B : MemB n mt5 := memB_update hmt4B (by omega)
    have hmt5_eq : ∀ a, a ≠ rT0 → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 → a ≠ recAddr → a ≠ recAddr + 1 → mt5 a = m2 a := by
      intro a h0 h1 h2 h3 h4 h5
      dsimp only [mt5, mt4, mt3, mt2, mt1]
      rw [Function.update_of_ne h3, Function.update_of_ne h5, Function.update_of_ne h3,
          Function.update_of_ne h4, Function.update_of_ne h2, hm4_eq a h0 h1 h2 h3]
    -- 5t6: stmtCopyBlock rBaseKey rT3 rKeyLen rK rKRem rT4 rT5
    have hcb := hoare_copyBlock (P := P) (base := base + 1 + trieWalkLoop.len + 2 + 2 + 2 + 4 + 1 + 1 + 1 + 1 + 1)
      (n := n) (srcReg := rBaseKey) (dstReg := rT3) (lenReg := rKeyLen)
      (idx := rK) (rem := rKRem) (tVal := rT4) (tAddr := rT5)
      (N := 2 * n + 1) (srcAddr := baseKey n) (dstAddr := recAddr + 2) (m0 := mt5)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by simp [trieWalkLoop, stmtZeroBlock, Stmt.seqs, Stmt.len]; omega)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by omega) (by omega) (by have := hbk_lt (2 * n) (by omega); omega) (by omega)
      (by left; have := hbk_lt (2 * n) (by omega); omega)
    rcases hcb (by simpa [trieWalkLoop, stmtZeroBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using
        hc_th.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left) mt5
      ⟨hmt5B,
       by rw [hmt5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt2.rZ_eq],
       by rw [hmt5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt2.r1_eq],
       by rw [hmt5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt2.rBK_eq],
       by simp [mt5],
       by rw [hmt5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt2.rKL_eq],
       fun _ => rfl⟩ with
      ⟨mt6, t_cb, ht_cb, et6, hmt6B, hmt6Z, _, _, _, _, hmt6Copy, hmt6Fr⟩
    -- 5t7: add rHeap rHeap rRecW
    have hmt6_H : mt6 rHeap = recAddr := by
      rw [hmt6Fr _ (by omega) (by omega) (by omega) (by omega) (by left; omega),
          hmt5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hmt6_RW : mt6 rRecW = 2 * n + 3 := by
      rw [hmt6Fr _ (by omega) (by omega) (by omega) (by omega) (by left; omega),
          hmt5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hSt2.rRW_eq]
    have hc_t7 := hc_th.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
    have et7 := Exec.add (P := P) (B := valBound n) (m := mt6)
      (by simpa [trieWalkLoop, stmtZeroBlock, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_t7.seq_left)
      (by omega) (by omega) (by omega) (by rw [hmt6_H]; omega) (by rw [hmt6_RW]; omega)
    rw [hmt6_H, hmt6_RW] at et7
    let mt7 := Function.update mt6 rHeap (recAddr + (2 * n + 3))
    have hmt7B : MemB n mt7 := memB_update hmt6B hrec_B
    -- 5t8: mov rZ rNxtHead rT2
    have hmt7_Z : mt7 rZ = 0 := by dsimp only [mt7]; rw [Function.update_of_ne (by omega), hmt6Z]
    have hmt7_t2 : mt7 rT2 = recAddr := by
      dsimp only [mt7]; rw [Function.update_of_ne (by omega),
        hmt6Fr _ (by omega) (by omega) (by omega) (by omega) (by left; omega)]
      dsimp only [mt5, mt4, mt3, mt2, mt1]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
    have et8 := Exec.mov (P := P) (B := valBound n) (m := mt7)
      (by simpa [trieWalkLoop, stmtZeroBlock, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_t7.seq_right.seq_left)
      (by omega) (by omega) (by omega) hmt7_Z (by rw [hmt7_t2]; omega)
    rw [hmt7_t2] at et8
    let mt8 := Function.update mt7 rNxtHead recAddr
    have hmt8B : MemB n mt8 := memB_update hmt7B (by omega)
    -- 5t9: arrayStore rTriePtr rT0 rT2 rT4
    have hmt8_ptr : mt8 rTriePtr = ptr := by
      dsimp only [mt8, mt7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hmt6Fr _ (by omega) (by omega) (by omega) (by omega) (by left; omega),
        hmt5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    have hmt8_t0 : mt8 rT0 = klast := by
      dsimp only [mt8, mt7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        hmt6Fr _ (by omega) (by omega) (by omega) (by omega) (by left; omega)]
      dsimp only [mt5, mt4, mt3, mt2, mt1, m4, m3]
      rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
          Function.update_of_ne (by omega), Function.update_self]
    have hmt8_t2 : mt8 rT2 = recAddr := by dsimp only [mt8]; rw [Function.update_of_ne (by omega), hmt7_t2]
    have et9 := Exec.arrayStore (P := P) (B := valBound n) (m := mt8)
      (by simpa [trieWalkLoop, stmtZeroBlock, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_t7.seq_right.seq_right)
      (by omega) (by omega) (by omega) (by omega) (by decide)
      (by rw [hmt8_ptr]; omega) (by rw [hmt8_t0]; omega) (by rw [hmt8_t2]; omega)
      (by rw [hmt8_ptr, hmt8_t0]; exact hptk_le)
    rw [hmt8_ptr, hmt8_t0, hmt8_t2] at et9
    let m_end := Function.update (Function.update mt8 rT4 (ptr + klast)) (ptr + klast) recAddr
    have hmendB : MemB n m_end := memB_update (memB_update hmt8B hptk_le) (by omega)
    have hif := Exec.ifZero_true (B := valBound n) (m := m4)
      (by simpa [trieWalkLoop, stmtZeroBlock, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_if)
      (by omega) (by simp [Stmt.len]; omega)
      (by simp [m4, hrec_z])
      (by simpa [stmtZeroBlock, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using
        et1.seq (et2.seq (et3.seq (et4.seq (et5.seq (et6.seq (et7.seq (et8.seq et9))))))))
    -- Frame preservation for `m_end`
    have hpres : ∀ a, a ≠ rHeap → a ≠ rNxtHead → a ≠ rK → a ≠ rKRem →
        a ≠ rT0 → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 → a ≠ rT4 → a ≠ rT5 →
        a ≠ ptr + klast → (a < recAddr ∨ recAddr + (2 * n + 3) ≤ a) → m_end a = m2 a := by
      intro a hH hN hK hKR h0 h1 h2 h3 h4 h5 hpk hout
      dsimp only [m_end, mt8, mt7]
      rw [Function.update_of_ne hpk, Function.update_of_ne h4, Function.update_of_ne hN, Function.update_of_ne hH,
          hmt6Fr a hK hKR h4 h5 (by omega), hmt5_eq a h0 h1 h2 h3 (by omega) (by omega)]
    have hfr_2e : UpsertFrame heapStart m2 m_end :=
      ⟨fun r hlt hH hN => hpres r hH hN (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega),
       fun r hr => hpres r (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
         (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
         (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
         (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
         (by rcases hr with h | h | h <;> omega) (by rcases hr with h | h | h <;> omega)
         (by rcases hr with h | h | h <;> omega) (by left; rcases hr with h | h | h <;> omega),
       fun a h1 h2 => hpres a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega)⟩
    have hTL_end : TrieListInv n heapStart 0 (Function.update tbl t (tbl t + w)) (t :: keys)
        (Function.update addrOf t recAddr) nd dep m_end :=
      trieListInv_alloc_record (by simpa [hmem] using hTL2) hmem hw_pos hpm2 hpd2 hpw2
        ⟨by dsimp only [m_end, mt8, mt7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
         hpres rTrieRoot (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega),
         by dsimp only [m_end, mt8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
         by dsimp only [m_end, mt8, mt7]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), hmt6Fr recAddr (by omega) (by omega) (by omega) (by omega) (by left; omega)]
            dsimp only [mt5, mt4, mt3, mt2]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_self],
         by dsimp only [m_end, mt8, mt7]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), hmt6Fr (recAddr + 1) (by omega) (by omega) (by omega) (by omega) (by left; omega)]
            dsimp only [mt5, mt4]; rw [Function.update_of_ne (by omega), Function.update_self],
         fun l hl => by
            have hbl_lt := hbk_lt l hl
            dsimp only [m_end, mt8, mt7]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), hmt6Copy l hl,
                hmt5_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hkey2 l hl],
         by dsimp only [m_end]; exact Function.update_self _ _ _,
         fun a h1 h2 h3 => hpres a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) (by omega) h3 (by left; omega)⟩
    have hseq := e1.seq (ew.seq (e3.seq (e4.seq hif)))
    exact ⟨m_end, 1 + (t_w + (2 + (2 + (1 + (1 + (1 + (1 + (1 + (1 + (t_cb + (1 + (1 + 2)))))))))))), by omega,
      by simpa [progTrieUpsert, trieWalkLoop, stmtZeroBlock, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hseq,
      staticInv_of_upsertFrame hSt2 hTL2.heapStart_ge hmendB hfr_2e,
      t :: keys, Function.update addrOf t recAddr, nd, dep, by simp [hmem], hTL_end, upsertFrame_trans hfr_m0_m2 hfr_2e⟩

end DeadlineDPRAM


