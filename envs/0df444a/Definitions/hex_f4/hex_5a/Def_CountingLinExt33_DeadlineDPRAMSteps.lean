-- Prove2me | Definitions.hex_f4.hex_5a.Def_CountingLinExt33_DeadlineDPRAMSteps
-- name    : CountingLinExt33_DeadlineDPRAMSteps
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T14:08:58.981684+00:00
-- url     : https://prove2.me/theorems/f45a0d5f-c328-52d2-9f52-81489288a510
-- title:
--   DFS frame push/pop RAM Hoare proofs for deadline DP
-- statement:
--   Proves Hoare triples for DFS stack frame manipulation and pattern-state update steps in the weighted deadline DP RAM implementation.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
import Definitions.hex_37.hex_31.Def_CountingLinExt33_DeadlineDPAlgo
import Definitions.hex_23.hex_0a.Def_CountingLinExt33_DeadlineDPRAM
import Definitions.hex_f5.hex_63.Def_CountingLinExt33_DeadlineDPRAMCore
import Definitions.hex_f1.hex_46.Def_CountingLinExt33_DeadlineDPRAMTrie
import Definitions.hex_08.hex_a2.Def_CountingLinExt33_DeadlineDPRAMAug

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Antichain & Core Transition Hoare Proofs (`DeadlineDPRAMSteps`)

Proves Hoare triples for:
1. `progAntichainSteps` (`hoare_antichainSteps`)
2. `progCoreSteps` (`hoare_coreSteps`)
-/

namespace DeadlineDPRAM

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP
open scoped Classical BigOperators

/-! ## Section 1: Pure Transition Helpers -/

lemma dpPaths_q_le_released {n : ℕ} {P : PartialOrder (Fin n)} {B : Finset (Fin n)}
    {g : Fin n → Option (Fin n)} {hg : Compatible P B g} :
    ∀ l s, 0 < dpPaths P B g hg l s → ∀ c, (s.2 c).val ≤ released P B g s.1 c := by
  intro l
  induction l with
  | zero =>
    intro s hs c
    simp only [dpPaths] at hs
    split_ifs at hs with heq
    · subst heq; simp [dpInitial]
    · omega
  | succ l ih =>
    intro t ht c
    simp only [dpPaths] at ht
    obtain ⟨s, _, hs⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by omega : (∑ s : DPState n, dpPaths P B g hg l s * dpEdge P B g hg s t) ≠ 0)
    have hp : 0 < dpPaths P B g hg l s := Nat.pos_of_ne_zero (left_ne_zero_of_mul hs)
    have he : 0 < dpEdge P B g hg s t := Nat.pos_of_ne_zero (right_ne_zero_of_mul hs)
    have ihs := ih s hp c
    unfold dpEdge at he
    by_cases h1 : 0 < ∑ d : Option (Fin n), if AntichainStep d s t then (s.2 d).val else 0
    · obtain ⟨d, _, hd⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by omega : (∑ d : Option (Fin n), if AntichainStep d s t then (s.2 d).val else 0) ≠ 0)
      split_ifs at hd with hstep
      · rw [hstep.2.1]
        by_cases hcd : c = d
        · subst hcd; have := hstep.2.2.1; omega
        · rw [hstep.2.2.2 c hcd]; exact ihs
      · exact absurd rfl hd
    · have h2 : 0 < ∑ x : Fin n, if CoreStep P B g hg x s t then 1 else 0 := by omega
      obtain ⟨x, _, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by omega : (∑ x : Fin n, if CoreStep P B g hg x s t then 1 else 0) ≠ 0)
      split_ifs at hx with hstep
      · have hrel := hstep.2.2.2.2.2 c
        have hI := hstep.2.2.1
        rw [hI] at hrel ⊢
        omega
      · exact absurd rfl hx

/-- Decode `c < n + 1` to `Option (Fin n)` (`c < n ↦ some ⟨c, _⟩`, `c = n ↦ none`). -/
def optOfNat (n c : ℕ) : Option (Fin n) :=
  if h : c < n then some ⟨c, h⟩ else none

lemma optOfNat_inj {n c₁ c₂ : ℕ} (h1 : c₁ < n + 1) (h2 : c₂ < n + 1)
    (heq : optOfNat n c₁ = optOfNat n c₂) : c₁ = c₂ := by
  unfold optOfNat at heq
  by_cases hc1 : c₁ < n <;> by_cases hc2 : c₂ < n
  · simp only [hc1, hc2, ↓reduceDIte] at heq; injection heq with h; exact congrArg Fin.val h
  · simp [hc1, hc2] at heq
  · simp [hc1, hc2] at heq
  · omega

lemma optOfNat_surj {n : ℕ} (c : Option (Fin n)) :
    ∃ k < n + 1, optOfNat n k = c := by
  cases c with
  | none => exact ⟨n, by omega, by simp [optOfNat]⟩
  | some x => exact ⟨x.val, by omega, by simp [optOfNat, x.isLt]⟩

lemma stateKey_n_add {n : ℕ} (s : DPState n) (c : ℕ) (hc : c < n + 1) :
    stateKey s (n + c) = (s.2 (optOfNat n c)).val := by
  unfold stateKey optOfNat
  by_cases hlt : c < n
  · have h1 : ¬ n + c < n := by omega
    have h2 : n + c < 2 * n := by omega
    simp only [h1, ↓reduceDIte, h2, hlt]
    have hfin : (⟨n + c - n, by omega⟩ : Fin n) = ⟨c, hlt⟩ := Fin.ext (by dsimp; omega)
    rw [hfin]
  · have hc_eq : c = n := by omega
    rw [hc_eq, show n + n = 2 * n by omega]
    simp [show ¬ 2 * n < n by omega]

/-- Construct the unique target of `AntichainStep c s` when `0 < (s.2 c).val`. -/
def antichainTarget {n : ℕ} (s : DPState n) (c : Option (Fin n)) : DPState n :=
  (s.1, fun d => if d = c then ⟨(s.2 c).val - 1, by have := (s.2 c).isLt; omega⟩ else s.2 d)

lemma antichainStep_target {n : ℕ} (s : DPState n) (c : Option (Fin n)) (hpos : 0 < (s.2 c).val) :
    AntichainStep c s (antichainTarget s c) := by
  refine ⟨hpos, rfl, ?_, fun d hd => by simp [antichainTarget, hd]⟩
  simp only [antichainTarget, ↓reduceIte]; omega

lemma stateKey_antichainTarget {n : ℕ} (s : DPState n) (c : ℕ) (hc : c < n + 1) :
    ∀ l < 2 * n + 1, stateKey (antichainTarget s (optOfNat n c)) l =
      if l = n + c then (s.2 (optOfNat n c)).val - 1 else stateKey s l := by
  intro l hl
  unfold stateKey antichainTarget
  by_cases hlt : l < n
  · have hne : l ≠ n + c := by omega
    simp [hlt, hne]
  · by_cases hlt2 : l < 2 * n
    · simp only [hlt, ↓reduceDIte, hlt2]
      by_cases heq : l = n + c
      · subst heq
        have hcn : c < n := by omega
        have hfin : (⟨n + c - n, by omega⟩ : Fin n) = ⟨c, hcn⟩ := Fin.ext (by dsimp; omega)
        have heq_opt : some (⟨c, hcn⟩ : Fin n) = optOfNat n c := by simp [optOfNat, hcn]
        simp only [hfin, heq_opt, ↓reduceIte]
      · have hne_opt : some (⟨l - n, by omega⟩ : Fin n) ≠ optOfNat n c := by
          unfold optOfNat; split_ifs with hcn
          · intro h; injection h with h'; have := congrArg Fin.val h'; dsimp at this; omega
          · intro h; cases h
        simp [heq, hne_opt]
    · have hl_eq : l = 2 * n := by omega
      subst hl_eq
      simp only [hlt, ↓reduceDIte, hlt2]
      by_cases heq : 2 * n = n + c
      · have hcn : ¬ c < n := by omega
        have heq_opt : (none : Option (Fin n)) = optOfNat n c := by simp [optOfNat, hcn]
        simp [heq, heq_opt]
      · have hcn : c < n := by omega
        have hne_opt : (none : Option (Fin n)) ≠ optOfNat n c := by simp [optOfNat, hcn]
        simp [heq, hne_opt]

/-- Partial antichain transition sum for `c < k`. -/
noncomputable def antichainSumPrefix {n : ℕ} (s : DPState n) (k : ℕ) (t : DPState n) : ℕ :=
  ∑ c ∈ Finset.range k, if AntichainStep (optOfNat n c) s t then (s.2 (optOfNat n c)).val else 0

lemma antichainSumPrefix_full {n : ℕ} (s t : DPState n) :
    antichainSumPrefix s (n + 1) t =
      ∑ c : Option (Fin n), if AntichainStep c s t then (s.2 c).val else 0 := by
  unfold antichainSumPrefix
  symm
  refine Finset.sum_bij (fun c _ => match c with | some x => x.val | none => n) ?_ ?_ ?_ ?_
  · intro c _; cases c with | none => simp | some x => simp [Nat.lt_succ_of_lt x.isLt]
  · intro c₁ _ c₂ _ h
    cases c₁ with
    | none => cases c₂ with | none => rfl | some x => simp at h; omega
    | some x => cases c₂ with | none => simp at h; omega | some y => simp at h; exact congrArg some (Fin.ext h)
  · intro k hk
    simp only [Finset.mem_range] at hk
    by_cases hlt : k < n
    · exact ⟨some ⟨k, hlt⟩, Finset.mem_univ _, rfl⟩
    · exact ⟨none, Finset.mem_univ _, by dsimp; omega⟩
  · intro c _
    cases c with
    | none => simp [optOfNat]
    | some x => simp [optOfNat, x.isLt]

lemma antichainSumPrefix_succ {n : ℕ} (s : DPState n) (k : ℕ) (_hk : k < n + 1) (t : DPState n) :
    antichainSumPrefix s (k + 1) t =
      antichainSumPrefix s k t +
        if AntichainStep (optOfNat n k) s t then (s.2 (optOfNat n k)).val else 0 := by
  unfold antichainSumPrefix
  rw [Finset.sum_range_succ]

/-! ## Section 2: `hoare_antichainSteps` -/

private lemma progTrieUpsert_len_55 : progTrieUpsert.len = 55 := by decide
private lemma copyBlock_len_10 (a b c d e f g : ℕ) : (stmtCopyBlock a b c d e f g).len = 10 := by
  simp [stmtCopyBlock, Stmt.seqs, Stmt.len]

/-- Frame preserved by `progAntichainSteps`: everything in `< 29` except `rHeap, rNxtHead, rAddW`,
    all registers `50..63`, and all memory `64 ≤ a < heapStart` except `baseKey n .. baseKey n + 2*n`. -/
def TransFrame (n heapStart : ℕ) (m0 m : ℕ → ℕ) : Prop :=
  (∀ r, r < 28 → r ≠ rHeap → r ≠ rNxtHead → m r = m0 r) ∧
  (∀ r, 54 ≤ r ∧ r < 64 → m r = m0 r) ∧
  (∀ a, 64 ≤ a → a < heapStart → (a < baseKey n ∨ baseKey n + (2 * n + 1) ≤ a) → m a = m0 a)

lemma transFrame_refl (n heapStart : ℕ) (m : ℕ → ℕ) : TransFrame n heapStart m m :=
  ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, fun _ _ _ _ => rfl⟩

lemma transFrame_trans {n heapStart : ℕ} {m0 m1 m2 : ℕ → ℕ}
    (h1 : TransFrame n heapStart m0 m1) (h2 : TransFrame n heapStart m1 m2) :
    TransFrame n heapStart m0 m2 :=
  ⟨fun r hlt h1' h2' => (h2.1 r hlt h1' h2').trans (h1.1 r hlt h1' h2'),
   fun r hr => (h2.2.1 r hr).trans (h1.2.1 r hr),
   fun a h1' h2' hout => (h2.2.2 a h1' h2' hout).trans (h1.2.2 a h1' h2' hout)⟩

lemma transFrame_of_upsertFrame {n heapStart : ℕ} {m0 m : ℕ → ℕ}
    (hfr : UpsertFrame heapStart m0 m) : TransFrame n heapStart m0 m :=
  ⟨fun r hlt h1 h2 => hfr.1 r (by omega) h1 h2,
   fun r hr => hfr.2.1 r (by right; right; omega),
   fun a h1 h2 _ => hfr.2.2 a h1 h2⟩

lemma staticInv_of_transFrame {n heapStart : ℕ} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    {m0 m : ℕ → ℕ} (hs : StaticInv n R B m0) (hhs : heapBase n ≤ heapStart)
    (hmB : MemB n m) (hfr : TransFrame n heapStart m0 m) : StaticInv n R B m := by
  have hrHeap : rHeap = 17 := rfl; have hrNxt : rNxtHead = 23 := rfl
  have hr2N : r2N = 54 := rfl
  refine staticInv_frame hs hmB (fun r hr => ?_) (fun a h1 h2 => ?_)
  · rcases hr with ⟨h1, _, _⟩ | h2
    · exact hfr.1 r (by omega) (by omega) (by omega)
    · exact hfr.2.1 r (by omega)
  · have hlt_bk : a < baseKey n := by
      unfold baseAct at h2; unfold baseKey
      have : 2 * n * n = n * n + n * n := by ring
      omega
    have hlt_hs : a < heapStart := by
      unfold baseAct at h2; unfold heapBase at hhs
      have : 2 * n * n = n * n + n * n := by ring
      omega
    exact hfr.2.2 a (by unfold baseR at h1; exact h1) hlt_hs (Or.inl hlt_bk)

set_option maxHeartbeats 2000000 in
/-- Hoare triple for `progAntichainSteps`: adds `w * ∑ c, if AntichainStep c s t then (s.2 c).val else 0`
    to the next-layer trie/list `tbl`. -/
theorem hoare_antichainSteps {P : List Instr} {base n heapStart maxKeys : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    {s : DPState n} {w stateAddr : ℕ}
    {tbl : DPState n → ℕ} {keys : List (DPState n)} {addrOf : DPState n → ℕ}
    {nodes : Finset ℕ} {nodeDepth : ℕ → ℕ} {m0 : ℕ → ℕ}
    (hbl : base + 100 ≤ valBound n)
    (hw_pos : 0 < w)
    (hsa_ge : 64 ≤ stateAddr) (hsa_lt : stateAddr + (2 * n + 1) ≤ heapStart)
    (hsa_disj : stateAddr + (2 * n + 1) ≤ baseKey n ∨ baseKey n + (2 * n + 1) ≤ stateAddr)
    (hsum_le : ∀ t, tbl t + w * antichainSumPrefix s (n + 1) t ≤ valBound n)
    (hkeys_cap : ∀ k ≤ n + 1, ∀ (ks : List (DPState n)), ks.Nodup →
      (∀ t, t ∈ ks ↔ 0 < tbl t + w * antichainSumPrefix s k t) → ks.length ≤ maxKeys)
    (hheap_cap : heapStart + (n + 1) + (maxKeys + 1) * (2 * n * (n + 1) + (2 * n + 3)) ≤ valBound n) :
    Hoare P base (valBound n) progAntichainSteps
      (fun m => StaticInv n R B m ∧
        TrieListInv n heapStart 0 tbl keys addrOf nodes nodeDepth m ∧
        m rWeight = w ∧ m rStateKey = stateAddr ∧
        (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧
        ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧
        ∃ keys' addrOf' nodes' nodeDepth',
          TrieListInv n heapStart 0
            (fun t => tbl t + w * antichainSumPrefix s (n + 1) t) keys' addrOf' nodes' nodeDepth' m ∧
          TransFrame n heapStart m0 m)
      ((n + 1) * (12 * n * n + 110 * n + 90) + 10) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNp1 : rNp1 = 4 := rfl; have hrKL : rKeyLen = 5 := rfl
  have hrBK : rBaseKey = 15 := rfl; have hrHeap : rHeap = 17 := rfl
  have hrNxt : rNxtHead = 23 := rfl; have hrRoot : rTrieRoot = 24 := rfl
  have hrW : rWeight = 26 := rfl; have hrSK : rStateKey = 27 := rfl; have hrAddW : rAddW = 28 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrT6 : rT6 = 42 := rfl; have hrT7 : rT7 = 43 := rfl; have hrT8 : rT8 = 44 := rfl; have hrT9 : rT9 = 45 := rfl
  have hr2N : r2N = 54 := rfl
  have hnp1_le : n + 1 ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hbk_ge : 64 ≤ baseKey n := by unfold baseKey; omega
  have hbk_lt : baseKey n + (2 * n + 1) ≤ heapBase n := by unfold baseKey heapBase; omega
  have hfor := Hoare.forRange (P := P) (base := base) (rZ := rZ) (r1 := r1)
    (idx := rI) (rem := rIRem) (lim := rNp1) (B := valBound n) (N := n + 1)
    (stepCap := 12 * n * n + 110 * n + 86)
    (body := .seqs [
      .add rT6 rStateKey rN,
      .arrayLoad rT7 rT6 rI rT8,
      .ifNz rZ rT7
        (.seqs [
          stmtCopyBlock rStateKey rBaseKey rKeyLen rJ rJRem rT8 rT9,
          .add rT8 rBaseKey rN,
          .dec r1 rT7,
          .arrayStore rT8 rI rT7 rT9,
          .inc r1 rT7,
          stmtMul rAddW rWeight rT7 rJ rJRem,
          progTrieUpsert
        ])
        .nop
    ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnp1_le
    (by simp [stmtCopyBlock, stmtMul, progTrieUpsert_len_55, Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => StaticInv n R B m ∧
      (∃ keys' addrOf' nodes' nodeDepth',
        TrieListInv n heapStart 0 (fun t => tbl t + w * antichainSumPrefix s k t) keys' addrOf' nodes' nodeDepth' m) ∧
      m rWeight = w ∧ m rStateKey = stateAddr ∧
      (∀ l < 2 * n + 1, m (stateAddr + l) = stateKey s l) ∧
      TransFrame n heapStart m0 m)
    (hInv_init := fun m ⟨hSt, ⟨ks, ao, nd, dep, hTL⟩, hmW, hmSK, hsk, hfr⟩ _ _ _ => by
      have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
      have hmB' : MemB n (Function.update (Function.update m rI 0) rIRem (n + 1)) :=
        memB_update (memB_update hSt.memB (by omega)) hnp1_le
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update m rI 0) rIRem (n + 1) a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      have hfr_step : TransFrame n heapStart m (Function.update (Function.update m rI 0) rIRem (n + 1)) :=
        ⟨fun r hlt _ _ => hheq r (by omega) (by omega),
         fun r hr => hheq r (by omega) (by omega),
         fun a h1 _ _ => hheq a (by omega) (by omega)⟩
      refine ⟨staticInv_of_transFrame hSt hTL.heapStart_ge hmB' hfr_step,
        ⟨ks, ao, nd, dep, ?_⟩,
        by rw [hheq _ (by omega) (by omega), hmW],
        by rw [hheq _ (by omega) (by omega), hmSK],
        fun l hl => by rw [hheq _ (by omega) (by omega), hsk l hl],
        transFrame_trans hfr hfr_step⟩
      exact {
        heapStart_ge := hTL.heapStart_ge
        heap_ge := by rw [hheq _ (by omega) (by omega)]; exact hTL.heap_ge
        heap_le := by rw [hheq _ (by omega) (by omega)]; exact hTL.heap_le
        keys_nodup := hTL.keys_nodup
        keys_iff := hTL.keys_iff
        root_mem := by rw [hheq _ (by omega) (by omega)]; exact hTL.root_mem
        root_depth := by rw [hheq _ (by omega) (by omega)]; exact hTL.root_depth
        nodes_bounds := fun p hp => by rw [hheq _ (by omega) (by omega)]; exact hTL.nodes_bounds p hp
        nodes_disj := hTL.nodes_disj
        rec_bounds := fun u hu => by rw [hheq _ (by omega) (by omega)]; exact hTL.rec_bounds u hu
        rec_disj := hTL.rec_disj
        rec_node_disj := hTL.rec_node_disj
        list_head := by have hlh := hTL.list_head; cases ks <;> simpa [hheq rNxtHead (by omega) (by omega)] using hlh
        list_links := fun idx hidx => by
          have := (hTL.rec_bounds ks[idx] (List.getElem_mem hidx)).1
          rw [hheq _ (by omega) (by omega)]; exact hTL.list_links idx hidx
        rec_weight := fun u hu => by
          have := (hTL.rec_bounds u hu).1; rw [hheq _ (by omega) (by omega)]; exact hTL.rec_weight u hu
        rec_key := fun u hu l hl => by
          have := (hTL.rec_bounds u hu).1; rw [hheq _ (by omega) (by omega)]; exact hTL.rec_key u hu l hl
        trie_child := fun p hp hdp c hc => by
          have := (hTL.nodes_bounds p hp).1; rw [hheq _ (by omega) (by omega)]; exact hTL.trie_child p hp hdp c hc
        trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
          have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1
          rw [hheq _ (by omega) (by omega), hheq _ (by omega) (by omega)]
          exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
        trie_leaf := fun u => by
          rw [hheq _ (by omega) (by omega), ← hTL.trie_leaf u]
          exact trieWalk_congr _ fun j hj hnz => by
            rcases trieWalk_step_mem hTL (stateKey u) (fun l _ => stateKey_le u l) j (by omega) with h0 | ⟨hm, _⟩
            · exact absurd h0 hnz
            · have := (hTL.nodes_bounds _ hm).1; exact hheq _ (by omega) (by omega)
      })
    (hInv_step := fun k hk m ⟨hSt, ⟨ks, ao, nd, dep, hTL⟩, hmW, hmSK, hsk, hfr⟩ _ _ _ _ => by
      have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
      have hmB' : MemB n (Function.update (Function.update m rI (k + 1)) rIRem (n + 1 - k - 1)) :=
        memB_update (memB_update hSt.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update m rI (k + 1)) rIRem (n + 1 - k - 1) a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      have hfr_step : TransFrame n heapStart m (Function.update (Function.update m rI (k + 1)) rIRem (n + 1 - k - 1)) :=
        ⟨fun r hlt _ _ => hheq r (by omega) (by omega),
         fun r hr => hheq r (by omega) (by omega),
         fun a h1 _ _ => hheq a (by omega) (by omega)⟩
      refine ⟨staticInv_of_transFrame hSt hTL.heapStart_ge hmB' hfr_step,
        ⟨ks, ao, nd, dep, ?_⟩,
        by rw [hheq _ (by omega) (by omega), hmW],
        by rw [hheq _ (by omega) (by omega), hmSK],
        fun l hl => by rw [hheq _ (by omega) (by omega), hsk l hl],
        transFrame_trans hfr hfr_step⟩
      exact {
        heapStart_ge := hTL.heapStart_ge
        heap_ge := by rw [hheq _ (by omega) (by omega)]; exact hTL.heap_ge
        heap_le := by rw [hheq _ (by omega) (by omega)]; exact hTL.heap_le
        keys_nodup := hTL.keys_nodup
        keys_iff := hTL.keys_iff
        root_mem := by rw [hheq _ (by omega) (by omega)]; exact hTL.root_mem
        root_depth := by rw [hheq _ (by omega) (by omega)]; exact hTL.root_depth
        nodes_bounds := fun p hp => by rw [hheq _ (by omega) (by omega)]; exact hTL.nodes_bounds p hp
        nodes_disj := hTL.nodes_disj
        rec_bounds := fun u hu => by rw [hheq _ (by omega) (by omega)]; exact hTL.rec_bounds u hu
        rec_disj := hTL.rec_disj
        rec_node_disj := hTL.rec_node_disj
        list_head := by have hlh := hTL.list_head; cases ks <;> simpa [hheq rNxtHead (by omega) (by omega)] using hlh
        list_links := fun idx hidx => by
          have := (hTL.rec_bounds ks[idx] (List.getElem_mem hidx)).1
          rw [hheq _ (by omega) (by omega)]; exact hTL.list_links idx hidx
        rec_weight := fun u hu => by
          have := (hTL.rec_bounds u hu).1; rw [hheq _ (by omega) (by omega)]; exact hTL.rec_weight u hu
        rec_key := fun u hu l hl => by
          have := (hTL.rec_bounds u hu).1; rw [hheq _ (by omega) (by omega)]; exact hTL.rec_key u hu l hl
        trie_child := fun p hp hdp c hc => by
          have := (hTL.nodes_bounds p hp).1; rw [hheq _ (by omega) (by omega)]; exact hTL.trie_child p hp hdp c hc
        trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
          have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1
          rw [hheq _ (by omega) (by omega), hheq _ (by omega) (by omega)]
          exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
        trie_leaf := fun u => by
          rw [hheq _ (by omega) (by omega), ← hTL.trie_leaf u]
          exact trieWalk_congr _ fun j hj hnz => by
            rcases trieWalk_step_mem hTL (stateKey u) (fun l _ => stateKey_le u l) j (by omega) with h0 | ⟨hm, _⟩
            · exact absurd h0 hnz
            · have := (hTL.nodes_bounds _ hm).1; exact hheq _ (by omega) (by omega)
      })
    (hbody := fun c hc hc_body m ⟨⟨hSt, ⟨ks, ao, nd, dep, hTL⟩, hmW, hmSK, hsk, hfr⟩, hmI, hmIR, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hc_body
      have hhs64 : 64 ≤ heapStart := le_trans (heapBase_ge n) hTL.heapStart_ge
      have hhs_le : heapStart ≤ valBound n := by omega
      have hks_le : ks.length ≤ maxKeys := hkeys_cap c (by omega) ks hTL.keys_nodup hTL.keys_iff
      have hheap_cap_ks : heapStart + (n + 1) + (ks.length + 1) * (2 * n * (n + 1) + (2 * n + 3)) ≤ valBound n := by
        have := Nat.mul_le_mul_right (2 * n * (n + 1) + (2 * n + 3)) (Nat.add_le_add_right hks_le 1)
        omega
      let qc := (s.2 (optOfNat n c)).val
      have hqc_le : qc ≤ n := Nat.lt_succ_iff.mp (s.2 (optOfNat n c)).isLt
      -- Step 1: add rT6 rStateKey rN
      have e1 := Exec.add (P := P) (B := valBound n) (m := m) hc_body.seq_left
        (by omega) (by omega) (by omega) (by rw [hmSK]; omega) (by rw [hSt.rN_eq]; omega)
      rw [hmSK, hSt.rN_eq] at e1
      let m1 := Function.update m rT6 (stateAddr + n)
      have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
      -- Step 2: arrayLoad rT7 rT6 rI rT8
      have e2 := Exec.arrayLoad (P := P) (B := valBound n) (m := m1) hc_body.seq_right.seq_left
        (by omega) (by omega) (by omega) (by omega)
        (by simp [m1]; omega) (by simp [m1, hmI]; omega)
        (by simp [m1, hmI]; omega) (hm1B _) (by simp [m1, hmI]; omega)
      have hm1_val : m1 (stateAddr + n + c) = qc := by
        dsimp only [m1]; rw [Function.update_of_ne (by omega), show stateAddr + n + c = stateAddr + (n + c) by omega,
          hsk (n + c) (by omega), stateKey_n_add s c hc]
      rw [show m1 rT6 = stateAddr + n by simp [m1], show m1 rI = c by simp [m1, hmI], hm1_val] at e2
      let m2 := Function.update (Function.update m1 rT8 (stateAddr + n + c)) rT7 qc
      have hm2B : MemB n m2 := memB_update (memB_update hm1B (by omega)) (by omega)
      have hm2_eq : ∀ a, a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → m2 a = m a := fun a h1 h2 h3 => by
        dsimp only [m2, m1]; rw [Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h1]
      have hc_if := hc_body.seq_right.seq_right
      by_cases hqc0 : qc = 0
      · -- qc = 0: skip ifNz (= ifZero_true)
        have hif := Exec.ifZero_true (B := valBound n) (m := m2) hc_if
          (by omega) (by simp [stmtCopyBlock, stmtMul, progTrieUpsert_len_55, Stmt.seqs, Stmt.len]; omega)
          (by simp [m2, hqc0]) Exec.nop
        have hfr_step : TransFrame n heapStart m m2 :=
          ⟨fun r hlt _ _ => hm2_eq r (by omega) (by omega) (by omega),
           fun r hr => hm2_eq r (by omega) (by omega) (by omega),
           fun a h1 _ _ => hm2_eq a (by omega) (by omega) (by omega)⟩
        have htbl_eq : (fun t => tbl t + w * antichainSumPrefix s (c + 1) t) =
            (fun t => tbl t + w * antichainSumPrefix s c t) := by
          funext t; rw [antichainSumPrefix_succ s c hc t]; change tbl t + w * (antichainSumPrefix s c t + if AntichainStep (optOfNat n c) s t then qc else 0) = _
          simp [hqc0]
        refine ⟨m2, 1 + (2 + (1 + 0)), by omega,
          by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e1.seq (e2.seq hif),
          ⟨staticInv_of_transFrame hSt hTL.heapStart_ge hm2B hfr_step,
           ⟨ks, ao, nd, dep, ?_⟩,
           by rw [hm2_eq _ (by omega) (by omega) (by omega), hmW],
           by rw [hm2_eq _ (by omega) (by omega) (by omega), hmSK],
           fun l hl => by rw [hm2_eq _ (by omega) (by omega) (by omega), hsk l hl],
           transFrame_trans hfr hfr_step⟩,
          by rw [hm2_eq _ (by omega) (by omega) (by omega), hmI],
          by rw [hm2_eq _ (by omega) (by omega) (by omega), hmIR],
          by rw [hm2_eq _ (by omega) (by omega) (by omega), hmZ],
          by rw [hm2_eq _ (by omega) (by omega) (by omega), hm1]⟩
        rw [htbl_eq]
        exact {
          heapStart_ge := hTL.heapStart_ge
          heap_ge := by rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.heap_ge
          heap_le := by rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.heap_le
          keys_nodup := hTL.keys_nodup
          keys_iff := hTL.keys_iff
          root_mem := by rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.root_mem
          root_depth := by rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.root_depth
          nodes_bounds := fun p hp => by rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.nodes_bounds p hp
          nodes_disj := hTL.nodes_disj
          rec_bounds := fun u hu => by rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.rec_bounds u hu
          rec_disj := hTL.rec_disj
          rec_node_disj := hTL.rec_node_disj
          list_head := by have hlh := hTL.list_head; cases ks <;> simpa [hm2_eq rNxtHead (by omega) (by omega) (by omega)] using hlh
          list_links := fun idx hidx => by
            have := (hTL.rec_bounds ks[idx] (List.getElem_mem hidx)).1
            rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.list_links idx hidx
          rec_weight := fun u hu => by
            have := (hTL.rec_bounds u hu).1; rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.rec_weight u hu
          rec_key := fun u hu l hl => by
            have := (hTL.rec_bounds u hu).1; rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.rec_key u hu l hl
          trie_child := fun p hp hdp c hc => by
            have := (hTL.nodes_bounds p hp).1; rw [hm2_eq _ (by omega) (by omega) (by omega)]; exact hTL.trie_child p hp hdp c hc
          trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
            have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1
            rw [hm2_eq _ (by omega) (by omega) (by omega), hm2_eq _ (by omega) (by omega) (by omega)]
            exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
          trie_leaf := fun u => by
            rw [hm2_eq _ (by omega) (by omega) (by omega), ← hTL.trie_leaf u]
            exact trieWalk_congr _ fun j hj hnz => by
              rcases trieWalk_step_mem hTL (stateKey u) (fun l _ => stateKey_le u l) j (by omega) with h0 | ⟨hm, _⟩
              · exact absurd h0 hnz
              · have := (hTL.nodes_bounds _ hm).1; exact hm2_eq _ (by omega) (by omega) (by omega)
        }
      · -- qc > 0: copy key, decrement qc, multiply w * qc, upsert!
        have hqc_pos : 0 < qc := Nat.pos_of_ne_zero hqc0
        let tc := antichainTarget s (optOfNat n c)
        have hstep_tc : AntichainStep (optOfNat n c) s tc := antichainStep_target s (optOfNat n c) hqc_pos
        have hc_th := hc_if.ifZero_else
        -- 3a: stmtCopyBlock rStateKey rBaseKey rKeyLen rJ rJRem rT8 rT9
        have hcb := hoare_copyBlock (P := P) (base := base + 3 + 1 + 2 + 1) (n := n)
          (srcReg := rStateKey) (dstReg := rBaseKey) (lenReg := rKeyLen)
          (idx := rJ) (rem := rJRem) (tVal := rT8) (tAddr := rT9)
          (N := 2 * n + 1) (srcAddr := stateAddr) (dstAddr := baseKey n) (m0 := m2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          hsa_ge hbk_ge (by omega) (by have := hTL.heapStart_ge; omega) hsa_disj
        rcases hcb (by simpa [Stmt.len, Nat.add_assoc] using hc_th.seq_left) m2
          ⟨hm2B, by rw [hm2_eq _ (by omega) (by omega) (by omega), hmZ],
           by rw [hm2_eq _ (by omega) (by omega) (by omega), hm1],
           by rw [hm2_eq _ (by omega) (by omega) (by omega), hmSK],
           by rw [hm2_eq _ (by omega) (by omega) (by omega), hSt.rBK_eq],
           by rw [hm2_eq _ (by omega) (by omega) (by omega), hSt.rKL_eq], fun _ => rfl⟩ with
          ⟨m3, t_cb, ht_cb, e3, hm3B, hm3Z, hm31, _, hm3BK, _, hm3Copy, hm3Fr⟩
        have hm3_eq : ∀ a, a ≠ rJ → a ≠ rJRem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 →
            (a < baseKey n ∨ baseKey n + (2 * n + 1) ≤ a) → m3 a = m a := fun a h1 h2 h3 h4 h5 h6 hout => by
          rw [hm3Fr a h1 h2 h5 h6 hout, hm2_eq a h3 h4 h5]
        -- 3b: add rT8 rBaseKey rN
        have hc_t3 := hc_th.seq_right
        have hm3_N : m3 rN = n := by rw [hm3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega), hSt.rN_eq]
        have e4 := Exec.add (P := P) (B := valBound n) (m := m3)
          (by simpa [copyBlock_len_10, Stmt.len, Nat.add_assoc] using hc_t3.seq_left)
          (by omega) (by omega) (by omega) (by rw [hm3BK]; have := hTL.heapStart_ge; omega) (by rw [hm3_N]; omega)
        rw [hm3BK, hm3_N] at e4
        let m4 := Function.update m3 rT8 (baseKey n + n)
        have hm4B : MemB n m4 := memB_update hm3B (by have := hTL.heapStart_ge; omega)
        -- 3c: dec r1 rT7
        have hm4_t7 : m4 rT7 = qc := by
          dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3Fr rT7 (by omega) (by omega) (by omega) (by omega) (by left; omega)]; simp [m2]
        have hm4_1 : m4 r1 = 1 := by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm31]
        have e5 := Exec.sub (P := P) (B := valBound n) (m := m4)
          (by simpa [copyBlock_len_10, Stmt.dec, Stmt.len, Nat.add_assoc] using hc_t3.seq_right.seq_left)
          (by omega) (by omega) (by omega) (by rw [hm4_t7]; omega) (by rw [hm4_1]; omega)
        rw [hm4_t7, hm4_1] at e5
        let m5 := Function.update m4 rT7 (qc - 1)
        have hm5B : MemB n m5 := memB_update hm4B (by omega)
        -- 3d: arrayStore rT8 rI rT7 rT9
        have hm5_t8 : m5 rT8 = baseKey n + n := by dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_self]
        have hm5_I : m5 rI = c := by
          dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            hm3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega), hmI]
        have e6 := Exec.arrayStore (P := P) (B := valBound n) (m := m5)
          (by simpa [copyBlock_len_10, Stmt.dec, Stmt.len, Nat.add_assoc] using hc_t3.seq_right.seq_right.seq_left)
          (by omega) (by omega) (by omega) (by omega) (by decide)
          (by rw [hm5_t8]; have := hTL.heapStart_ge; omega) (by rw [hm5_I]; omega) (by simp [m5]; omega)
          (by rw [hm5_t8, hm5_I]; have := hTL.heapStart_ge; omega)
        rw [hm5_t8, hm5_I, show m5 rT7 = qc - 1 by simp [m5]] at e6
        let m6 := Function.update (Function.update m5 rT9 (baseKey n + n + c)) (baseKey n + n + c) (qc - 1)
        have hm6B : MemB n m6 := memB_update (memB_update hm5B (by have := hTL.heapStart_ge; omega)) (by omega)
        -- 3e: inc r1 rT7
        have hm6_t7 : m6 rT7 = qc - 1 := by
          dsimp only [m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m5]
        have hm6_1 : m6 r1 = 1 := by
          dsimp only [m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), hm4_1]
        have hc_t7 := hc_t3.seq_right.seq_right.seq_right
        have e7 := Exec.add (P := P) (B := valBound n) (m := m6)
          (by simpa [copyBlock_len_10, Stmt.dec, Stmt.inc, Stmt.len, Nat.add_assoc] using hc_t7.seq_left)
          (by omega) (by omega) (by omega) (by rw [hm6_t7]; omega) (by rw [hm6_1]; omega)
        rw [hm6_t7, hm6_1, show qc - 1 + 1 = qc by omega] at e7
        let m7 := Function.update m6 rT7 qc
        have hm7B : MemB n m7 := memB_update hm6B (by omega)
        have hm7_eq : ∀ a, a ≠ rJ → a ≠ rJRem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 →
            (a < baseKey n ∨ baseKey n + (2 * n + 1) ≤ a) → m7 a = m a := fun a h1 h2 h3 h4 h5 h6 hout => by
          dsimp only [m7, m6, m5, m4]
          rw [Function.update_of_ne h4, Function.update_of_ne (by omega), Function.update_of_ne h6,
              Function.update_of_ne h4, Function.update_of_ne h5, hm3_eq a h1 h2 h3 h4 h5 h6 hout]
        -- 3f: stmtMul rAddW rWeight rT7 rJ rJRem
        have haddW_sum : tbl tc + w * antichainSumPrefix s c tc + w * qc ≤ valBound n := by
          have hsum := hsum_le tc
          have hmono : antichainSumPrefix s (c + 1) tc ≤ antichainSumPrefix s (n + 1) tc := by
            unfold antichainSumPrefix
            exact Finset.sum_le_sum_of_subset (Finset.range_mono (by omega))
          have hstep_val : antichainSumPrefix s (c + 1) tc = antichainSumPrefix s c tc + qc := by
            rw [antichainSumPrefix_succ s c hc tc, if_pos hstep_tc]
          have : w * antichainSumPrefix s (c + 1) tc ≤ w * antichainSumPrefix s (n + 1) tc :=
            Nat.mul_le_mul_left w hmono
          have : w * antichainSumPrefix s (c + 1) tc = w * antichainSumPrefix s c tc + w * qc := by
            rw [hstep_val, mul_add]
          omega
        have hmul := hoare_mul (P := P) (base := base + 3 + 1 + 2 + 1 + 10 + 1 + 1 + 2 + 1) (n := n)
          (dst := rAddW) (a := rWeight) (b := rT7) (idx := rJ) (rem := rJRem) (A := w) (Bv := qc) (m0 := m7)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by have := hSt.memB rWeight; rw [hmW] at this; exact this) (by omega) (by omega)
        rcases hmul (by simpa [copyBlock_len_10, Stmt.dec, Stmt.inc, Stmt.len, Nat.add_assoc] using hc_t7.seq_right.seq_left) m7
          ⟨hm7B, by rw [hm7_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega), hmZ],
           by rw [hm7_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega), hm1],
           by rw [hm7_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega), hmW],
           by simp [m7], fun _ => rfl⟩ with
          ⟨m8, t_mul, ht_mul, e8, hm8B, _, _, hm8AddW, hm8Fr⟩
        have hm8_eq : ∀ a, a ≠ rAddW → a ≠ rJ → a ≠ rJRem → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 →
            (a < baseKey n ∨ baseKey n + (2 * n + 1) ≤ a) → m8 a = m a := fun a hW h1 h2 h3 h4 h5 h6 hout => by
          rw [hm8Fr a hW h1 h2, hm7_eq a h1 h2 h3 h4 h5 h6 hout]
        have hfr_m8 : TransFrame n heapStart m m8 :=
          ⟨fun r hlt _ _ => hm8_eq r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega),
           fun r hr => hm8_eq r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega),
           fun a h1 _ hout => hm8_eq a (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hout⟩
        have hSt8 : StaticInv n R B m8 := staticInv_of_transFrame hSt hTL.heapStart_ge hm8B hfr_m8
        have hTL8 : TrieListInv n heapStart 0 (fun t => tbl t + w * antichainSumPrefix s c t) ks ao nd dep m8 := {
          heapStart_ge := hTL.heapStart_ge
          heap_ge := by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega)]; exact hTL.heap_ge
          heap_le := by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega)]; exact hTL.heap_le
          keys_nodup := hTL.keys_nodup
          keys_iff := hTL.keys_iff
          root_mem := by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega)]; exact hTL.root_mem
          root_depth := by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega)]; exact hTL.root_depth
          nodes_bounds := fun p hp => by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega)]; exact hTL.nodes_bounds p hp
          nodes_disj := hTL.nodes_disj
          rec_bounds := fun u hu => by rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega)]; exact hTL.rec_bounds u hu
          rec_disj := hTL.rec_disj
          rec_node_disj := hTL.rec_node_disj
          list_head := by have hlh := hTL.list_head; cases ks <;> simpa [hm8_eq rNxtHead (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega)] using hlh
          list_links := fun idx hidx => by
            have := (hTL.rec_bounds ks[idx] (List.getElem_mem hidx)).1; have := hTL.heapStart_ge
            rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by right; omega)]; exact hTL.list_links idx hidx
          rec_weight := fun u hu => by
            have := (hTL.rec_bounds u hu).1; have := hTL.heapStart_ge
            rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by right; omega)]; exact hTL.rec_weight u hu
          rec_key := fun u hu l hl => by
            have := (hTL.rec_bounds u hu).1; have := hTL.heapStart_ge
            rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by right; omega)]; exact hTL.rec_key u hu l hl
          trie_child := fun p hp hdp c hc => by
            have := (hTL.nodes_bounds p hp).1; have := hTL.heapStart_ge
            rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by right; omega)]; exact hTL.trie_child p hp hdp c hc
          trie_inj := fun p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂ => by
            have := (hTL.nodes_bounds p₁ hp₁).1; have := (hTL.nodes_bounds p₂ hp₂).1; have := hTL.heapStart_ge
            rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by right; omega),
                hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by right; omega)]
            exact hTL.trie_inj p₁ hp₁ p₂ hp₂ hd₁ hd₂ c₁ hc₁ c₂ hc₂
          trie_leaf := fun u => by
            rw [hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega), ← hTL.trie_leaf u]
            exact trieWalk_congr _ fun j hj hnz => by
              rcases trieWalk_step_mem hTL (stateKey u) (fun l _ => stateKey_le u l) j (by omega) with h0 | ⟨hm, _⟩
              · exact absurd h0 hnz
              · have := (hTL.nodes_bounds _ hm).1; have := hTL.heapStart_ge
                exact hm8_eq _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by right; omega)
        }
        have hkey8 : ∀ d < 2 * n + 1, m8 (baseKey n + d) = stateKey tc d := fun d hd => by
          rw [hm8Fr _ (by omega) (by omega) (by omega), stateKey_antichainTarget s c hc d hd]
          dsimp only [m7, m6]
          rw [Function.update_of_ne (by omega)]
          by_cases hdc : d = n + c
          · subst hdc; rw [show baseKey n + (n + c) = baseKey n + n + c by omega, Function.update_self, if_pos rfl]
          · rw [if_neg hdc, Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
            dsimp only [m5, m4]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3Copy d hd,
                hm2_eq _ (by omega) (by omega) (by omega), hsk d hd]
        -- 3g: progTrieUpsert
        have hup := hoare_trieUpsert (P := P) (base := base + 3 + 1 + 2 + 1 + 10 + 1 + 1 + 2 + 1 + 8)
          (n := n) (heapStart := heapStart) (R := R) (B := B)
          (tbl := fun t => tbl t + w * antichainSumPrefix s c t)
          (keys := ks) (addrOf := ao) (nodes := nd) (nodeDepth := dep)
          (t := tc) (w := w * qc) (m0 := m8)
          (by omega) (Nat.mul_pos hw_pos hqc_pos) haddW_sum hheap_cap_ks
        rcases hup (by simpa [copyBlock_len_10, stmtMul, Stmt.dec, Stmt.inc, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_t7.seq_right.seq_right) m8
          ⟨hSt8, hTL8, hm8AddW, hkey8, fun _ => rfl⟩ with
          ⟨m9, t_up, ht_up, e9, hSt9, ks', ao', nd', dep', _, hTL9, hfr9⟩
        have htbl9_eq : Function.update (fun t => tbl t + w * antichainSumPrefix s c t) tc
            (tbl tc + w * antichainSumPrefix s c tc + w * qc) =
            (fun t => tbl t + w * antichainSumPrefix s (c + 1) t) := by
          funext t
          rw [antichainSumPrefix_succ s c hc t]
          by_cases htc : t = tc
          · subst htc; simp only [Function.update_self, hstep_tc, ↓reduceIte]; ring
          · rw [Function.update_of_ne htc]
            have hnot : ¬ AntichainStep (optOfNat n c) s t := fun h => htc (antichainStep_unique_target _ s t tc h hstep_tc)
            simp [hnot]
        rw [htbl9_eq] at hTL9
        have hif := Exec.ifZero_false (B := valBound n) (m := m2) (m' := m9) hc_if
          (by omega) (by omega) (by simp [stmtCopyBlock, stmtMul, progTrieUpsert_len_55, Stmt.seqs, Stmt.len]; omega)
          (by simp [m2, hqc0]) (hm2B _) hSt9.rZ_eq
          (by simpa [copyBlock_len_10, stmtMul, Stmt.dec, Stmt.inc, Stmt.seqs, Stmt.len, Nat.add_assoc] using
            e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq e9))))))
        have hfr_step : TransFrame n heapStart m m9 := transFrame_trans hfr_m8 (transFrame_of_upsertFrame hfr9)
        refine ⟨m9, 1 + (2 + (1 + (t_cb + (1 + (1 + (2 + (1 + (t_mul + t_up)))))) + 1)), by omega,
          by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e1.seq (e2.seq hif),
          ⟨hSt9, ⟨ks', ao', nd', dep', hTL9⟩,
           by rw [hfr_step.1 rWeight (by omega) (by omega) (by omega), hmW],
           by rw [hfr_step.1 rStateKey (by omega) (by omega) (by omega), hmSK],
           fun l hl => by rw [hfr_step.2.2 (stateAddr + l) (by omega) (by omega) (by rcases hsa_disj with h | h <;> [left; right] <;> omega), hsk l hl],
           transFrame_trans hfr hfr_step⟩,
          by rw [hfr9.2.1 rI (Or.inl rfl), hm8_eq rI (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega), hmI],
          by rw [hfr9.2.1 rIRem (Or.inr (Or.inl rfl)), hm8_eq rIRem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by left; omega), hmIR],
          hSt9.rZ_eq, hSt9.r1_eq⟩)
  exact hfor.weaken
    (fun m ⟨hSt, hTL, hmW, hmSK, hsk, h0⟩ =>
      ⟨⟨hSt, ⟨keys, addrOf, nodes, nodeDepth, by simpa [antichainSumPrefix] using hTL⟩,
        hmW, hmSK, hsk, ⟨fun r _ _ _ => h0 r, fun r _ => h0 r, fun a _ _ _ => h0 a⟩⟩,
       hSt.rNp1_eq, hSt.rZ_eq, hSt.r1_eq⟩)
    (fun m ⟨⟨hSt, ⟨ks, ao, nd, dep, hTL⟩, _, _, _, hfr⟩, _, _, _, _⟩ =>
      ⟨hSt, ks, ao, nd, dep, hTL, hfr⟩)
    (by
      have : (n + 1) * (12 * n * n + 110 * n + 86 + 4) = (n + 1) * (12 * n * n + 110 * n + 90) := by ring
      omega)

end DeadlineDPRAM


