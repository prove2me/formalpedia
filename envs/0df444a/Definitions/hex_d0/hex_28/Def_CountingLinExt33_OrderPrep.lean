-- Prove2me | Definitions.hex_d0.hex_28.Def_CountingLinExt33_OrderPrep
-- name    : CountingLinExt33_OrderPrep
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T14:32:43.704867+00:00
-- url     : https://prove2.me/theorems/d0286ca5-2916-5a5c-a79b-98877feb153a
-- title:
--   Order input preparation and relocation sandwich combinator
-- statement:
--   Proves Hoare triples for saving any valid `OrderInput` to the odd memory bank, computing its transitive closure, and stitching relocated RAM subroutines (`haltsWithin_sandwich`).
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_a5.hex_92.Def_CountingLinExt33_DualizeAndDP
import Definitions.hex_d8.hex_c4.Def_CountingLinExt33_RAMReloc

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Shared Order Input Preparation & Relocation Stitching (`OrderPrep`)

Provides reusable RAM subroutines and Hoare triples for:
1. `encodeOrder` input memory lemmas (`encodeOrder_getD_zero`, `encodeOrder_edge`, etc.).
2. `progSaveOrderToOdd`: saves `inputMem (encodeOrder a)` into odd bank `2 * k + 21`
   while leaving all even addresses `2 * r + 20` for `r ≥ 2 + n * n` equal to `0`.
3. `progCopyOddToEven`: copies `2 * k + 21` to `2 * k + 20` for `k < 2 + n * n` and
   initializes `m 0 = 0, m 2 = 20`, establishing `RAMReloc.BankMatch (inputMem (encodeOrder a)) m`.
4. `progCopyEvenBToBaseB`: copies `B` indicator from `2 * v + 20` (`v < n`) to `baseB n + v`.
5. `progLoadOrderAndClose`: loads `n`, copies `a.edge` from odd bank via `tmpBase n` to `baseR n`,
   and runs `progFloydWarshall rBaseR` if `a.closed = false` (preserving `baseB n .. baseB n + n - 1`).
6. `haltsWithin_sandwich`: stitches `pre`, `relocProg` (placed after `post ; halt`), `post`, and `halt`
   into a `HaltsWithin` certificate, keeping `post`'s `base` independent of `subProg.length`.
-/

namespace OrderPrep

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP DeadlineDPRAM DualizeAndDP
open scoped Classical

/-! ## Section 1: `encodeOrder` Input Memory Lemmas -/

lemma encodeOrder_length {n : ℕ} (a : OrderInput n) :
    (encodeOrder a).length = 2 + n * n := by
  unfold encodeOrder
  simp [List.length_flatMap, List.map_const']
  omega

lemma encodeOrder_getD_zero {n : ℕ} (a : OrderInput n) :
    inputMem (encodeOrder a) 0 = n := by
  unfold inputMem encodeOrder; simp

lemma encodeOrder_getD_one {n : ℕ} (a : OrderInput n) :
    inputMem (encodeOrder a) 1 = if a.closed then 1 else 0 := by
  unfold inputMem encodeOrder; simp

lemma encodeOrder_edge {n : ℕ} (a : OrderInput n) (u v : Fin n) :
    inputMem (encodeOrder a) (2 + u.val * n + v.val) = if a.edge u v then 1 else 0 := by
  unfold inputMem encodeOrder
  simp only [List.cons_append, List.nil_append, List.getD_eq_getElem?_getD]
  have hidx : 2 + u.val * n + v.val = (u.val * n + v.val) + 2 := by omega
  rw [hidx]
  simp only [List.getElem?_cons_succ]
  have hflat : ∀ (l : List (Fin n)) (k : ℕ),
      (l.flatMap (fun i => (List.finRange n).map (fun j => if a.edge i j then 1 else 0)))[k]? =
        match l[k / n]? with
        | none => none
        | some i =>
          if h : k % n < n then some (if a.edge i ⟨k % n, h⟩ then 1 else 0) else none := by
    intro l
    induction l with
    | nil => intro k; simp
    | cons x xs ih =>
      intro k
      simp only [List.flatMap_cons]
      by_cases hk : k < n
      · rw [List.getElem?_append_left (by simp [hk])]
        rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
        simp [List.getElem?_eq_getElem, hk]
      · rw [List.getElem?_append_right (by simp; omega)]
        simp only [List.length_map, List.length_finRange]
        have hpos : 0 < n := by omega
        have h1 : k - n + n = k := Nat.sub_add_cancel (by omega)
        have hdiv : k / n = (k - n) / n + 1 := by
          have := Nat.add_div_right (k - n) hpos
          rwa [h1] at this
        have hmod : k % n = (k - n) % n := by
          have := Nat.add_mod_right (k - n) n
          rwa [h1] at this
        rw [ih (k - n), hdiv, hmod]
        simp
  rw [hflat (List.finRange n) (u.val * n + v.val)]
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hdiv : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.isLt, add_zero]
  have hmod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  rw [hdiv, hmod]
  simp [List.getElem?_eq_getElem, u.isLt, v.isLt]

lemma encodeOrder_getD_ge {n : ℕ} (a : OrderInput n) {k : ℕ} (hk : 2 + n * n ≤ k) :
    inputMem (encodeOrder a) k = 0 := by
  unfold inputMem
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by rw [encodeOrder_length]; omega)]
  rfl

lemma encodeOrder_bit_le1 {n : ℕ} (a : OrderInput n) {k : ℕ} (hk : 1 ≤ k) :
    inputMem (encodeOrder a) k ≤ 1 := by
  by_cases hk1 : k = 1
  · subst hk1; rw [encodeOrder_getD_one]; split_ifs <;> omega
  · by_cases hlt : k < 2 + n * n
    · have hk2 : k - 2 < n * n := by omega
      have hpos : 0 < n := by
        by_contra h0; push_neg at h0
        have : n = 0 := by omega
        subst this; simp at hk2
      have hu : (k - 2) / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hv : (k - 2) % n < n := Nat.mod_lt (k - 2) hpos
      have heq : k = 2 + (⟨(k - 2) / n, hu⟩ : Fin n).val * n + (⟨(k - 2) % n, hv⟩ : Fin n).val := by
        have := Nat.div_add_mod (k - 2) n; dsimp; rw [Nat.mul_comm]; omega
      rw [heq, encodeOrder_edge]; split_ifs <;> omega
    · rw [encodeOrder_getD_ge a (by omega)]; omega

lemma inputMem_encodeOrder_memB {n : ℕ} (a : OrderInput n) :
    MemB n (inputMem (encodeOrder a)) := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0; rw [encodeOrder_getD_zero]
    have := valBound_ge_heapBase n; unfold heapBase at this; omega
  · have h1 := encodeOrder_bit_le1 a (k := k) (by omega)
    have h2 := valBound_ge_1000 n; omega

/-! ## Section 2: Address Bounds & Temporary Buffer -/

def tmpBase (n : ℕ) : ℕ := 2 * n * n + 6 * n + 100

lemma valBound_ge_2M (n : ℕ) : 2000000 ≤ valBound n := by
  unfold valBound
  have h1 : 2 ^ 8 ≤ (n + 2) ^ (3 * n + 8) :=
    le_trans (Nat.pow_le_pow_left (by omega) 8) (Nat.pow_le_pow_right (by omega) (by omega))
  have h2 : 2 ^ 8 = 256 := by norm_num
  omega

lemma tmpBase_le_valBound (n : ℕ) : tmpBase n + n * n + 200 ≤ valBound n := by
  unfold tmpBase valBound
  have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  nlinarith

lemma baseB_lt_tmpBase (n : ℕ) : baseB n + n < tmpBase n := by
  unfold baseB tmpBase; nlinarith

lemma oddBank_lt_tmpBase (n : ℕ) : 2 * (2 + n * n) + 65 < tmpBase n := by
  unfold tmpBase; nlinarith

lemma evenB_lt_baseB (n v : ℕ) (hv : v < n) : 2 * v + 20 < baseB n := by
  unfold baseB
  have : 2 * v < n * n + 44 := by nlinarith
  omega

/-! ## Section 3: `progSaveOrderToOdd` -/

def stmtPack6 : Stmt :=
  .seqs [
    .add 1 1 1, .add 1 1 2,
    .add 1 1 1, .add 1 1 3,
    .add 1 1 1, .add 1 1 4,
    .add 1 1 1, .add 1 1 5,
    .add 1 1 1, .add 1 1 6
  ]

def stmtMulNN_06 : Stmt :=
  .seqs [
    .const 2 0,
    .const 3 0,
    .add 4 0 2,
    .const 5 1,
    .whileNz 2 4 (.seq (.add 3 3 0) (.sub 4 4 5))
  ]

def stmtCopyTailToOdd : Stmt :=
  .seqs [
    .const 5 1,
    .add 4 3 5,
    .const 6 6,
    .sub 3 4 6,
    .add 5 4 4,
    .const 6 65,
    .add 5 5 6,
    .whileNz 2 3 (.seqs [
      .load 6 4,
      .store 5 6,
      .const 6 1,
      .sub 4 4 6,
      .sub 3 3 6,
      .const 6 2,
      .sub 5 5 6
    ])
  ]

def stmtUnpackOddBit (addr : ℕ) : Stmt :=
  .seqs [
    .half 4 1,
    .add 5 4 4,
    .sub 5 1 5,
    .const 6 addr,
    .store 6 5,
    .add 1 4 2
  ]

def stmtUnpackHeadToOdd : Stmt :=
  .seqs [
    stmtUnpackOddBit 77,
    stmtUnpackOddBit 75,
    stmtUnpackOddBit 73,
    stmtUnpackOddBit 71,
    stmtUnpackOddBit 69,
    stmtUnpackOddBit 67,
    .const 6 65,
    .store 6 0
  ]

def progSaveOrderToOdd : Stmt :=
  .seqs [stmtPack6, stmtMulNN_06, stmtCopyTailToOdd, stmtUnpackHeadToOdd]

lemma stmtPack6_len : stmtPack6.len = 10 := by decide
lemma stmtMulNN_06_len : stmtMulNN_06.len = 8 := by decide
lemma stmtCopyTailToOdd_len : stmtCopyTailToOdd.len = 16 := by decide
lemma stmtUnpackOddBit_len (a : ℕ) : (stmtUnpackOddBit a).len = 6 := by
  simp [stmtUnpackOddBit, Stmt.seqs, Stmt.len]
lemma stmtUnpackHeadToOdd_len : stmtUnpackHeadToOdd.len = 38 := by decide
lemma progSaveOrderToOdd_len : progSaveOrderToOdd.len = 72 := by decide

private lemma hoare_unpackOddBit {P_prog : List Instr} {base n addr val bit : ℕ}
    (haddr_vb : addr ≤ valBound n) (haddr_ge : 20 ≤ addr)
    (hbl : base + 10 ≤ valBound n) (hval_vb : 2 * val + bit ≤ valBound n) (hbit : bit ≤ 1) :
    Hoare P_prog base (valBound n) (stmtUnpackOddBit addr)
      (fun m => MemB n m ∧ m 1 = 2 * val + bit ∧ m 2 = 0)
      (fun m => MemB n m ∧ m 1 = val ∧ m 2 = 0 ∧ m addr = bit)
      6 := by
  have hB1000 := valBound_ge_1000 n
  intro hc m ⟨hmB, hm1, hm2⟩
  have e1 := Exec.half (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega) (hmB 1)
  have hhalf : (2 * val + bit) / 2 = val := by omega
  rw [hm1, hhalf] at e1
  let m1 := Function.update m 4 val
  have hm1B : MemB n m1 := memB_update hmB (by omega)
  have e2 := Exec.add (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m1]; omega) (by simp [m1]; omega)
  rw [show m1 4 = val by simp [m1]] at e2
  let m2 := Function.update m1 5 (val + val)
  have hm2B : MemB n m2 := memB_update hm1B (by omega)
  have hm2_1 : m2 1 = 2 * val + bit := by
    dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm1]
  have e3 := Exec.sub (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm2_1]; omega) (by simp [m2]; omega)
  rw [hm2_1, show m2 5 = val + val by simp [m2], show 2 * val + bit - (val + val) = bit by omega] at e3
  let m3 := Function.update m2 5 bit
  have hm3B : MemB n m3 := memB_update hm2B (by omega)
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left
    (by omega) haddr_vb
  let m4 := Function.update m3 6 addr
  have hm4B : MemB n m4 := memB_update hm3B haddr_vb
  have hm4_5 : m4 5 = bit := by dsimp only [m4]; rw [Function.update_of_ne (by omega)]; simp [m3]
  have e5 := Exec.store (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by simp [m4]; exact haddr_vb) (by rw [hm4_5]; omega)
  rw [show m4 6 = addr by simp [m4], hm4_5] at e5
  let m5 := Function.update m4 addr bit
  have hm5B : MemB n m5 := memB_update hm4B (by omega)
  have hm5_4 : m5 4 = val := by
    dsimp only [m5, m4, m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
  have hm5_2 : m5 2 = 0 := by
    dsimp only [m5, m4, m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc.seq_right.seq_right.seq_right.seq_right.seq_right
    (by omega) (by omega) (by omega) (by rw [hm5_4]; omega) (by rw [hm5_2]; omega)
  rw [hm5_4, hm5_2, Nat.add_zero] at e6
  let m6 := Function.update m5 1 val
  have hm6B : MemB n m6 := memB_update hm5B (by omega)
  exact ⟨m6, 6, le_rfl, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))),
    hm6B, by simp [m6], by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_2],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega)]; simp [m5]⟩

private lemma hoare_unpackOddBit_frame {P_prog : List Instr} {base n addr val bit : ℕ} {m0 : ℕ → ℕ}
    (haddr_vb : addr ≤ valBound n) (haddr_ge : 20 ≤ addr)
    (hbl : base + 10 ≤ valBound n) (hval_vb : 2 * val + bit ≤ valBound n) (hbit : bit ≤ 1) :
    Hoare P_prog base (valBound n) (stmtUnpackOddBit addr)
      (fun m => MemB n m ∧ m 1 = 2 * val + bit ∧ m 2 = 0 ∧ ∀ a, m a = m0 a)
      (fun m => MemB n m ∧ m 1 = val ∧ m 2 = 0 ∧ m addr = bit ∧
        ∀ a, a ≠ 1 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ addr → m a = m0 a)
      6 := by
  have hB1000 := valBound_ge_1000 n
  intro hc m ⟨hmB, hm1, hm2, hm0⟩
  have e1 := Exec.half (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega) (hmB 1)
  have hhalf : (2 * val + bit) / 2 = val := by omega
  rw [hm1, hhalf] at e1
  let m1 := Function.update m 4 val
  have hm1B : MemB n m1 := memB_update hmB (by omega)
  have e2 := Exec.add (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m1]; omega) (by simp [m1]; omega)
  rw [show m1 4 = val by simp [m1]] at e2
  let m2 := Function.update m1 5 (val + val)
  have hm2B : MemB n m2 := memB_update hm1B (by omega)
  have hm2_1 : m2 1 = 2 * val + bit := by
    dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm1]
  have e3 := Exec.sub (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm2_1]; omega) (by simp [m2]; omega)
  rw [hm2_1, show m2 5 = val + val by simp [m2], show 2 * val + bit - (val + val) = bit by omega] at e3
  let m3 := Function.update m2 5 bit
  have hm3B : MemB n m3 := memB_update hm2B (by omega)
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left
    (by omega) haddr_vb
  let m4 := Function.update m3 6 addr
  have hm4B : MemB n m4 := memB_update hm3B haddr_vb
  have hm4_5 : m4 5 = bit := by dsimp only [m4]; rw [Function.update_of_ne (by omega)]; simp [m3]
  have e5 := Exec.store (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by simp [m4]; exact haddr_vb) (by rw [hm4_5]; omega)
  rw [show m4 6 = addr by simp [m4], hm4_5] at e5
  let m5 := Function.update m4 addr bit
  have hm5B : MemB n m5 := memB_update hm4B (by omega)
  have hm5_4 : m5 4 = val := by
    dsimp only [m5, m4, m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
  have hm5_2 : m5 2 = 0 := by
    dsimp only [m5, m4, m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc.seq_right.seq_right.seq_right.seq_right.seq_right
    (by omega) (by omega) (by omega) (by rw [hm5_4]; omega) (by rw [hm5_2]; omega)
  rw [hm5_4, hm5_2, Nat.add_zero] at e6
  let m6 := Function.update m5 1 val
  have hm6B : MemB n m6 := memB_update hm5B (by omega)
  exact ⟨m6, 6, le_rfl, e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))),
    hm6B, by simp [m6], by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_2],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega)]; simp [m5],
    fun a h1 h4 h5 h6 ha => by
      dsimp only [m6, m5, m4, m3, m2, m1]
      rw [Function.update_of_ne h1, Function.update_of_ne ha, Function.update_of_ne h6,
          Function.update_of_ne h5, Function.update_of_ne h5, Function.update_of_ne h4, hm0 a]⟩

set_option maxHeartbeats 2000000 in
theorem hoare_saveOrderToOdd {P_prog : List Instr} {base n : ℕ} (a : OrderInput n)
    (hbl : base + 100 ≤ valBound n) :
    Hoare P_prog base (valBound n) progSaveOrderToOdd
      (fun m => m = inputMem (encodeOrder a))
      (fun m => MemB n m ∧
        (∀ k < 2 + n * n, m (2 * k + 65) = inputMem (encodeOrder a) k) ∧
        (∀ r, 2 + n * n ≤ r → m (2 * r + 20) = 0) ∧
        (∀ addr, 2 * (2 + n * n) + 79 ≤ addr → m addr = 0))
      (10 * n * n + 6 * n + 100) := by
  have hB1000 := valBound_ge_1000 n
  have htb := tmpBase_le_valBound n
  have h2nn_vb : 2 * (n * n) + 200 ≤ valBound n := by unfold tmpBase at htb; nlinarith
  have hnn_vb : n * n ≤ valBound n := by omega
  have hn_vb : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  intro hc m hm_eq
  subst hm_eq
  let inp := inputMem (encodeOrder a)
  have hinpB : MemB n inp := inputMem_encodeOrder_memB a
  have hb : ∀ k, 1 ≤ k → inp k ≤ 1 := fun k hk => encodeOrder_bit_le1 a hk
  have hb1 := hb 1 (by omega); have hb2 := hb 2 (by omega); have hb3 := hb 3 (by omega)
  have hb4 := hb 4 (by omega); have hb5 := hb 5 (by omega); have hb6 := hb 6 (by omega)
  -- Phase 1: stmtPack6
  have hc1 := hc.seq_left
  have ep1 := Exec.add (P := P_prog) (B := valBound n) (m := inp) hc1.seq_left (by omega) (by omega) (by omega) (by omega) (by omega)
  let p1 := Function.update inp 1 (inp 1 + inp 1)
  have ep2 := Exec.add (P := P_prog) (B := valBound n) (m := p1) hc1.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [p1]; omega) (by simp [p1]; omega)
  let p2 := Function.update p1 1 (p1 1 + p1 2)
  have ep3 := Exec.add (P := P_prog) (B := valBound n) (m := p2) hc1.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [p2, p1]; omega) (by simp [p2, p1]; omega)
  let p3 := Function.update p2 1 (p2 1 + p2 1)
  have ep4 := Exec.add (P := P_prog) (B := valBound n) (m := p3) hc1.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [p3, p2, p1]; omega) (by simp [p3, p2, p1]; omega)
  let p4 := Function.update p3 1 (p3 1 + p3 3)
  have ep5 := Exec.add (P := P_prog) (B := valBound n) (m := p4) hc1.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [p4, p3, p2, p1]; omega) (by simp [p4, p3, p2, p1]; omega)
  let p5 := Function.update p4 1 (p4 1 + p4 1)
  have ep6 := Exec.add (P := P_prog) (B := valBound n) (m := p5) hc1.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [p5, p4, p3, p2, p1]; omega) (by simp [p5, p4, p3, p2, p1]; omega)
  let p6 := Function.update p5 1 (p5 1 + p5 4)
  have ep7 := Exec.add (P := P_prog) (B := valBound n) (m := p6) hc1.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [p6, p5, p4, p3, p2, p1]; omega) (by simp [p6, p5, p4, p3, p2, p1]; omega)
  let p7 := Function.update p6 1 (p6 1 + p6 1)
  have ep8 := Exec.add (P := P_prog) (B := valBound n) (m := p7) hc1.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [p7, p6, p5, p4, p3, p2, p1]; omega) (by simp [p7, p6, p5, p4, p3, p2, p1]; omega)
  let p8 := Function.update p7 1 (p7 1 + p7 5)
  have ep9 := Exec.add (P := P_prog) (B := valBound n) (m := p8) hc1.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [p8, p7, p6, p5, p4, p3, p2, p1]; omega) (by simp [p8, p7, p6, p5, p4, p3, p2, p1]; omega)
  let p9 := Function.update p8 1 (p8 1 + p8 1)
  have ep10 := Exec.add (P := P_prog) (B := valBound n) (m := p9) hc1.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (by simp [p9, p8, p7, p6, p5, p4, p3, p2, p1]; omega) (by simp [p9, p8, p7, p6, p5, p4, p3, p2, p1]; omega)
  let mp := Function.update p9 1 (p9 1 + p9 6)
  have hpack_val : mp 1 = 32 * inp 1 + 16 * inp 2 + 8 * inp 3 + 4 * inp 4 + 2 * inp 5 + inp 6 := by
    simp only [mp, p9, p8, p7, p6, p5, p4, p3, p2, p1, Function.update_self,
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 1), Function.update_of_ne (by decide : (3 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (4 : ℕ) ≠ 1), Function.update_of_ne (by decide : (5 : ℕ) ≠ 1),
      Function.update_of_ne (by decide : (6 : ℕ) ≠ 1)]
    ring
  have hmp_ne1 : ∀ k, k ≠ 1 → mp k = inp k := fun k hk => by
    simp only [mp, p9, p8, p7, p6, p5, p4, p3, p2, p1, Function.update_of_ne hk]
  have hmpB : MemB n mp := fun k => by
    by_cases hk : k = 1
    · subst hk; rw [hpack_val]; omega
    · rw [hmp_ne1 k hk]; exact hinpB k
  have e_pack : Exec P_prog base stmtPack6.len (valBound n) inp mp 10 :=
    ep1.seq (ep2.seq (ep3.seq (ep4.seq (ep5.seq (ep6.seq (ep7.seq (ep8.seq (ep9.seq ep10))))))))
  -- Phase 2: stmtMulNN_06
  have hc2 := hc.seq_right.seq_left
  have em1 := Exec.const (P := P_prog) (B := valBound n) (m := mp) hc2.seq_left (by omega) (by omega)
  let m2_1 := Function.update mp 2 0
  have em2 := Exec.const (P := P_prog) (B := valBound n) (m := m2_1) hc2.seq_right.seq_left (by omega) (by omega)
  let m2_2 := Function.update m2_1 3 0
  have hm2_2_0 : m2_2 0 = n := by
    dsimp only [m2_2, m2_1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmp_ne1 0 (by omega)]; exact encodeOrder_getD_zero a
  have hm2_2_2 : m2_2 2 = 0 := by dsimp only [m2_2]; rw [Function.update_of_ne (by omega)]; simp [m2_1]
  have em3 := Exec.add (P := P_prog) (B := valBound n) (m := m2_2) hc2.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm2_2_0]; exact hn_vb) (by rw [hm2_2_2]; omega)
  rw [hm2_2_0, hm2_2_2, Nat.add_zero] at em3
  let m2_3 := Function.update m2_2 4 n
  have em4 := Exec.const (P := P_prog) (B := valBound n) (m := m2_3) hc2.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m2_4 := Function.update m2_3 5 1
  have hm2_4B : MemB n m2_4 := memB_update (memB_update (memB_update (memB_update hmpB (by omega)) (by omega)) hn_vb) (by omega)
  have hm2_4_ge7 : ∀ k, 7 ≤ k → m2_4 k = inp k := fun k hk => by
    dsimp only [m2_4, m2_3, m2_2, m2_1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmp_ne1 k (by omega)]
  have hmul_loop : ∀ rem m_cur,
      MemB n m_cur → m_cur 0 = n → m_cur 1 = mp 1 → m_cur 2 = 0 → m_cur 4 = rem →
      m_cur 5 = 1 → m_cur 3 + rem * n = n * n → (∀ k, 7 ≤ k → m_cur k = inp k) →
      ∃ m_out t, t ≤ 4 * rem + 1 ∧
        Exec P_prog (base + stmtPack6.len + 4) (Stmt.whileNz 2 4 (.seq (.add 3 3 0) (.sub 4 4 5))).len (valBound n) m_cur m_out t ∧
        MemB n m_out ∧ m_out 0 = n ∧ m_out 1 = mp 1 ∧ m_out 2 = 0 ∧ m_out 3 = n * n ∧
        (∀ k, 7 ≤ k → m_out k = inp k) := by
    intro rem
    induction rem with
    | zero =>
      intro m_cur hmB h0 h1 h2 h4 h5 h3 hge7
      have he := Exec.whileNz_exit (B := valBound n) (m := m_cur) hc2.seq_right.seq_right.seq_right.seq_right
        (by omega) (by simp [stmtPack6_len, Stmt.len]; omega) h4
      exact ⟨m_cur, 1, le_rfl, he, hmB, h0, h1, h2, by simpa using h3, hge7⟩
    | succ r ih =>
      intro m_cur hmB h0 h1 h2 h4 h5 h3 hge7
      have hcb := hc2.seq_right.seq_right.seq_right.seq_right.whileNz_body
      have h3n : m_cur 3 + n ≤ n * n := by
        have : (r + 1) * n = r * n + n := by ring
        omega
      have ea := Exec.add (P := P_prog) (B := valBound n) (m := m_cur) hcb.seq_left
        (by omega) (by omega) (by omega) (by omega) (by rw [h0]; exact hn_vb)
      rw [h0] at ea
      let m_a := Function.update m_cur 3 (m_cur 3 + n)
      have hmaB : MemB n m_a := memB_update hmB (by omega)
      have hma4 : m_a 4 = r + 1 := by dsimp only [m_a]; rw [Function.update_of_ne (by omega), h4]
      have hma5 : m_a 5 = 1 := by dsimp only [m_a]; rw [Function.update_of_ne (by omega), h5]
      have es := Exec.sub (P := P_prog) (B := valBound n) (m := m_a) hcb.seq_right
        (by omega) (by omega) (by omega) (by rw [hma4]; have := hmaB 4; rw [hma4] at this; exact this) (by rw [hma5]; omega)
      rw [hma4, hma5, show r + 1 - 1 = r by omega] at es
      let m_b := Function.update m_a 4 r
      have hmbB : MemB n m_b := memB_update hmaB (by have := hmaB 4; omega)
      rcases ih m_b hmbB
        (by dsimp only [m_b, m_a]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h0])
        (by dsimp only [m_b, m_a]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h1])
        (by dsimp only [m_b, m_a]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2])
        (by simp [m_b])
        (by dsimp only [m_b, m_a]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h5])
        (by dsimp only [m_b, m_a]; rw [Function.update_of_ne (by omega), Function.update_self]; have : (r + 1) * n = r * n + n := (by ring); omega)
        (fun k hk => by dsimp only [m_b, m_a]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hge7 k hk]) with
        ⟨m_out, t, ht, e_rest, hmoB, hmo0, hmo1, hmo2, hmo3, hmo7⟩
      have e_step := Exec.whileNz_step (B := valBound n) (m := m_cur) (m₁ := m_b) (m₂ := m_out)
        hc2.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by simp [stmtPack6_len, Stmt.len]; omega)
        (by rw [h4]; omega) (hmB 4) (by dsimp only [m_b, m_a]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2])
        (ea.seq es) e_rest
      exact ⟨m_out, 1 + (1 + 1) + 1 + t, by omega, e_step, hmoB, hmo0, hmo1, hmo2, hmo3, hmo7⟩
  rcases hmul_loop n m2_4 hm2_4B
    (by dsimp only [m2_4, m2_3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_2_0])
    (by dsimp only [m2_4, m2_3, m2_2, m2_1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)])
    (by dsimp only [m2_4, m2_3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_2_2])
    (by dsimp only [m2_4]; rw [Function.update_of_ne (by omega)]; simp [m2_3])
    (by simp [m2_4])
    (by dsimp only [m2_4, m2_3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2_2])
    hm2_4_ge7 with ⟨m2, t2, ht2, e_mul_loop, hm2B, hm2_0, hm2_1, hm2_2, hm2_3, hm2_7⟩
  have e_mul : Exec P_prog (base + stmtPack6.len) stmtMulNN_06.len (valBound n) mp m2 (1 + (1 + (1 + (1 + t2)))) :=
    em1.seq (em2.seq (em3.seq (em4.seq (by convert e_mul_loop using 1 <;> simp [Stmt.seqs, Stmt.len]))))
  -- Phase 3: stmtCopyTailToOdd
  have hc3 := hc.seq_right.seq_right.seq_left
  have ec1 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc3.seq_left (by omega) (by omega)
  let c1 := Function.update m2 5 1
  have ec2 := Exec.add (P := P_prog) (B := valBound n) (m := c1) hc3.seq_right.seq_left
    (by omega) (by omega) (by omega) (by dsimp only [c1]; rw [Function.update_of_ne (by omega), hm2_3]; exact hnn_vb) (by simp [c1]; omega)
  rw [show c1 3 = n * n by dsimp only [c1]; rw [Function.update_of_ne (by omega), hm2_3], show c1 5 = 1 by simp [c1]] at ec2
  let c2 := Function.update c1 4 (n * n + 1)
  have ec3 := Exec.const (P := P_prog) (B := valBound n) (m := c2) hc3.seq_right.seq_right.seq_left (by omega) (by omega)
  let c3 := Function.update c2 6 6
  have ec4 := Exec.sub (P := P_prog) (B := valBound n) (m := c3) hc3.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by dsimp only [c3]; rw [Function.update_of_ne (by omega)]; simp [c2]; omega) (by simp [c3]; omega)
  rw [show c3 4 = n * n + 1 by dsimp only [c3]; rw [Function.update_of_ne (by omega)]; simp [c2], show c3 6 = 6 by simp [c3]] at ec4
  let c4 := Function.update c3 3 (n * n + 1 - 6)
  have ec5 := Exec.add (P := P_prog) (B := valBound n) (m := c4) hc3.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega)
    (by dsimp only [c4, c3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [c2]; omega)
    (by dsimp only [c4, c3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [c2]; omega)
  rw [show c4 4 = n * n + 1 by dsimp only [c4, c3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [c2]] at ec5
  let c5 := Function.update c4 5 (n * n + 1 + (n * n + 1))
  have ec6 := Exec.const (P := P_prog) (B := valBound n) (m := c5) hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let c6 := Function.update c5 6 65
  have ec7 := Exec.add (P := P_prog) (B := valBound n) (m := c6) hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega)
    (by dsimp only [c6]; rw [Function.update_of_ne (by omega)]; simp [c5]; omega)
    (by simp [c6]; omega)
  rw [show c6 5 = n * n + 1 + (n * n + 1) by dsimp only [c6]; rw [Function.update_of_ne (by omega)]; simp [c5],
      show c6 6 = 65 by simp [c6]] at ec7
  let c7 := Function.update c6 5 (n * n + 1 + (n * n + 1) + 65)
  have hc7B : MemB n c7 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hm2B (by omega))
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hc7_ge7 : ∀ k, 7 ≤ k → c7 k = inp k := fun k hk => by
    dsimp only [c7, c6, c5, c4, c3, c2, c1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), hm2_7 k hk]
  have hcopy_loop : ∀ rem m_cur,
      MemB n m_cur → m_cur 0 = n → m_cur 1 = mp 1 → m_cur 2 = 0 →
      m_cur 3 = rem → (0 < rem → m_cur 4 = 6 + rem) → m_cur 5 = 2 * m_cur 4 + 65 →
      6 + rem ≤ n * n + 1 ∨ rem = 0 →
      (∀ k, 7 ≤ k → k ≤ 6 + rem → m_cur k = inp k) →
      (∀ k, 7 ≤ k → 6 + rem < k → k < 2 + n * n → m_cur (2 * k + 65) = inp k) →
      (∀ r, 2 + n * n ≤ r → m_cur (2 * r + 20) = 0) →
      (∀ addr, 2 * (2 + n * n) + 79 ≤ addr → m_cur addr = 0) →
      ∃ m_out t, t ≤ 9 * rem + 1 ∧
        Exec P_prog (base + stmtPack6.len + stmtMulNN_06.len + 7)
          (Stmt.whileNz 2 3 (.seqs [.load 6 4, .store 5 6, .const 6 1, .sub 4 4 6, .sub 3 3 6, .const 6 2, .sub 5 5 6])).len
          (valBound n) m_cur m_out t ∧
        MemB n m_out ∧ m_out 0 = n ∧ m_out 1 = mp 1 ∧ m_out 2 = 0 ∧
        (∀ k, 7 ≤ k → k < 2 + n * n → m_out (2 * k + 65) = inp k) ∧
        (∀ r, 2 + n * n ≤ r → m_out (2 * r + 20) = 0) ∧
        (∀ addr, 2 * (2 + n * n) + 79 ≤ addr → m_out addr = 0) := by
    intro rem
    induction rem with
    | zero =>
      intro m_cur hmB h0 h1 h2 h3 _ _ _ _ hdone hev hhi
      have he := Exec.whileNz_exit (B := valBound n) (m := m_cur)
        hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
        (by omega) (by simp [stmtPack6_len, stmtMulNN_06_len, Stmt.seqs, Stmt.len]; omega) h3
      exact ⟨m_cur, 1, le_rfl, by convert he using 1; simp [Stmt.len], hmB, h0, h1, h2,
        fun k hk1 hk2 => hdone k hk1 (by omega) hk2, hev, hhi⟩
    | succ r ih =>
      intro m_cur hmB h0 h1 h2 h3 h4 h5 hle hsrc hdone hev hhi
      have hsrc_eq : m_cur 4 = 6 + (r + 1) := h4 (Nat.succ_pos r)
      have hsrc_le : 6 + (r + 1) ≤ n * n + 1 := by rcases hle with h | h <;> omega
      have hdst_eq : m_cur 5 = 2 * (6 + (r + 1)) + 65 := by omega
      have hdst_vb : 2 * (6 + (r + 1)) + 65 ≤ valBound n := by omega
      have hcb := hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.whileNz_body
      have hval_eq : m_cur (6 + (r + 1)) = inp (6 + (r + 1)) := hsrc (6 + (r + 1)) (by omega) le_rfl
      have hval_le : inp (6 + (r + 1)) ≤ 1 := hb _ (by omega)
      have el1 := Exec.load (P := P_prog) (B := valBound n) (m := m_cur) hcb.seq_left
        (by omega) (by omega) (by rw [hsrc_eq]; unfold tmpBase at htb; omega) (by rw [hsrc_eq, hval_eq]; omega)
      rw [hsrc_eq, hval_eq] at el1
      let l1 := Function.update m_cur 6 (inp (6 + (r + 1)))
      have el2 := Exec.store (P := P_prog) (B := valBound n) (m := l1) hcb.seq_right.seq_left
        (by omega) (by omega) (by dsimp only [l1]; rw [Function.update_of_ne (by omega), hdst_eq]; exact hdst_vb)
        (by simp [l1]; omega)
      rw [show l1 5 = 2 * (6 + (r + 1)) + 65 by dsimp only [l1]; rw [Function.update_of_ne (by omega), hdst_eq],
          show l1 6 = inp (6 + (r + 1)) by simp [l1]] at el2
      let l2 := Function.update l1 (2 * (6 + (r + 1)) + 65) (inp (6 + (r + 1)))
      have el3 := Exec.const (P := P_prog) (B := valBound n) (m := l2) hcb.seq_right.seq_right.seq_left (by omega) (by omega)
      let l3 := Function.update l2 6 1
      have hl3_4 : l3 4 = 6 + (r + 1) := by
        dsimp only [l3, l2, l1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsrc_eq]
      have el4 := Exec.sub (P := P_prog) (B := valBound n) (m := l3) hcb.seq_right.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hl3_4]; unfold tmpBase at htb; omega) (by simp [l3]; omega)
      rw [hl3_4, show l3 6 = 1 by simp [l3], show 6 + (r + 1) - 1 = 6 + r by omega] at el4
      let l4 := Function.update l3 4 (6 + r)
      have hl4_3 : l4 3 = r + 1 := by
        dsimp only [l4, l3, l2, l1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h3]
      have hl4_6 : l4 6 = 1 := by dsimp only [l4]; rw [Function.update_of_ne (by omega)]; simp [l3]
      have el5 := Exec.sub (P := P_prog) (B := valBound n) (m := l4) hcb.seq_right.seq_right.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hl4_3]; unfold tmpBase at htb; omega) (by rw [hl4_6]; omega)
      rw [hl4_3, hl4_6, show r + 1 - 1 = r by omega] at el5
      let l5 := Function.update l4 3 r
      have el6 := Exec.const (P := P_prog) (B := valBound n) (m := l5) hcb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
      let l6 := Function.update l5 6 2
      have hl6_5 : l6 5 = 2 * (6 + (r + 1)) + 65 := by
        dsimp only [l6, l5, l4, l3, l2, l1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hdst_eq]
      have el7 := Exec.sub (P := P_prog) (B := valBound n) (m := l6) hcb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hl6_5]; exact hdst_vb) (by simp [l6]; omega)
      rw [hl6_5, show l6 6 = 2 by simp [l6], show 2 * (6 + (r + 1)) + 65 - 2 = 2 * (6 + r) + 65 by omega] at el7
      let l7 := Function.update l6 5 (2 * (6 + r) + 65)
      have hl7_eq : ∀ a, a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ 2 * (6 + (r + 1)) + 65 → l7 a = m_cur a :=
        fun a ha3 ha4 ha5 ha6 haD => by
          dsimp only [l7, l6, l5, l4, l3, l2, l1]
          rw [Function.update_of_ne ha5, Function.update_of_ne ha6, Function.update_of_ne ha3,
              Function.update_of_ne ha4, Function.update_of_ne ha6, Function.update_of_ne haD, Function.update_of_ne ha6]
      have hl7B : MemB n l7 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hmB (by omega))
        (by omega)) (by omega)) (by unfold tmpBase at htb; omega)) (by unfold tmpBase at htb; omega)) (by omega)) (by omega)
      rcases ih l7 hl7B
        (by rw [hl7_eq 0 (by omega) (by omega) (by omega) (by omega) (by omega), h0])
        (by rw [hl7_eq 1 (by omega) (by omega) (by omega) (by omega) (by omega), h1])
        (by rw [hl7_eq 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2])
        (by dsimp only [l7, l6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [l5])
        (fun _ => by dsimp only [l7, l6, l5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [l4])
        (by dsimp only [l7, l6, l5]; rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [l4])
        (Or.inl (by omega))
        (fun k hk1 hk2 => by rw [hl7_eq k (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hsrc k hk1 (by omega))
        (fun k hk1 hk2 hk3 => by
          by_cases hkeq : k = 6 + (r + 1)
          · subst hkeq
            dsimp only [l7, l6, l5, l4, l3]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [l2]
          · rw [hl7_eq _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hdone k hk1 (by omega) hk3)
        (fun rv hrv => by rw [hl7_eq _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hev rv hrv)
        (fun addr haddr => by rw [hl7_eq _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hhi addr haddr) with
        ⟨m_out, t, ht, e_rest, hmoB, hmo0, hmo1, hmo2, hmo_odd, hmo_ev, hmo_hi⟩
      have e_step := Exec.whileNz_step (B := valBound n) (m := m_cur) (m₁ := l7) (m₂ := m_out)
        hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
        (by omega) (by omega) (by simp [stmtPack6_len, stmtMulNN_06_len, Stmt.seqs, Stmt.len]; omega)
        (by rw [h3]; omega) (hmB 3) (by rw [hl7_eq 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2])
        (el1.seq (el2.seq (el3.seq (el4.seq (el5.seq (el6.seq el7)))))) (by convert e_rest using 1; simp [Stmt.len])
      exact ⟨m_out, 1 + 7 + 1 + t, by omega, by convert e_step using 1; simp [Stmt.len], hmoB, hmo0, hmo1, hmo2, hmo_odd, hmo_ev, hmo_hi⟩
  rcases hcopy_loop (n * n + 1 - 6) c7 hc7B
    (by dsimp only [c7, c6, c5, c4, c3, c2, c1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_0])
    (by dsimp only [c7, c6, c5, c4, c3, c2, c1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_1])
    (by dsimp only [c7, c6, c5, c4, c3, c2, c1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_2])
    (by dsimp only [c7, c6, c5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [c4])
    (fun hpos => by dsimp only [c7, c6, c5, c4, c3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [c2]; omega)
    (by dsimp only [c7, c6, c5, c4, c3]; rw [Function.update_self, Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [c2]; omega)
    (by by_cases h : n * n + 1 ≤ 6; exact Or.inr (by omega); exact Or.inl (by omega))
    (fun k hk1 _ => hc7_ge7 k hk1)
    (fun k hk1 hk2 hk3 => by omega)
    (fun rv hrv => by rw [hc7_ge7 _ (by omega)]; exact encodeOrder_getD_ge a (by omega))
    (fun addr haddr => by rw [hc7_ge7 _ (by omega)]; exact encodeOrder_getD_ge a (by omega)) with
    ⟨m3, t3, ht3, e_copy_loop, hm3B, hm3_0, hm3_1, hm3_2, hm3_odd, hm3_ev, hm3_hi⟩
  have e_copy : Exec P_prog (base + stmtPack6.len + stmtMulNN_06.len) stmtCopyTailToOdd.len (valBound n) m2 m3 (1 + (1 + (1 + (1 + (1 + (1 + (1 + t3))))))) :=
    ec1.seq (ec2.seq (ec3.seq (ec4.seq (ec5.seq (ec6.seq (ec7.seq (by convert e_copy_loop using 1 <;> simp [Stmt.seqs, Stmt.len])))))))
  -- Phase 4: stmtUnpackHeadToOdd
  have hc4 := hc.seq_right.seq_right.seq_right
  have hu6 := hoare_unpackOddBit_frame (P_prog := P_prog) (base := base + stmtPack6.len + stmtMulNN_06.len + stmtCopyTailToOdd.len) (n := n)
    (addr := 77) (val := 16 * inp 1 + 8 * inp 2 + 4 * inp 3 + 2 * inp 4 + inp 5) (bit := inp 6) (m0 := m3)
    (by omega) (by omega) (by simp [stmtPack6_len, stmtMulNN_06_len, stmtCopyTailToOdd_len]; omega) (by omega) hb6
  rcases hu6 (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc4.seq_left) m3
    ⟨hm3B, by rw [hm3_1, hpack_val]; ring, hm3_2, fun _ => rfl⟩ with ⟨u6, tu6, htu6, eu6, hu6B, hu6_1, hu6_2, hu6_33, hu6Fr⟩
  have hu5 := hoare_unpackOddBit_frame (P_prog := P_prog) (base := base + stmtPack6.len + stmtMulNN_06.len + stmtCopyTailToOdd.len + 6) (n := n)
    (addr := 75) (val := 8 * inp 1 + 4 * inp 2 + 2 * inp 3 + inp 4) (bit := inp 5) (m0 := u6)
    (by omega) (by omega) (by simp [stmtPack6_len, stmtMulNN_06_len, stmtCopyTailToOdd_len]; omega) (by omega) hb5
  rcases hu5 (by simpa [stmtUnpackOddBit_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc4.seq_right.seq_left) u6
    ⟨hu6B, by rw [hu6_1]; ring, hu6_2, fun _ => rfl⟩ with ⟨u5, tu5, htu5, eu5, hu5B, hu5_1, hu5_2, hu5_31, hu5Fr⟩
  have hu4 := hoare_unpackOddBit_frame (P_prog := P_prog) (base := base + stmtPack6.len + stmtMulNN_06.len + stmtCopyTailToOdd.len + 12) (n := n)
    (addr := 73) (val := 4 * inp 1 + 2 * inp 2 + inp 3) (bit := inp 4) (m0 := u5)
    (by omega) (by omega) (by simp [stmtPack6_len, stmtMulNN_06_len, stmtCopyTailToOdd_len]; omega) (by omega) hb4
  rcases hu4 (by simpa [stmtUnpackOddBit_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc4.seq_right.seq_right.seq_left) u5
    ⟨hu5B, by rw [hu5_1]; ring, hu5_2, fun _ => rfl⟩ with ⟨u4, tu4, htu4, eu4, hu4B, hu4_1, hu4_2, hu4_29, hu4Fr⟩
  have hu3 := hoare_unpackOddBit_frame (P_prog := P_prog) (base := base + stmtPack6.len + stmtMulNN_06.len + stmtCopyTailToOdd.len + 18) (n := n)
    (addr := 71) (val := 2 * inp 1 + inp 2) (bit := inp 3) (m0 := u4)
    (by omega) (by omega) (by simp [stmtPack6_len, stmtMulNN_06_len, stmtCopyTailToOdd_len]; omega) (by omega) hb3
  rcases hu3 (by simpa [stmtUnpackOddBit_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc4.seq_right.seq_right.seq_right.seq_left) u4
    ⟨hu4B, by rw [hu4_1]; ring, hu4_2, fun _ => rfl⟩ with ⟨u3, tu3, htu3, eu3, hu3B, hu3_1, hu3_2, hu3_27, hu3Fr⟩
  have hu2 := hoare_unpackOddBit_frame (P_prog := P_prog) (base := base + stmtPack6.len + stmtMulNN_06.len + stmtCopyTailToOdd.len + 24) (n := n)
    (addr := 69) (val := inp 1) (bit := inp 2) (m0 := u3)
    (by omega) (by omega) (by simp [stmtPack6_len, stmtMulNN_06_len, stmtCopyTailToOdd_len]; omega) (by omega) hb2
  rcases hu2 (by simpa [stmtUnpackOddBit_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc4.seq_right.seq_right.seq_right.seq_right.seq_left) u3
    ⟨hu3B, hu3_1, hu3_2, fun _ => rfl⟩ with ⟨u2, tu2, htu2, eu2, hu2B, hu2_1, hu2_2, hu2_25, hu2Fr⟩
  have hu1 := hoare_unpackOddBit_frame (P_prog := P_prog) (base := base + stmtPack6.len + stmtMulNN_06.len + stmtCopyTailToOdd.len + 30) (n := n)
    (addr := 67) (val := 0) (bit := inp 1) (m0 := u2)
    (by omega) (by omega) (by simp [stmtPack6_len, stmtMulNN_06_len, stmtCopyTailToOdd_len]; omega) (by omega) hb1
  rcases hu1 (by simpa [stmtUnpackOddBit_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc4.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left) u2
    ⟨hu2B, by rw [hu2_1]; ring, hu2_2, fun _ => rfl⟩ with ⟨u1, tu1, htu1, eu1, hu1B, _, _, hu1_23, hu1Fr⟩
  have hu1_0 : u1 0 = n := by
    rw [hu1Fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        hu2Fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        hu3Fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        hu4Fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        hu5Fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
        hu6Fr 0 (by omega) (by omega) (by omega) (by omega) (by omega), hm3_0]
  have hc4_end := hc4.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have eu0_1 := Exec.const (P := P_prog) (B := valBound n) (m := u1) hc4_end.seq_left (by omega) (by omega)
  let u0_1 := Function.update u1 6 65
  have eu0_2 := Exec.store (P := P_prog) (B := valBound n) (m := u0_1) hc4_end.seq_right
    (by omega) (by omega) (by simp [u0_1]; omega) (by dsimp only [u0_1]; rw [Function.update_of_ne (by omega), hu1_0]; exact hn_vb)
  rw [show u0_1 6 = 65 by simp [u0_1], show u0_1 0 = n by dsimp only [u0_1]; rw [Function.update_of_ne (by omega), hu1_0]] at eu0_2
  let m_end := Function.update u0_1 65 n
  have hmendB : MemB n m_end := memB_update (memB_update hu1B (by omega)) hn_vb
  have hmend_fr : ∀ k, k ≠ 1 → k ≠ 4 → k ≠ 5 → k ≠ 6 → k ≠ 65 → k ≠ 67 → k ≠ 69 → k ≠ 71 → k ≠ 73 → k ≠ 75 → k ≠ 77 → m_end k = m3 k :=
    fun k h1 h4 h5 h6 h21 h23 h25 h27 h29 h31 h33 => by
      dsimp only [m_end, u0_1]
      rw [Function.update_of_ne h21, Function.update_of_ne h6,
          hu1Fr k h1 h4 h5 h6 h23, hu2Fr k h1 h4 h5 h6 h25, hu3Fr k h1 h4 h5 h6 h27,
          hu4Fr k h1 h4 h5 h6 h29, hu5Fr k h1 h4 h5 h6 h31, hu6Fr k h1 h4 h5 h6 h33]
  have e_head : Exec P_prog (base + stmtPack6.len + stmtMulNN_06.len + stmtCopyTailToOdd.len) stmtUnpackHeadToOdd.len (valBound n) m3 m_end
      (tu6 + (tu5 + (tu4 + (tu3 + (tu2 + (tu1 + (1 + 1))))))) := by
    have e7 := eu0_1.seq eu0_2
    have e6 := eu1.seq (by convert e7 using 1; simp [stmtUnpackOddBit_len, Stmt.len])
    have e5 := eu2.seq (by convert e6 using 1; simp [stmtUnpackOddBit_len, Stmt.len])
    have e4 := eu3.seq (by convert e5 using 1; simp [stmtUnpackOddBit_len, Stmt.len])
    have e3 := eu4.seq (by convert e4 using 1; simp [stmtUnpackOddBit_len, Stmt.len])
    have e2 := eu5.seq (by convert e3 using 1; simp [stmtUnpackOddBit_len, Stmt.len])
    convert eu6.seq (by convert e2 using 1; simp [stmtUnpackOddBit_len, Stmt.len]) using 1
    simp [stmtUnpackHeadToOdd, stmtUnpackOddBit_len, Stmt.seqs, Stmt.len]
  refine ⟨m_end, 10 + ((1 + (1 + (1 + (1 + t2)))) + ((1 + (1 + (1 + (1 + (1 + (1 + (1 + t3))))))) + (tu6 + (tu5 + (tu4 + (tu3 + (tu2 + (tu1 + (1 + 1))))))))),
    by have : 9 * (n * n) ≤ 10 * n * n := by clear * -; nlinarith
       omega,
    by convert e_pack.seq (e_mul.seq (e_copy.seq e_head)) using 1; simp [progSaveOrderToOdd, Stmt.seqs, Stmt.len],
    hmendB, ?_, ?_, ?_⟩
  · intro k hk
    by_cases hk7 : 7 ≤ k
    · rw [hmend_fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      exact hm3_odd k hk7 hk
    · interval_cases k
      · dsimp only [m_end]; rw [Function.update_self]; exact (encodeOrder_getD_zero a).symm
      · dsimp only [m_end, u0_1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hu1_23]
      · dsimp only [m_end, u0_1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hu1Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu2_25]
      · dsimp only [m_end, u0_1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hu1Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu2Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu3_27]
      · dsimp only [m_end, u0_1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hu1Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu2Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu3Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu4_29]
      · dsimp only [m_end, u0_1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hu1Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu2Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu3Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu4Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu5_31]
      · dsimp only [m_end, u0_1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hu1Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu2Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu3Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu4Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu5Fr _ (by omega) (by omega) (by omega) (by omega) (by omega), hu6_33]
  · intro rv hrv
    rw [hmend_fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hm3_ev rv hrv
  · intro addr haddr
    rw [hmend_fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact hm3_hi addr haddr

/-! ## Section 4: `progCopyOddToEven` (establishes `BankMatch (inputMem (encodeOrder a))`) -/

def progCopyOddToEven : Stmt :=
  .seqs [
    .const 6 65,
    .load 0 6,
    .const 2 0,
    .const 3 0,
    .add 4 0 2,
    .const 5 1,
    .whileNz 2 4 (.seq (.add 3 3 0) (.sub 4 4 5)),
    .const 6 2,
    .add 3 3 6,
    .const 4 65,
    .const 5 20,
    .whileNz 2 3 (.seqs [
      .load 6 4,
      .store 5 6,
      .const 6 2,
      .add 4 4 6,
      .add 5 5 6,
      .const 6 1,
      .sub 3 3 6
    ]),
    .const 0 0,
    .const 2 20
  ]

lemma progCopyOddToEven_len : progCopyOddToEven.len = 25 := by decide

theorem hoare_copyOddToEven {P_prog : List Instr} {base n : ℕ} (a : OrderInput n) {m0 : ℕ → ℕ}
    (hbl : base + 40 ≤ valBound n) :
    Hoare P_prog base (valBound n) progCopyOddToEven
      (fun m => MemB n m ∧
        (∀ k < 2 + n * n, m (2 * k + 65) = inputMem (encodeOrder a) k) ∧
        (∀ r, 2 + n * n ≤ r → m (2 * r + 20) = 0) ∧
        ∀ addr, m addr = m0 addr)
      (fun m => MemB n m ∧ RAMReloc.BankMatch (inputMem (encodeOrder a)) m ∧
        ∀ addr, addr % 2 = 1 → 65 ≤ addr → m addr = m0 addr)
      (10 * n * n + 6 * n + 40) := by
  have hB1000 := valBound_ge_1000 n
  have htb := tmpBase_le_valBound n
  have h2nn_vb : 2 * (n * n) + 200 ≤ valBound n := by unfold tmpBase at htb; nlinarith
  have hnn_vb : n * n ≤ valBound n := by omega
  have hn_vb : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  intro hc m ⟨hmB, hodd, hev, hm0⟩
  have h21 : m 65 = n := by simpa [encodeOrder_getD_zero] using hodd 0 (by omega)
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 6 65
  have hm1_21 : m1 65 = n := by dsimp only [m1]; rw [Function.update_of_ne (by omega), h21]
  have e2 := Exec.load (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by simp [m1]; omega) (by rw [show m1 6 = 65 by simp [m1], hm1_21]; exact hn_vb)
  rw [show m1 6 = 65 by simp [m1], hm1_21] at e2
  let m2 := Function.update m1 0 n
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 2 0
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m4 := Function.update m3 3 0
  have hm4_0 : m4 0 = n := by dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2]
  have hm4_2 : m4 2 = 0 := by dsimp only [m4]; rw [Function.update_of_ne (by omega)]; simp [m3]
  have e5 := Exec.add (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm4_0]; exact hn_vb) (by rw [hm4_2]; omega)
  rw [hm4_0, hm4_2, Nat.add_zero] at e5
  let m5 := Function.update m4 4 n
  have e6 := Exec.const (P := P_prog) (B := valBound n) (m := m5) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m6 := Function.update m5 5 1
  have hm6B : MemB n m6 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hmB (by omega)) hn_vb) (by omega)) (by omega)) hn_vb) (by omega)
  have hm6_ge20 : ∀ addr, 20 ≤ addr → m6 addr = m0 addr := fun addr ha => by
    dsimp only [m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm0 addr]
  -- Multiply loop: m 3 := n * n
  have hc_w1 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have hmul : ∀ rem mc,
      MemB n mc → mc 0 = n → mc 2 = 0 → mc 4 = rem → mc 5 = 1 → mc 3 + rem * n = n * n →
      (∀ addr, 20 ≤ addr → mc addr = m0 addr) →
      ∃ mo t, t ≤ 4 * rem + 1 ∧
        Exec P_prog (base + 6) (Stmt.whileNz 2 4 (.seq (.add 3 3 0) (.sub 4 4 5))).len (valBound n) mc mo t ∧
        MemB n mo ∧ mo 2 = 0 ∧ mo 3 = n * n ∧ (∀ addr, 20 ≤ addr → mo addr = m0 addr) := by
    intro rem
    induction rem with
    | zero =>
      intro mc hB h0 h2 h4 h5 h3 hge
      have he := Exec.whileNz_exit (B := valBound n) (m := mc) hc_w1.seq_left (by omega) (by simp [Stmt.len]; omega) h4
      exact ⟨mc, 1, le_rfl, by convert he using 1; simp [Stmt.len], hB, h2, by simpa using h3, hge⟩
    | succ r ih =>
      intro mc hB h0 h2 h4 h5 h3 hge
      have hcb := hc_w1.seq_left.whileNz_body
      have h3n : mc 3 + n ≤ n * n := by have : (r + 1) * n = r * n + n := (by ring); omega
      have ea := Exec.add (P := P_prog) (B := valBound n) (m := mc) hcb.seq_left (by omega) (by omega) (by omega) (by omega) (by rw [h0]; exact hn_vb)
      rw [h0] at ea
      let ma := Function.update mc 3 (mc 3 + n)
      have hmaB : MemB n ma := memB_update hB (by omega)
      have es := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hcb.seq_right (by omega) (by omega) (by omega)
        (by have := hmaB 4; exact this)
        (by dsimp only [ma]; rw [Function.update_of_ne (by omega), h5]; omega)
      rw [show ma 4 = r + 1 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h4],
          show ma 5 = 1 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h5], show r + 1 - 1 = r by omega] at es
      let mb := Function.update ma 4 r
      have hmbB : MemB n mb := memB_update hmaB (by have := hmaB 4; dsimp only [ma] at this; rw [Function.update_of_ne (by omega), h4] at this; omega)
      rcases ih mb hmbB
        (by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h0])
        (by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2])
        (by simp [mb])
        (by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h5])
        (by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_self]; have : (r + 1) * n = r * n + n := (by ring); omega)
        (fun addr ha => by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hge addr ha]) with
        ⟨mo, t, ht, e_r, hmoB, hmo2, hmo3, hmo_ge⟩
      have e_st := Exec.whileNz_step (B := valBound n) (m := mc) (m₁ := mb) (m₂ := mo) hc_w1.seq_left
        (by omega) (by omega) (by simp [Stmt.len]; omega) (by rw [h4]; omega) (hB 4)
        (by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2])
        (ea.seq es) (by convert e_r using 1; simp [Stmt.len])
      exact ⟨mo, 1 + (1 + 1) + 1 + t, by omega, by convert e_st using 1; simp [Stmt.len], hmoB, hmo2, hmo3, hmo_ge⟩
  rcases hmul n m6 hm6B
    (by dsimp only [m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm4_0])
    (by dsimp only [m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm4_2])
    (by dsimp only [m6]; rw [Function.update_of_ne (by omega)]; simp [m5])
    (by simp [m6])
    (by dsimp only [m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m4])
    hm6_ge20 with ⟨m7, t7, ht7, e_mul, hm7B, hm7_2, hm7_3, hm7_ge20⟩
  -- Setup copy loop
  have hc_c := hc_w1.seq_right
  have ec1 := Exec.const (P := P_prog) (B := valBound n) (m := m7) hc_c.seq_left (by omega) (by omega)
  let m8 := Function.update m7 6 2
  have ec2 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc_c.seq_right.seq_left
    (by omega) (by omega) (by omega) (by dsimp only [m8]; rw [Function.update_of_ne (by omega), hm7_3]; exact hnn_vb) (by simp [m8]; omega)
  rw [show m8 3 = n * n by dsimp only [m8]; rw [Function.update_of_ne (by omega), hm7_3], show m8 6 = 2 by simp [m8]] at ec2
  let m9 := Function.update m8 3 (n * n + 2)
  have ec3 := Exec.const (P := P_prog) (B := valBound n) (m := m9) hc_c.seq_right.seq_right.seq_left (by omega) (by omega)
  let m10 := Function.update m9 4 65
  have ec4 := Exec.const (P := P_prog) (B := valBound n) (m := m10) hc_c.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m11 := Function.update m10 5 20
  have hm11B : MemB n m11 := memB_update (memB_update (memB_update (memB_update hm7B (by omega)) (by omega)) (by omega)) (by omega)
  have hm11_ge20 : ∀ addr, 20 ≤ addr → m11 addr = m0 addr := fun addr ha => by
    dsimp only [m11, m10, m9, m8]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm7_ge20 addr ha]
  have hc_w2 := hc_c.seq_right.seq_right.seq_right.seq_right
  -- Copy loop: for k = 0 .. n*n + 1, copy m (2*k+65) to m (2*k+20)
  have hcp : ∀ rem k mc,
      k + rem = 2 + n * n → MemB n mc → mc 2 = 0 → mc 3 = rem →
      mc 4 = 2 * k + 65 → mc 5 = 2 * k + 20 →
      (∀ j < k, mc (2 * j + 20) = inputMem (encodeOrder a) j) →
      (∀ r, 2 + n * n ≤ r → mc (2 * r + 20) = 0) →
      (∀ addr, addr % 2 = 1 → 65 ≤ addr → mc addr = m0 addr) →
      ∃ mo t, t ≤ 9 * rem + 1 ∧
        Exec P_prog (base + 14)
          (Stmt.whileNz 2 3 (.seqs [.load 6 4, .store 5 6, .const 6 2, .add 4 4 6, .add 5 5 6, .const 6 1, .sub 3 3 6])).len
          (valBound n) mc mo t ∧
        MemB n mo ∧
        (∀ j < 2 + n * n, mo (2 * j + 20) = inputMem (encodeOrder a) j) ∧
        (∀ r, 2 + n * n ≤ r → mo (2 * r + 20) = 0) ∧
        (∀ addr, addr % 2 = 1 → 65 ≤ addr → mo addr = m0 addr) := by
    intro rem
    induction rem with
    | zero =>
      intro k mc hkr hB h2 h3 _ _ hdone hev hodd_fr
      have he := Exec.whileNz_exit (B := valBound n) (m := mc) hc_w2.seq_left (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) h3
      exact ⟨mc, 1, le_rfl, by convert he using 1; simp [Stmt.len], hB, fun j hj => hdone j (by omega), hev, hodd_fr⟩
    | succ r ih =>
      intro k mc hkr hB h2 h3 h4 h5 hdone hev hodd_fr
      have hcb := hc_w2.seq_left.whileNz_body
      have hsrc_vb : 2 * k + 65 ≤ valBound n := by omega
      have hval : mc (2 * k + 65) = inputMem (encodeOrder a) k := by
        rw [hodd_fr _ (by omega) (by omega), ← hm0 _, hodd k (by omega)]
      have hval_vb : inputMem (encodeOrder a) k ≤ valBound n := inputMem_encodeOrder_memB a k
      have el1 := Exec.load (P := P_prog) (B := valBound n) (m := mc) hcb.seq_left
        (by omega) (by omega) (by rw [h4]; exact hsrc_vb) (by rw [h4, hval]; exact hval_vb)
      rw [h4, hval] at el1
      let l1 := Function.update mc 6 (inputMem (encodeOrder a) k)
      have el2 := Exec.store (P := P_prog) (B := valBound n) (m := l1) hcb.seq_right.seq_left
        (by omega) (by omega) (by dsimp only [l1]; rw [Function.update_of_ne (by omega), h5]; omega) (by simp [l1]; exact hval_vb)
      rw [show l1 5 = 2 * k + 20 by dsimp only [l1]; rw [Function.update_of_ne (by omega), h5],
          show l1 6 = inputMem (encodeOrder a) k by simp [l1]] at el2
      let l2 := Function.update l1 (2 * k + 20) (inputMem (encodeOrder a) k)
      have el3 := Exec.const (P := P_prog) (B := valBound n) (m := l2) hcb.seq_right.seq_right.seq_left (by omega) (by omega)
      let l3 := Function.update l2 6 2
      have hl3_4 : l3 4 = 2 * k + 65 := by dsimp only [l3, l2, l1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h4]
      have el4 := Exec.add (P := P_prog) (B := valBound n) (m := l3) hcb.seq_right.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hl3_4]; exact hsrc_vb) (by simp [l3]; omega)
      rw [hl3_4, show l3 6 = 2 by simp [l3]] at el4
      let l4 := Function.update l3 4 (2 * k + 65 + 2)
      have hl4_5 : l4 5 = 2 * k + 20 := by
        dsimp only [l4, l3, l2, l1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h5]
      have hl4_6 : l4 6 = 2 := by dsimp only [l4]; rw [Function.update_of_ne (by omega)]; simp [l3]
      have el5 := Exec.add (P := P_prog) (B := valBound n) (m := l4) hcb.seq_right.seq_right.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hl4_5]; omega) (by rw [hl4_6]; omega)
      rw [hl4_5, hl4_6] at el5
      let l5 := Function.update l4 5 (2 * k + 20 + 2)
      have el6 := Exec.const (P := P_prog) (B := valBound n) (m := l5) hcb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
      let l6 := Function.update l5 6 1
      have hl6_3 : l6 3 = r + 1 := by
        dsimp only [l6, l5, l4, l3, l2, l1]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h3]
      have el7 := Exec.sub (P := P_prog) (B := valBound n) (m := l6) hcb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hl6_3]; unfold tmpBase at htb; omega) (by simp [l6]; omega)
      rw [hl6_3, show l6 6 = 1 by simp [l6], show r + 1 - 1 = r by omega] at el7
      let l7 := Function.update l6 3 r
      have hl7_eq : ∀ addr, addr ≠ 3 → addr ≠ 4 → addr ≠ 5 → addr ≠ 6 → addr ≠ 2 * k + 20 → l7 addr = mc addr :=
        fun addr ha3 ha4 ha5 ha6 haD => by
          dsimp only [l7, l6, l5, l4, l3, l2, l1]
          rw [Function.update_of_ne ha3, Function.update_of_ne ha6, Function.update_of_ne ha5,
              Function.update_of_ne ha4, Function.update_of_ne ha6, Function.update_of_ne haD, Function.update_of_ne ha6]
      have hl7B : MemB n l7 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hB hval_vb) hval_vb)
        (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
      rcases ih (k + 1) l7 (by omega) hl7B
        (by rw [hl7_eq 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2])
        (by simp [l7])
        (by dsimp only [l7, l6, l5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [l4]; omega)
        (by dsimp only [l7, l6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [l5]; omega)
        (fun j hj => by
          by_cases hjk : j = k
          · subst hjk; dsimp only [l7, l6, l5, l4, l3]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [l2]
          · rw [hl7_eq _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hdone j (by omega))
        (fun rv hrv => by rw [hl7_eq _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hev rv hrv)
        (fun addr hodd_a ha20 => by rw [hl7_eq addr (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hodd_fr addr hodd_a ha20) with
        ⟨mo, t, ht, e_r, hmoB, hmo_d, hmo_ev, hmo_odd⟩
      have e_st := Exec.whileNz_step (B := valBound n) (m := mc) (m₁ := l7) (m₂ := mo) hc_w2.seq_left
        (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) (by rw [h3]; omega) (hB 3)
        (by rw [hl7_eq 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2])
        (el1.seq (el2.seq (el3.seq (el4.seq (el5.seq (el6.seq el7)))))) (by convert e_r using 1; simp [Stmt.len])
      exact ⟨mo, 1 + 7 + 1 + t, by omega, by convert e_st using 1; simp [Stmt.len], hmoB, hmo_d, hmo_ev, hmo_odd⟩
  rcases hcp (2 + n * n) 0 m11 (by omega) hm11B
    (by dsimp only [m11, m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm7_2])
    (by dsimp only [m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m9]; omega)
    (by dsimp only [m11]; rw [Function.update_of_ne (by omega)]; simp [m10])
    (by simp [m11])
    (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (fun rv hrv => by rw [hm11_ge20 _ (by omega), ← hm0 _]; exact hev rv hrv)
    (fun addr _ ha65 => hm11_ge20 addr (by omega)) with ⟨m12, t12, ht12, e_cp, hm12B, hm12_d, hm12_ev, hm12_odd⟩
  -- Final: const 0 0; const 2 20
  have ef1 := Exec.const (P := P_prog) (B := valBound n) (m := m12) hc_w2.seq_right.seq_left (by omega) (by omega)
  let m13 := Function.update m12 0 0
  have ef2 := Exec.const (P := P_prog) (B := valBound n) (m := m13) hc_w2.seq_right.seq_right (by omega) (by omega)
  let m14 := Function.update m13 2 20
  have hm14B : MemB n m14 := memB_update (memB_update hm12B (by omega)) (by omega)
  have e_all : Exec P_prog base progCopyOddToEven.len (valBound n) m m14
      (1 + (1 + (1 + (1 + (1 + (1 + (t7 + (1 + (1 + (1 + (1 + (t12 + (1 + 1))))))))))))) := by
    have e_tail := ef1.seq ef2
    have e_t2 := e_cp.seq (by convert e_tail using 1; simp [Stmt.seqs, Stmt.len])
    have e_t3 := ec1.seq (ec2.seq (ec3.seq (ec4.seq (by convert e_t2 using 1; simp [Stmt.seqs, Stmt.len]))))
    have e_t4 := e_mul.seq (by convert e_t3 using 1; simp [Stmt.seqs, Stmt.len])
    convert e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (by convert e_t4 using 1; simp [Stmt.seqs, Stmt.len])))))) using 1
    simp [progCopyOddToEven, Stmt.seqs, Stmt.len]
  refine ⟨m14, _, by have h1 : 9 * (2 + n * n) = 9 * (n * n) + 18 := by ring
                     have h2 : 9 * (n * n) ≤ 10 * n * n := by clear * -; nlinarith
                     omega, e_all, hm14B, ?_, ?_⟩
  · refine ⟨by change m14 0 = 0; simp [m14, m13], by change m14 2 = 20; simp [m14], fun r => ?_⟩
    unfold RAMReloc.physOff RAMReloc.bankOff
    dsimp only [m14, m13]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    by_cases hr : r < 2 + n * n
    · exact hm12_d r hr
    · rw [hm12_ev r (by omega), encodeOrder_getD_ge a (by omega)]
  · intro addr hodd_a ha65
    dsimp only [m14, m13]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
    exact hm12_odd addr hodd_a ha65

/-! ## Section 5: `progCopyEvenBToTmpB`, `progLoadOrderAndClose`, & `progCopyTmpBToBaseB` -/

def tmpB (n : ℕ) : ℕ := tmpBase n + n * n

/-- Copies `B` indicator from even bank `2 * v + 20` (`v < n`) into `tmpB n + v`
    (`= 3 * n * n + 6 * n + 100 + v`), using ONLY registers `< 20` so no address `≥ 20`
    is touched except `tmpB n .. tmpB n + n - 1`. -/
def progCopyEvenBToTmpB : Stmt :=
  .seqs [
    .const 12 65,
    .load rN 12,
    .const rZ 0,
    .const r1 1,
    stmtMul rNN rN rN 10 11,
    .add 15 rNN rNN,
    .add 15 15 rNN,
    .add 12 rN rN,
    .add 13 12 12,
    .add 12 12 13,
    .add 15 15 12,
    .const 12 100,
    .add 15 15 12,
    .const 12 20,
    .forRange rZ r1 10 11 rN (.seqs [
      .load 13 12,
      .arrayStore 15 10 13 14,
      .const 14 2,
      .add 12 12 14
    ])
  ]

lemma progCopyEvenBToTmpB_len : progCopyEvenBToTmpB.len = 32 := by decide

set_option maxHeartbeats 2000000 in
theorem hoare_copyEvenBToTmpB {P_prog : List Instr} {base n : ℕ} {B : Finset (Fin n)} {m0 : ℕ → ℕ}
    (hbl : base + 50 ≤ valBound n) :
    Hoare P_prog base (valBound n) progCopyEvenBToTmpB
      (fun m => MemB n m ∧ m 65 = n ∧
        (∀ v : Fin n, m (2 * v.val + 20) = if v ∈ B then 1 else 0) ∧
        ∀ addr, m addr = m0 addr)
      (fun m => MemB n m ∧ m rN = n ∧
        (∀ v : Fin n, m (tmpB n + v.val) = if v ∈ B then 1 else 0) ∧
        ∀ addr, 65 ≤ addr → addr < tmpB n → m addr = m0 addr)
      (16 * n + 40) := by
  have hB1000 := valBound_ge_1000 n
  have h3nn_vb : 3 * (n * n) + 7 * n + 200 ≤ valBound n := by
    have : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    unfold valBound; nlinarith
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hnn_vb : n * n ≤ valBound n := by omega
  have htmpB_vb : tmpB n + n ≤ valBound n := by unfold tmpB tmpBase; nlinarith
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNN : rNN = 3 := rfl
  intro hc m ⟨hmB, hm65, hB_ev, hm0⟩
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 12 65
  have hm1_65 : m1 65 = n := by dsimp only [m1]; rw [Function.update_of_ne (by omega), hm65]
  have e2 := Exec.load (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by simp [m1]; omega) (by rw [show m1 12 = 65 by simp [m1], hm1_65]; exact hn_vb)
  rw [show m1 12 = 65 by simp [m1], hm1_65] at e2
  let m2 := Function.update m1 rN n
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 rZ 0
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m4 := Function.update m3 r1 1
  have hm4B : MemB n m4 := memB_update (memB_update (memB_update (memB_update hmB (by omega)) hn_vb) (by omega)) (by omega)
  have hm4_eq : ∀ addr, 20 ≤ addr → m4 addr = m0 addr := fun addr ha => by
    dsimp only [m4, m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm0 addr]
  have hmul := hoare_mul (P := P_prog) (base := base + 4) (n := n)
    (dst := rNN) (a := rN) (b := rN) (idx := 10) (rem := 11) (A := n) (Bv := n) (m0 := m4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hn_vb hn_vb hnn_vb
  rcases hmul (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right.seq_right.seq_right.seq_left) m4
    ⟨hm4B, by dsimp only [m4]; rw [Function.update_of_ne (by omega)]; simp [m3], by simp [m4],
     by dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2],
     by dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2],
     fun _ => rfl⟩ with ⟨m5, t_mul, ht_mul, e_mul, hm5B, hm5_Z, hm5_1, hm5_NN, hm5Fr⟩
  have hm5_N : m5 rN = n := by rw [hm5Fr rN (by omega) (by omega) (by omega)]; dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2]
  have hm5_eq : ∀ addr, 20 ≤ addr → m5 addr = m0 addr :=
    fun addr ha => by rw [hm5Fr addr (by omega) (by omega) (by omega), hm4_eq addr ha]
  have hc5 := hc.seq_right.seq_right.seq_right.seq_right.seq_right
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc5.seq_left (by omega) (by omega) (by omega) (by rw [hm5_NN]; exact hnn_vb) (by rw [hm5_NN]; exact hnn_vb)
  rw [hm5_NN] at e6
  let m6 := Function.update m5 15 (n * n + n * n)
  have e7 := Exec.add (P := P_prog) (B := valBound n) (m := m6) hc5.seq_right.seq_left (by omega) (by omega) (by omega)
    (by simp [m6]; omega) (by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_NN]; exact hnn_vb)
  rw [show m6 15 = n * n + n * n by simp [m6], show m6 rNN = n * n by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_NN]] at e7
  let m7 := Function.update m6 15 (n * n + n * n + n * n)
  have hm7_N : m7 rN = n := by dsimp only [m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm5_N]
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc5.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm7_N]; exact hn_vb) (by rw [hm7_N]; exact hn_vb)
  rw [hm7_N] at e8
  let m8 := Function.update m7 12 (n + n)
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc5.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m8]; omega) (by simp [m8]; omega)
  rw [show m8 12 = n + n by simp [m8]] at e9
  let m9 := Function.update m8 13 (n + n + (n + n))
  have e10 := Exec.add (P := P_prog) (B := valBound n) (m := m9) hc5.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega)
    (by dsimp only [m9]; rw [Function.update_of_ne (by omega)]; simp [m8]; omega) (by simp [m9]; omega)
  rw [show m9 12 = n + n by dsimp only [m9]; rw [Function.update_of_ne (by omega)]; simp [m8],
      show m9 13 = n + n + (n + n) by simp [m9]] at e10
  let m10 := Function.update m9 12 (n + n + (n + n + (n + n)))
  have hm10_15 : m10 15 = n * n + n * n + n * n := by
    dsimp only [m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m7]
  have e11 := Exec.add (P := P_prog) (B := valBound n) (m := m10) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm10_15]; omega) (by simp [m10]; omega)
  rw [hm10_15, show m10 12 = n + n + (n + n + (n + n)) by simp [m10]] at e11
  let m11 := Function.update m10 15 (n * n + n * n + n * n + (n + n + (n + n + (n + n))))
  have e12 := Exec.const (P := P_prog) (B := valBound n) (m := m11) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m12 := Function.update m11 12 100
  have hm12_15 : m12 15 = 3 * n * n + 6 * n := by
    dsimp only [m12]; rw [Function.update_of_ne (by omega)]; simp [m11]; ring
  have e13 := Exec.add (P := P_prog) (B := valBound n) (m := m12) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm12_15]; nlinarith) (by simp [m12]; omega)
  rw [hm12_15, show m12 12 = 100 by simp [m12], show 3 * n * n + 6 * n + 100 = tmpB n by unfold tmpB tmpBase; ring] at e13
  let m13 := Function.update m12 15 (tmpB n)
  have e14 := Exec.const (P := P_prog) (B := valBound n) (m := m13) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m14 := Function.update m13 12 20
  have hm14B : MemB n m14 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hm5B
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hm14_fr : ∀ addr, addr ≠ 12 → addr ≠ 13 → addr ≠ 15 → m14 addr = m5 addr := fun addr h1 h2 h3 => by
    dsimp only [m14, m13, m12, m11, m10, m9, m8, m7, m6]
    rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h1, Function.update_of_ne h3,
        Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h3]
  have hfor := Hoare.forRange (P := P_prog) (base := base + 21) (rZ := rZ) (r1 := r1)
    (idx := 10) (rem := 11) (lim := rN) (B := valBound n) (N := n) (stepCap := 5)
    (body := .seqs [.load 13 12, .arrayStore 15 10 13 14, .const 14 2, .add 12 12 14])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_vb
    (by simp [Stmt.seqs, Stmt.len, arrayStore_len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun v mv => MemB n mv ∧ mv rN = n ∧ mv 15 = tmpB n ∧ mv 12 = 2 * v + 20 ∧
      (∀ u : Fin n, u.val < v → mv (tmpB n + u.val) = if u ∈ B then 1 else 0) ∧
      (∀ u : Fin n, v ≤ u.val → mv (2 * u.val + 20) = if u ∈ B then 1 else 0) ∧
      (∀ addr, 65 ≤ addr → addr < tmpB n → mv addr = m0 addr))
    (hInv_init := fun mv ⟨hB, hN, h15, h12, hB1, hB2, hfr⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mv 10 0) 11 n) :=
        memB_update (memB_update hB (by omega)) hn_vb
      have heq : ∀ a, a ≠ 10 → a ≠ 11 → Function.update (Function.update mv 10 0) 11 n a = mv a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨hmB', by rw [heq _ (by omega) (by omega), hN], by rw [heq _ (by omega) (by omega), h15],
        by rw [heq _ (by omega) (by omega), h12],
        fun u hu => by rw [heq _ (by unfold tmpB tmpBase; omega) (by unfold tmpB tmpBase; omega)]; exact hB1 u hu,
        fun u hu => by rw [heq _ (by omega) (by omega)]; exact hB2 u hu,
        fun addr ha hb => by rw [heq addr (by omega) (by omega)]; exact hfr addr ha hb⟩)
    (hInv_step := fun v hv mv ⟨hB, hN, h15, h12, hB1, hB2, hfr⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mv 10 (v + 1)) 11 (n - v - 1)) :=
        memB_update (memB_update hB (by omega)) (by omega)
      have heq : ∀ a, a ≠ 10 → a ≠ 11 → Function.update (Function.update mv 10 (v + 1)) 11 (n - v - 1) a = mv a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨hmB', by rw [heq _ (by omega) (by omega), hN], by rw [heq _ (by omega) (by omega), h15],
        by rw [heq _ (by omega) (by omega), h12],
        fun u hu => by rw [heq _ (by unfold tmpB tmpBase; omega) (by unfold tmpB tmpBase; omega)]; exact hB1 u hu,
        fun u hu => by rw [heq _ (by omega) (by omega)]; exact hB2 u hu,
        fun addr ha hb => by rw [heq addr (by omega) (by omega)]; exact hfr addr ha hb⟩)
    (hbody := fun v hv hcb mv ⟨⟨hB, hN, h15, h12, hB1, hB2, hfr⟩, hmI, hmIR, hmZ, hm1⟩ => by
      let vf : Fin n := ⟨v, hv⟩
      have hval : mv (2 * v + 20) = if vf ∈ B then 1 else 0 := hB2 vf le_rfl
      have h2v_vb : 2 * v + 20 ≤ valBound n := by omega
      have eb1 := Exec.load (P := P_prog) (B := valBound n) (m := mv) hcb.seq_left
        (by omega) (by omega) (by rw [h12]; exact h2v_vb) (by rw [h12, hval]; split_ifs <;> omega)
      rw [h12, hval] at eb1
      let mv1 := Function.update mv 13 (if vf ∈ B then 1 else 0)
      have hmv1B : MemB n mv1 := memB_update hB (by split_ifs <;> omega)
      have hmv1_15 : mv1 15 = tmpB n := by dsimp only [mv1]; rw [Function.update_of_ne (by omega), h15]
      have hmv1_I : mv1 10 = v := by dsimp only [mv1]; rw [Function.update_of_ne (by omega), hmI]
      have eb2 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := mv1) hcb.seq_right.seq_left
        (by omega) (by omega) (by omega) (by omega) (by decide)
        (by rw [hmv1_15]; omega) (by rw [hmv1_I]; omega) (by simp [mv1]; split_ifs <;> omega) (by rw [hmv1_15, hmv1_I]; omega)
      rw [hmv1_15, hmv1_I, show mv1 13 = if vf ∈ B then 1 else 0 by simp [mv1]] at eb2
      let mv2 := Function.update (Function.update mv1 14 (tmpB n + v)) (tmpB n + v) (if vf ∈ B then 1 else 0)
      have hmv2B : MemB n mv2 := memB_update (memB_update hmv1B (by omega)) (by split_ifs <;> omega)
      have eb3 := Exec.const (P := P_prog) (B := valBound n) (m := mv2) hcb.seq_right.seq_right.seq_left (by omega) (by omega)
      let mv3 := Function.update mv2 14 2
      have hmv3_12 : mv3 12 = 2 * v + 20 := by
        dsimp only [mv3, mv2, mv1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by unfold tmpB tmpBase; omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h12]
      have eb4 := Exec.add (P := P_prog) (B := valBound n) (m := mv3) hcb.seq_right.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hmv3_12]; exact h2v_vb) (by simp [mv3]; omega)
      rw [hmv3_12, show mv3 14 = 2 by simp [mv3]] at eb4
      let mv4 := Function.update mv3 12 (2 * v + 20 + 2)
      have hmv4B : MemB n mv4 := memB_update (memB_update hmv2B (by omega)) (by omega)
      have hmv4_eq : ∀ a, a ≠ 12 → a ≠ 13 → a ≠ 14 → a ≠ tmpB n + v → mv4 a = mv a := fun a h1 h2 h3 h4 => by
        dsimp only [mv4, mv3, mv2, mv1]
        rw [Function.update_of_ne h1, Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2]
      exact ⟨mv4, 1 + (2 + (1 + 1)), le_rfl, eb1.seq (eb2.seq (eb3.seq eb4)),
        ⟨hmv4B,
         by rw [hmv4_eq rN (by omega) (by omega) (by omega) (by unfold tmpB tmpBase; omega), hN],
         by rw [hmv4_eq 15 (by omega) (by omega) (by omega) (by unfold tmpB tmpBase; omega), h15],
         by simp [mv4]; omega,
         fun u hu => by
           by_cases huv : u.val = v
           · have hue : u = vf := Fin.ext huv
             subst hue; dsimp only [mv4, mv3]; rw [Function.update_of_ne (by unfold tmpB tmpBase; omega), Function.update_of_ne (by unfold tmpB tmpBase; omega)]; simp [mv2, vf]
           · rw [hmv4_eq _ (by unfold tmpB tmpBase; omega) (by unfold tmpB tmpBase; omega) (by unfold tmpB tmpBase; omega) (by omega)]; exact hB1 u (by omega),
         fun u hu => by
           have hlt : 2 * u.val + 20 < tmpB n := by unfold tmpB tmpBase; have := u.isLt; nlinarith
           rw [hmv4_eq _ (by omega) (by omega) (by omega) (by omega)]; exact hB2 u (by omega),
         fun addr ha hb => by
           rw [hmv4_eq addr (by omega) (by omega) (by omega) (by omega)]; exact hfr addr ha hb⟩,
        by rw [hmv4_eq 10 (by omega) (by omega) (by omega) (by unfold tmpB tmpBase; omega), hmI],
        by rw [hmv4_eq 11 (by omega) (by omega) (by omega) (by unfold tmpB tmpBase; omega), hmIR],
        by rw [hmv4_eq rZ (by omega) (by omega) (by omega) (by unfold tmpB tmpBase; omega), hmZ],
        by rw [hmv4_eq r1 (by omega) (by omega) (by omega) (by unfold tmpB tmpBase; omega), hm1]⟩)
  rcases hfor (by simpa [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len, Nat.add_assoc] using hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right) m14
    ⟨⟨hm14B,
      (hm14_fr rN (by omega) (by omega) (by omega)).trans hm5_N,
      by dsimp only [m14]; rw [Function.update_of_ne (by omega)]; simp [m13],
      by simp [m14],
      fun _ hu => absurd hu (Nat.not_lt_zero _),
      fun u _ => by
        rw [hm14_fr _ (by omega) (by omega) (by omega), hm5_eq _ (by omega), ← hm0 _]
        exact hB_ev u,
      fun addr ha _ => (hm14_fr addr (by omega) (by omega) (by omega)).trans (hm5_eq addr (by omega))⟩,
     (hm14_fr rN (by omega) (by omega) (by omega)).trans hm5_N,
     (hm14_fr rZ (by omega) (by omega) (by omega)).trans hm5_Z,
     (hm14_fr r1 (by omega) (by omega) (by omega)).trans hm5_1⟩ with
    ⟨m15, t_for, ht_for, e_for, ⟨hm15B, hm15_N, _, _, hm15_B, _, hm15_fr⟩, _, _, _, _⟩
  have e_all : Exec P_prog base progCopyEvenBToTmpB.len (valBound n) m m15
      (1 + (1 + (1 + (1 + (t_mul + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + t_for)))))))))))))) := by
    have e_t1 := e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq (e14.seq (by convert e_for using 1; simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len])))))))))
    have e_t2 := e_mul.seq (by convert e_t1 using 1; simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len])
    convert e1.seq (e2.seq (e3.seq (e4.seq (by convert e_t2 using 1; simp [Stmt.seqs, Stmt.len])))) using 1
    simp [progCopyEvenBToTmpB, stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len]
  refine ⟨m15, _, by omega, e_all, hm15B, hm15_N, fun v => hm15_B v v.isLt, hm15_fr⟩

/-- Loads `n` into `rN`, copies `a.edge` from odd bank `2 * (2 + k) + 65` into `baseR n + k`
    via `tmpBase n` (zero overlap), and runs `progFloydWarshall rBaseR` if `m 67 = 0`
    (`a.closed = false`). Preserves all addresses `≥ tmpB n = tmpBase n + n * n`. -/
def progLoadOrderCopy : Stmt :=
  .seqs [
    .const rT0 65,
    .load rN rT0,
    .const rZ 0,
    .const r1 1,
    stmtMul rNN rN rN rI rIRem,
    .const rBaseR 64,
    .add rT10 rNN rNN,
    .add rT0 rN rN,
    .add rT1 rT0 rT0,
    .add rT0 rT0 rT1,
    .add rT10 rT10 rT0,
    .const rT0 100,
    .add rT10 rT10 rT0,
    .const rT0 69,
    .forRange rZ r1 rI rIRem rNN (.seqs [
      .load rT1 rT0,
      .arrayStore rT10 rI rT1 rT2,
      .const rT2 2,
      .add rT0 rT0 rT2
    ]),
    .const rT0 67,
    .load rT11 rT0,
    stmtCopyBlock rT10 rBaseR rNN rI rIRem rT0 rT1
  ]

def progLoadOrderAndClose : Stmt :=
  .seq progLoadOrderCopy (.ifZero rZ rT11 (progFloydWarshall rBaseR) .nop)

lemma progLoadOrderCopy_len : progLoadOrderCopy.len = 44 := by decide
lemma progLoadOrderAndClose_len : progLoadOrderAndClose.len = 78 := by decide
private lemma fwR_len : (progFloydWarshall rBaseR).len = 32 := by decide

set_option maxHeartbeats 2000000 in
private lemma hoare_loadOrderCopy {P_prog : List Instr} {base n : ℕ}
    (a : OrderInput n) {m0 : ℕ → ℕ}
    (hbl : base + 100 ≤ valBound n) :
    Hoare P_prog base (valBound n) progLoadOrderCopy
      (fun m => MemB n m ∧
        (∀ k < 2 + n * n, m (2 * k + 65) = inputMem (encodeOrder a) k) ∧
        ∀ addr, m addr = m0 addr)
      (fun m => MemB n m ∧ m rN = n ∧ m rZ = 0 ∧ m r1 = 1 ∧ m rBaseR = baseR n ∧
        m rT11 = (if a.closed then 1 else 0) ∧
        (∀ u v : Fin n, m (baseR n + u.val * n + v.val) = if a.edge u v then 1 else 0) ∧
        (∀ addr, tmpB n ≤ addr → m addr = m0 addr))
      (20 * n * n + 10 * n + 40) := by
  have hB1000 := valBound_ge_1000 n
  have h3nn_vb : 3 * (n * n) + 7 * n + 200 ≤ valBound n := by
    have : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    unfold valBound; nlinarith
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hnn_vb : n * n ≤ valBound n := by omega
  have hbr_vb : baseR n + n * n ≤ valBound n := by unfold baseR; omega
  have hodd_tb : 2 * (2 + n * n) + 65 < tmpBase n := oddBank_lt_tmpBase n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNN : rNN = 3 := rfl; have hrBR : rBaseR = 8 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl; have hrT2 : rT2 = 38 := rfl
  have hrT10 : rT10 = 46 := rfl; have hrT11 : rT11 = 47 := rfl
  intro hc m ⟨hmB, hodd, hm0⟩
  have h65 : m 65 = n := by simpa [encodeOrder_getD_zero] using hodd 0 (by omega)
  have h67 : m 67 = if a.closed then 1 else 0 := by simpa [encodeOrder_getD_one] using hodd 1 (by omega)
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m rT0 65
  have hm1_65 : m1 65 = n := by dsimp only [m1]; rw [Function.update_of_ne (by omega), h65]
  have e2 := Exec.load (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left
    (by omega) (by omega) (by simp [m1]; omega) (by rw [show m1 rT0 = 65 by simp [m1], hm1_65]; exact hn_vb)
  rw [show m1 rT0 = 65 by simp [m1], hm1_65] at e2
  let m2 := Function.update m1 rN n
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 rZ 0
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m4 := Function.update m3 r1 1
  have hm4B : MemB n m4 := memB_update (memB_update (memB_update (memB_update hmB (by omega)) hn_vb) (by omega)) (by omega)
  have hm4_ge50 : ∀ addr, 50 ≤ addr → m4 addr = m0 addr := fun addr ha => by
    dsimp only [m4, m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm0 addr]
  have hmul := hoare_mul (P := P_prog) (base := base + 4) (n := n)
    (dst := rNN) (a := rN) (b := rN) (idx := rI) (rem := rIRem) (A := n) (Bv := n) (m0 := m4)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hn_vb hn_vb hnn_vb
  rcases hmul (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right.seq_right.seq_right.seq_left) m4
    ⟨hm4B, by dsimp only [m4]; rw [Function.update_of_ne (by omega)]; simp [m3], by simp [m4],
     by dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2],
     by dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2],
     fun _ => rfl⟩ with ⟨m5, t_mul, ht_mul, e_mul, hm5B, hm5_Z, hm5_1, hm5_NN, hm5Fr⟩
  have hm5_N : m5 rN = n := by rw [hm5Fr rN (by omega) (by omega) (by omega)]; dsimp only [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2]
  have hm5_ge50 : ∀ addr, 50 ≤ addr → m5 addr = m0 addr := fun addr ha => (hm5Fr addr (by omega) (by omega) (by omega)).trans (hm4_ge50 addr ha)
  have hc5 := hc.seq_right.seq_right.seq_right.seq_right.seq_right
  have e6 := Exec.const (P := P_prog) (B := valBound n) (m := m5) hc5.seq_left (by omega) (by omega)
  let m6 := Function.update m5 rBaseR 64
  have e7 := Exec.add (P := P_prog) (B := valBound n) (m := m6) hc5.seq_right.seq_left
    (by omega) (by omega) (by omega) (by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_NN]; exact hnn_vb)
    (by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_NN]; exact hnn_vb)
  rw [show m6 rNN = n * n by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_NN]] at e7
  let m7 := Function.update m6 rT10 (n * n + n * n)
  have hm7_N : m7 rN = n := by dsimp only [m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm5_N]
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc5.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm7_N]; exact hn_vb) (by rw [hm7_N]; exact hn_vb)
  rw [hm7_N] at e8
  let m8 := Function.update m7 rT0 (n + n)
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc5.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m8]; omega) (by simp [m8]; omega)
  rw [show m8 rT0 = n + n by simp [m8]] at e9
  let m9 := Function.update m8 rT1 (n + n + (n + n))
  have e10 := Exec.add (P := P_prog) (B := valBound n) (m := m9) hc5.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by dsimp only [m9]; rw [Function.update_of_ne (by omega)]; simp [m8]; omega) (by simp [m9]; omega)
  rw [show m9 rT0 = n + n by dsimp only [m9]; rw [Function.update_of_ne (by omega)]; simp [m8],
      show m9 rT1 = n + n + (n + n) by simp [m9]] at e10
  let m10 := Function.update m9 rT0 (n + n + (n + n + (n + n)))
  have hm10_T10 : m10 rT10 = n * n + n * n := by
    dsimp only [m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m7]
  have e11 := Exec.add (P := P_prog) (B := valBound n) (m := m10) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm10_T10]; omega) (by simp [m10]; omega)
  rw [hm10_T10, show m10 rT0 = n + n + (n + n + (n + n)) by simp [m10]] at e11
  let m11 := Function.update m10 rT10 (n * n + n * n + (n + n + (n + n + (n + n))))
  have e12 := Exec.const (P := P_prog) (B := valBound n) (m := m11) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m12 := Function.update m11 rT0 100
  have hm12_T10 : m12 rT10 = 2 * n * n + 6 * n := by
    dsimp only [m12]; rw [Function.update_of_ne (by omega)]; simp [m11]; ring
  have e13 := Exec.add (P := P_prog) (B := valBound n) (m := m12) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm12_T10]; nlinarith) (by simp [m12]; omega)
  rw [hm12_T10, show m12 rT0 = 100 by simp [m12]] at e13
  let m13 := Function.update m12 rT10 (tmpBase n)
  have e14 := Exec.const (P := P_prog) (B := valBound n) (m := m13) hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m14 := Function.update m13 rT0 69
  have hm14B : MemB n m14 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hm5B
    (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by unfold tmpBase; nlinarith)) (by omega)
  have hm14_fr : ∀ addr, addr ≠ rBaseR → addr ≠ rT0 → addr ≠ rT1 → addr ≠ rT10 → m14 addr = m5 addr := fun addr h1 h2 h3 h4 => by
    dsimp only [m14, m13, m12, m11, m10, m9, m8, m7, m6]
    rw [Function.update_of_ne h2, Function.update_of_ne h4, Function.update_of_ne h2, Function.update_of_ne h4,
        Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h4, Function.update_of_ne h1]
  have hc_rest := hc5.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  -- Copy odd(2 + k) = 2 * k + 69 to tmpBase n + k for k = 0..n*n-1
  have hfor := Hoare.forRange (P := P_prog) (base := base + 21) (rZ := rZ) (r1 := r1)
    (idx := rI) (rem := rIRem) (lim := rNN) (B := valBound n) (N := n * n) (stepCap := 5)
    (body := .seqs [.load rT1 rT0, .arrayStore rT10 rI rT1 rT2, .const rT2 2, .add rT0 rT0 rT2])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hnn_vb
    (by simp [Stmt.seqs, Stmt.len, arrayStore_len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k mk => MemB n mk ∧ mk rN = n ∧ mk rNN = n * n ∧ mk rBaseR = baseR n ∧
      mk rT10 = tmpBase n ∧ mk rT0 = 2 * k + 69 ∧ mk 67 = (if a.closed then 1 else 0) ∧
      (∀ j < k, mk (tmpBase n + j) = inputMem (encodeOrder a) (2 + j)) ∧
      (∀ j, k ≤ j → j < n * n → mk (2 * j + 69) = inputMem (encodeOrder a) (2 + j)) ∧
      (∀ addr, tmpB n ≤ addr → mk addr = m0 addr))
    (hInv_init := fun mk ⟨hB, hN, hNN, hBR, hT10, hT0, h67k, h1, h2, hhi⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mk rI 0) rIRem (n * n)) :=
        memB_update (memB_update hB (by omega)) hnn_vb
      have heq : ∀ x, x ≠ rI → x ≠ rIRem → Function.update (Function.update mk rI 0) rIRem (n * n) x = mk x :=
        fun x h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨hmB', by rw [heq _ (by omega) (by omega), hN], by rw [heq _ (by omega) (by omega), hNN],
        by rw [heq _ (by omega) (by omega), hBR], by rw [heq _ (by omega) (by omega), hT10],
        by rw [heq _ (by omega) (by omega), hT0], by rw [heq _ (by omega) (by omega), h67k],
        fun j hj => by rw [heq _ (by unfold tmpBase; omega) (by unfold tmpBase; omega)]; exact h1 j hj,
        fun j hj1 hj2 => by rw [heq _ (by omega) (by omega)]; exact h2 j hj1 hj2,
        fun addr ha => by rw [heq _ (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega)]; exact hhi addr ha⟩)
    (hInv_step := fun k hk mk ⟨hB, hN, hNN, hBR, hT10, hT0, h67k, h1, h2, hhi⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mk rI (k + 1)) rIRem (n * n - k - 1)) :=
        memB_update (memB_update hB (by omega)) (by omega)
      have heq : ∀ x, x ≠ rI → x ≠ rIRem → Function.update (Function.update mk rI (k + 1)) rIRem (n * n - k - 1) x = mk x :=
        fun x h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨hmB', by rw [heq _ (by omega) (by omega), hN], by rw [heq _ (by omega) (by omega), hNN],
        by rw [heq _ (by omega) (by omega), hBR], by rw [heq _ (by omega) (by omega), hT10],
        by rw [heq _ (by omega) (by omega), hT0], by rw [heq _ (by omega) (by omega), h67k],
        fun j hj => by rw [heq _ (by unfold tmpBase; omega) (by unfold tmpBase; omega)]; exact h1 j hj,
        fun j hj1 hj2 => by rw [heq _ (by omega) (by omega)]; exact h2 j hj1 hj2,
        fun addr ha => by rw [heq _ (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega)]; exact hhi addr ha⟩)
    (hbody := fun k hk hcb mk ⟨⟨hB, hN, hNN, hBR, hT10, hT0, h67k, h1, h2, hhi⟩, hmI, hmIR, hmZ, hm1⟩ => by
      have hsrc_vb : 2 * k + 69 ≤ valBound n := by omega
      have hval_eq : mk (2 * k + 69) = inputMem (encodeOrder a) (2 + k) := h2 k le_rfl hk
      have hval_le : inputMem (encodeOrder a) (2 + k) ≤ 1 := encodeOrder_bit_le1 a (by omega)
      have eb1 := Exec.load (P := P_prog) (B := valBound n) (m := mk) hcb.seq_left
        (by omega) (by omega) (by rw [hT0]; exact hsrc_vb) (by rw [hT0, hval_eq]; omega)
      rw [hT0, hval_eq] at eb1
      let mk1 := Function.update mk rT1 (inputMem (encodeOrder a) (2 + k))
      have hmk1B : MemB n mk1 := memB_update hB (by omega)
      have hmk1_T10 : mk1 rT10 = tmpBase n := by dsimp only [mk1]; rw [Function.update_of_ne (by omega), hT10]
      have hmk1_I : mk1 rI = k := by dsimp only [mk1]; rw [Function.update_of_ne (by omega), hmI]
      have htb_k_vb : tmpBase n + k ≤ valBound n := by unfold tmpBase; nlinarith
      have eb2 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := mk1) hcb.seq_right.seq_left
        (by omega) (by omega) (by omega) (by omega) (by decide)
        (by rw [hmk1_T10]; unfold tmpBase; nlinarith) (by rw [hmk1_I]; omega) (by simp [mk1]; omega) (by rw [hmk1_T10, hmk1_I]; exact htb_k_vb)
      rw [hmk1_T10, hmk1_I, show mk1 rT1 = inputMem (encodeOrder a) (2 + k) by simp [mk1]] at eb2
      let mk2 := Function.update (Function.update mk1 rT2 (tmpBase n + k)) (tmpBase n + k) (inputMem (encodeOrder a) (2 + k))
      have hmk2B : MemB n mk2 := memB_update (memB_update hmk1B htb_k_vb) (by omega)
      have eb3 := Exec.const (P := P_prog) (B := valBound n) (m := mk2) hcb.seq_right.seq_right.seq_left (by omega) (by omega)
      let mk3 := Function.update mk2 rT2 2
      have hmk3_T0 : mk3 rT0 = 2 * k + 69 := by
        dsimp only [mk3, mk2, mk1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by unfold tmpBase; omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hT0]
      have eb4 := Exec.add (P := P_prog) (B := valBound n) (m := mk3) hcb.seq_right.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hmk3_T0]; exact hsrc_vb) (by simp [mk3]; omega)
      rw [hmk3_T0, show mk3 rT2 = 2 by simp [mk3]] at eb4
      let mk4 := Function.update mk3 rT0 (2 * k + 69 + 2)
      have hmk4B : MemB n mk4 := memB_update (memB_update hmk2B (by omega)) (by omega)
      have hmk4_eq : ∀ x, x ≠ rT0 → x ≠ rT1 → x ≠ rT2 → x ≠ tmpBase n + k → mk4 x = mk x := fun x hx1 hx2 hx3 hx4 => by
        dsimp only [mk4, mk3, mk2, mk1]
        rw [Function.update_of_ne hx1, Function.update_of_ne hx3, Function.update_of_ne hx4, Function.update_of_ne hx3, Function.update_of_ne hx2]
      exact ⟨mk4, 1 + (2 + (1 + 1)), le_rfl, eb1.seq (eb2.seq (eb3.seq eb4)),
        ⟨hmk4B,
         by rw [hmk4_eq rN (by omega) (by omega) (by omega) (by unfold tmpBase; omega), hN],
         by rw [hmk4_eq rNN (by omega) (by omega) (by omega) (by unfold tmpBase; omega), hNN],
         by rw [hmk4_eq rBaseR (by omega) (by omega) (by omega) (by unfold tmpBase; omega), hBR],
         by rw [hmk4_eq rT10 (by omega) (by omega) (by omega) (by unfold tmpBase; omega), hT10],
         by simp [mk4]; omega,
         by rw [hmk4_eq 67 (by omega) (by omega) (by omega) (by unfold tmpBase; omega), h67k],
         fun j hj => by
           by_cases hjk : j = k
           · subst hjk; dsimp only [mk4, mk3]; rw [Function.update_of_ne (by unfold tmpBase; omega), Function.update_of_ne (by unfold tmpBase; omega)]; simp [mk2]
           · rw [hmk4_eq _ (by unfold tmpBase; omega) (by unfold tmpBase; omega) (by unfold tmpBase; omega) (by omega)]; exact h1 j (by omega),
         fun j hj1 hj2 => by
           rw [hmk4_eq _ (by omega) (by omega) (by omega) (by omega)]; exact h2 j (by omega) hj2,
         fun addr ha => by
           rw [hmk4_eq addr (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB at ha; omega)]; exact hhi addr ha⟩,
        by rw [hmk4_eq rI (by omega) (by omega) (by omega) (by unfold tmpBase; omega), hmI],
        by rw [hmk4_eq rIRem (by omega) (by omega) (by omega) (by unfold tmpBase; omega), hmIR],
        by rw [hmk4_eq rZ (by omega) (by omega) (by omega) (by unfold tmpBase; omega), hmZ],
        by rw [hmk4_eq r1 (by omega) (by omega) (by omega) (by unfold tmpBase; omega), hm1]⟩)
  rcases hfor (by simpa [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len, Nat.add_assoc] using hc_rest.seq_left) m14
    ⟨⟨hm14B,
      (hm14_fr rN (by omega) (by omega) (by omega) (by omega)).trans hm5_N,
      (hm14_fr rNN (by omega) (by omega) (by omega) (by omega)).trans hm5_NN,
      by dsimp only [m14, m13, m12, m11, m10, m9, m8, m7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m6, baseR],
      by dsimp only [m14]; rw [Function.update_of_ne (by omega)]; simp [m13],
      by simp [m14],
      by rw [hm14_fr 67 (by omega) (by omega) (by omega) (by omega), hm5_ge50 67 (by omega), ← hm0 67, h67],
      fun _ hj => absurd hj (Nat.not_lt_zero _),
      fun j _ hj => by
        rw [hm14_fr _ (by omega) (by omega) (by omega) (by omega), hm5_ge50 _ (by omega), ← hm0 _]
        simpa [show 2 * (2 + j) + 65 = 2 * j + 69 by omega] using hodd (2 + j) (by omega),
      fun addr ha => (hm14_fr addr (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega)).trans (hm5_ge50 addr (by unfold tmpB tmpBase at ha; omega))⟩,
     (hm14_fr rNN (by omega) (by omega) (by omega) (by omega)).trans hm5_NN,
     (hm14_fr rZ (by omega) (by omega) (by omega) (by omega)).trans hm5_Z,
     (hm14_fr r1 (by omega) (by omega) (by omega) (by omega)).trans hm5_1⟩ with
    ⟨m15, t_for, ht_for, e_for, ⟨hm15B, hm15_N, hm15_NN, hm15_BR, hm15_T10, _, hm15_67, hm15_tmp, _, hm15_hi⟩, _, _, hm15_Z, hm15_1⟩
  -- Load tag from m 67 into rT11 BEFORE stmtCopyBlock
  have hc_tag := hc_rest.seq_right
  have et1 := Exec.const (P := P_prog) (B := valBound n) (m := m15) hc_tag.seq_left (by omega) (by omega)
  let m16 := Function.update m15 rT0 67
  have hm16_67 : m16 67 = if a.closed then 1 else 0 := by dsimp only [m16]; rw [Function.update_of_ne (by omega), hm15_67]
  have et2 := Exec.load (P := P_prog) (B := valBound n) (m := m16) hc_tag.seq_right.seq_left
    (by omega) (by omega) (by simp [m16]; omega) (by rw [show m16 rT0 = 67 by simp [m16], hm16_67]; split_ifs <;> omega)
  rw [show m16 rT0 = 67 by simp [m16], hm16_67] at et2
  let m17 := Function.update m16 rT11 (if a.closed then 1 else 0)
  have hm17B : MemB n m17 := memB_update (memB_update hm15B (by omega)) (by split_ifs <;> omega)
  have hm17_eq : ∀ addr, addr ≠ rT0 → addr ≠ rT11 → m17 addr = m15 addr := fun addr h1 h2 => by
    dsimp only [m17, m16]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  -- Copy tmpBase n + k to baseR n + k
  have hc_cb := hc_tag.seq_right.seq_right
  have hcb := hoare_copyBlock (P := P_prog) (base := base + 21 + 11 + 2) (n := n)
    (srcReg := rT10) (dstReg := rBaseR) (lenReg := rNN) (idx := rI) (rem := rIRem) (tVal := rT0) (tAddr := rT1)
    (N := n * n) (srcAddr := tmpBase n) (dstAddr := baseR n) (m0 := m17)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold tmpBase; omega) (by unfold baseR; omega) (by unfold tmpBase; nlinarith) hbr_vb
    (Or.inr (by unfold baseR tmpBase; nlinarith))
  rcases hcb (by simpa [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len, Nat.add_assoc] using hc_cb) m17
    ⟨hm17B, (hm17_eq rZ (by omega) (by omega)).trans hm15_Z,
     (hm17_eq r1 (by omega) (by omega)).trans hm15_1,
     (hm17_eq rT10 (by omega) (by omega)).trans hm15_T10,
     (hm17_eq rBaseR (by omega) (by omega)).trans hm15_BR,
     (hm17_eq rNN (by omega) (by omega)).trans hm15_NN, fun _ => rfl⟩ with
    ⟨m18, t_cb, ht_cb, e_cb, hm18B, hm18_Z, hm18_1, _, hm18_BR, _, hm18_dst, hm18Fr⟩
  have hm18_N : m18 rN = n := (hm18Fr rN (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans ((hm17_eq rN (by omega) (by omega)).trans hm15_N)
  have hm18_T11 : m18 rT11 = if a.closed then 1 else 0 := by
    rw [hm18Fr rT11 (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))]; simp [m17]
  have hm18_R : ∀ u v : Fin n, m18 (baseR n + u.val * n + v.val) = if a.edge u v then 1 else 0 := fun u v => by
    have huv : u.val * n + v.val < n * n := by
      have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
      have h2 : (u.val + 1) * n = u.val * n + n := by ring
      have := v.isLt; omega
    rw [show baseR n + u.val * n + v.val = baseR n + (u.val * n + v.val) by omega,
        hm18_dst (u.val * n + v.val) huv,
        hm17_eq _ (by unfold tmpBase; omega) (by unfold tmpBase; omega),
        hm15_tmp (u.val * n + v.val) huv,
        show 2 + (u.val * n + v.val) = 2 + u.val * n + v.val by omega, encodeOrder_edge]
  have e_copy : Exec P_prog base progLoadOrderCopy.len (valBound n) m m18
      (1 + (1 + (1 + (1 + (t_mul + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (t_for + (1 + (1 + t_cb))))))))))))))))) := by
    have e_t1 := et1.seq (et2.seq (by convert e_cb using 1; simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len]))
    have e_t2 := e_for.seq (by convert e_t1 using 1; simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len])
    have e_t3 := e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq (e14.seq (by convert e_t2 using 1; simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len])))))))))
    have e_t4 := e_mul.seq (by convert e_t3 using 1; simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayStore_len])
    rw [progLoadOrderCopy_len]
    convert e1.seq (e2.seq (e3.seq (e4.seq (by convert e_t4 using 1; simp [Stmt.seqs, Stmt.len])))) using 1
    simp [stmtMul, Stmt.forRange, stmtCopyBlock, Stmt.seqs, Stmt.len, arrayLoad_len, arrayStore_len]
  have ht_cp : 1 + (1 + (1 + (1 + (t_mul + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (t_for + (1 + (1 + t_cb)))))))))))))))) ≤
      20 * n * n + 10 * n + 40 := by
    have h1 : n * n * (5 + 4) = 9 * n * n := by ring
    have h2 : 8 * (n * n) = 8 * n * n := by ring
    have h3 : 9 * n * n + 8 * n * n ≤ 20 * n * n := by clear * -; nlinarith
    omega
  exact ⟨m18, _, ht_cp, e_copy, hm18B, hm18_N, hm18_Z, hm18_1, hm18_BR, hm18_T11, hm18_R,
    fun addr ha => by
      rw [hm18Fr addr (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega) (Or.inr (by unfold baseR tmpB tmpBase at *; nlinarith)),
          hm17_eq addr (by unfold tmpB tmpBase at ha; omega) (by unfold tmpB tmpBase at ha; omega),
          hm15_hi addr ha]⟩

theorem hoare_loadOrderAndClose {P_prog : List Instr} {base n : ℕ}
    {P : PartialOrder (Fin n)} (a : OrderInput n) (_hval : ValidInput P a) {m0 : ℕ → ℕ}
    (hbl : base + 100 ≤ valBound n) :
    Hoare P_prog base (valBound n) progLoadOrderAndClose
      (fun m => MemB n m ∧
        (∀ k < 2 + n * n, m (2 * k + 65) = inputMem (encodeOrder a) k) ∧
        ∀ addr, m addr = m0 addr)
      (fun m => MemB n m ∧ m rN = n ∧
        (∀ u v : Fin n, m (baseR n + u.val * n + v.val) = if (if a.closed then a.edge else boolClosure a.edge) u v then 1 else 0) ∧
        (∀ addr, tmpB n ≤ addr → m addr = m0 addr))
      (12 * n * n * n + 40 * n * n + 30 * n + 60) := by
  have hB1000 := valBound_ge_1000 n
  have h3nn_vb : 3 * (n * n) + 7 * n + 200 ≤ valBound n := by
    have : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    unfold valBound; nlinarith
  have hbr_vb : baseR n + n * n ≤ valBound n := by unfold baseR; omega
  have hrZ : rZ = 1 := rfl; have hrT11 : rT11 = 47 := rfl; have hrBR : rBaseR = 8 := rfl
  intro hc_top m hm
  rcases hoare_loadOrderCopy a (m0 := m0) hbl hc_top.seq_left m hm with
    ⟨m18, t_cp, ht_cp, e_cp, hm18B, hm18_N, hm18_Z, hm18_1, hm18_BR, hm18_T11, hm18_R, hm18_hi⟩
  have hc_if : Contains P_prog (base + 44) (.ifZero rZ rT11 (progFloydWarshall rBaseR) .nop) := by
    simpa [progLoadOrderCopy_len] using hc_top.seq_right
  have e_cp' : Exec P_prog base 44 (valBound n) m m18 t_cp := by
    simpa [progLoadOrderCopy_len] using e_cp
  by_cases hcl : a.closed = true
  · have hif := Exec.ifZero_false (B := valBound n) (m := m18) (m' := m18) hc_if
      (by omega) (by omega) (by simp [fwR_len, Stmt.len]; omega)
      (by rw [hm18_T11, if_pos hcl]; omega) (hm18B _) hm18_Z Exec.nop
    have e_if' : Exec P_prog (base + 44) 34 (valBound n) m18 m18 (1 + 0 + 1) := by
      simpa [Stmt.len, fwR_len] using hif
    refine ⟨m18, t_cp + (1 + 0 + 1), by have : 20 * n * n ≤ 40 * n * n := (by clear * -; nlinarith); omega,
      by rw [progLoadOrderAndClose_len]; exact e_cp'.seq e_if',
      hm18B, hm18_N, fun u v => by rw [hm18_R u v, if_pos hcl], hm18_hi⟩
  · have hfw := hoare_floydWarshall (P := P_prog) (base := base + 44 + 2) (n := n)
      (baseMatReg := rBaseR) (matAddr := baseR n) (a0 := a.edge) (m0 := m18)
      (by omega) (by omega) (by unfold baseR; omega) hbr_vb
    rcases hfw (by simpa [Stmt.len, Nat.add_assoc] using hc_if.ifZero_then) m18
      ⟨hm18B, hm18_N, hm18_Z, hm18_1, hm18_BR, hm18_R, fun _ => rfl⟩ with
      ⟨m19, t_fw, ht_fw, e_fw, hm19B, hm19_N, _, _, _, hm19_R, hm19Fr⟩
    have hif := Exec.ifZero_true (B := valBound n) (m := m18) hc_if
      (by omega) (by simp [fwR_len, Stmt.len]; omega)
      (by rw [hm18_T11, if_neg hcl]) (by simpa [Stmt.len] using e_fw)
    have e_if' : Exec P_prog (base + 44) 34 (valBound n) m18 m19 (1 + t_fw) := by
      simpa [Stmt.len, fwR_len] using hif
    refine ⟨m19, t_cp + (1 + t_fw),
      by have : 20 * n * n + 20 * n * n = 40 * n * n := (by ring); omega,
      by rw [progLoadOrderAndClose_len]; exact e_cp'.seq e_if',
      hm19B, hm19_N, fun u v => by rw [hm19_R u v, if_neg hcl],
      fun addr ha => by
        rw [hm19Fr addr (Or.inr (Or.inl ⟨by unfold tmpB tmpBase at ha; omega, Or.inr (by unfold baseR tmpB tmpBase at *; nlinarith)⟩)),
            hm18_hi addr ha]⟩

/-- Copies `B` indicator from `tmpB n + v` (`v < n`) into `baseB n + v`, preserving `baseR n` and `rN`. -/
def progCopyTmpBToBaseB : Stmt :=
  .seqs [
    .const rZ 0,
    .const r1 1,
    stmtMul rNN rN rN rI rIRem,
    .const rBaseB 64,
    .add rBaseB rBaseB rNN,
    .add rT10 rNN rNN,
    .add rT10 rT10 rNN,
    .add rT0 rN rN,
    .add rT1 rT0 rT0,
    .add rT0 rT0 rT1,
    .add rT10 rT10 rT0,
    .const rT0 100,
    .add rT10 rT10 rT0,
    stmtCopyBlock rT10 rBaseB rN rI rIRem rT0 rT1
  ]

lemma progCopyTmpBToBaseB_len : progCopyTmpBToBaseB.len = 30 := by decide

theorem hoare_copyTmpBToBaseB {P_prog : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hbl : base + 45 ≤ valBound n) :
    Hoare P_prog base (valBound n) progCopyTmpBToBaseB
      (fun m => MemB n m ∧ m rN = n ∧
        (∀ u v : Fin n, m (baseR n + u.val * n + v.val) = if R u v then 1 else 0) ∧
        (∀ v : Fin n, m (tmpB n + v.val) = if v ∈ B then 1 else 0))
      (fun m => MemB n m ∧ m rN = n ∧
        (∀ u v : Fin n, m (baseR n + u.val * n + v.val) = if R u v then 1 else 0) ∧
        (∀ v : Fin n, m (baseB n + v.val) = if v ∈ B then 1 else 0))
      (16 * n + 30) := by
  have hB1000 := valBound_ge_1000 n
  have h3nn_vb : 3 * (n * n) + 7 * n + 200 ≤ valBound n := by
    have : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
    have : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
    unfold valBound; nlinarith
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hnn_vb : n * n ≤ valBound n := by omega
  have hbb_vb : baseB n + n ≤ valBound n := by unfold baseB; nlinarith
  have htmpB_vb : tmpB n + n ≤ valBound n := by unfold tmpB tmpBase; nlinarith
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNN : rNN = 3 := rfl; have hrBB : rBaseB = 9 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl; have hrT10 : rT10 = 46 := rfl
  intro hc m ⟨hmB, hmN, hR_enc, hB_enc⟩
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m rZ 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 r1 1
  have hm2B : MemB n m2 := memB_update (memB_update hmB (by omega)) (by omega)
  have hm2_eq : ∀ addr, addr ≠ rZ → addr ≠ r1 → m2 addr = m addr := fun addr h1 h2 => by
    dsimp only [m2, m1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hmul := hoare_mul (P := P_prog) (base := base + 2) (n := n)
    (dst := rNN) (a := rN) (b := rN) (idx := rI) (rem := rIRem) (A := n) (Bv := n) (m0 := m2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hn_vb hn_vb hnn_vb
  rcases hmul (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right.seq_left) m2
    ⟨hm2B, by dsimp only [m2]; rw [Function.update_of_ne (by omega)]; simp [m1], by simp [m2],
     (hm2_eq rN (by omega) (by omega)).trans hmN, (hm2_eq rN (by omega) (by omega)).trans hmN, fun _ => rfl⟩ with
    ⟨m3, t_mul, ht_mul, e_mul, hm3B, hm3_Z, hm3_1, hm3_NN, hm3Fr⟩
  have hm3_ge64 : ∀ addr, 64 ≤ addr → m3 addr = m addr := fun addr ha =>
    (hm3Fr addr (by omega) (by omega) (by omega)).trans (hm2_eq addr (by omega) (by omega))
  have hm3_N : m3 rN = n := (hm3Fr rN (by omega) (by omega) (by omega)).trans ((hm2_eq rN (by omega) (by omega)).trans hmN)
  have hc3 := hc.seq_right.seq_right.seq_right
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc3.seq_left (by omega) (by omega)
  let m4 := Function.update m3 rBaseB 64
  have e5 := Exec.add (P := P_prog) (B := valBound n) (m := m4) hc3.seq_right.seq_left (by omega) (by omega) (by omega)
    (by simp [m4]; omega) (by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_NN]; exact hnn_vb)
  rw [show m4 rBaseB = 64 by simp [m4], show m4 rNN = n * n by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3_NN]] at e5
  let m5 := Function.update m4 rBaseB (baseB n)
  have hm5_NN : m5 rNN = n * n := by dsimp only [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_NN]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc3.seq_right.seq_right.seq_left (by omega) (by omega) (by omega)
    (by rw [hm5_NN]; exact hnn_vb) (by rw [hm5_NN]; exact hnn_vb)
  rw [hm5_NN] at e6
  let m6 := Function.update m5 rT10 (n * n + n * n)
  have hm6_NN : m6 rNN = n * n := by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_NN]
  have e7 := Exec.add (P := P_prog) (B := valBound n) (m := m6) hc3.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega)
    (by simp [m6]; omega) (by rw [hm6_NN]; exact hnn_vb)
  rw [show m6 rT10 = n * n + n * n by simp [m6], hm6_NN] at e7
  let m7 := Function.update m6 rT10 (n * n + n * n + n * n)
  have hm7_N : m7 rN = n := by dsimp only [m7, m6, m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_N]
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc3.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm7_N]; exact hn_vb) (by rw [hm7_N]; exact hn_vb)
  rw [hm7_N] at e8
  let m8 := Function.update m7 rT0 (n + n)
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m8]; omega) (by simp [m8]; omega)
  rw [show m8 rT0 = n + n by simp [m8]] at e9
  let m9 := Function.update m8 rT1 (n + n + (n + n))
  have e10 := Exec.add (P := P_prog) (B := valBound n) (m := m9) hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega)
    (by dsimp only [m9]; rw [Function.update_of_ne (by omega)]; simp [m8]; omega) (by simp [m9]; omega)
  rw [show m9 rT0 = n + n by dsimp only [m9]; rw [Function.update_of_ne (by omega)]; simp [m8],
      show m9 rT1 = n + n + (n + n) by simp [m9]] at e10
  let m10 := Function.update m9 rT0 (n + n + (n + n + (n + n)))
  have hm10_T10 : m10 rT10 = n * n + n * n + n * n := by
    dsimp only [m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m7]
  have e11 := Exec.add (P := P_prog) (B := valBound n) (m := m10) hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega)
    (by rw [hm10_T10]; omega) (by simp [m10]; omega)
  rw [hm10_T10, show m10 rT0 = n + n + (n + n + (n + n)) by simp [m10]] at e11
  let m11 := Function.update m10 rT10 (n * n + n * n + n * n + (n + n + (n + n + (n + n))))
  have e12 := Exec.const (P := P_prog) (B := valBound n) (m := m11) hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m12 := Function.update m11 rT0 100
  have hm12_T10 : m12 rT10 = 3 * n * n + 6 * n := by
    dsimp only [m12]; rw [Function.update_of_ne (by omega)]; simp [m11]; ring
  have e13 := Exec.add (P := P_prog) (B := valBound n) (m := m12) hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega)
    (by rw [hm12_T10]; nlinarith) (by simp [m12]; omega)
  rw [hm12_T10, show m12 rT0 = 100 by simp [m12], show 3 * n * n + 6 * n + 100 = tmpB n by unfold tmpB tmpBase; ring] at e13
  let m13 := Function.update m12 rT10 (tmpB n)
  have hm13B : MemB n m13 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hm3B
    (by omega)) (by unfold baseB; omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hm13_fr : ∀ addr, addr ≠ rBaseB → addr ≠ rT0 → addr ≠ rT1 → addr ≠ rT10 → m13 addr = m3 addr := fun addr h1 h2 h3 h4 => by
    dsimp only [m13, m12, m11, m10, m9, m8, m7, m6, m5, m4]
    rw [Function.update_of_ne h4, Function.update_of_ne h2, Function.update_of_ne h4, Function.update_of_ne h2,
        Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h4, Function.update_of_ne h4,
        Function.update_of_ne h1, Function.update_of_ne h1]
  have hcb := hoare_copyBlock (P := P_prog) (base := base + 20) (n := n)
    (srcReg := rT10) (dstReg := rBaseB) (lenReg := rN) (idx := rI) (rem := rIRem) (tVal := rT0) (tAddr := rT1)
    (N := n) (srcAddr := tmpB n) (dstAddr := baseB n) (m0 := m13)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold tmpB tmpBase; omega) (by unfold baseB; omega) htmpB_vb hbb_vb
    (Or.inr (by unfold baseB tmpB tmpBase; nlinarith))
  rcases hcb (by simpa [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc3.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right) m13
    ⟨hm13B, (hm13_fr rZ (by omega) (by omega) (by omega) (by omega)).trans hm3_Z,
     (hm13_fr r1 (by omega) (by omega) (by omega) (by omega)).trans hm3_1,
     by simp [m13],
     by dsimp only [m13, m12, m11, m10, m9, m8, m7, m6]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m5],
     (hm13_fr rN (by omega) (by omega) (by omega) (by omega)).trans hm3_N, fun _ => rfl⟩ with
    ⟨m14, t_cb, ht_cb, e_cb, hm14B, _, _, _, _, hm14_N, hm14_dst, hm14Fr⟩
  have e_all : Exec P_prog base progCopyTmpBToBaseB.len (valBound n) m m14
      (1 + (1 + (t_mul + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + t_cb))))))))))))) := by
    have e_t1 := e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq (by convert e_cb using 1; simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len]))))))))))
    have e_t2 := e_mul.seq (by convert e_t1 using 1; simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len])
    convert e1.seq (e2.seq (by convert e_t2 using 1; simp [Stmt.seqs, Stmt.len])) using 1
    simp [progCopyTmpBToBaseB, stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len]
  refine ⟨m14, _, by omega, e_all, hm14B, hm14_N, ?_, ?_⟩
  · intro u v
    have huv : u.val * n + v.val < n * n := by
      have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
      have h2 : (u.val + 1) * n = u.val * n + n := by ring
      have := v.isLt; omega
    rw [hm14Fr _ (by unfold baseR; omega) (by unfold baseR; omega) (by unfold baseR; omega) (by unfold baseR; omega) (Or.inl (by unfold baseR baseB; omega)),
        hm13_fr _ (by unfold baseR; omega) (by unfold baseR; omega) (by unfold baseR; omega) (by unfold baseR; omega),
        hm3_ge64 _ (by unfold baseR; omega)]
    exact hR_enc u v
  · intro v
    rw [hm14_dst v.val v.isLt,
        hm13_fr _ (by unfold tmpB tmpBase; omega) (by unfold tmpB tmpBase; omega) (by unfold tmpB tmpBase; omega) (by unfold tmpB tmpBase; omega),
        hm3_ge64 _ (by unfold tmpB tmpBase; omega)]
    exact hB_enc v

/-! ## Section 6: Sandwich Program Combinator (`pre ; jz 0 reloc ; post ; halt ; relocProg ; jz 0 post`) -/

/-- Combines `pre`, an opaque `subProg`, and `post` into a single RAM program where `post`
    always sits at fixed address `pre.len + 1` (independent of `subProg.length`). -/
def sandwichProg (pre post : Stmt) (subProg : List Instr) : List Instr :=
  let postBase := pre.len + 1
  let relocBase := postBase + post.len + 1
  pre.compile 0 ++ [Instr.jz 0 relocBase] ++ post.compile postBase ++ [Instr.halt] ++
    RAMReloc.relocProg relocBase subProg ++ [Instr.jz 0 postBase]

lemma sandwich_contains_pre (pre post : Stmt) (subProg : List Instr) :
    Contains (sandwichProg pre post subProg) 0 pre := by
  intro k hk
  unfold sandwichProg
  simp only [Nat.zero_add, List.append_assoc]
  rw [List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk),
      List.getElem?_eq_getElem (by rw [Stmt.compile_length]; exact hk)]

lemma sandwich_contains_post (pre post : Stmt) (subProg : List Instr) :
    Contains (sandwichProg pre post subProg) (pre.len + 1) post := by
  intro k hk
  unfold sandwichProg
  have h1 : (pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)]).length = pre.len + 1 := by
    simp [Stmt.compile_length]
  rw [show pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1) ++ [Instr.halt] ++
        RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg ++ [Instr.jz 0 (pre.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)]) ++
      (post.compile (pre.len + 1) ++ ([Instr.halt] ++ RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg ++ [Instr.jz 0 (pre.len + 1)])) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk),
      List.getElem?_eq_getElem (by rw [Stmt.compile_length]; exact hk)]

lemma sandwich_contains_reloc (pre post : Stmt) (subProg : List Instr) :
    RAMReloc.ContainsReloc (sandwichProg pre post subProg) (pre.len + 1 + post.len + 1) subProg := by
  intro k hk
  unfold sandwichProg
  have h1 : (pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1) ++ [Instr.halt]).length =
      pre.len + 1 + post.len + 1 := by
    simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1) ++ [Instr.halt] ++
        RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg ++ [Instr.jz 0 (pre.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1) ++ [Instr.halt]) ++
      (RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg ++ [Instr.jz 0 (pre.len + 1)]) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

lemma sandwich_jz_pre (pre post : Stmt) (subProg : List Instr) :
    (sandwichProg pre post subProg)[pre.len]? = some (Instr.jz 0 (pre.len + 1 + post.len + 1)) := by
  unfold sandwichProg
  rw [show pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1) ++ [Instr.halt] ++
        RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg ++ [Instr.jz 0 (pre.len + 1)] =
      pre.compile 0 ++ ([Instr.jz 0 (pre.len + 1 + post.len + 1)] ++
        (post.compile (pre.len + 1) ++ [Instr.halt] ++ RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg ++ [Instr.jz 0 (pre.len + 1)])) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [Stmt.compile_length]), Stmt.compile_length, Nat.sub_self]
  rfl

lemma sandwich_halt (pre post : Stmt) (subProg : List Instr) :
    (sandwichProg pre post subProg)[pre.len + 1 + post.len]? = some Instr.halt := by
  unfold sandwichProg
  have h1 : (pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1)).length =
      pre.len + 1 + post.len := by
    simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1) ++ [Instr.halt] ++
        RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg ++ [Instr.jz 0 (pre.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1)) ++
      ([Instr.halt] ++ (RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg ++ [Instr.jz 0 (pre.len + 1)])) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]
  rfl

lemma sandwich_jz_back (pre post : Stmt) (subProg : List Instr) :
    (sandwichProg pre post subProg)[pre.len + 1 + post.len + 1 + 4 * subProg.length]? =
      some (Instr.jz 0 (pre.len + 1)) := by
  unfold sandwichProg
  have h1 : (pre.compile 0 ++ [Instr.jz 0 (pre.len + 1 + post.len + 1)] ++ post.compile (pre.len + 1) ++ [Instr.halt] ++
      RAMReloc.relocProg (pre.len + 1 + post.len + 1) subProg).length =
      pre.len + 1 + post.len + 1 + 4 * subProg.length := by
    simp [Stmt.compile_length, RAMReloc.relocProg_length]; omega
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]
  rfl

/-- Stitches `Exec` of `pre`, `HaltsWithin` of `subProg`, and `Exec` of `post` into a
    `HaltsWithin` certificate for `sandwichProg pre post subProg`. -/
theorem haltsWithin_sandwich {pre post : Stmt} {subProg : List Instr}
    {m0 m1 : ℕ → ℕ} {subIn : ℕ → ℕ} {B tPre tPost subBudget : ℕ}
    {QSub QFinal : (ℕ → ℕ) → Prop}
    (ePre : Exec (sandwichProg pre post subProg) 0 pre.len B m0 m1 tPre)
    (hbm1 : RAMReloc.BankMatch subIn m1)
    (hSub : HaltsWithin subProg subIn subBudget QSub)
    (hPost : ∀ m1' subOut, RAMReloc.BankMatch subOut m1' → QSub subOut →
      (∀ a, RAMReloc.Preserved a → m1' a = m1 a) →
      ∃ m3' tPost', tPost' ≤ tPost ∧
        Exec (sandwichProg pre post subProg) (pre.len + 1) post.len B m1' m3' tPost' ∧
        QFinal m3') :
    HaltsWithin (sandwichProg pre post subProg) m0
      (tPre * (8 * logLen B) +
       (1 + logLen 0 + logLen 0 + logLen (pre.len + 1 + post.len + 1)) +
       RAMReloc.costFactor (pre.len + 1 + post.len + 1) subProg.length * (subBudget + 1) +
       (1 + logLen 0 + logLen 0 + logLen (pre.len + 1)) +
       tPost * (8 * logLen B))
      QFinal := by
  let P := sandwichProg pre post subProg
  let postBase := pre.len + 1
  let relocBase := postBase + post.len + 1
  rcases RAMReloc.relocProg_sim (sandwich_contains_reloc pre post subProg) hbm1 hSub with
    ⟨tSub, m2', subOut, hrunSub, hbm2', hQSub, hPres, hcostSub⟩
  rcases hPost m2' subOut hbm2' hQSub hPres with ⟨m3', tPost', htPost', ePost, hQFinal⟩
  have hjz1_step : step P ⟨pre.len, m1⟩ = ⟨relocBase, m1⟩ := by
    simp [step, P, sandwich_jz_pre, hbm1.1, relocBase, postBase]
  have hjz1_cost : stepCost P ⟨pre.len, m1⟩ = 1 + logLen 0 + logLen 0 + logLen relocBase := by
    simp [stepCost, P, sandwich_jz_pre, hbm1.1, relocBase, postBase]; omega
  have hjz2_step : step P ⟨relocBase + 4 * subProg.length, m2'⟩ = ⟨postBase, m2'⟩ := by
    simp [step, P, sandwich_jz_back, hbm2'.1, relocBase, postBase]
  have hjz2_cost : stepCost P ⟨relocBase + 4 * subProg.length, m2'⟩ = 1 + logLen 0 + logLen 0 + logLen postBase := by
    simp [stepCost, P, sandwich_jz_back, hbm2'.1, relocBase, postBase]; omega
  have h1 : run P ⟨0, m0⟩ tPre = ⟨pre.len, m1⟩ := by simpa using ePre.1
  have h2 : run P ⟨0, m0⟩ (tPre + 1) = ⟨relocBase, m1⟩ := by
    rw [run_add, h1]; simp [run, hjz1_step]
  have h3 : run P ⟨0, m0⟩ (tPre + 1 + tSub) = ⟨relocBase + 4 * subProg.length, m2'⟩ := by
    rw [run_add, h2]; exact hrunSub
  have h4 : run P ⟨0, m0⟩ (tPre + 1 + tSub + 1) = ⟨postBase, m2'⟩ := by
    rw [run_add, h3]; simp [run, hjz2_step]
  have hrun_tot : run P ⟨0, m0⟩ (tPre + 1 + tSub + 1 + tPost') = ⟨postBase + post.len, m3'⟩ := by
    rw [run_add, h4]; exact ePost.1
  have hcost_tot : runCost P ⟨0, m0⟩ (tPre + 1 + tSub + 1 + tPost') ≤
      tPre * (8 * logLen B) +
      (1 + logLen 0 + logLen 0 + logLen relocBase) +
      RAMReloc.costFactor relocBase subProg.length * (subBudget + 1) +
      (1 + logLen 0 + logLen 0 + logLen postBase) +
      tPost * (8 * logLen B) := by
    rw [runCost_add, runCost_add, runCost_add, runCost_add, h1, h2, h3, h4]
    have hc1 : runCost P ⟨0, m0⟩ tPre ≤ tPre * (8 * logLen B) := ePre.2
    have hc2 : runCost P ⟨pre.len, m1⟩ 1 = 1 + logLen 0 + logLen 0 + logLen relocBase := by
      simp [runCost, hjz1_cost]
    have hc4 : runCost P ⟨relocBase + 4 * subProg.length, m2'⟩ 1 = 1 + logLen 0 + logLen 0 + logLen postBase := by
      simp [runCost, hjz2_cost]
    have hc5 : runCost P ⟨postBase, m2'⟩ tPost' ≤ tPost * (8 * logLen B) :=
      le_trans ePost.2 (Nat.mul_le_mul_right _ htPost')
    dsimp only [P, relocBase, postBase] at *
    omega
  refine ⟨tPre + 1 + tSub + 1 + tPost', ?_, hcost_tot, ?_⟩
  · rw [hrun_tot]; left; exact sandwich_halt pre post subProg
  · rw [hrun_tot]; exact hQFinal

end OrderPrep


