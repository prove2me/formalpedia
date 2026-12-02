-- Prove2me | solution 1 for CountingLinExt33.deadline_dp_for_antichain
-- status  : ACCEPTED   (prove)
-- author  : @ogiekako
-- created : 2026-12-01T14:39:30.049156+00:00
-- url     : https://prove2.me/submissions/50f491d1-bbb3-4c5e-871e-26ebc285cb04

import Mathlib
import Definitions.hex_a5.hex_92.Def_CountingLinExt33_DualizeAndDP

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Proof of `CountingLinExt33.deadline_dp_given_antichain`

Given `inputMem (encodeOrder ⟨true, fun u v => decide (P.lt u v)⟩ ++ List.ofFn (fun v => if v ∈ B then 1 else 0))`,
shifts `2 + j` upwards to `64 + j` (`j < n * n + n`) in descending order (packing `m 1..m 6` into register `1`
so registers `2..6` can be used as loop scratch), then runs `DualizeAndDP.progDualizeAndDP`
and halts with `extensionCount P` in register `0`.
-/

namespace DeadlineDPGivenAntichain

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP DeadlineDPRAM DualizeAndDP
open scoped Classical

private lemma valBound_ge_2M (n : ℕ) : 2000000 ≤ valBound n := by
  unfold valBound
  have h1 : 2 ^ 8 ≤ (n + 2) ^ (3 * n + 8) :=
    le_trans (Nat.pow_le_pow_left (by omega) 8) (Nat.pow_le_pow_right (by omega) (by omega))
  omega

private lemma valBound_ge_10nn (n : ℕ) : 10 * n * n + 20 * n + 500 ≤ valBound n := by
  unfold valBound
  have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith

/-! ## Section 1: Input Memory Lemmas -/

lemma encodeOrder_len' {n : ℕ} (a : OrderInput n) :
    (encodeOrder a).length = 2 + n * n := by
  unfold encodeOrder
  simp [List.length_flatMap, List.map_const']
  omega

lemma encodeOrder_edge' {n : ℕ} (a : OrderInput n) (u v : Fin n) :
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
      have hlen : ((List.finRange n).map (fun j => if a.edge x j then 1 else 0)).length = n := by simp
      by_cases hk : k < n
      · rw [List.getElem?_append_left (by omega)]
        rw [Nat.div_eq_of_lt hk, Nat.mod_eq_of_lt hk]
        simp [List.getElem?_eq_getElem, hk]
      · rw [List.getElem?_append_right (by omega), hlen]
        have hpos : 0 < n := by omega
        have hdiv : k / n = (k - n) / n + 1 := by
          have h1 : k = (k - n) + n := by omega
          conv_lhs => rw [h1]
          rw [Nat.add_div_right _ hpos]
        have hmod : k % n = (k - n) % n := by
          have h1 : k = (k - n) + n := by omega
          conv_lhs => rw [h1]
          exact Nat.add_mod_right (k - n) n
        rw [ih (k - n), hdiv, hmod]
        simp
  rw [hflat (List.finRange n) (u.val * n + v.val)]
  have hpos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) u.isLt
  have hdiv : (u.val * n + v.val) / n = u.val := by
    rw [Nat.mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt v.isLt, add_zero]
  have hmod : (u.val * n + v.val) % n = v.val := by
    rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt v.isLt]
  rw [hdiv, hmod]
  simp [u.isLt, v.isLt]

private noncomputable def combinedInput {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) : List ℕ :=
  encodeOrder ⟨true, fun u v => decide (P.lt u v)⟩ ++
    List.ofFn (fun v : Fin n => if v ∈ B then 1 else 0)

lemma combinedInput_zero {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) :
    inputMem (combinedInput P B) 0 = n := by
  unfold inputMem combinedInput encodeOrder; simp

lemma combinedInput_edge {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) (u v : Fin n) :
    inputMem (combinedInput P B) (2 + u.val * n + v.val) = if P.lt u v then 1 else 0 := by
  have hlt : 2 + u.val * n + v.val < (encodeOrder ⟨true, fun u v => decide (P.lt u v)⟩).length := by
    rw [encodeOrder_len']
    have hu : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
    have : (u.val + 1) * n = u.val * n + n := by ring
    have := v.isLt; omega
  unfold inputMem combinedInput
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hlt, ← List.getD_eq_getElem?_getD]
  have h := encodeOrder_edge' ⟨true, fun u v => decide (P.lt u v)⟩ u v
  unfold inputMem at h
  rw [h]; simp

lemma combinedInput_antichain {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) (v : Fin n) :
    inputMem (combinedInput P B) (2 + n * n + v.val) = if v ∈ B then 1 else 0 := by
  have hlen : (encodeOrder ⟨true, fun u v => decide (P.lt u v)⟩).length = 2 + n * n :=
    encodeOrder_len' _
  unfold inputMem combinedInput
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen]
  have hsub : 2 + n * n + v.val - (2 + n * n) = v.val := by omega
  rw [hsub, List.getElem?_ofFn]
  simp [v.isLt]

lemma combinedInput_bit_le1 {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n))
    {k : ℕ} (hk : 1 ≤ k) :
    inputMem (combinedInput P B) k ≤ 1 := by
  by_cases hk1 : k = 1
  · subst hk1; unfold inputMem combinedInput encodeOrder; simp
  · by_cases hlt1 : k < 2 + n * n
    · have hk2 : k - 2 < n * n := by omega
      have hpos : 0 < n := Nat.pos_of_ne_zero (fun hn0 => by rw [hn0, Nat.mul_zero] at hk2; exact Nat.not_lt_zero _ hk2)
      have hu : (k - 2) / n < n := Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
      have hv : (k - 2) % n < n := Nat.mod_lt (k - 2) hpos
      have heq : k = 2 + (⟨(k - 2) / n, hu⟩ : Fin n).val * n + (⟨(k - 2) % n, hv⟩ : Fin n).val := by
        have := Nat.div_add_mod (k - 2) n; dsimp; rw [Nat.mul_comm]; omega
      rw [heq, combinedInput_edge]; split_ifs <;> omega
    · by_cases hlt2 : k < 2 + n * n + n
      · have hv : k - (2 + n * n) < n := by omega
        have heq : k = 2 + n * n + (⟨k - (2 + n * n), hv⟩ : Fin n).val := by dsimp; omega
        rw [heq, combinedInput_antichain]; split_ifs <;> omega
      · unfold inputMem combinedInput
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
        · simp
        · rw [List.length_append, encodeOrder_len', List.length_ofFn]; omega

lemma combinedInput_memB {n : ℕ} (P : PartialOrder (Fin n)) (B : Finset (Fin n)) :
    MemB n (inputMem (combinedInput P B)) := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0; rw [combinedInput_zero]
    have := valBound_ge_heapBase n; unfold heapBase at this; omega
  · have h1 := combinedInput_bit_le1 P B (k := k) (by omega)
    have h2 := valBound_ge_1000 n; omega

/-! ## Section 2: `progShiftInputTo64` (shifts `2 + j → 64 + j` for `j < n * n + n`) -/

def stmtPack6 : Stmt :=
  .seqs [
    .add 1 1 1, .add 1 1 2,
    .add 1 1 1, .add 1 1 3,
    .add 1 1 1, .add 1 1 4,
    .add 1 1 1, .add 1 1 5,
    .add 1 1 1, .add 1 1 6
  ]

def stmtMulNNAddN : Stmt :=
  .seqs [
    .const 2 0,
    .const 3 0,
    .add 4 0 2,
    .const 5 1,
    .whileNz 2 4 (.seq (.add 3 3 0) (.sub 4 4 5)),
    .add 3 3 0
  ]

def stmtCopyTailTo64 : Stmt :=
  .seqs [
    .const 6 2,
    .add 4 3 6,       -- 4 = 2 + n*n + n
    .const 6 7,
    .sub 3 4 6,       -- 3 = (2 + n*n + n) - 7
    .const 6 62,
    .add 5 4 6,       -- 5 = 64 + n*n + n
    .whileNz 2 3 (.seqs [
      .const 6 1,
      .sub 4 4 6,
      .sub 5 5 6,
      .sub 3 3 6,
      .load 6 4,
      .store 5 6
    ])
  ]

def stmtUnpackBit (addr : ℕ) : Stmt :=
  .seqs [
    .half 4 1,
    .add 5 4 4,
    .sub 5 1 5,
    .const 6 addr,
    .store 6 5,
    .add 1 4 2
  ]

def stmtUnpackHeadTo64 : Stmt :=
  .seqs [
    stmtUnpackBit 68,
    stmtUnpackBit 67,
    stmtUnpackBit 66,
    stmtUnpackBit 65,
    stmtUnpackBit 64
  ]

def progShiftInputTo64 : Stmt :=
  .seqs [stmtPack6, stmtMulNNAddN, stmtCopyTailTo64, stmtUnpackHeadTo64]

lemma stmtPack6_len : stmtPack6.len = 10 := by decide
lemma stmtMulNNAddN_len : stmtMulNNAddN.len = 9 := by decide
lemma stmtCopyTailTo64_len : stmtCopyTailTo64.len = 14 := by decide
lemma stmtUnpackBit_len (a : ℕ) : (stmtUnpackBit a).len = 6 := by simp [stmtUnpackBit, Stmt.seqs, Stmt.len]
lemma stmtUnpackHeadTo64_len : stmtUnpackHeadTo64.len = 30 := by decide
lemma progShiftInputTo64_len : progShiftInputTo64.len = 63 := by decide

private lemma hoare_pack6 {P_prog : List Instr} {base n : ℕ} {m0 : ℕ → ℕ}
    (hb : ∀ k, 1 ≤ k → k ≤ 6 → m0 k ≤ 1) :
    Hoare P_prog base (valBound n) stmtPack6
      (fun m => MemB n m ∧ ∀ a, m a = m0 a)
      (fun m => MemB n m ∧
        m 1 = m0 6 + 2 * (m0 5 + 2 * (m0 4 + 2 * (m0 3 + 2 * (m0 2 + 2 * m0 1)))) ∧
        ∀ a, a ≠ 1 → m a = m0 a)
      10 := by
  have h1000 := valBound_ge_1000 n
  have h1 := hb 1 (by omega) (by omega); have h2 := hb 2 (by omega) (by omega)
  have h3 := hb 3 (by omega) (by omega); have h4 := hb 4 (by omega) (by omega)
  have h5 := hb 5 (by omega) (by omega); have h6 := hb 6 (by omega) (by omega)
  intro hc m ⟨hmB, hmeq⟩
  have e1 := Exec.add (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega) (by omega) (by rw [hmeq 1]; omega) (by rw [hmeq 1]; omega)
  rw [hmeq 1] at e1; let m1 := Function.update m 1 (m0 1 + m0 1)
  have hm1_2 : m1 2 = m0 2 := by dsimp [m1]; rw [Function.update_of_ne (by omega), hmeq 2]
  have e2 := Exec.add (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m1]; omega) (by rw [hm1_2]; omega)
  rw [show m1 1 = m0 1 + m0 1 by simp [m1], hm1_2] at e2; let m2 := Function.update m1 1 (m0 1 + m0 1 + m0 2)
  have e3 := Exec.add (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m2]; omega) (by simp [m2]; omega)
  rw [show m2 1 = m0 1 + m0 1 + m0 2 by simp [m2]] at e3; let m3 := Function.update m2 1 (m0 1 + m0 1 + m0 2 + (m0 1 + m0 1 + m0 2))
  have hm3_3 : m3 3 = m0 3 := by dsimp [m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmeq 3]
  have e4 := Exec.add (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m3]; omega) (by rw [hm3_3]; omega)
  rw [show m3 1 = m0 1 + m0 1 + m0 2 + (m0 1 + m0 1 + m0 2) by simp [m3], hm3_3] at e4
  let v3 := m0 1 + m0 1 + m0 2 + (m0 1 + m0 1 + m0 2) + m0 3
  let m4 := Function.update m3 1 v3
  have e5 := Exec.add (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m4, v3]; omega) (by simp [m4, v3]; omega)
  rw [show m4 1 = v3 by simp [m4]] at e5; let m5 := Function.update m4 1 (v3 + v3)
  have hm5_4 : m5 4 = m0 4 := by dsimp [m5, m4, m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmeq 4]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m5, v3]; omega) (by rw [hm5_4]; omega)
  rw [show m5 1 = v3 + v3 by simp [m5], hm5_4] at e6; let v4 := v3 + v3 + m0 4; let m6 := Function.update m5 1 v4
  have e7 := Exec.add (P := P_prog) (B := valBound n) (m := m6) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m6, v4, v3]; omega) (by simp [m6, v4, v3]; omega)
  rw [show m6 1 = v4 by simp [m6]] at e7; let m7 := Function.update m6 1 (v4 + v4)
  have hm7_5 : m7 5 = m0 5 := by dsimp [m7, m6, m5, m4, m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmeq 5]
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m7, v4, v3]; omega) (by rw [hm7_5]; omega)
  rw [show m7 1 = v4 + v4 by simp [m7], hm7_5] at e8; let v5 := v4 + v4 + m0 5; let m8 := Function.update m7 1 v5
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by simp [m8, v5, v4, v3]; omega) (by simp [m8, v5, v4, v3]; omega)
  rw [show m8 1 = v5 by simp [m8]] at e9; let m9 := Function.update m8 1 (v5 + v5)
  have hm9_6 : m9 6 = m0 6 := by dsimp [m9, m8, m7, m6, m5, m4, m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmeq 6]
  have e10 := Exec.add (P := P_prog) (B := valBound n) (m := m9) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (by simp [m9, v5, v4, v3]; omega) (by rw [hm9_6]; omega)
  rw [show m9 1 = v5 + v5 by simp [m9], hm9_6] at e10
  let m10 := Function.update m9 1 (v5 + v5 + m0 6)
  have hm10_ne : ∀ a, a ≠ 1 → m10 a = m0 a := fun a ha => by
    dsimp [m10, m9, m8, m7, m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne ha, Function.update_of_ne ha, Function.update_of_ne ha, Function.update_of_ne ha, Function.update_of_ne ha,
        Function.update_of_ne ha, Function.update_of_ne ha, Function.update_of_ne ha, Function.update_of_ne ha, Function.update_of_ne ha, hmeq a]
  refine ⟨m10, 10, le_rfl,
    by simpa [stmtPack6, Stmt.seqs, Stmt.len] using e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (e7.seq (e8.seq (e9.seq e10)))))))),
    fun a => by
      by_cases ha : a = 1
      · subst ha; simp [m10, v5, v4, v3]; omega
      · rw [hm10_ne a ha, ← hmeq a]; exact hmB a,
    by simp [m10, v5, v4, v3]; omega, hm10_ne⟩

private lemma hoare_mulNNAddN {P_prog : List Instr} {base n : ℕ} {m0 : ℕ → ℕ}
    (hbl : base + 12 ≤ valBound n) :
    Hoare P_prog base (valBound n) stmtMulNNAddN
      (fun m => MemB n m ∧ m 0 = n ∧ ∀ a, m a = m0 a)
      (fun m => MemB n m ∧ m 0 = n ∧ m 2 = 0 ∧ m 3 = n * n + n ∧
        ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → m a = m0 a)
      (4 * n + 10) := by
  have h10nn := valBound_ge_10nn n
  have hn_vb : n ≤ valBound n := by nlinarith
  intro hc m ⟨hmB, hm0_0, hmeq⟩
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 2 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 3 0
  have hm2_0 : m2 0 = n := by dsimp [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm0_0]
  have hm2_2 : m2 2 = 0 := by dsimp [m2]; rw [Function.update_of_ne (by omega)]; simp [m1]
  have e3 := Exec.add (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm2_0]; omega) (by rw [hm2_2]; omega)
  rw [hm2_0, hm2_2, add_zero] at e3; let m3 := Function.update m2 4 n
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m4 := Function.update m3 5 1
  have hm4B : MemB n m4 := memB_update (memB_update (memB_update (memB_update hmB (by omega)) (by omega)) hn_vb) (by omega)
  have hm4_fr : ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → m4 a = m0 a := fun a h2 h3 h4 h5 => by
    dsimp [m4, m3, m2, m1]; rw [Function.update_of_ne h5, Function.update_of_ne h4, Function.update_of_ne h3, Function.update_of_ne h2, hmeq a]
  let Inv (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ n, MemB n mx ∧ mx 0 = n ∧ mx 2 = 0 ∧ mx 3 = k * n ∧ mx 4 = n - k ∧ mx 5 = 1 ∧
      ∀ a, a ≠ 2 → a ≠ 3 → a ≠ 4 → a ≠ 5 → mx a = m0 a
  have hInv0 : Inv m4 := ⟨0, Nat.zero_le _, hm4B,
    (hm4_fr 0 (by omega) (by omega) (by omega) (by omega)).trans ((hmeq 0).symm.trans hm0_0),
    by dsimp [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2_2],
    by dsimp [m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m2],
    by dsimp [m4]; rw [Function.update_of_ne (by omega)]; simp [m3],
    by simp [m4], hm4_fr⟩
  have hc4 := hc.seq_right.seq_right.seq_right.seq_right
  have hw := Exec.whileNz_ind (B := valBound n) hc4.seq_left (by omega) (by omega)
    (by simp [Stmt.len]; omega) Inv (fun mx => mx 4) 2
    (by
      intro mx ⟨k, hk, hB', h0, h2, h3, h4, h5, hfr⟩ hnz
      have hkn : k < n := by omega
      have hkn_vb : (k + 1) * n ≤ valBound n := by have := Nat.mul_le_mul_right n hkn; nlinarith
      refine ⟨hB' 4, ?_⟩
      have hb := hc4.seq_left.whileNz_body
      have s1 := Exec.add (P := P_prog) (B := valBound n) (m := mx) hb.seq_left (by omega) (by omega) (by omega) (hB' _) (hB' _)
      rw [h3, h0] at s1; let ma := Function.update mx 3 (k * n + n)
      have hmaB : MemB n ma := memB_update hB' (by have : (k + 1) * n = k * n + n := (by ring); omega)
      have s2 := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hb.seq_right (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [show ma 4 = n - k by dsimp [ma]; rw [Function.update_of_ne (by omega), h4],
          show ma 5 = 1 by dsimp [ma]; rw [Function.update_of_ne (by omega), h5]] at s2
      let mb := Function.update ma 4 (n - k - 1)
      refine ⟨mb, 2, le_rfl, by simpa [Stmt.len] using s1.seq s2,
        by dsimp [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2],
        ⟨k + 1, by omega, memB_update hmaB (by omega),
         by dsimp [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h0],
         by dsimp [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h2],
         by dsimp [mb]; rw [Function.update_of_ne (by omega)]; simp [ma]; ring,
         by simp [mb]; omega,
         by dsimp [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h5],
         fun a h2a h3a h4a h5a => by dsimp [mb, ma]; rw [Function.update_of_ne h4a, Function.update_of_ne h3a, hfr a h2a h3a h4a h5a]⟩,
        by simp [mb]; omega⟩)
    n m4 hInv0 (by dsimp [m4]; rw [Function.update_of_ne (by omega)]; simp [m3])
  rcases hw with ⟨m5, sw, hsw, ew, ⟨kw, hkw, hm5B, hm5_0, hm5_2, hm5_3, hm5_4, _, hm5_fr⟩, hm5_4z⟩
  have hkw_eq : kw = n := by omega
  rw [hkw_eq] at hm5_3
  have e5 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc4.seq_right (by omega) (by omega) (by omega) (hm5B _) (hm5B _)
  rw [hm5_3, hm5_0] at e5
  let m6 := Function.update m5 3 (n * n + n)
  refine ⟨m6, 1 + (1 + (1 + (1 + (sw + 1)))), by omega,
    by convert e1.seq (e2.seq (e3.seq (e4.seq (ew.seq e5)))) using 1; simp [stmtMulNNAddN, Stmt.seqs, Stmt.len],
    memB_update hm5B (by nlinarith),
    by dsimp [m6]; rw [Function.update_of_ne (by omega), hm5_0],
    by dsimp [m6]; rw [Function.update_of_ne (by omega), hm5_2],
    by simp [m6],
    fun a h2 h3 h4 h5 => by dsimp [m6]; rw [Function.update_of_ne h3, hm5_fr a h2 h3 h4 h5]⟩

set_option maxHeartbeats 2000000 in
private lemma hoare_copyTailTo64 {P_prog : List Instr} {base n v1 : ℕ} {m0 : ℕ → ℕ}
    (hbl : base + 20 ≤ valBound n) :
    Hoare P_prog base (valBound n) stmtCopyTailTo64
      (fun m => MemB n m ∧ m 0 = n ∧ m 1 = v1 ∧ m 2 = 0 ∧ m 3 = n * n + n ∧
        ∀ a, 7 ≤ a → m a = m0 a)
      (fun m => MemB n m ∧ m 0 = n ∧ m 1 = v1 ∧ m 2 = 0 ∧
        ∀ j, 5 ≤ j → j < n * n + n → m (64 + j) = m0 (2 + j))
      (8 * (n * n + n) + 15) := by
  have h10nn := valBound_ge_10nn n
  have hnn_vb : n * n + n + 100 ≤ valBound n := by nlinarith
  intro hc m ⟨hmB, hm0_0, hm1_v1, hm2_0, hm3_eq, hge7⟩
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 6 2
  have hm1_3 : m1 3 = n * n + n := by dsimp [m1]; rw [Function.update_of_ne (by omega), hm3_eq]
  have e2 := Exec.add (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm1_3]; nlinarith) (by simp [m1]; omega)
  rw [hm1_3, show m1 6 = 2 by simp [m1]] at e2; let m2 := Function.update m1 4 (n * n + n + 2)
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 6 7
  have hm3_4 : m3 4 = n * n + n + 2 := by dsimp [m3]; rw [Function.update_of_ne (by omega)]; simp [m2]
  have e4 := Exec.sub (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm3_4]; nlinarith) (by simp [m3]; omega)
  rw [hm3_4, show m3 6 = 7 by simp [m3]] at e4; let m4 := Function.update m3 3 (n * n + n + 2 - 7)
  have e5 := Exec.const (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m5 := Function.update m4 6 62
  have hm5_4 : m5 4 = n * n + n + 2 := by dsimp [m5, m4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm3_4]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (by rw [hm5_4]; nlinarith) (by simp [m5]; omega)
  rw [hm5_4, show m5 6 = 62 by simp [m5]] at e6; let m6 := Function.update m5 5 (n * n + n + 2 + 62)
  have hm6B : MemB n m6 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hmB (by omega)) (by omega)) (by omega)) (by omega)) (by omega)) (by omega)
  have hm6_fr : ∀ a, a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 6 → m6 a = m a := fun a h3 h4 h5 h6 => by
    dsimp [m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne h5, Function.update_of_ne h6, Function.update_of_ne h3, Function.update_of_ne h6, Function.update_of_ne h4, Function.update_of_ne h6]
  let Ntail := n * n + n + 2 - 7
  let Inv (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ Ntail, MemB n mx ∧ mx 0 = n ∧ mx 1 = v1 ∧ mx 2 = 0 ∧ mx 3 = k ∧
      (k = 0 ∨ (mx 4 = 7 + k ∧ mx 5 = 69 + k)) ∧
      (∀ a, 7 ≤ a → a < 7 + k → mx a = m0 a) ∧
      (∀ j, 5 + k ≤ j → j < n * n + n → mx (64 + j) = m0 (2 + j))
  have hInv0 : Inv m6 := ⟨Ntail, le_rfl, hm6B,
    (hm6_fr 0 (by omega) (by omega) (by omega) (by omega)).trans hm0_0,
    (hm6_fr 1 (by omega) (by omega) (by omega) (by omega)).trans hm1_v1,
    (hm6_fr 2 (by omega) (by omega) (by omega) (by omega)).trans hm2_0,
    by dsimp [m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m4, Ntail],
    by by_cases hnt : Ntail = 0
       · exact Or.inl hnt
       · right; constructor
         · dsimp [m6]; rw [Function.update_of_ne (by omega)]; rw [hm5_4]; dsimp [Ntail] at hnt ⊢; omega
         · simp [m6, Ntail]; dsimp [Ntail] at hnt; omega,
    fun a ha _ => (hm6_fr a (by omega) (by omega) (by omega) (by omega)).trans (hge7 a ha),
    fun j hj1 hj2 => by dsimp [Ntail] at hj1; omega⟩
  have hc_w := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have hw := Exec.whileNz_ind (B := valBound n) hc_w (by omega) (by omega)
    (by simp [Stmt.seqs, Stmt.len]; omega) Inv (fun mx => mx 3) 6
    (by
      intro mx ⟨k, hk, hB', h0, h1v, h2, h3, h45, hsrc, hdst⟩ hnz
      have hkpos : 1 ≤ k := by omega
      have ⟨h4, h5⟩ : mx 4 = 7 + k ∧ mx 5 = 69 + k := h45.resolve_left (by omega)
      have hk_le_nn : k ≤ n * n + n := by dsimp [Ntail] at hk; omega
      have hsrc_eq : mx (7 + (k - 1)) = m0 (7 + (k - 1)) := hsrc (7 + (k - 1)) (by omega) (by omega)
      refine ⟨hB' 3, ?_⟩
      have hb := hc_w.whileNz_body
      have s1 := Exec.const (P := P_prog) (B := valBound n) (m := mx) hb.seq_left (by omega) (by omega)
      let ma := Function.update mx 6 1
      have hmaB : MemB n ma := memB_update hB' (by omega)
      have s2 := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hb.seq_right.seq_left (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [show ma 4 = 7 + k by dsimp [ma]; rw [Function.update_of_ne (by omega), h4], show ma 6 = 1 by simp [ma]] at s2
      let mb := Function.update ma 4 (7 + k - 1)
      have hmbB : MemB n mb := memB_update hmaB (by omega)
      have s3 := Exec.sub (P := P_prog) (B := valBound n) (m := mb) hb.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmbB _) (hmbB _)
      rw [show mb 5 = 69 + k by dsimp [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h5],
          show mb 6 = 1 by dsimp [mb]; rw [Function.update_of_ne (by omega)]; simp [ma]] at s3
      let mc := Function.update mb 5 (69 + k - 1)
      have hmcB : MemB n mc := memB_update hmbB (by omega)
      have s4 := Exec.sub (P := P_prog) (B := valBound n) (m := mc) hb.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmcB _) (hmcB _)
      rw [show mc 3 = k by dsimp [mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h3],
          show mc 6 = 1 by dsimp [mc, mb]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [ma]] at s4
      let md := Function.update mc 3 (k - 1)
      have hmdB : MemB n md := memB_update hmcB (by omega)
      have hmd_4 : md 4 = 7 + (k - 1) := by dsimp [md, mc]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [mb]; omega
      have hmd_src : md (7 + (k - 1)) = m0 (7 + (k - 1)) := by
        dsimp [md, mc, mb, ma]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hsrc_eq]
      have s5 := Exec.load (P := P_prog) (B := valBound n) (m := md) hb.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by rw [hmd_4]; omega) (hmdB _)
      rw [hmd_4, hmd_src] at s5
      let me := Function.update md 6 (m0 (7 + (k - 1)))
      have hmeB : MemB n me := memB_update hmdB (by rw [← hmd_src]; exact hmdB _)
      have hme_5 : me 5 = 69 + (k - 1) := by dsimp [me, md]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [mc]; omega
      have s6 := Exec.store (P := P_prog) (B := valBound n) (m := me) hb.seq_right.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by rw [hme_5]; omega) (hmeB _)
      rw [hme_5, show me 6 = m0 (7 + (k - 1)) by simp [me]] at s6
      let mf := Function.update me (69 + (k - 1)) (m0 (7 + (k - 1)))
      have hmf_ag : ∀ a, a ≠ 3 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ 69 + (k - 1) → mf a = mx a := fun a h3a h4a h5a h6a hda => by
        dsimp [mf, me, md, mc, mb, ma]
        rw [Function.update_of_ne hda, Function.update_of_ne h6a, Function.update_of_ne h3a, Function.update_of_ne h5a, Function.update_of_ne h4a, Function.update_of_ne h6a]
      refine ⟨mf, 6, le_rfl,
        by simpa [Stmt.seqs, Stmt.len] using s1.seq (s2.seq (s3.seq (s4.seq (s5.seq s6)))),
        by rw [hmf_ag 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2],
        ⟨k - 1, by omega, memB_update hmeB (by rw [← hmd_src]; exact hmdB _),
         by rw [hmf_ag 0 (by omega) (by omega) (by omega) (by omega) (by omega), h0],
         by rw [hmf_ag 1 (by omega) (by omega) (by omega) (by omega) (by omega), h1v],
         by rw [hmf_ag 2 (by omega) (by omega) (by omega) (by omega) (by omega), h2],
         by dsimp [mf, me]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [md],
         Or.inr ⟨by dsimp [mf]; rw [Function.update_of_ne (by omega)]; dsimp [me]; rw [Function.update_of_ne (by omega)]; exact hmd_4,
                 by dsimp [mf]; rw [Function.update_of_ne (by omega)]; exact hme_5⟩,
         fun a ha1 ha2 => by rw [hmf_ag a (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hsrc a ha1 (by omega),
         fun j hj1 hj2 => by
          by_cases hjeq : j = 5 + (k - 1)
          · subst hjeq
            have h1 : 64 + (5 + (k - 1)) = 69 + (k - 1) := by omega
            have h2 : 2 + (5 + (k - 1)) = 7 + (k - 1) := by omega
            rw [h1, h2]; simp [mf]
          · rw [hmf_ag _ (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hdst j (by omega) hj2⟩,
        by dsimp [mf, me]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [md]; omega⟩)
    Ntail m6 hInv0 (by dsimp [m6, m5]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m4, Ntail])
  rcases hw with ⟨m7, sw, hsw, ew, ⟨kw, _, hm7B, hm7_0, hm7_1, hm7_2, hm7_3, _, _, hm7_dst⟩, hm7_3z⟩
  have hkw0 : kw = 0 := by omega
  rw [hkw0] at hm7_dst
  refine ⟨m7, 1 + (1 + (1 + (1 + (1 + (1 + sw))))), by dsimp [Ntail] at hsw; omega,
    by convert e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq ew))))) using 1; simp [stmtCopyTailTo64, Stmt.seqs, Stmt.len],
    hm7B, hm7_0, hm7_1, hm7_2, fun j hj1 hj2 => hm7_dst j (by omega) hj2⟩

private lemma hoare_unpackBit {P_prog : List Instr} {base n addr b rest : ℕ} {m0 : ℕ → ℕ}
    (hb : b ≤ 1) (haddr : 64 ≤ addr) (haddr_vb : addr ≤ valBound n) :
    Hoare P_prog base (valBound n) (stmtUnpackBit addr)
      (fun m => MemB n m ∧ m 1 = b + 2 * rest ∧ m 2 = 0 ∧ ∀ a, m a = m0 a)
      (fun m => MemB n m ∧ m 1 = rest ∧ m 2 = 0 ∧ m addr = b ∧
        ∀ a, a ≠ 1 → a ≠ 4 → a ≠ 5 → a ≠ 6 → a ≠ addr → m a = m0 a)
      6 := by
  have h1000 := valBound_ge_1000 n
  intro hc m ⟨hmB, hm1, hm2, hmeq⟩
  have hrest_vb : rest ≤ valBound n := by have := hmB 1; omega
  have e1 := Exec.half (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega) (hmB 1)
  rw [hm1, show (b + 2 * rest) / 2 = rest by omega] at e1
  let m1 := Function.update m 4 rest
  have hm1B : MemB n m1 := memB_update hmB hrest_vb
  have e2 := Exec.add (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega) (by omega) (hm1B _) (hm1B _)
  rw [show m1 4 = rest by simp [m1]] at e2
  let m2 := Function.update m1 5 (rest + rest)
  have hm2B : MemB n m2 := memB_update hm1B (by have := hmB 1; omega)
  have hm2_1 : m2 1 = b + 2 * rest := by dsimp [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm1]
  have e3 := Exec.sub (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm2B _) (hm2B _)
  rw [hm2_1, show m2 5 = rest + rest by simp [m2], show b + 2 * rest - (rest + rest) = b by omega] at e3
  let m3 := Function.update m2 5 b
  have hm3B : MemB n m3 := memB_update hm2B (by omega)
  have e4 := Exec.const (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left (by omega) haddr_vb
  let m4 := Function.update m3 6 addr
  have hm4B : MemB n m4 := memB_update hm3B haddr_vb
  have hm4_5 : m4 5 = b := by dsimp [m4]; rw [Function.update_of_ne (by omega)]; simp [m3]
  have e5 := Exec.store (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by simp [m4]; exact haddr_vb) (hm4B _)
  rw [show m4 6 = addr by simp [m4], hm4_5] at e5
  let m5 := Function.update m4 addr b
  have hm5B : MemB n m5 := memB_update hm4B (by omega)
  have hm5_4 : m5 4 = rest := by dsimp [m5, m4, m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
  have hm5_2 : m5 2 = 0 := by dsimp [m5, m4, m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm2]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5) hc.seq_right.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (hm5B _) (hm5B _)
  rw [hm5_4, hm5_2, add_zero] at e6
  let m6 := Function.update m5 1 rest
  refine ⟨m6, 6, le_rfl,
    by simpa [stmtUnpackBit, Stmt.seqs, Stmt.len] using e1.seq (e2.seq (e3.seq (e4.seq (e5.seq e6)))),
    memB_update hm5B hrest_vb,
    by simp [m6],
    by dsimp [m6]; rw [Function.update_of_ne (by omega), hm5_2],
    by dsimp [m6]; rw [Function.update_of_ne (by omega)]; simp [m5],
    fun a h1a h4a h5a h6a had => by
      dsimp [m6, m5, m4, m3, m2, m1]
      rw [Function.update_of_ne h1a, Function.update_of_ne had, Function.update_of_ne h6a, Function.update_of_ne h5a, Function.update_of_ne h5a, Function.update_of_ne h4a, hmeq a]⟩

lemma hoare_shiftInputTo64 {P_prog : List Instr} {base n : ℕ} {m0 : ℕ → ℕ}
    (hb : ∀ k, 1 ≤ k → k ≤ 6 → m0 k ≤ 1)
    (hbl : base + 70 ≤ valBound n) :
    Hoare P_prog base (valBound n) progShiftInputTo64
      (fun m => MemB n m ∧ m 0 = n ∧ ∀ a, m a = m0 a)
      (fun m => MemB n m ∧ m 0 = n ∧ ∀ j < n * n + n, m (64 + j) = m0 (2 + j))
      (8 * (n * n + n) + 4 * n + 70) := by
  have h1000 := valBound_ge_1000 n
  intro hc m ⟨hmB, hm0_0, hmeq⟩
  rcases hoare_pack6 hb hc.seq_left m ⟨hmB, hmeq⟩ with ⟨m1, s1, hs1, e1, hm1B, hm1_1, hm1_ne⟩
  rcases hoare_mulNNAddN (m0 := m1) (by simp [stmtPack6_len]; omega) hc.seq_right.seq_left m1
    ⟨hm1B, (hm1_ne 0 (by omega)).trans ((hmeq 0).symm.trans hm0_0), fun _ => rfl⟩ with
    ⟨m2, s2, hs2, e2, hm2B, hm2_0, hm2_2, hm2_3, hm2_fr⟩
  rcases hoare_copyTailTo64 (v1 := m1 1) (m0 := m0) (by simp [stmtPack6_len, stmtMulNNAddN_len]; omega) hc.seq_right.seq_right.seq_left m2
    ⟨hm2B, hm2_0, hm2_fr 1 (by omega) (by omega) (by omega) (by omega), hm2_2, hm2_3,
     fun a ha => (hm2_fr a (by omega) (by omega) (by omega) (by omega)).trans (hm1_ne a (by omega))⟩ with
    ⟨m3, s3, hs3, e3, hm3B, hm3_0, hm3_1, hm3_2, hm3_tail⟩
  have hc_un := hc.seq_right.seq_right.seq_right
  rcases hoare_unpackBit (m0 := m3) (hb 6 (by omega) (by omega)) (by omega) (by omega) hc_un.seq_left m3
    ⟨hm3B, hm3_1.trans hm1_1, hm3_2, fun _ => rfl⟩ with ⟨m4, u1, hu1, eu1, hm4B, hm4_1, hm4_2, hm4_68, hm4_fr⟩
  rcases hoare_unpackBit (m0 := m4) (hb 5 (by omega) (by omega)) (by omega) (by omega) hc_un.seq_right.seq_left m4
    ⟨hm4B, hm4_1, hm4_2, fun _ => rfl⟩ with ⟨m5, u2, hu2, eu2, hm5B, hm5_1, hm5_2, hm5_67, hm5_fr⟩
  rcases hoare_unpackBit (m0 := m5) (hb 4 (by omega) (by omega)) (by omega) (by omega) hc_un.seq_right.seq_right.seq_left m5
    ⟨hm5B, hm5_1, hm5_2, fun _ => rfl⟩ with ⟨m6, u3, hu3, eu3, hm6B, hm6_1, hm6_2, hm6_66, hm6_fr⟩
  rcases hoare_unpackBit (m0 := m6) (hb 3 (by omega) (by omega)) (by omega) (by omega) hc_un.seq_right.seq_right.seq_right.seq_left m6
    ⟨hm6B, hm6_1, hm6_2, fun _ => rfl⟩ with ⟨m7, u4, hu4, eu4, hm7B, hm7_1, hm7_2, hm7_65, hm7_fr⟩
  rcases hoare_unpackBit (m0 := m7) (hb 2 (by omega) (by omega)) (by omega) (by omega) hc_un.seq_right.seq_right.seq_right.seq_right m7
    ⟨hm7B, hm7_1, hm7_2, fun _ => rfl⟩ with ⟨m8, u5, hu5, eu5, hm8B, _, _, hm8_64, hm8_fr⟩
  let totSteps := s1 + (s2 + (s3 + (u1 + (u2 + (u3 + (u4 + u5))))))
  have htot : totSteps ≤ 8 * (n * n + n) + 4 * n + 70 := by dsimp [totSteps]; omega
  refine ⟨m8, totSteps, htot,
    by convert e1.seq (e2.seq (e3.seq (eu1.seq (eu2.seq (eu3.seq (eu4.seq eu5)))))) using 1
       simp [progShiftInputTo64, stmtPack6_len, stmtMulNNAddN_len, stmtCopyTailTo64_len, stmtUnpackHeadTo64, stmtUnpackBit_len, Stmt.seqs, Stmt.len],
    hm8B,
    by rw [hm8_fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
           hm7_fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
           hm6_fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
           hm5_fr 0 (by omega) (by omega) (by omega) (by omega) (by omega),
           hm4_fr 0 (by omega) (by omega) (by omega) (by omega) (by omega), hm3_0],
    fun j hj => by
      by_cases hj5 : 5 ≤ j
      · rw [hm8_fr _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hm7_fr _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hm6_fr _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hm5_fr _ (by omega) (by omega) (by omega) (by omega) (by omega),
            hm4_fr _ (by omega) (by omega) (by omega) (by omega) (by omega)]
        exact hm3_tail j hj5 hj
      · interval_cases j
        · exact hm8_64
        · rw [hm8_fr 65 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm7_65
        · rw [hm8_fr 66 (by omega) (by omega) (by omega) (by omega) (by omega),
              hm7_fr 66 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm6_66
        · rw [hm8_fr 67 (by omega) (by omega) (by omega) (by omega) (by omega),
              hm7_fr 67 (by omega) (by omega) (by omega) (by omega) (by omega),
              hm6_fr 67 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm5_67
        · rw [hm8_fr 68 (by omega) (by omega) (by omega) (by omega) (by omega),
              hm7_fr 68 (by omega) (by omega) (by omega) (by omega) (by omega),
              hm6_fr 68 (by omega) (by omega) (by omega) (by omega) (by omega),
              hm5_fr 68 (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hm4_68⟩

/-! ## Section 3: Main Theorem -/

def fullStmt : Stmt := .seq progShiftInputTo64 progDualizeAndDP

def fullProg : List Instr := fullStmt.compile 0 ++ [.halt]

private lemma logLen_valBound_le' (n : ℕ) : logLen (valBound n) ≤ 40 * (n + 2) ^ 2 := by
  have h1 : valBound n ≤ 2 ^ (39 * (n + 2) ^ 2) := by
    unfold valBound
    have h10000 : 10000 ≤ 2 ^ 14 := by norm_num
    have hpow : (n + 2) ^ (3 * n + 8) ≤ (2 ^ (n + 2)) ^ (3 * n + 8) :=
      Nat.pow_le_pow_left (by have := Nat.lt_two_pow_self (n := n + 2); omega) _
    rw [← Nat.pow_mul] at hpow
    have hmul : 10000 * (n + 2) ^ (3 * n + 8) ≤ 2 ^ 14 * 2 ^ ((n + 2) * (3 * n + 8)) :=
      Nat.mul_le_mul h10000 hpow
    rw [← Nat.pow_add] at hmul
    refine le_trans hmul (Nat.pow_le_pow_right (by norm_num) ?_)
    nlinarith
  have hsz : (valBound n).size ≤ 39 * (n + 2) ^ 2 + 1 := by
    rw [Nat.size_le]; exact lt_of_le_of_lt h1 (Nat.pow_lt_pow_right (by norm_num) (by omega))
  unfold logLen
  have h4 : 4 ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ n + 2) 2
  omega

theorem deadline_dp_for_antichain_proved :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n)),
        Antichain P B →
        ∃ (P' : PartialOrder (Fin n)),
          (P' = P ∨ P' = dualOrder P) ∧
          2 * (upperCore P' B).card ≤ (lowerCore P' B).card + (upperCore P' B).card ∧
          HaltsWithin prog
            (inputMem (encodeOrder ⟨true, fun u v => decide (P.lt u v)⟩ ++
              List.ofFn (fun v : Fin n => if v ∈ B then 1 else 0)))
            (c * (n + 1) ^ d * (1 + totalStates P' B))
            (fun m => m 0 = extensionCount P) := by
  refine ⟨fullProg, 50000000, 15, ?_⟩
  intro n P B hB
  let R : Fin n → Fin n → Bool := fun u v => decide (P.lt u v)
  have hR : ∀ u v, R u v = true ↔ P.lt u v := fun u v => by simp [R]
  have h2M := valBound_ge_2M n
  have hhc : Contains fullProg 0 fullStmt := contains_compile_self fullStmt
  rcases hoare_dualizeAndDP (P_prog := fullProg) (base := progShiftInputTo64.len)
    (n := n) (P := P) (R := R) (B := B) hR hB (by rw [progShiftInputTo64_len]; omega) with
    ⟨P', hP'_or, hP'_core, hdp⟩
  refine ⟨P', hP'_or, hP'_core, ?_⟩
  let m0 := inputMem (combinedInput P B)
  rcases hoare_shiftInputTo64 (P_prog := fullProg) (base := 0) (n := n) (m0 := m0)
    (fun k hk1 _ => combinedInput_bit_le1 P B hk1) (by omega) hhc.seq_left m0
    ⟨combinedInput_memB P B, combinedInput_zero P B, fun _ => rfl⟩ with
    ⟨m1, s1, hs1, e1, hm1B, hm1_0, hm1_64⟩
  have hm1_R : ∀ u v : Fin n, m1 (baseR n + u.val * n + v.val) = if R u v then 1 else 0 := by
    intro u v
    have hlt : u.val * n + v.val < n * n + n := by
      have hu : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
      have : (u.val + 1) * n = u.val * n + n := by ring
      have := v.isLt; omega
    have haddr : baseR n + u.val * n + v.val = 64 + (u.val * n + v.val) := by unfold baseR; omega
    rw [haddr, hm1_64 _ hlt]
    have h2 : 2 + (u.val * n + v.val) = 2 + u.val * n + v.val := by omega
    rw [h2]; dsimp [m0]; rw [combinedInput_edge]; simp [R]
  have hm1_B : ∀ v : Fin n, m1 (baseB n + v.val) = if v ∈ B then 1 else 0 := by
    intro v
    have hlt : n * n + v.val < n * n + n := by have := v.isLt; omega
    have haddr : baseB n + v.val = 64 + (n * n + v.val) := by unfold baseB; omega
    rw [haddr, hm1_64 _ hlt]
    have h2 : 2 + (n * n + v.val) = 2 + n * n + v.val := by omega
    rw [h2]; dsimp [m0]; exact combinedInput_antichain P B v
  rcases hdp hhc.seq_right m1 ⟨hm1B, hm1_0, hm1_R, hm1_B⟩ with ⟨m2, s2, hs2, e2, hm2_0⟩
  have e_all : Exec fullProg 0 fullStmt.len (valBound n) m0 m2 (s1 + s2) := e1.seq e2
  have hw := haltsWithin_of_exec (Q := fun m => m 0 = extensionCount P) e_all hm2_0
  rcases hw with ⟨t, hh, hc_cost, hq⟩
  refine ⟨t, hh, le_trans hc_cost ?_, hq⟩
  have hll := logLen_valBound_le' n
  have hstep : s1 + s2 ≤ 26000 * (n + 1) ^ 12 * (1 + totalStates P' B) := by
    have hpoly : 17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600 ≤ 25000 * (n + 1) ^ 12 := by
      have hp5 : (n + 1) ^ 5 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
      have h5 : 17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600 ≤ 25000 * (n + 1) ^ 5 := by
        have h1 : n ≤ n + 1 := by omega
        have h2 : n ^ 2 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left h1 2) (Nat.pow_le_pow_right (by omega) (by omega))
        have h3 : n ^ 3 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left h1 3) (Nat.pow_le_pow_right (by omega) (by omega))
        have h4 : n ^ 4 ≤ (n + 1) ^ 5 := le_trans (Nat.pow_le_pow_left h1 4) (Nat.pow_le_pow_right (by omega) (by omega))
        have h5' : n ^ 5 ≤ (n + 1) ^ 5 := Nat.pow_le_pow_left h1 5
        have h0 : 1 ≤ (n + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
        have h1' : n ≤ (n + 1) ^ 5 := le_trans h1 (by have := Nat.le_self_pow (by omega : 5 ≠ 0) (n + 1); exact this)
        nlinarith
      nlinarith
    have h1 : 8 * (n * n + n) + 4 * n + 70 + (60 * n * n + 120 * n + 100) ≤ 1000 * (n + 1) ^ 12 := by
      have hp : (n + 1) ^ 2 ≤ (n + 1) ^ 12 := Nat.pow_le_pow_right (by omega) (by omega)
      nlinarith
    have h2 : 1 ≤ 1 + totalStates P' B := by omega
    have h3 : 1000 * (n + 1) ^ 12 ≤ 1000 * (n + 1) ^ 12 * (1 + totalStates P' B) :=
      Nat.le_mul_of_pos_right _ h2
    have h4 : (1 + totalStates P' B) * (17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600) ≤
        (1 + totalStates P' B) * (25000 * (n + 1) ^ 12) := Nat.mul_le_mul_left _ hpoly
    nlinarith [hs1, hs2]
  have hcost_mul : 8 * logLen (valBound n) ≤ 1500 * (n + 1) ^ 2 := by
    have : (n + 2) ^ 2 ≤ 4 * (n + 1) ^ 2 := by nlinarith
    nlinarith
  have hfinal : (s1 + s2) * (8 * logLen (valBound n)) ≤ 50000000 * (n + 1) ^ 15 * (1 + totalStates P' B) := by
    have h1 := Nat.mul_le_mul hstep hcost_mul
    have h2 : (n + 1) ^ 12 * (n + 1) ^ 2 ≤ (n + 1) ^ 15 := by
      rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
    calc (s1 + s2) * (8 * logLen (valBound n))
        ≤ (26000 * (n + 1) ^ 12 * (1 + totalStates P' B)) * (1500 * (n + 1) ^ 2) := h1
      _ = 39000000 * ((n + 1) ^ 12 * (n + 1) ^ 2) * (1 + totalStates P' B) := by ring
      _ ≤ 50000000 * (n + 1) ^ 15 * (1 + totalStates P' B) := by
          exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (by norm_num) h2)
  exact hfinal

end DeadlineDPGivenAntichain



open CountingLinExt33.Main MinrankTW CountingLinExt33 in
open scoped Classical in
theorem solution :
    ∃ (prog : List Instr) (c d : ℕ),
      ∀ (n : ℕ) (P : PartialOrder (Fin n)) (B : Finset (Fin n)),
        Antichain P B →
        ∃ (P' : PartialOrder (Fin n)),
          (P' = P ∨ P' = dualOrder P) ∧
          2 * (upperCore P' B).card ≤ (lowerCore P' B).card + (upperCore P' B).card ∧
          HaltsWithin prog
            (inputMem (encodeOrder ⟨true, fun u v => decide (P.lt u v)⟩ ++
              List.ofFn (fun v : Fin n => if v ∈ B then 1 else 0)))
            (c * (n + 1) ^ d * (1 + totalStates P' B))
            (fun m => m 0 = extensionCount P) :=
  DeadlineDPGivenAntichain.deadline_dp_for_antichain_proved
