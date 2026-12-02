-- Prove2me | Definitions.hex_51.hex_46.Def_CountingLinExt33_OddBankDP
-- name    : CountingLinExt33_OddBankDP
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T14:37:33.684069+00:00
-- url     : https://prove2.me/theorems/51467793-63ad-509e-8393-909925fe5265
-- title:
--   Two-stage odd/even bank relocated deadline DP runner
-- statement:
--   Proves `haltsWithin_postInnerProg` and `haltsWithin_twoStage`, executing an antichain-finding subroutine in the even bank and the weighted deadline DP in the odd bank.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_d0.hex_28.Def_CountingLinExt33_OrderPrep
import Definitions.hex_a5.hex_92.Def_CountingLinExt33_DualizeAndDP

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Shared Odd-Bank Deadline DP Runner (`OddBankDP`)

Provides the two-stage relocated execution pipeline shared by `theorem_1` and `deadline_dp_time`:
1. `postInnerProg`: standalone RAM program (`progLoadOrderAndClose ; progCopyTmpBToBaseB ; progDualizeAndDP ; halt`)
   that runs cleanly inside the odd bank (`off = 21`).
2. `progCopyEvenBToOddTmpB`: transfers `B` from even bank `2 * v + 20` (`v < n`) to odd bank
   `2 * (tmpB n + v) + 21` using only even registers `< 20` and requiring NO global `MemB` bound
   on the even bank (only `m 151 = n`, `m (2 * v + 20) ≤ 1`, and `∀ r, m (2 * r + 21) ≤ valBound n`).
3. `progShiftOddToQuadOdd`: shifts `encodeOrder a` from `2 * k + 65` to `4 * k + 151 = physOff 21 (2 * k + 65)`
   while preserving even bank `2 * r + 20` and `m 0 = 0, m 2 = 20`.
4. `twoStageProg` + `haltsWithin_twoStage`: sandwiches `mid` before `sub1` (even bank) and `sub2` (odd bank)
   so `mid` sits at fixed address `pre.len + 1` independent of `sub1.length` and `sub2.length`.
-/

namespace OddBankDP

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP DeadlineDPRAM OrderPrep DualizeAndDP
open scoped Classical

/-! ## Section 1: `postInnerProg` (runs in odd bank `off = 21`) -/

def postInner : Stmt :=
  .seq progLoadOrderAndClose (.seq progCopyTmpBToBaseB progDualizeAndDP)

def postInnerProg : List Instr :=
  postInner.compile 0 ++ [.halt]

noncomputable def postInnerSteps (n : ℕ) (P' : PartialOrder (Fin n)) (B : Finset (Fin n)) : ℕ :=
  (1 + totalStates P' B) * (17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800)

lemma valBound_ge_10nn (n : ℕ) : 10 * n * n + 20 * n + 500 ≤ valBound n := by
  have h1 : (n + 2) ^ 2 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  have h2 : (n + 2) ^ 2 = n * n + 4 * n + 4 := by ring
  have h3 : (n + 2) ^ 3 ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (n + 2) ^ 3 = n ^ 3 + 6 * n ^ 2 + 12 * n + 8 := by ring
  have h5 : n ^ 2 = n * n := by ring
  unfold valBound
  nlinarith

lemma haltsWithin_postInnerProg {n : ℕ} {P : PartialOrder (Fin n)} (a : OrderInput n)
    (hval : ValidInput P a) {B : Finset (Fin n)} (hB : Antichain P B) {vmem : ℕ → ℕ}
    (hvB : MemB n vmem)
    (hord : ∀ k < 2 + n * n, vmem (2 * k + 65) = inputMem (encodeOrder a) k)
    (hB_enc : ∀ v : Fin n, vmem (tmpB n + v.val) = if v ∈ B then 1 else 0) :
    ∃ P' : PartialOrder (Fin n),
      (P' = P ∨ P' = dualOrder P) ∧
      2 * (upperCore P' B).card ≤ (lowerCore P' B).card + (upperCore P' B).card ∧
      HaltsWithin postInnerProg vmem (postInnerSteps n P' B * (8 * logLen (valBound n)))
        (fun m => m 0 = extensionCount P) := by
  have h2M := valBound_ge_2M n
  let R : Fin n → Fin n → Bool := if a.closed then a.edge else boolClosure a.edge
  have hR : ∀ u v, R u v = true ↔ P.lt u v := by
    intro u v
    unfold ValidInput at hval
    dsimp only [R]
    split_ifs with hcl
    · rw [if_pos hcl] at hval; exact hval u v
    · rw [if_neg hcl] at hval; exact hval u v
  have hc_top : Contains postInnerProg 0 postInner := by
    intro k hk
    unfold postInnerProg
    rw [Nat.zero_add, List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk),
        List.getElem?_eq_getElem (by rw [Stmt.compile_length]; exact hk)]
  rcases hoare_loadOrderAndClose (P_prog := postInnerProg) (base := 0) a hval (m0 := vmem) (by omega)
      hc_top.seq_left vmem ⟨hvB, hord, fun _ => rfl⟩ with
    ⟨m1, t1, ht1, e1, hm1B, hm1N, hm1R, hm1Hi⟩
  have hm1B_enc : ∀ v : Fin n, m1 (tmpB n + v.val) = if v ∈ B then 1 else 0 := fun v => by
    rw [hm1Hi _ (by omega)]; exact hB_enc v
  rcases hoare_copyTmpBToBaseB (P_prog := postInnerProg) (base := 78) (R := R) (B := B) (by omega)
      (by simpa [progLoadOrderAndClose_len] using hc_top.seq_right.seq_left) m1 ⟨hm1B, hm1N, hm1R, hm1B_enc⟩ with
    ⟨m2, t2, ht2, e2, hm2B, hm2N, hm2R, hm2B_enc⟩
  rcases hoare_dualizeAndDP (P_prog := postInnerProg) (base := 108) (n := n) (P := P) (R := R) (B := B)
      hR hB (by omega) with
    ⟨P', hP'_or, hP'_card, hDP⟩
  rcases hDP (by simpa [progLoadOrderAndClose_len, progCopyTmpBToBaseB_len] using hc_top.seq_right.seq_right)
      m2 ⟨hm2B, hm2N, hm2R, hm2B_enc⟩ with
    ⟨m3, t3, ht3, e3, hm3_0⟩
  have e_all : Exec postInnerProg 0 postInner.len (valBound n) vmem m3 (t1 + (t2 + t3)) := by
    have e23 := e2.seq (by convert e3 using 1; simp [progCopyTmpBToBaseB_len])
    have e123 := e1.seq (by convert e23 using 1; simp [progLoadOrderAndClose_len])
    convert e123 using 1
    simp [postInner, Stmt.len, progLoadOrderAndClose_len, progCopyTmpBToBaseB_len]
  have hsteps_le : t1 + (t2 + t3) ≤ postInnerSteps n P' B := by
    unfold postInnerSteps
    have hts : 1 ≤ 1 + totalStates P' B := by omega
    have h1 : 12 * n * n * n + 40 * n * n + 30 * n + 60 + (16 * n + 30) + (60 * n * n + 120 * n + 100) ≤
        20 * n ^ 3 + 100 * n ^ 2 + 200 * n + 200 := by
      have : 12 * n * n * n = 12 * n ^ 3 := by ring
      have : 40 * n * n = 40 * n ^ 2 := by ring
      have : 60 * n * n = 60 * n ^ 2 := by ring
      omega
    have h2 : 20 * n ^ 3 + 100 * n ^ 2 + 200 * n + 200 ≤
        (1 + totalStates P' B) * (20 * n ^ 3 + 100 * n ^ 2 + 200 * n + 200) :=
      Nat.le_mul_of_pos_left _ hts
    have h3 : (1 + totalStates P' B) * (17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600) +
        (1 + totalStates P' B) * (20 * n ^ 3 + 100 * n ^ 2 + 200 * n + 200) =
        (1 + totalStates P' B) * (17 * n ^ 5 + 180 * n ^ 4 + 820 * n ^ 3 + 1600 * n ^ 2 + 1400 * n + 800) := by
      ring
    omega
  have hhalts := haltsWithin_of_exec (Q := fun m => m 0 = extensionCount P) e_all hm3_0
  refine ⟨P', hP'_or, hP'_card, ?_⟩
  rcases hhalts with ⟨t, hh, hc, hq⟩
  exact ⟨t, hh, le_trans hc (Nat.mul_le_mul_right _ hsteps_le), hq⟩

/-! ## Section 2: `progCopyEvenBToOddTmpB` (even bank `B` → odd bank `tmpB`) -/

/-- Transfers `B` indicator from even bank `2 * v + 20` (`v < n`) to odd bank
    `2 * (tmpB n + v) + 21`, using only even registers `6, 8, 10, 12, 14, 16, 18`
    and setting `m 0 = 0, m 2 = 21` for `BankMatchOff 21`. -/
def progCopyEvenBToOddTmpB : Stmt :=
  .seqs [
    .const 8 0,
    .const 10 1,
    .const 14 151,
    .load 6 14,
    .const 16 0,
    .add 12 6 8,
    .whileNz 8 12 (.seq (.add 16 16 6) (.sub 12 12 10)),
    .add 14 16 16,
    .add 16 14 14,
    .add 16 16 14,
    .add 14 6 6,
    .add 18 14 14,
    .add 14 14 18,
    .add 14 14 14,
    .add 16 16 14,
    .const 14 221,
    .add 16 16 14,
    .const 14 20,
    .add 12 6 8,
    .whileNz 8 12 (.seqs [
      .load 18 14,
      .store 16 18,
      .add 14 14 10,
      .add 14 14 10,
      .add 16 16 10,
      .add 16 16 10,
      .sub 12 12 10
    ]),
    .const 0 0,
    .const 2 21
  ]

lemma progCopyEvenBToOddTmpB_len : progCopyEvenBToOddTmpB.len = 33 := by decide

set_option maxHeartbeats 2000000 in
theorem hoare_copyEvenBToOddTmpB {P_prog : List Instr} {base n : ℕ} {B : Finset (Fin n)} {m0 : ℕ → ℕ}
    (hbl : base + 40 ≤ valBound n) :
    Hoare P_prog base (valBound n) progCopyEvenBToOddTmpB
      (fun m => m 151 = n ∧
        (∀ v : Fin n, m (2 * v.val + 20) = if v ∈ B then 1 else 0) ∧
        (∀ r, m (2 * r + 21) ≤ valBound n) ∧
        (∀ a, m a = m0 a))
      (fun m => m 0 = 0 ∧ m 2 = 21 ∧
        (∀ r, m (2 * r + 21) ≤ valBound n) ∧
        (∀ v : Fin n, m (2 * (tmpB n + v.val) + 21) = if v ∈ B then 1 else 0) ∧
        (∀ a, 21 ≤ a → a % 2 = 1 → (∀ v : Fin n, a ≠ 2 * (tmpB n + v.val) + 21) → m a = m0 a))
      (16 * n + 30) := by
  have h2M := valBound_ge_2M n
  have h10nn := valBound_ge_10nn n
  have hn_vb : n ≤ valBound n := by nlinarith
  have hnn_vb : n * n ≤ valBound n := by nlinarith
  intro hc m ⟨hm151, hB_enc, hOddB, hm0⟩
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 8 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 10 1
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 14 151
  have hm3_151 : m3 151 = n := by
    dsimp only [m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm151]
  have e4 := Exec.load (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by simp [m3]; omega) (by rw [show m3 14 = 151 by simp [m3], hm3_151]; omega)
  rw [show m3 14 = 151 by simp [m3], hm3_151] at e4
  let m4 := Function.update m3 6 n
  have e5 := Exec.const (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega)
  let m5 := Function.update m4 16 0
  have hm5_6 : m5 6 = n := by dsimp only [m5]; rw [Function.update_of_ne (by omega)]; simp [m4]
  have hm5_8 : m5 8 = 0 := by
    dsimp only [m5, m4, m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
  have hm5_10 : m5 10 = 1 := by
    dsimp only [m5, m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; simp [m2]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5)
    hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm5_6]; omega) (by rw [hm5_8]; omega)
  rw [hm5_6, hm5_8, add_zero] at e6
  let m6 := Function.update m5 12 n
  have hm6_ge20 : ∀ a, 20 ≤ a → m6 a = m a := fun a ha => by
    dsimp only [m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]
  let Inv1 (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ n, mx 6 = n ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = n - k ∧ mx 16 = k * n ∧
      (∀ a, 20 ≤ a → mx a = m a)
  have hInv1_0 : Inv1 m6 := ⟨0, Nat.zero_le _,
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_6],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_8],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_10],
    by simp [m6],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega)]; simp [m5],
    hm6_ge20⟩
  have hc_w1 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
  have hw1 := Exec.whileNz_ind (B := valBound n) hc_w1
    (by omega) (by omega) (by simp [Stmt.len]; omega) Inv1 (fun mx => mx 12) 2
    (by
      intro mx ⟨k, hk, h6, h8, h10, h12, h16, hge20⟩ hnz
      have hkn : k < n := by omega
      have hkn1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hkn
      have hkn0 : k * n ≤ n * n := Nat.mul_le_mul_right n hk
      refine ⟨by rw [h12]; omega, ?_⟩
      have b1 := Exec.add (P := P_prog) (B := valBound n) (m := mx) hc_w1.whileNz_body.seq_left
        (by omega) (by omega) (by omega) (by rw [h16]; omega) (by rw [h6]; omega)
      rw [h16, h6, show k * n + n = (k + 1) * n by ring] at b1
      let ma := Function.update mx 16 ((k + 1) * n)
      have b2 := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hc_w1.whileNz_body.seq_right
        (by omega) (by omega) (by omega)
        (by dsimp only [ma]; rw [Function.update_of_ne (by omega), h12]; omega)
        (by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]; omega)
      rw [show ma 12 = n - k by dsimp only [ma]; rw [Function.update_of_ne (by omega), h12],
          show ma 10 = 1 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]] at b2
      let mb := Function.update ma 12 (n - k - 1)
      refine ⟨mb, 2, le_rfl, b1.seq b2,
        by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
        ⟨k + 1, by omega,
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h6],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10],
         by simp [mb]; omega,
         by dsimp only [mb]; rw [Function.update_of_ne (by omega)]; simp [ma],
         fun a ha => by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hge20 a ha⟩,
        by simp [mb]; omega⟩)
    n m6 hInv1_0 (by simp [m6])
  rcases hw1 with ⟨m7, s1, hs1, ew1, ⟨k1, hk1, hm7_6, hm7_8, hm7_10, hm7_12, hm7_16, hm7_ge20⟩, hm7_12z⟩
  have hk1_eq : k1 = n := by omega
  rw [hk1_eq] at hm7_16
  have hc7 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc7.seq_left
    (by omega) (by omega) (by omega) (by rw [hm7_16]; omega) (by rw [hm7_16]; omega)
  rw [hm7_16] at e8
  let m8 := Function.update m7 14 (n * n + n * n)
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc7.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m8]; nlinarith) (by simp [m8]; nlinarith)
  rw [show m8 14 = n * n + n * n by simp [m8]] at e9
  let m9 := Function.update m8 16 (n * n + n * n + (n * n + n * n))
  have hm9_14 : m9 14 = n * n + n * n := by dsimp only [m9]; rw [Function.update_of_ne (by omega)]; simp [m8]
  have e10 := Exec.add (P := P_prog) (B := valBound n) (m := m9) hc7.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m9]; nlinarith) (by rw [hm9_14]; nlinarith)
  rw [show m9 16 = n * n + n * n + (n * n + n * n) by simp [m9], hm9_14] at e10
  let m10 := Function.update m9 16 (n * n + n * n + (n * n + n * n) + (n * n + n * n))
  have hm10_6 : m10 6 = n := by
    dsimp only [m10, m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), hm7_6]
  have e11 := Exec.add (P := P_prog) (B := valBound n) (m := m10) hc7.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm10_6]; omega) (by rw [hm10_6]; omega)
  rw [hm10_6] at e11
  let m11 := Function.update m10 14 (n + n)
  have e12 := Exec.add (P := P_prog) (B := valBound n) (m := m11) hc7.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m11]; omega) (by simp [m11]; omega)
  rw [show m11 14 = n + n by simp [m11]] at e12
  let m12 := Function.update m11 18 (n + n + (n + n))
  have hm12_14 : m12 14 = n + n := by dsimp only [m12]; rw [Function.update_of_ne (by omega)]; simp [m11]
  have e13 := Exec.add (P := P_prog) (B := valBound n) (m := m12) hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm12_14]; omega) (by simp [m12]; omega)
  rw [hm12_14, show m12 18 = n + n + (n + n) by simp [m12]] at e13
  let m13 := Function.update m12 14 (n + n + (n + n + (n + n)))
  have e14 := Exec.add (P := P_prog) (B := valBound n) (m := m13) hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by simp [m13]; omega) (by simp [m13]; omega)
  rw [show m13 14 = n + n + (n + n + (n + n)) by simp [m13]] at e14
  let m14 := Function.update m13 14 (n + n + (n + n + (n + n)) + (n + n + (n + n + (n + n))))
  have hm14_16 : m14 16 = 6 * n * n := by
    dsimp only [m14, m13, m12, m11]
    rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
    simp only [m10, Function.update_self]; ring
  have hm14_14 : m14 14 = 12 * n := by simp only [m14, Function.update_self]; ring
  have e15 := Exec.add (P := P_prog) (B := valBound n) (m := m14)
    hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm14_16]; nlinarith) (by rw [hm14_14]; omega)
  rw [hm14_16, hm14_14] at e15
  let m15 := Function.update m14 16 (6 * n * n + 12 * n)
  have e16 := Exec.const (P := P_prog) (B := valBound n) (m := m15)
    hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega)
  let m16 := Function.update m15 14 221
  have hm16_16 : m16 16 = 6 * n * n + 12 * n := by
    dsimp only [m16]; rw [Function.update_of_ne (by omega)]; simp [m15]
  have e17 := Exec.add (P := P_prog) (B := valBound n) (m := m16)
    hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm16_16]; nlinarith) (by simp [m16]; omega)
  rw [hm16_16, show m16 14 = 221 by simp [m16],
      show 6 * n * n + 12 * n + 221 = 2 * tmpB n + 21 by unfold tmpB tmpBase; ring] at e17
  let m17 := Function.update m16 16 (2 * tmpB n + 21)
  have e18 := Exec.const (P := P_prog) (B := valBound n) (m := m17)
    hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega)
  let m18 := Function.update m17 14 20
  have hm18_fr : ∀ a, a ≠ 14 → a ≠ 16 → a ≠ 18 → m18 a = m7 a := fun a h14 h16 h18 => by
    dsimp only [m18, m17, m16, m15, m14, m13, m12, m11, m10, m9, m8]
    rw [Function.update_of_ne h14, Function.update_of_ne h16, Function.update_of_ne h14,
        Function.update_of_ne h16, Function.update_of_ne h14, Function.update_of_ne h14,
        Function.update_of_ne h18, Function.update_of_ne h14, Function.update_of_ne h16,
        Function.update_of_ne h16, Function.update_of_ne h14]
  have e19 := Exec.add (P := P_prog) (B := valBound n) (m := m18)
    hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega)
    (by rw [hm18_fr 6 (by omega) (by omega) (by omega), hm7_6]; omega)
    (by rw [hm18_fr 8 (by omega) (by omega) (by omega), hm7_8]; omega)
  rw [hm18_fr 6 (by omega) (by omega) (by omega), hm7_6,
      hm18_fr 8 (by omega) (by omega) (by omega), hm7_8, add_zero] at e19
  let m19 := Function.update m18 12 n
  have hm19_ge20 : ∀ a, 20 ≤ a → m19 a = m a := fun a ha => by
    dsimp only [m19]; rw [Function.update_of_ne (by omega), hm18_fr a (by omega) (by omega) (by omega), hm7_ge20 a ha]
  let Inv2 (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ n, mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = n - k ∧
      mx 14 = 2 * k + 20 ∧ mx 16 = 2 * (tmpB n + k) + 21 ∧
      (∀ v : Fin n, mx (2 * v.val + 20) = if v ∈ B then 1 else 0) ∧
      (∀ r, mx (2 * r + 21) ≤ valBound n) ∧
      (∀ v : Fin n, v.val < k → mx (2 * (tmpB n + v.val) + 21) = if v ∈ B then 1 else 0) ∧
      (∀ a, 21 ≤ a → a % 2 = 1 → (∀ v : Fin n, a ≠ 2 * (tmpB n + v.val) + 21) → mx a = m0 a)
  have hInv2_0 : Inv2 m19 := ⟨0, Nat.zero_le _,
    by dsimp only [m19]; rw [Function.update_of_ne (by omega), hm18_fr 8 (by omega) (by omega) (by omega), hm7_8],
    by dsimp only [m19]; rw [Function.update_of_ne (by omega), hm18_fr 10 (by omega) (by omega) (by omega), hm7_10],
    by simp [m19],
    by dsimp only [m19]; rw [Function.update_of_ne (by omega)]; simp [m18],
    by dsimp only [m19, m18]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m17],
    fun v => by rw [hm19_ge20 _ (by omega)]; exact hB_enc v,
    fun r => by rw [hm19_ge20 _ (by omega)]; exact hOddB r,
    fun _ hv => by omega,
    fun a ha _ _ => by rw [hm19_ge20 a (by omega), hm0 a]⟩
  have hc19 := hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have hc_w2 := hc19.seq_left
  have hw2 := Exec.whileNz_ind (B := valBound n) hc_w2
    (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) Inv2 (fun mx => mx 12) 7
    (by
      intro mx ⟨k, hk, h8, h10, h12, h14, h16, hBv, hOd, hDone, hFr⟩ hnz
      have hkn : k < n := by omega
      have hsrc_vb : 2 * k + 20 ≤ valBound n := by omega
      have hdst_vb : 2 * (tmpB n + k) + 23 ≤ valBound n := by unfold tmpB tmpBase; nlinarith
      let kv : Fin n := ⟨k, hkn⟩
      let bit := if kv ∈ B then 1 else 0
      have hbit_le : bit ≤ 1 := by dsimp only [bit]; split_ifs <;> omega
      have hmx_src : mx (2 * k + 20) = bit := hBv kv
      refine ⟨by rw [h12]; omega, ?_⟩
      have hb := hc_w2.whileNz_body
      have b1 := Exec.load (P := P_prog) (B := valBound n) (m := mx) hb.seq_left
        (by omega) (by omega) (by rw [h14]; omega) (by rw [h14, hmx_src]; omega)
      rw [h14, hmx_src] at b1
      let ma := Function.update mx 18 bit
      have hma_16 : ma 16 = 2 * (tmpB n + k) + 21 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h16]
      have b2 := Exec.store (P := P_prog) (B := valBound n) (m := ma) hb.seq_right.seq_left
        (by omega) (by omega) (by rw [hma_16]; omega) (by simp [ma]; omega)
      rw [hma_16, show ma 18 = bit by simp [ma]] at b2
      let mb := Function.update ma (2 * (tmpB n + k) + 21) bit
      have hmb_14 : mb 14 = 2 * k + 20 := by
        dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h14]
      have hmb_10 : mb 10 = 1 := by
        dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10]
      have b3 := Exec.add (P := P_prog) (B := valBound n) (m := mb) hb.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hmb_14]; omega) (by rw [hmb_10]; omega)
      rw [hmb_14, hmb_10] at b3
      let mc := Function.update mb 14 (2 * k + 20 + 1)
      have hmc_10 : mc 10 = 1 := by dsimp only [mc]; rw [Function.update_of_ne (by omega), hmb_10]
      have b4 := Exec.add (P := P_prog) (B := valBound n) (m := mc) hb.seq_right.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by simp [mc]; omega) (by rw [hmc_10]; omega)
      rw [show mc 14 = 2 * k + 20 + 1 by simp [mc], hmc_10] at b4
      let md := Function.update mc 14 (2 * k + 20 + 1 + 1)
      have hmd_16 : md 16 = 2 * (tmpB n + k) + 21 := by
        dsimp only [md, mc, mb, ma]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), h16]
      have hmd_10 : md 10 = 1 := by dsimp only [md]; rw [Function.update_of_ne (by omega), hmc_10]
      have b5 := Exec.add (P := P_prog) (B := valBound n) (m := md) hb.seq_right.seq_right.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hmd_16]; omega) (by rw [hmd_10]; omega)
      rw [hmd_16, hmd_10] at b5
      let me := Function.update md 16 (2 * (tmpB n + k) + 21 + 1)
      have hme_10 : me 10 = 1 := by dsimp only [me]; rw [Function.update_of_ne (by omega), hmd_10]
      have b6 := Exec.add (P := P_prog) (B := valBound n) (m := me) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
        (by omega) (by omega) (by omega) (by simp [me]; omega) (by rw [hme_10]; omega)
      rw [show me 16 = 2 * (tmpB n + k) + 21 + 1 by simp [me], hme_10] at b6
      let mf := Function.update me 16 (2 * (tmpB n + k) + 21 + 1 + 1)
      have hmf_12 : mf 12 = n - k := by
        dsimp only [mf, me, md, mc, mb, ma]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), h12]
      have hmf_10 : mf 10 = 1 := by dsimp only [mf]; rw [Function.update_of_ne (by omega), hme_10]
      have b7 := Exec.sub (P := P_prog) (B := valBound n) (m := mf) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hmf_12]; omega) (by rw [hmf_10]; omega)
      rw [hmf_12, hmf_10] at b7
      let mg := Function.update mf 12 (n - k - 1)
      have hmg_ag : ∀ a, a ≠ 12 → a ≠ 14 → a ≠ 16 → a ≠ 18 → a ≠ 2 * (tmpB n + k) + 21 → mg a = mx a := by
        intro a h12a h14a h16a h18a hda
        dsimp only [mg, mf, me, md, mc, mb, ma]
        rw [Function.update_of_ne h12a, Function.update_of_ne h16a, Function.update_of_ne h16a,
            Function.update_of_ne h14a, Function.update_of_ne h14a, Function.update_of_ne hda,
            Function.update_of_ne h18a]
      refine ⟨mg, 7, le_rfl,
        by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq b7))))),
        by rw [hmg_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8],
        ⟨k + 1, by omega,
         by rw [hmg_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8],
         by rw [hmg_ag 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10],
         by simp [mg]; omega,
         by dsimp only [mg, mf, me]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [md]; omega,
         by dsimp only [mg]; rw [Function.update_of_ne (by omega)]; simp [mf]; omega,
         fun v => by rw [hmg_ag (2 * v.val + 20) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hBv v,
         fun r => by
          by_cases hr : 2 * r + 21 = 2 * (tmpB n + k) + 21
          · rw [hr]
            dsimp only [mg, mf, me, md, mc]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
            simp [mb]; omega
          · rw [hmg_ag (2 * r + 21) (by omega) (by omega) (by omega) (by omega) hr]; exact hOd r,
         fun v hv => by
          by_cases hvk : v.val = k
          · have hveq : v = kv := Fin.ext hvk
            subst hveq
            dsimp only [mg, mf, me, md, mc]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
            simp [mb, bit, kv]
          · rw [hmg_ag (2 * (tmpB n + v.val) + 21) (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hDone v (by omega),
         fun a ha hodd hne => by
          rw [hmg_ag a (by omega) (by omega) (by omega) (by omega) (hne kv)]
          exact hFr a ha hodd hne⟩,
        by simp [mg]; omega⟩)
    n m19 hInv2_0 (by simp [m19])
  rcases hw2 with ⟨m20, s2, hs2, ew2, ⟨k2, hk2, _, _, hm20_12, _, _, _, hm20_Od, hm20_Done, hm20_Fr⟩, hm20_12z⟩
  have hk2_eq : k2 = n := by omega
  rw [hk2_eq] at hm20_Done
  -- 5. .const 0 0; .const 2 21
  have e21 := Exec.const (P := P_prog) (B := valBound n) (m := m20) hc19.seq_right.seq_left (by omega) (by omega)
  let m21 := Function.update m20 0 0
  have e22 := Exec.const (P := P_prog) (B := valBound n) (m := m21) hc19.seq_right.seq_right (by omega) (by omega)
  let m22 := Function.update m21 2 21
  let totSteps := 1 + (1 + (1 + (1 + (1 + (1 + (s1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (s2 + (1 + 1))))))))))))))))))))
  have e_all : Exec P_prog base progCopyEvenBToOddTmpB.len (valBound n) m m22 totSteps := by
    have e_tail := e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq (e17.seq (e18.seq (e19.seq (ew2.seq (e21.seq e22)))))))))))))
    convert e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (ew1.seq e_tail)))))) using 1
    simp [progCopyEvenBToOddTmpB, Stmt.seqs, Stmt.len]
  have htot_le : totSteps ≤ 16 * n + 30 := by
    dsimp only [totSteps]; linarith [hs1, hs2]
  refine ⟨m22, totSteps, htot_le, e_all,
    by dsimp only [m22]; rw [Function.update_of_ne (by omega)]; simp [m21],
    by simp [m22],
    fun r => by dsimp only [m22, m21]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hm20_Od r,
    fun v => by dsimp only [m22, m21]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hm20_Done v v.isLt,
    fun a ha hodd hne => by dsimp only [m22, m21]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; exact hm20_Fr a ha hodd hne⟩

/-! ## Section 3: `progShiftOddToQuadOdd` (`2 * k + 65` → `4 * k + 151`) -/

/-- Copies `encodeOrder a` from `2 * k + 65` (`k < 2 + n * n`) downwards into
    `4 * k + 151 = physOff 21 (2 * k + 65)` using only registers `6, 8, 10, 12, 14, 16, 18`.
    Preserves `m 0`, `m 2`, all even addresses `≥ 20`, and `MemB n`. -/
def progShiftOddToQuadOdd : Stmt :=
  .seqs [
    .const 8 0,
    .const 10 1,
    .const 14 65,
    .load 6 14,
    .const 16 0,
    .add 12 6 8,
    .whileNz 8 12 (.seq (.add 16 16 6) (.sub 12 12 10)),
    .add 12 16 10,
    .add 12 12 10,
    .add 14 16 16,
    .const 18 67,
    .add 14 14 18,
    .add 18 16 16,
    .add 16 18 18,
    .const 18 155,
    .add 16 16 18,
    .whileNz 8 12 (.seqs [
      .load 18 14,
      .store 16 18,
      .sub 14 14 10,
      .sub 14 14 10,
      .sub 16 16 10,
      .sub 16 16 10,
      .sub 16 16 10,
      .sub 16 16 10,
      .sub 12 12 10
    ])
  ]

lemma progShiftOddToQuadOdd_len : progShiftOddToQuadOdd.len = 30 := by decide

set_option maxHeartbeats 2000000 in
theorem hoare_shiftOddToQuadOdd {P_prog : List Instr} {base n : ℕ} (a : OrderInput n) {m0 : ℕ → ℕ}
    (hbl : base + 40 ≤ valBound n) :
    Hoare P_prog base (valBound n) progShiftOddToQuadOdd
      (fun m => MemB n m ∧
        (∀ k < 2 + n * n, m (2 * k + 65) = inputMem (encodeOrder a) k) ∧
        (∀ addr, m addr = m0 addr))
      (fun m => MemB n m ∧
        (∀ k < 2 + n * n, m (4 * k + 151) = inputMem (encodeOrder a) k) ∧
        (∀ addr, (addr = 0 ∨ addr = 2 ∨ (20 ≤ addr ∧ addr % 2 = 0)) → m addr = m0 addr))
      (12 * n * n + 4 * n + 50) := by
  have h2M := valBound_ge_2M n
  have h10nn := valBound_ge_10nn n
  have hn_vb : n ≤ valBound n := by nlinarith
  have hnn_vb : n * n ≤ valBound n := by nlinarith
  intro hc m ⟨hmB, hOdd, hm0⟩
  have hm65 : m 65 = n := by
    have := hOdd 0 (by omega); simp only [Nat.mul_zero, Nat.zero_add, encodeOrder_getD_zero] at this; exact this
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m 8 0
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 10 1
  have e3 := Exec.const (P := P_prog) (B := valBound n) (m := m2) hc.seq_right.seq_right.seq_left (by omega) (by omega)
  let m3 := Function.update m2 14 65
  have hm3_65 : m3 65 = n := by
    dsimp only [m3, m2, m1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm65]
  have e4 := Exec.load (P := P_prog) (B := valBound n) (m := m3) hc.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by simp [m3]; omega) (by rw [show m3 14 = 65 by simp [m3], hm3_65]; omega)
  rw [show m3 14 = 65 by simp [m3], hm3_65] at e4
  let m4 := Function.update m3 6 n
  have e5 := Exec.const (P := P_prog) (B := valBound n) (m := m4) hc.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m5 := Function.update m4 16 0
  have hm5_6 : m5 6 = n := by dsimp only [m5]; rw [Function.update_of_ne (by omega)]; simp [m4]
  have hm5_8 : m5 8 = 0 := by
    dsimp only [m5, m4, m3, m2]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m1]
  have hm5_10 : m5 10 = 1 := by
    dsimp only [m5, m4, m3]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
      Function.update_of_ne (by omega)]; simp [m2]
  have e6 := Exec.add (P := P_prog) (B := valBound n) (m := m5)
    hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
    (by omega) (by omega) (by omega) (by rw [hm5_6]; omega) (by rw [hm5_8]; omega)
  rw [hm5_6, hm5_8, add_zero] at e6
  let m6 := Function.update m5 12 n
  have hm6B : MemB n m6 := memB_update (memB_update (memB_update (memB_update (memB_update (memB_update hmB
    (by omega)) (by omega)) (by omega)) hn_vb) (by omega)) hn_vb
  have hm6_fr : ∀ addr, addr ≠ 6 → addr ≠ 8 → addr ≠ 10 → addr ≠ 12 → addr ≠ 14 → addr ≠ 16 → m6 addr = m addr := by
    intro addr h6 h8 h10 h12 h14 h16
    dsimp only [m6, m5, m4, m3, m2, m1]
    rw [Function.update_of_ne h12, Function.update_of_ne h16, Function.update_of_ne h6,
        Function.update_of_ne h14, Function.update_of_ne h10, Function.update_of_ne h8]
  let Inv1 (mx : ℕ → ℕ) : Prop :=
    ∃ k ≤ n, MemB n mx ∧ mx 6 = n ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = n - k ∧ mx 16 = k * n ∧
      (∀ addr, addr ≠ 6 → addr ≠ 8 → addr ≠ 10 → addr ≠ 12 → addr ≠ 14 → addr ≠ 16 → mx addr = m addr)
  have hInv1_0 : Inv1 m6 := ⟨0, Nat.zero_le _, hm6B,
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_6],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_8],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega), hm5_10],
    by simp [m6],
    by dsimp only [m6]; rw [Function.update_of_ne (by omega)]; simp [m5],
    hm6_fr⟩
  have hc_w1 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left
  have hw1 := Exec.whileNz_ind (B := valBound n) hc_w1
    (by omega) (by omega) (by simp [Stmt.len]; omega) Inv1 (fun mx => mx 12) 2
    (by
      intro mx ⟨k, hk, hB', h6, h8, h10, h12, h16, hFr⟩ hnz
      have hkn : k < n := by omega
      have hkn1 : (k + 1) * n ≤ n * n := Nat.mul_le_mul_right n hkn
      refine ⟨hB' 12, ?_⟩
      have b1 := Exec.add (P := P_prog) (B := valBound n) (m := mx) hc_w1.whileNz_body.seq_left
        (by omega) (by omega) (by omega) (hB' _) (hB' _)
      rw [h16, h6, show k * n + n = (k + 1) * n by ring] at b1
      let ma := Function.update mx 16 ((k + 1) * n)
      have hmaB : MemB n ma := memB_update hB' (by omega)
      have b2 := Exec.sub (P := P_prog) (B := valBound n) (m := ma) hc_w1.whileNz_body.seq_right
        (by omega) (by omega) (by omega) (hmaB _) (hmaB _)
      rw [show ma 12 = n - k by dsimp only [ma]; rw [Function.update_of_ne (by omega), h12],
          show ma 10 = 1 by dsimp only [ma]; rw [Function.update_of_ne (by omega), h10]] at b2
      let mb := Function.update ma 12 (n - k - 1)
      refine ⟨mb, 2, le_rfl, b1.seq b2,
        by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
        ⟨k + 1, by omega, memB_update hmaB (by omega),
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h6],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h8],
         by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10],
         by simp [mb]; omega,
         by dsimp only [mb]; rw [Function.update_of_ne (by omega)]; simp [ma],
         fun addr h6a h8a h10a h12a h14a h16a => by
           dsimp only [mb, ma]; rw [Function.update_of_ne h12a, Function.update_of_ne h16a]; exact hFr addr h6a h8a h10a h12a h14a h16a⟩,
        by simp [mb]; omega⟩)
    n m6 hInv1_0 (by simp [m6])
  rcases hw1 with ⟨m7, s1, hs1, ew1, ⟨k1, hk1, hm7B, hm7_6, hm7_8, hm7_10, hm7_12, hm7_16, hm7_fr⟩, hm7_12z⟩
  have hk1_eq : k1 = n := by omega
  rw [hk1_eq] at hm7_16
  -- Set 12 = n*n + 2, 14 = 2*(n*n + 1) + 65 = 2*n*n + 67, 16 = 4*(n*n + 1) + 151 = 4*n*n + 155
  have hc7 := hc.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have e8 := Exec.add (P := P_prog) (B := valBound n) (m := m7) hc7.seq_left (by omega) (by omega) (by omega) (hm7B _) (hm7B _)
  rw [hm7_16, hm7_10] at e8
  let m8 := Function.update m7 12 (n * n + 1)
  have hm8B : MemB n m8 := memB_update hm7B (by nlinarith)
  have hm8_10 : m8 10 = 1 := by dsimp only [m8]; rw [Function.update_of_ne (by omega), hm7_10]
  have e9 := Exec.add (P := P_prog) (B := valBound n) (m := m8) hc7.seq_right.seq_left (by omega) (by omega) (by omega) (hm8B _) (hm8B _)
  rw [show m8 12 = n * n + 1 by simp [m8], hm8_10] at e9
  let m9 := Function.update m8 12 (n * n + 1 + 1)
  have hm9B : MemB n m9 := memB_update hm8B (by nlinarith)
  have hm9_16 : m9 16 = n * n := by dsimp only [m9, m8]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm7_16]
  have e10 := Exec.add (P := P_prog) (B := valBound n) (m := m9) hc7.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm9B _) (hm9B _)
  rw [hm9_16] at e10
  let m10 := Function.update m9 14 (n * n + n * n)
  have hm10B : MemB n m10 := memB_update hm9B (by nlinarith)
  have e11 := Exec.const (P := P_prog) (B := valBound n) (m := m10) hc7.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m11 := Function.update m10 18 67
  have hm11B : MemB n m11 := memB_update hm10B (by omega)
  have e12 := Exec.add (P := P_prog) (B := valBound n) (m := m11) hc7.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm11B _) (hm11B _)
  rw [show m11 14 = n * n + n * n by dsimp only [m11]; rw [Function.update_of_ne (by omega)]; simp [m10],
      show m11 18 = 67 by simp [m11]] at e12
  let m12 := Function.update m11 14 (n * n + n * n + 67)
  have hm12B : MemB n m12 := memB_update hm11B (by nlinarith)
  have hm12_16 : m12 16 = n * n := by
    dsimp only [m12, m11, m10]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm9_16]
  have e13 := Exec.add (P := P_prog) (B := valBound n) (m := m12) hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm12B _) (hm12B _)
  rw [hm12_16] at e13
  let m13 := Function.update m12 18 (n * n + n * n)
  have hm13B : MemB n m13 := memB_update hm12B (by nlinarith)
  have e14 := Exec.add (P := P_prog) (B := valBound n) (m := m13) hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm13B _) (hm13B _)
  rw [show m13 18 = n * n + n * n by simp [m13]] at e14
  let m14 := Function.update m13 16 (n * n + n * n + (n * n + n * n))
  have hm14B : MemB n m14 := memB_update hm13B (by nlinarith)
  have e15 := Exec.const (P := P_prog) (B := valBound n) (m := m14) hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega)
  let m15 := Function.update m14 18 155
  have hm15B : MemB n m15 := memB_update hm14B (by omega)
  have e16 := Exec.add (P := P_prog) (B := valBound n) (m := m15) hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hm15B _) (hm15B _)
  rw [show m15 16 = n * n + n * n + (n * n + n * n) by dsimp only [m15]; rw [Function.update_of_ne (by omega)]; simp [m14],
      show m15 18 = 155 by simp [m15]] at e16
  let m16 := Function.update m15 16 (n * n + n * n + (n * n + n * n) + 155)
  have hm16B : MemB n m16 := memB_update hm15B (by nlinarith)
  have hm16_fr : ∀ addr, addr ≠ 6 → addr ≠ 8 → addr ≠ 10 → addr ≠ 12 → addr ≠ 14 → addr ≠ 16 → addr ≠ 18 → m16 addr = m addr := by
    intro addr h6 h8 h10 h12 h14 h16 h18
    dsimp only [m16, m15, m14, m13, m12, m11, m10, m9, m8]
    rw [Function.update_of_ne h16, Function.update_of_ne h18, Function.update_of_ne h16,
        Function.update_of_ne h18, Function.update_of_ne h14, Function.update_of_ne h18,
        Function.update_of_ne h14, Function.update_of_ne h12, Function.update_of_ne h12]
    exact hm7_fr addr h6 h8 h10 h12 h14 h16
  let Inv2 (mx : ℕ → ℕ) : Prop :=
    ∃ rem ≤ 2 + n * n, MemB n mx ∧ mx 8 = 0 ∧ mx 10 = 1 ∧ mx 12 = rem ∧
      (0 < rem → mx 14 = 2 * (rem - 1) + 65 ∧ mx 16 = 4 * (rem - 1) + 151) ∧
      (∀ k < rem, mx (2 * k + 65) = inputMem (encodeOrder a) k) ∧
      (∀ k, rem ≤ k → k < 2 + n * n → mx (4 * k + 151) = inputMem (encodeOrder a) k) ∧
      (∀ addr, (addr = 0 ∨ addr = 2 ∨ (20 ≤ addr ∧ addr % 2 = 0)) → mx addr = m0 addr)
  have hInv2_0 : Inv2 m16 := ⟨2 + n * n, le_rfl, hm16B,
    by dsimp only [m16, m15, m14, m13, m12, m11, m10, m9, m8]
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm7_8],
    by dsimp only [m16, m15, m14, m13, m12, m11, m10, m9, m8]
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), hm7_10],
    by dsimp only [m16, m15, m14, m13, m12, m11, m10]
       rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
           Function.update_of_ne (by omega)]; simp [m9]; omega,
    fun _ => ⟨by dsimp only [m16, m15, m14, m13]
                 rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                     Function.update_of_ne (by omega), Function.update_of_ne (by omega)]; simp [m12]; omega,
              by simp [m16]; omega⟩,
    fun k hk => by rw [hm16_fr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hOdd k hk,
    fun _ h1 h2 => by omega,
    fun addr haddr => by
      have hne : addr ≠ 6 ∧ addr ≠ 8 ∧ addr ≠ 10 ∧ addr ≠ 12 ∧ addr ≠ 14 ∧ addr ≠ 16 ∧ addr ≠ 18 := by
        rcases haddr with rfl | rfl | ⟨h1, _⟩ <;> omega
      rw [hm16_fr addr hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2.1 hne.2.2.2.2.2.1 hne.2.2.2.2.2.2, hm0 addr]⟩
  have hc_w2 := hc7.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right
  have hw2 := Exec.whileNz_ind (B := valBound n) hc_w2
    (by omega) (by omega) (by simp [Stmt.seqs, Stmt.len]; omega) Inv2 (fun mx => mx 12) 9
    (by
      intro mx ⟨rem, hrem, hB', h8, h10, h12, hPtr, hSrc, hDst, hEv⟩ hnz
      have hpos : 0 < rem := by omega
      let k := rem - 1
      have hk_lt : k < 2 + n * n := by omega
      have h4k_vb : 4 * k + 151 ≤ valBound n := by nlinarith
      have h2k_vb : 2 * k + 65 ≤ valBound n := by omega
      have h14 : mx 14 = 2 * k + 65 := (hPtr hpos).1
      have h16 : mx 16 = 4 * k + 151 := (hPtr hpos).2
      have hmx_src : mx (2 * k + 65) = inputMem (encodeOrder a) k := hSrc k (by omega)
      refine ⟨hB' 12, ?_⟩
      have hb := hc_w2.whileNz_body
      have b1 := Exec.load (P := P_prog) (B := valBound n) (m := mx) hb.seq_left
        (by omega) (by omega) (by rw [h14]; exact h2k_vb) (hB' _)
      rw [h14, hmx_src] at b1
      let ma := Function.update mx 18 (inputMem (encodeOrder a) k)
      have hmaB : MemB n ma := memB_update hB' (by rw [← hmx_src]; exact hB' _)
      have hma_16 : ma 16 = 4 * k + 151 := by dsimp only [ma]; rw [Function.update_of_ne (by omega), h16]
      have b2 := Exec.store (P := P_prog) (B := valBound n) (m := ma) hb.seq_right.seq_left
        (by omega) (by omega) (by rw [hma_16]; exact h4k_vb) (hmaB _)
      rw [hma_16, show ma 18 = inputMem (encodeOrder a) k by simp [ma]] at b2
      let mb := Function.update ma (4 * k + 151) (inputMem (encodeOrder a) k)
      have hmbB : MemB n mb := memB_update hmaB (by rw [← hmx_src]; exact hB' _)
      have hmb_14 : mb 14 = 2 * k + 65 := by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h14]
      have hmb_10 : mb 10 = 1 := by dsimp only [mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h10]
      have b3 := Exec.sub (P := P_prog) (B := valBound n) (m := mb) hb.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmbB _) (hmbB _)
      rw [hmb_14, hmb_10] at b3
      let mc := Function.update mb 14 (2 * k + 65 - 1)
      have hmcB : MemB n mc := memB_update hmbB (by omega)
      have hmc_10 : mc 10 = 1 := by dsimp only [mc]; rw [Function.update_of_ne (by omega), hmb_10]
      have b4 := Exec.sub (P := P_prog) (B := valBound n) (m := mc) hb.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmcB _) (hmcB _)
      rw [show mc 14 = 2 * k + 65 - 1 by simp [mc], hmc_10] at b4
      let md := Function.update mc 14 (2 * k + 65 - 1 - 1)
      have hmdB : MemB n md := memB_update hmcB (by omega)
      have hmd_16 : md 16 = 4 * k + 151 := by
        dsimp only [md, mc, mb, ma]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega), h16]
      have hmd_10 : md 10 = 1 := by dsimp only [md]; rw [Function.update_of_ne (by omega), hmc_10]
      have b5 := Exec.sub (P := P_prog) (B := valBound n) (m := md) hb.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmdB _) (hmdB _)
      rw [hmd_16, hmd_10] at b5
      let me := Function.update md 16 (4 * k + 151 - 1)
      have hmeB : MemB n me := memB_update hmdB (by omega)
      have hme_10 : me 10 = 1 := by dsimp only [me]; rw [Function.update_of_ne (by omega), hmd_10]
      have b6 := Exec.sub (P := P_prog) (B := valBound n) (m := me) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmeB _) (hmeB _)
      rw [show me 16 = 4 * k + 151 - 1 by simp [me], hme_10] at b6
      let mf := Function.update me 16 (4 * k + 151 - 1 - 1)
      have hmfB : MemB n mf := memB_update hmeB (by omega)
      have hmf_10 : mf 10 = 1 := by dsimp only [mf]; rw [Function.update_of_ne (by omega), hme_10]
      have b7 := Exec.sub (P := P_prog) (B := valBound n) (m := mf) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmfB _) (hmfB _)
      rw [show mf 16 = 4 * k + 151 - 1 - 1 by simp [mf], hmf_10] at b7
      let mg := Function.update mf 16 (4 * k + 151 - 1 - 1 - 1)
      have hmgB : MemB n mg := memB_update hmfB (by omega)
      have hmg_10 : mg 10 = 1 := by dsimp only [mg]; rw [Function.update_of_ne (by omega), hmf_10]
      have b8 := Exec.sub (P := P_prog) (B := valBound n) (m := mg) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_left (by omega) (by omega) (by omega) (hmgB _) (hmgB _)
      rw [show mg 16 = 4 * k + 151 - 1 - 1 - 1 by simp [mg], hmg_10] at b8
      let mh := Function.update mg 16 (4 * k + 151 - 1 - 1 - 1 - 1)
      have hmhB : MemB n mh := memB_update hmgB (by omega)
      have hmh_12 : mh 12 = rem := by
        dsimp only [mh, mg, mf, me, md, mc, mb, ma]
        rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), Function.update_of_ne (by omega),
            Function.update_of_ne (by omega), Function.update_of_ne (by omega), h12]
      have hmh_10 : mh 10 = 1 := by dsimp only [mh]; rw [Function.update_of_ne (by omega), hmg_10]
      have b9 := Exec.sub (P := P_prog) (B := valBound n) (m := mh) hb.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right.seq_right (by omega) (by omega) (by omega) (hmhB _) (hmhB _)
      rw [hmh_12, hmh_10] at b9
      let mi := Function.update mh 12 (rem - 1)
      have hmi_ag : ∀ addr, addr ≠ 12 → addr ≠ 14 → addr ≠ 16 → addr ≠ 18 → addr ≠ 4 * k + 151 → mi addr = mx addr := by
        intro addr h12a h14a h16a h18a hda
        dsimp only [mi, mh, mg, mf, me, md, mc, mb, ma]
        rw [Function.update_of_ne h12a, Function.update_of_ne h16a, Function.update_of_ne h16a,
            Function.update_of_ne h16a, Function.update_of_ne h16a, Function.update_of_ne h14a,
            Function.update_of_ne h14a, Function.update_of_ne hda, Function.update_of_ne h18a]
      refine ⟨mi, 9, le_rfl,
        by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using b1.seq (b2.seq (b3.seq (b4.seq (b5.seq (b6.seq (b7.seq (b8.seq b9))))))),
        by rw [hmi_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8],
        ⟨rem - 1, by omega, memB_update hmhB (by omega),
         by rw [hmi_ag 8 (by omega) (by omega) (by omega) (by omega) (by omega), h8],
         by rw [hmi_ag 10 (by omega) (by omega) (by omega) (by omega) (by omega), h10],
         by simp [mi],
         fun hpos' => ⟨by dsimp only [mi, mh, mg, mf, me]
                          rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                              Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                              Function.update_of_ne (by omega)]; simp [md]; omega,
                       by dsimp only [mi]; rw [Function.update_of_ne (by omega)]; simp [mh]; omega⟩,
         fun j hj => by
          rw [hmi_ag (2 * j + 65) (by omega) (by omega) (by omega) (by omega) (by omega)]
          exact hSrc j (by omega),
         fun j hj1 hj2 => by
          by_cases hjk : j = k
          · subst hjk
            dsimp only [mi, mh, mg, mf, me, md, mc]
            rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                Function.update_of_ne (by omega)]
            simp [mb]
          · rw [hmi_ag (4 * j + 151) (by omega) (by omega) (by omega) (by omega) (by omega)]
            exact hDst j (by omega) hj2,
         fun addr haddr => by
          have hne : addr ≠ 12 ∧ addr ≠ 14 ∧ addr ≠ 16 ∧ addr ≠ 18 ∧ addr ≠ 4 * k + 151 := by
            rcases haddr with rfl | rfl | ⟨h1, h2⟩ <;> omega
          rw [hmi_ag addr hne.1 hne.2.1 hne.2.2.1 hne.2.2.2.1 hne.2.2.2.2]
          exact hEv addr haddr⟩,
        by simp [mi]; omega⟩)
    (2 + n * n) m16 hInv2_0 (by dsimp only [m16, m15, m14, m13, m12, m11, m10]
                                rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                                    Function.update_of_ne (by omega), Function.update_of_ne (by omega),
                                    Function.update_of_ne (by omega)]; simp [m9]; omega)
  rcases hw2 with ⟨m17, s2, hs2, ew2, ⟨rem', _, hm17B, _, _, hm17_12, _, _, hm17_Dst, hm17_Ev⟩, hm17_12z⟩
  have hrem0 : rem' = 0 := by omega
  subst hrem0
  have e_all : Exec P_prog base progShiftOddToQuadOdd.len (valBound n) m m17
      (1 + (1 + (1 + (1 + (1 + (1 + (s1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + (1 + s2)))))))))))))))) := by
    have e_tail := e8.seq (e9.seq (e10.seq (e11.seq (e12.seq (e13.seq (e14.seq (e15.seq (e16.seq ew2))))))))
    convert e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq (ew1.seq e_tail)))))) using 1
    simp [progShiftOddToQuadOdd, Stmt.seqs, Stmt.len]
  refine ⟨m17, _, by clear * - hs1 hs2; nlinarith, e_all, hm17B, fun k hk => hm17_Dst k (Nat.zero_le _) hk, hm17_Ev⟩

/-! ## Section 4: Two-Stage Sandwich Program Combinator (`pre → sub1 (even) → mid → sub2 (odd) → mov 0 21 ; halt`) -/

/-- Sandwiches `mid` at fixed address `pre.len + 1` (independent of `sub1.length` and `sub2.length`),
    running `sub1` in the even bank (`off = 20`), then `mid`, then `sub2` in the odd bank (`off = 21`),
    then copying `m 21` (`sub2`'s register 0) into `m 0` and halting. -/
def twoStageProg (pre mid : Stmt) (sub1 sub2 : List Instr) : List Instr :=
  let midBase := pre.len + 1
  let endBase := midBase + mid.len + 1
  let base1 := endBase + 2
  let base2 := base1 + 4 * sub1.length + 1
  pre.compile 0 ++ [Instr.jz 0 base1] ++
  mid.compile midBase ++ [Instr.jz 0 base2] ++
  [Instr.add 0 21 0, Instr.halt] ++
  RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 midBase] ++
  RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 endBase]

lemma twoStage_contains_pre (pre mid : Stmt) (sub1 sub2 : List Instr) :
    Contains (twoStageProg pre mid sub1 sub2) 0 pre := by
  intro k hk
  unfold twoStageProg
  simp only [Nat.zero_add, List.append_assoc]
  rw [List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk),
      List.getElem?_eq_getElem (by rw [Stmt.compile_length]; exact hk)]

lemma twoStage_contains_mid (pre mid : Stmt) (sub1 sub2 : List Instr) :
    Contains (twoStageProg pre mid sub1 sub2) (pre.len + 1) mid := by
  intro k hk
  unfold twoStageProg
  dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1]).length = pre.len + 1 := by simp [Stmt.compile_length]
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 base1]) ++
      (mid.compile (pre.len + 1) ++ ([Instr.jz 0 base2] ++ [Instr.add 0 21 0, Instr.halt] ++
        RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)])) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left (by rw [Stmt.compile_length]; exact hk),
      List.getElem?_eq_getElem (by rw [Stmt.compile_length]; exact hk)]

lemma twoStage_contains_sub1 (pre mid : Stmt) (sub1 sub2 : List Instr) :
    RAMReloc.ContainsRelocOff 20 (twoStageProg pre mid sub1 sub2) (pre.len + 1 + mid.len + 1 + 2) sub1 := by
  intro k hk
  unfold twoStageProg
  dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
      [Instr.add 0 21 0, Instr.halt]).length = base1 := by
    simp [Stmt.compile_length, base1]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt]) ++
      (RAMReloc.relocProgOff 20 base1 sub1 ++ ([Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)])) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

lemma twoStage_contains_sub2 (pre mid : Stmt) (sub1 sub2 : List Instr) :
    RAMReloc.ContainsRelocOff 21 (twoStageProg pre mid sub1 sub2)
      (pre.len + 1 + mid.len + 1 + 2 + 4 * sub1.length + 1) sub2 := by
  intro k hk
  unfold twoStageProg
  dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
      [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++
      [Instr.jz 0 (pre.len + 1)]).length = base2 := by
    simp [Stmt.compile_length, RAMReloc.relocProgOff_length, base2, base1]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)]) ++
      (RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)]) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1, Nat.add_sub_cancel_left,
      List.getElem?_append_left hk, List.getElem?_eq_getElem hk]

lemma twoStage_jz1 (pre mid : Stmt) (sub1 sub2 : List Instr) :
    (twoStageProg pre mid sub1 sub2)[pre.len]? =
      some (Instr.jz 0 (pre.len + 1 + mid.len + 1 + 2)) := by
  unfold twoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)] =
      pre.compile 0 ++ ([Instr.jz 0 base1] ++ (mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)])) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [Stmt.compile_length]), Stmt.compile_length, Nat.sub_self]; rfl

lemma twoStage_jz2 (pre mid : Stmt) (sub1 sub2 : List Instr) :
    (twoStageProg pre mid sub1 sub2)[pre.len + 1 + mid.len]? =
      some (Instr.jz 0 (pre.len + 1 + mid.len + 1 + 2 + 4 * sub1.length + 1)) := by
  unfold twoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1)).length = pre.len + 1 + mid.len := by
    simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1)) ++
      ([Instr.jz 0 base2] ++ ([Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++
        [Instr.jz 0 (pre.len + 1)] ++ RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)])) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

lemma twoStage_add_end (pre mid : Stmt) (sub1 sub2 : List Instr) :
    (twoStageProg pre mid sub1 sub2)[pre.len + 1 + mid.len + 1]? = some (Instr.add 0 21 0) := by
  unfold twoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2]).length =
      pre.len + 1 + mid.len + 1 := by simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2]) ++
      ([Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)]) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

lemma twoStage_halt (pre mid : Stmt) (sub1 sub2 : List Instr) :
    (twoStageProg pre mid sub1 sub2)[pre.len + 1 + mid.len + 1 + 1]? = some Instr.halt := by
  unfold twoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2]).length =
      pre.len + 1 + mid.len + 1 := by simp [Stmt.compile_length]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2]) ++
      ([Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)]) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]; omega), h1,
      show pre.len + 1 + mid.len + 1 + 1 - (pre.len + 1 + mid.len + 1) = 1 by omega]; rfl

lemma twoStage_jz_back1 (pre mid : Stmt) (sub1 sub2 : List Instr) :
    (twoStageProg pre mid sub1 sub2)[pre.len + 1 + mid.len + 1 + 2 + 4 * sub1.length]? =
      some (Instr.jz 0 (pre.len + 1)) := by
  unfold twoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
      [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1).length =
      base1 + 4 * sub1.length := by
    simp [Stmt.compile_length, RAMReloc.relocProgOff_length, base1]; omega
  rw [show pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
        RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)] =
      (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
        [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1) ++
      ([Instr.jz 0 (pre.len + 1)] ++ (RAMReloc.relocProgOff 21 base2 sub2 ++ [Instr.jz 0 (pre.len + 1 + mid.len + 1)])) by
    simp [List.append_assoc]]
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

lemma twoStage_jz_back2 (pre mid : Stmt) (sub1 sub2 : List Instr) :
    (twoStageProg pre mid sub1 sub2)[pre.len + 1 + mid.len + 1 + 2 + 4 * sub1.length + 1 + 4 * sub2.length]? =
      some (Instr.jz 0 (pre.len + 1 + mid.len + 1)) := by
  unfold twoStageProg; dsimp only
  set base1 := pre.len + 1 + mid.len + 1 + 2
  set base2 := base1 + 4 * sub1.length + 1
  have h1 : (pre.compile 0 ++ [Instr.jz 0 base1] ++ mid.compile (pre.len + 1) ++ [Instr.jz 0 base2] ++
      [Instr.add 0 21 0, Instr.halt] ++ RAMReloc.relocProgOff 20 base1 sub1 ++ [Instr.jz 0 (pre.len + 1)] ++
      RAMReloc.relocProgOff 21 base2 sub2).length =
      base2 + 4 * sub2.length := by
    simp [Stmt.compile_length, RAMReloc.relocProgOff_length, base2, base1]; omega
  rw [List.getElem?_append_right (by rw [h1]), h1, Nat.sub_self]; rfl

theorem haltsWithin_twoStage {pre mid : Stmt} {sub1 sub2 : List Instr}
    {m0 m1 sub1In : ℕ → ℕ} {B tPre tMid sub1Budget sub2Budget ans : ℕ}
    {QSub1 : (ℕ → ℕ) → Prop}
    (ePre : Exec (twoStageProg pre mid sub1 sub2) 0 pre.len B m0 m1 tPre)
    (hbm1 : RAMReloc.BankMatchOff 20 sub1In m1)
    (hSub1 : HaltsWithin sub1 sub1In sub1Budget QSub1)
    (hMid : ∀ m2 sub1Out, RAMReloc.BankMatchOff 20 sub1Out m2 → QSub1 sub1Out →
      (∀ a, RAMReloc.PreservedOff 20 a → m2 a = m1 a) →
      ∃ m3 sub2In tMid', tMid' ≤ tMid ∧
        Exec (twoStageProg pre mid sub1 sub2) (pre.len + 1) mid.len B m2 m3 tMid' ∧
        RAMReloc.BankMatchOff 21 sub2In m3 ∧
        HaltsWithin sub2 sub2In sub2Budget (fun mem => mem 0 = ans)) :
    let midBase := pre.len + 1
    let endBase := midBase + mid.len + 1
    let base1 := endBase + 2
    let base2 := base1 + 4 * sub1.length + 1
    HaltsWithin (twoStageProg pre mid sub1 sub2) m0
      (tPre * (8 * logLen B) +
       (1 + logLen 0 + logLen 0 + logLen base1) +
       RAMReloc.costFactor base1 sub1.length * (sub1Budget + 1) +
       (1 + logLen 0 + logLen 0 + logLen midBase) +
       tMid * (8 * logLen B) +
       (1 + logLen 0 + logLen 0 + logLen base2) +
       RAMReloc.costFactor base2 sub2.length * (sub2Budget + 1) +
       (1 + logLen 0 + logLen 0 + logLen endBase) +
       (1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans))
      (fun m => m 0 = ans) := by
  intro midBase endBase base1 base2
  let P := twoStageProg pre mid sub1 sub2
  rcases RAMReloc.relocProgOff_sim (by omega) (by omega) (twoStage_contains_sub1 pre mid sub1 sub2) hbm1 hSub1 with
    ⟨tSub1, m2, sub1Out, hrun1, hbm2, hQ1, hPres1, hcost1⟩
  rcases hMid m2 sub1Out hbm2 hQ1 hPres1 with ⟨m3, sub2In, tMid', htMid', eMid, hbm3, hSub2⟩
  rcases RAMReloc.relocProgOff_sim (by omega) (by omega) (twoStage_contains_sub2 pre mid sub1 sub2) hbm3 hSub2 with
    ⟨tSub2, m4, sub2Out, hrun2, hbm4, hQ2, _, hcost2⟩
  have hm4_0 : m4 0 = 0 := hbm4.1
  have hm4_21 : m4 21 = ans := by
    have := hbm4.2.2 0; unfold RAMReloc.physOff at this; simpa [hQ2] using this
  -- Step-by-step execution
  have hjz1_s : step P ⟨pre.len, m1⟩ = ⟨base1, m1⟩ := by
    simp [step, P, twoStage_jz1, hbm1.1, base1, endBase, midBase]
  have hjz1_c : stepCost P ⟨pre.len, m1⟩ = 1 + logLen 0 + logLen 0 + logLen base1 := by
    simp [stepCost, P, twoStage_jz1, hbm1.1, base1, endBase, midBase]; omega
  have hjzb1_s : step P ⟨base1 + 4 * sub1.length, m2⟩ = ⟨midBase, m2⟩ := by
    simp [step, P, twoStage_jz_back1, hbm2.1, base1, endBase, midBase]
  have hjzb1_c : stepCost P ⟨base1 + 4 * sub1.length, m2⟩ = 1 + logLen 0 + logLen 0 + logLen midBase := by
    simp [stepCost, P, twoStage_jz_back1, hbm2.1, base1, endBase, midBase]; omega
  have hjz2_s : step P ⟨midBase + mid.len, m3⟩ = ⟨base2, m3⟩ := by
    simp [step, P, twoStage_jz2, hbm3.1, base2, base1, endBase, midBase]
  have hjz2_c : stepCost P ⟨midBase + mid.len, m3⟩ = 1 + logLen 0 + logLen 0 + logLen base2 := by
    simp [stepCost, P, twoStage_jz2, hbm3.1, base2, base1, endBase, midBase]; omega
  have hjzb2_s : step P ⟨base2 + 4 * sub2.length, m4⟩ = ⟨endBase, m4⟩ := by
    simp [step, P, twoStage_jz_back2, hbm4.1, base2, base1, endBase, midBase]
  have hjzb2_c : stepCost P ⟨base2 + 4 * sub2.length, m4⟩ = 1 + logLen 0 + logLen 0 + logLen endBase := by
    simp [stepCost, P, twoStage_jz_back2, hbm4.1, base2, base1, endBase, midBase]; omega
  let m5 := Function.update m4 0 ans
  have hadd_s : step P ⟨endBase, m4⟩ = ⟨endBase + 1, m5⟩ := by
    simp [step, P, twoStage_add_end, hm4_21, hm4_0, m5, endBase, midBase]
  have hadd_c : stepCost P ⟨endBase, m4⟩ = 1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans := by
    simp [stepCost, P, twoStage_add_end, hm4_21, hm4_0, endBase, midBase]
  -- Chain runs
  have r1 : run P ⟨0, m0⟩ tPre = ⟨pre.len, m1⟩ := by simpa using ePre.1
  have r2 : run P ⟨0, m0⟩ (tPre + 1) = ⟨base1, m1⟩ := by rw [run_add, r1]; simp [run, hjz1_s]
  have r3 : run P ⟨0, m0⟩ (tPre + 1 + tSub1) = ⟨base1 + 4 * sub1.length, m2⟩ := by rw [run_add, r2]; exact hrun1
  have r4 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1) = ⟨midBase, m2⟩ := by rw [run_add, r3]; simp [run, hjzb1_s]
  have r5 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid') = ⟨midBase + mid.len, m3⟩ := by rw [run_add, r4]; exact eMid.1
  have r6 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1) = ⟨base2, m3⟩ := by rw [run_add, r5]; simp [run, hjz2_s]
  have r7 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2) = ⟨base2 + 4 * sub2.length, m4⟩ := by rw [run_add, r6]; exact hrun2
  have r8 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2 + 1) = ⟨endBase, m4⟩ := by rw [run_add, r7]; simp [run, hjzb2_s]
  have r9 : run P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2 + 1 + 1) = ⟨endBase + 1, m5⟩ := by rw [run_add, r8]; simp [run, hadd_s]
  -- Chain costs
  have hcost_tot : runCost P ⟨0, m0⟩ (tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2 + 1 + 1) ≤
      tPre * (8 * logLen B) +
      (1 + logLen 0 + logLen 0 + logLen base1) +
      RAMReloc.costFactor base1 sub1.length * (sub1Budget + 1) +
      (1 + logLen 0 + logLen 0 + logLen midBase) +
      tMid * (8 * logLen B) +
      (1 + logLen 0 + logLen 0 + logLen base2) +
      RAMReloc.costFactor base2 sub2.length * (sub2Budget + 1) +
      (1 + logLen 0 + logLen 0 + logLen endBase) +
      (1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans) := by
    rw [runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add, runCost_add,
        r1, r2, r3, r4, r5, r6, r7, r8]
    have hc1 : runCost P ⟨0, m0⟩ tPre ≤ tPre * (8 * logLen B) := ePre.2
    have hc2 : runCost P ⟨pre.len, m1⟩ 1 = 1 + logLen 0 + logLen 0 + logLen base1 := by simp [runCost, hjz1_c]
    have hc4 : runCost P ⟨base1 + 4 * sub1.length, m2⟩ 1 = 1 + logLen 0 + logLen 0 + logLen midBase := by simp [runCost, hjzb1_c]
    have hc5 : runCost P ⟨midBase, m2⟩ tMid' ≤ tMid * (8 * logLen B) := le_trans eMid.2 (Nat.mul_le_mul_right _ htMid')
    have hc6 : runCost P ⟨midBase + mid.len, m3⟩ 1 = 1 + logLen 0 + logLen 0 + logLen base2 := by simp [runCost, hjz2_c]
    have hc8 : runCost P ⟨base2 + 4 * sub2.length, m4⟩ 1 = 1 + logLen 0 + logLen 0 + logLen endBase := by simp [runCost, hjzb2_c]
    have hc9 : runCost P ⟨endBase, m4⟩ 1 = 1 + logLen 0 + logLen 21 + logLen 0 + logLen ans + logLen 0 + logLen ans := by
      simp [runCost, hadd_c]
    dsimp only [P, base2, base1, endBase, midBase] at *
    omega
  refine ⟨tPre + 1 + tSub1 + 1 + tMid' + 1 + tSub2 + 1 + 1, ?_, hcost_tot, ?_⟩
  · rw [r9]; left; exact twoStage_halt pre mid sub1 sub2
  · rw [r9]; simp [m5]

end OddBankDP


