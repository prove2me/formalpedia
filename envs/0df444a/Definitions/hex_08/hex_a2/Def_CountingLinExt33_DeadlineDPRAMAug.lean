-- Prove2me | Definitions.hex_08.hex_a2.Def_CountingLinExt33_DeadlineDPRAMAug
-- name    : CountingLinExt33_DeadlineDPRAMAug
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T14:07:37.227162+00:00
-- url     : https://prove2.me/theorems/08a23ecd-c698-5d07-b5f6-1c17eb89a7bb
-- title:
--   RAM augmented-poset acyclicity Hoare proof for deadline DP
-- statement:
--   Proves the Hoare triple for building the augmented precedence graph and checking acyclicity (`progBuildAugAndClose`) during partial-pattern enumeration.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_e6.hex_66.Def_CountingLinExt33_RAMLib
import Definitions.hex_37.hex_31.Def_CountingLinExt33_DeadlineDPAlgo
import Definitions.hex_23.hex_0a.Def_CountingLinExt33_DeadlineDPRAM
import Definitions.hex_f5.hex_63.Def_CountingLinExt33_DeadlineDPRAMCore
import Definitions.hex_f1.hex_46.Def_CountingLinExt33_DeadlineDPRAMTrie

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Augmented Adjacency & Transition Hoare Proofs (`DeadlineDPRAMAug`)

Proves Hoare triples for:
1. `progBuildAugAndClose` (`hoare_buildAugAndClose`)
2. `progAntichainSteps` (`hoare_antichainSteps`)
3. `progCoreSteps` (`hoare_coreSteps`)
-/

namespace DeadlineDPRAM

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP
open scoped Classical BigOperators

/-! ## Section 1: `hoare_buildAugAndClose` -/

/-- Encoding of a partial pattern `g : Fin n → Option (Fin n)` in `baseG n .. baseG n + n - 1`. -/
def PatEnc {n : ℕ} (g : Fin n → Option (Fin n)) (m : ℕ → ℕ) : Prop :=
  ∀ v : Fin n, m (baseG n + v.val) = match g v with | none => n | some x => x.val

/-- Matrix encoding of `M : Fin n → Fin n → Bool` at `baseQ n`. -/
def QMatEnc {n : ℕ} (M : Fin n → Fin n → Bool) (m : ℕ → ℕ) : Prop :=
  ∀ i j : Fin n, m (baseQ n + i.val * n + j.val) = if M i j then 1 else 0

lemma baseQ_add_nn_le (n : ℕ) : baseQ n + n * n ≤ valBound n := by
  have := valBound_ge_heapBase n
  unfold baseQ heapBase at *
  have : 2 * n * n = n * n + n * n := by ring
  omega

lemma baseR_add_nn_le (n : ℕ) : baseR n + n * n ≤ valBound n := by
  have := valBound_ge_heapBase n; unfold baseR heapBase at *
  have : 2 * n * n = n * n + n * n := by ring
  omega

lemma baseB_add_n_le (n : ℕ) : baseB n + n ≤ valBound n := by
  have := valBound_ge_heapBase n; unfold baseB heapBase at *
  have : 2 * n * n = n * n + n * n := by ring
  omega

lemma baseG_add_n_le (n : ℕ) : baseG n + n ≤ valBound n := by
  have := valBound_ge_heapBase n; unfold baseG heapBase at *
  have : 2 * n * n = n * n + n * n := by ring
  omega

private def augInnerYStmt : Stmt :=
  .forRange rZ r1 rJ rJRem rN
    (.seqs [
      .arrayLoad rT11 rBaseB rJ rT12,
      .ifZero rZ rT11
        (.seqs [
          .arrayLoad rT11 rT7 rJ rT12,
          .ifNz rZ rT11
            (.seqs [
              stmtEq rT11 rT8 rJ rT12 rT13,
              .ifZero rZ rT11 (.arrayStore rT10 rJ r1 rT12) .nop
            ])
            .nop
        ])
        .nop
    ])

private lemma augInnerYStmt_len : augInnerYStmt.len = 26 := by decide

private def augOuterVStmt : Stmt :=
  .forRange rZ r1 rL0 rL0Rem rN
    (.seqs [
      .arrayLoad rT8 rBaseG rL0 rT9,
      .sub rT9 rN rT8,
      .ifNz rZ rT9
        (.seqs [
          stmtMul rT10 rT8 rN rI rIRem,
          .add rT10 rT10 rBaseQ,
          augInnerYStmt
        ])
        .nop,
      .add rT7 rT7 rN
    ])

private lemma augOuterVStmt_len : augOuterVStmt.len = 47 := by decide
private lemma copyBlock_len_10 (a b c d e f g : ℕ) : (stmtCopyBlock a b c d e f g).len = 10 := by
  simp [stmtCopyBlock, Stmt.seqs, Stmt.len]
private lemma fwQ_len : (progFloydWarshall rBaseQ).len = 32 := by decide

/-- Partial augmented adjacency using only `v < k`. -/
private def augAdjPrefix {n : ℕ} (R : Fin n → Fin n → Bool) (B : Finset (Fin n))
    (g : Fin n → Option (Fin n)) (k : ℕ) (x y : Fin n) : Bool :=
  R x y || decide (∃ v : Fin n, v.val < k ∧ v ∈ B ∧ g v = some x ∧ y ∉ B ∧ R v y = true ∧ x ≠ y)

/-- Inner `y`-loop of `progBuildAugAndClose` for a fixed `v` with `g v = some gv`. -/
private lemma hoare_augInnerY {P : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {M : Fin n → Fin n → Bool}
    {v gv : Fin n} {m0 : ℕ → ℕ}
    (hbl : base + 30 ≤ valBound n) :
    Hoare P base (valBound n) augInnerYStmt
      (fun m => StaticInv n R B m ∧ QMatEnc M m ∧
        m rT7 = baseR n + v.val * n ∧ m rT8 = gv.val ∧ m rT10 = baseQ n + gv.val * n ∧
        ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧
        QMatEnc (fun x y => M x y || decide (x = gv ∧ y ∉ B ∧ R v y = true ∧ gv ≠ y)) m ∧
        m rT7 = baseR n + v.val * n ∧ m rT8 = gv.val ∧ m rT10 = baseQ n + gv.val * n ∧
        (∀ a, a ≠ rJ → a ≠ rJRem → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 →
          (a < baseQ n ∨ baseQ n + n * n ≤ a) → m a = m0 a))
      (28 * n + 4) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBB : rBaseB = 9 := rfl; have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrT7 : rT7 = 43 := rfl; have hrT8 : rT8 = 44 := rfl; have hrT10 : rT10 = 46 := rfl
  have hrT11 : rT11 = 47 := rfl; have hrT12 : rT12 = 48 := rfl; have hrT13 : rT13 = 49 := rfl
  have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hq_ge : 64 ≤ baseQ n := by unfold baseQ; omega
  have hq_le : baseQ n + n * n ≤ valBound n := baseQ_add_nn_le n
  have hfor := Hoare.forRange (P := P) (base := base) (rZ := rZ) (r1 := r1)
    (idx := rJ) (rem := rJRem) (lim := rN) (B := valBound n) (N := n) (stepCap := 24)
    (body := .seqs [
      .arrayLoad rT11 rBaseB rJ rT12,
      .ifZero rZ rT11
        (.seqs [
          .arrayLoad rT11 rT7 rJ rT12,
          .ifNz rZ rT11
            (.seqs [
              stmtEq rT11 rT8 rJ rT12 rT13,
              .ifZero rZ rT11 (.arrayStore rT10 rJ r1 rT12) .nop
            ])
            .nop
        ])
        .nop
    ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
    (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => StaticInv n R B m ∧
      QMatEnc (fun x y => M x y || decide (y.val < k ∧ x = gv ∧ y ∉ B ∧ R v y = true ∧ gv ≠ y)) m ∧
      m rT7 = baseR n + v.val * n ∧ m rT8 = gv.val ∧ m rT10 = baseQ n + gv.val * n ∧
      (∀ a, a ≠ rJ → a ≠ rJRem → a ≠ rT11 → a ≠ rT12 → a ≠ rT13 →
        (a < baseQ n ∨ baseQ n + n * n ≤ a) → m a = m0 a))
    (hInv_init := fun m ⟨hSt, hQ, h7, h8, h10, hfr⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update m rJ 0) rJRem n) :=
        memB_update (memB_update hSt.memB (by omega)) hn_le
      have hheq : ∀ a, a ≠ rJ → a ≠ rJRem → Function.update (Function.update m rJ 0) rJRem n a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      refine ⟨staticInv_frame hSt hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        fun i j => by rw [hheq _ (by omega) (by omega)]; exact hQ i j,
        by rw [hheq _ (by omega) (by omega), h7],
        by rw [hheq _ (by omega) (by omega), h8],
        by rw [hheq _ (by omega) (by omega), h10],
        fun a h1 h2 h3 h4 h5 hout => by rw [hheq a h1 h2, hfr a h1 h2 h3 h4 h5 hout]⟩)
    (hInv_step := fun k hk m ⟨hSt, hQ, h7, h8, h10, hfr⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update m rJ (k + 1)) rJRem (n - k - 1)) :=
        memB_update (memB_update hSt.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rJ → a ≠ rJRem → Function.update (Function.update m rJ (k + 1)) rJRem (n - k - 1) a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      refine ⟨staticInv_frame hSt hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        fun i j => by rw [hheq _ (by omega) (by omega)]; exact hQ i j,
        by rw [hheq _ (by omega) (by omega), h7],
        by rw [hheq _ (by omega) (by omega), h8],
        by rw [hheq _ (by omega) (by omega), h10],
        fun a h1 h2 h3 h4 h5 hout => by rw [hheq a h1 h2, hfr a h1 h2 h3 h4 h5 hout]⟩)
    (hbody := fun y hy hc m ⟨⟨hSt, hQ, h7, h8, h10, hfr⟩, hmJ, hmJR, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hc
      let yf : Fin n := ⟨y, hy⟩
      have hbb_ge : 64 ≤ baseB n := by unfold baseB; omega
      have hbr_ge : 64 ≤ baseR n := by unfold baseR; omega
      have hbb_le : baseB n + y ≤ valBound n := by have := baseB_add_n_le n; omega
      -- Step 1: arrayLoad rT11 rBaseB rJ rT12
      have e1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hc.seq_left
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hSt.rBB_eq]; have := baseB_add_n_le n; omega)
        (by rw [hmJ]; omega) (by rw [hSt.rBB_eq, hmJ]; exact hbb_le) (hSt.memB _)
        (by rw [hSt.rBB_eq, hmJ]; omega)
      rw [hSt.rBB_eq, hmJ, hSt.B_ind yf] at e1
      let m1 := Function.update (Function.update m rT12 (baseB n + y)) rT11 (if yf ∈ B then 1 else 0)
      have hm1B : MemB n m1 := memB_update (memB_update hSt.memB hbb_le) (by split_ifs <;> omega)
      have hm1_eq : ∀ a, a ≠ rT11 → a ≠ rT12 → m1 a = m a := fun a h1 h2 => by
        dsimp only [m1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      have hc_if1 := hc.seq_right
      by_cases hyB : yf ∈ B
      · -- yf ∈ B: skip ifZero
        have hif1 := Exec.ifZero_false (B := valBound n) (m := m1) (m' := m1) hc_if1
          (by omega) (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega)
          (by simp [m1, hyB]) (hm1B _) (by rw [hm1_eq _ (by omega) (by omega), hmZ]) Exec.nop
        refine ⟨m1, 2 + (1 + 0 + 1), by omega, by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e1.seq hif1,
          ⟨staticInv_frame hSt hm1B (fun r hr => hm1_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
            (fun a h1 _ => hm1_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
           fun i j => by
             rw [hm1_eq _ (by omega) (by omega), hQ i j]
             have hiff : (j.val < y + 1 ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j) ↔
                    (j.val < y ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j) := by
               constructor
               · rintro ⟨h1, h2, h3, h4, h5⟩
                 have hne : j ≠ yf := fun h => h3 (h ▸ hyB)
                 have : j.val ≠ y := fun h => hne (Fin.ext h)
                 exact ⟨by omega, h2, h3, h4, h5⟩
               · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by omega, h2, h3, h4, h5⟩
             have hbeq : (M i j || decide (j.val < y ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j)) =
                         (M i j || decide (j.val < y + 1 ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j)) := by
               apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff]
             exact congrArg (fun b => if b = true then 1 else 0) hbeq,
           by rw [hm1_eq _ (by omega) (by omega), h7],
           by rw [hm1_eq _ (by omega) (by omega), h8],
           by rw [hm1_eq _ (by omega) (by omega), h10],
           fun a h1 h2 h3 h4 h5 hout => by rw [hm1_eq a h3 h4, hfr a h1 h2 h3 h4 h5 hout]⟩,
          by rw [hm1_eq _ (by omega) (by omega), hmJ], by rw [hm1_eq _ (by omega) (by omega), hmJR],
          by rw [hm1_eq _ (by omega) (by omega), hmZ], by rw [hm1_eq _ (by omega) (by omega), hm1]⟩
      · -- yf ∉ B: check R[v, y]
        have hc_th1 := hc_if1.ifZero_then
        have hrv_le : baseR n + v.val * n + y ≤ valBound n := by
          have := baseR_add_nn_le n
          have : v.val * n + y < n * n := by
            calc v.val * n + y < v.val * n + n := by omega
            _ = (v.val + 1) * n := by ring
            _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
          omega
        have e2 := Exec.arrayLoad (P := P) (B := valBound n) (m := m1) hc_th1.seq_left
          (by omega) (by omega) (by omega) (by omega)
          (by rw [hm1_eq _ (by omega) (by omega), h7]; omega)
          (by rw [hm1_eq _ (by omega) (by omega), hmJ]; omega)
          (by rw [hm1_eq _ (by omega) (by omega), hm1_eq _ (by omega) (by omega), h7, hmJ]; exact hrv_le)
          (hm1B _) (by rw [hm1_eq _ (by omega) (by omega), hm1_eq _ (by omega) (by omega), h7, hmJ]; omega)
        rw [hm1_eq rT7 (by omega) (by omega), hm1_eq rJ (by omega) (by omega), h7, hmJ,
            hm1_eq (baseR n + v.val * n + y) (by omega) (by omega),
            hSt.R_mat v yf] at e2
        let m2 := Function.update (Function.update m1 rT12 (baseR n + v.val * n + y)) rT11 (if R v yf then 1 else 0)
        have hm2B : MemB n m2 := memB_update (memB_update hm1B hrv_le) (by split_ifs <;> omega)
        have hm2_eq : ∀ a, a ≠ rT11 → a ≠ rT12 → m2 a = m a := fun a h1 h2 => by
          dsimp only [m2]; rw [Function.update_of_ne h1, Function.update_of_ne h2, hm1_eq a h1 h2]
        have hc_if2 := hc_th1.seq_right
        by_cases hRv : R v yf = true
        · -- R v yf = true: check gv == y (ifNz = ifZero with branches swapped!)
          have hc_th2 := hc_if2.ifZero_else
          have heq := hoare_eq (P := P) (base := base + 3 + 2 + 2 + 0 + 2 + 1) (n := n)
            (dst := rT11) (rA := rT8) (rB := rJ) (t1 := rT12) (t2 := rT13) (A := gv.val) (Bv := y) (m0 := m2)
            (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
            (by decide) (by decide) (by decide) (by decide) (by decide)
            (by decide) (by decide) (by decide) (by decide)
          rcases heq (by simpa [Stmt.len, Nat.add_assoc] using hc_th2.seq_left) m2
            ⟨hm2B, by rw [hm2_eq _ (by omega) (by omega), hmZ], by rw [hm2_eq _ (by omega) (by omega), h8],
             by rw [hm2_eq _ (by omega) (by omega), hmJ], fun _ => rfl⟩ with
            ⟨m3, t_eq, ht_eq, e3, hm3B, hm3Z, hm3Res, hm3Fr⟩
          have hm3_eq : ∀ a, a ≠ rT11 → a ≠ rT12 → a ≠ rT13 → m3 a = m a := fun a h1 h2 h3 => by
            rw [hm3Fr a h1 h2 h3, hm2_eq a h1 h2]
          have hc_if3 := hc_th2.seq_right
          by_cases hgvy : gv.val = y
          · -- gv = yf: skip store
            have hif3 := Exec.ifZero_false (B := valBound n) (m := m3) (m' := m3)
              (by simpa [stmtEq, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_if3)
              (by omega) (by omega) (by simp [Stmt.len]; omega)
              (by simp [hm3Res, hgvy]) (hm3B _) hm3Z Exec.nop
            have hif2 := Exec.ifZero_false (B := valBound n) (m := m2) (m' := m3) hc_if2
              (by omega) (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega)
              (by simp [m2, hRv]) (hm2B _) hm3Z (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e3.seq hif3)
            have hif1 := Exec.ifZero_true (B := valBound n) (m := m1) hc_if1
              (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega)
              (by simp [m1, hyB]) (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e2.seq hif2)
            refine ⟨m3, 2 + (1 + (2 + (1 + (t_eq + (1 + 0 + 1)) + 1))), by omega,
              by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e1.seq hif1,
              ⟨staticInv_frame hSt hm3B (fun r hr => hm3_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
                (fun a h1 _ => hm3_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
               fun i j => by
                 rw [hm3_eq _ (by omega) (by omega) (by omega), hQ i j]
                 have hiff : (j.val < y + 1 ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j) ↔
                        (j.val < y ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j) := by
                   constructor
                   · rintro ⟨h1, h2, h3, h4, h5⟩
                     have : j.val ≠ y := fun h => h5 (Fin.ext (by omega))
                     exact ⟨by omega, h2, h3, h4, h5⟩
                   · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by omega, h2, h3, h4, h5⟩
                 have hbeq : (M i j || decide (j.val < y ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j)) =
                             (M i j || decide (j.val < y + 1 ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j)) := by
                   apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff]
                 exact congrArg (fun b => if b = true then 1 else 0) hbeq,
               by rw [hm3_eq _ (by omega) (by omega) (by omega), h7],
               by rw [hm3_eq _ (by omega) (by omega) (by omega), h8],
               by rw [hm3_eq _ (by omega) (by omega) (by omega), h10],
               fun a h1 h2 h3 h4 h5 hout => by rw [hm3_eq a h3 h4 h5, hfr a h1 h2 h3 h4 h5 hout]⟩,
              by rw [hm3_eq _ (by omega) (by omega) (by omega), hmJ],
              by rw [hm3_eq _ (by omega) (by omega) (by omega), hmJR],
              hm3Z, by rw [hm3_eq _ (by omega) (by omega) (by omega), hm1]⟩
          · -- gv ≠ yf: store Q[gv, y] := 1
            have hqgy_lt : gv.val * n + y < n * n := by
              calc gv.val * n + y < gv.val * n + n := by omega
              _ = (gv.val + 1) * n := by ring
              _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
            have hqgy_le : baseQ n + gv.val * n + y ≤ valBound n := by omega
            have e4 := Exec.arrayStore (P := P) (B := valBound n) (m := m3)
              (by simpa [stmtEq, Stmt.len, Nat.add_assoc] using hc_if3.ifZero_then)
              (by omega) (by omega) (by omega) (by omega) (by decide)
              (by rw [hm3_eq _ (by omega) (by omega) (by omega), h10]; omega)
              (by rw [hm3_eq _ (by omega) (by omega) (by omega), hmJ]; omega)
              (by rw [hm3_eq _ (by omega) (by omega) (by omega), hm1]; omega)
              (by rw [hm3_eq _ (by omega) (by omega) (by omega), hm3_eq _ (by omega) (by omega) (by omega), h10, hmJ]; exact hqgy_le)
            rw [hm3_eq rT10 (by omega) (by omega) (by omega), hm3_eq rJ (by omega) (by omega) (by omega),
                hm3_eq r1 (by omega) (by omega) (by omega), h10, hmJ, hm1] at e4
            let m4 := Function.update (Function.update m3 rT12 (baseQ n + gv.val * n + y)) (baseQ n + gv.val * n + y) 1
            have hm4B : MemB n m4 := memB_update (memB_update hm3B hqgy_le) (by omega)
            have hm4_eq : ∀ a, a ≠ rT11 → a ≠ rT12 → a ≠ rT13 → a ≠ baseQ n + gv.val * n + y → m4 a = m a := by
              intro a h1 h2 h3 h4
              dsimp only [m4]; rw [Function.update_of_ne h4, Function.update_of_ne h2, hm3_eq a h1 h2 h3]
            have hif3 := Exec.ifZero_true (B := valBound n) (m := m3)
              (by simpa [stmtEq, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_if3)
              (by omega) (by simp [Stmt.len]; omega)
              (by simp [hm3Res, hgvy]) e4
            have hif2 := Exec.ifZero_false (B := valBound n) (m := m2) (m' := m4) hc_if2
              (by omega) (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega)
              (by simp [m2, hRv]) (hm2B _) (by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), hmZ])
              (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e3.seq hif3)
            have hif1 := Exec.ifZero_true (B := valBound n) (m := m1) hc_if1
              (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega)
              (by simp [m1, hyB]) (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e2.seq hif2)
            refine ⟨m4, 2 + (1 + (2 + (1 + (t_eq + (1 + 2)) + 1))), by omega,
              by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e1.seq hif1,
              ⟨staticInv_frame hSt hm4B
                (fun r hr => hm4_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
                (fun a h1 h2 => hm4_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct baseQ at *; omega)),
               fun i j => by
                 by_cases hij : i = gv ∧ j = yf
                 · rcases hij with ⟨hi, hj⟩
                   have hne_gv : gv ≠ yf := fun h => hgvy (congrArg Fin.val h)
                   rw [hi, hj]
                   simp [m4, yf, hyB, hRv, hne_gv]
                 · have hne_addr : baseQ n + i.val * n + j.val ≠ baseQ n + gv.val * n + y := by
                     intro h
                     have hmul : i.val * n + j.val = gv.val * n + y := by omega
                     have hdiv := congrArg (· / n) hmul
                     have hmod := congrArg (· % n) hmul
                     have hn0 : 0 < n := by omega
                     rw [Nat.mul_comm i.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt j.isLt, Nat.add_zero,
                         Nat.mul_comm gv.val n, Nat.mul_add_div hn0, Nat.div_eq_of_lt hy, Nat.add_zero] at hdiv
                     rw [Nat.mul_comm i.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt,
                         Nat.mul_comm gv.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt hy] at hmod
                     exact hij ⟨Fin.ext hdiv, Fin.ext hmod⟩
                   rw [hm4_eq _ (by omega) (by omega) (by omega) hne_addr, hQ i j]
                   have hiff : (j.val < y + 1 ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j) ↔
                          (j.val < y ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j) := by
                     constructor
                     · rintro ⟨h1, h2, h3, h4, h5⟩
                       have : j.val ≠ y := fun h => hij ⟨h2, Fin.ext h⟩
                       exact ⟨by omega, h2, h3, h4, h5⟩
                     · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by omega, h2, h3, h4, h5⟩
                   have hbeq : (M i j || decide (j.val < y ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j)) =
                               (M i j || decide (j.val < y + 1 ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j)) := by
                     apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff]
                   exact congrArg (fun b => if b = true then 1 else 0) hbeq,
               by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), h7],
               by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), h8],
               by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), h10],
               fun a h1 h2 h3 h4 h5 hout => by rw [hm4_eq a h3 h4 h5 (by omega), hfr a h1 h2 h3 h4 h5 hout]⟩,
              by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), hmJ],
              by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), hmJR],
              by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), hmZ],
              by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega), hm1]⟩
        · -- R v yf = false: skip ifNz (= ifZero_true)
          have hRvf : R v yf = false := Bool.eq_false_iff.2 hRv
          have hif2 := Exec.ifZero_true (B := valBound n) (m := m2) hc_if2
            (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega) (by simp [m2, hRvf]) Exec.nop
          have hif1 := Exec.ifZero_true (B := valBound n) (m := m1) hc_if1
            (by omega) (by simp [stmtEq, Stmt.seqs, Stmt.len]; omega)
            (by simp [m1, hyB]) (by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e2.seq hif2)
          refine ⟨m2, 2 + (1 + (2 + (1 + 0))), by omega,
            by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len] using e1.seq hif1,
            ⟨staticInv_frame hSt hm2B (fun r hr => hm2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
              (fun a h1 _ => hm2_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
             fun i j => by
               rw [hm2_eq _ (by omega) (by omega), hQ i j]
               have hiff : (j.val < y + 1 ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j) ↔
                      (j.val < y ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j) := by
                 constructor
                 · rintro ⟨h1, h2, h3, h4, h5⟩
                   have : j.val ≠ y := fun h => by rw [show j = yf from Fin.ext h] at h4; simp [hRvf] at h4
                   exact ⟨by omega, h2, h3, h4, h5⟩
                 · rintro ⟨h1, h2, h3, h4, h5⟩; exact ⟨by omega, h2, h3, h4, h5⟩
               have hbeq : (M i j || decide (j.val < y ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j)) =
                           (M i j || decide (j.val < y + 1 ∧ i = gv ∧ j ∉ B ∧ R v j = true ∧ gv ≠ j)) := by
                 apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff]
               exact congrArg (fun b => if b = true then 1 else 0) hbeq,
             by rw [hm2_eq _ (by omega) (by omega), h7],
             by rw [hm2_eq _ (by omega) (by omega), h8],
             by rw [hm2_eq _ (by omega) (by omega), h10],
             fun a h1 h2 h3 h4 h5 hout => by rw [hm2_eq a h3 h4, hfr a h1 h2 h3 h4 h5 hout]⟩,
            by rw [hm2_eq _ (by omega) (by omega), hmJ], by rw [hm2_eq _ (by omega) (by omega), hmJR],
            by rw [hm2_eq _ (by omega) (by omega), hmZ], by rw [hm2_eq _ (by omega) (by omega), hm1]⟩)
  exact hfor.weaken
    (fun m ⟨hSt, hQ, h7, h8, h10, h0⟩ =>
      ⟨⟨hSt, by simpa using hQ, h7, h8, h10, fun a _ _ _ _ _ _ => h0 a⟩, hSt.rN_eq, hSt.rZ_eq, hSt.r1_eq⟩)
    (fun m ⟨⟨hSt, hQ, h7, h8, h10, hfr⟩, _, _, _, _⟩ =>
      ⟨hSt, fun i j => by simpa [j.isLt] using hQ i j, h7, h8, h10, hfr⟩)
    (by omega)

/-- Outer `v`-loop of `progBuildAugAndClose`: augments `Q` (initially `R`) to `augAdj R B g`. -/
private lemma hoare_augOuterV {P : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {m0 : ℕ → ℕ}
    (hg_B : ∀ v, v ∉ B → g v = none)
    (hbl : base + 60 ≤ valBound n) :
    Hoare P base (valBound n) augOuterVStmt
      (fun m => StaticInv n R B m ∧ PatEnc g m ∧ QMatEnc R m ∧ m rT7 = baseR n ∧ ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧ PatEnc g m ∧ QMatEnc (augAdj R B g) m ∧
        (∀ a, a < 30 ∨ (54 ≤ a ∧ a < baseQ n) ∨ baseQ n + n * n ≤ a → m a = m0 a))
      (36 * n * n + 20 * n + 4) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBG : rBaseG = 12 := rfl; have hrBQ : rBaseQ = 14 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrT7 : rT7 = 43 := rfl; have hrT8 : rT8 = 44 := rfl; have hrT9 : rT9 = 45 := rfl
  have hrT10 : rT10 = 46 := rfl; have hrT11 : rT11 = 47 := rfl; have hrT12 : rT12 = 48 := rfl; have hrT13 : rT13 = 49 := rfl
  have hrL0 : rL0 = 50 := rfl; have hrL0Rem : rL0Rem = 51 := rfl; have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hq_ge : 64 ≤ baseQ n := by unfold baseQ; omega
  have hq_le : baseQ n + n * n ≤ valBound n := baseQ_add_nn_le n
  have hfor := Hoare.forRange (P := P) (base := base) (rZ := rZ) (r1 := r1)
    (idx := rL0) (rem := rL0Rem) (lim := rN) (B := valBound n) (N := n) (stepCap := 36 * n + 16)
    (body := .seqs [
      .arrayLoad rT8 rBaseG rL0 rT9,
      .sub rT9 rN rT8,
      .ifNz rZ rT9
        (.seqs [
          stmtMul rT10 rT8 rN rI rIRem,
          .add rT10 rT10 rBaseQ,
          augInnerYStmt
        ])
        .nop,
      .add rT7 rT7 rN
    ])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
    (by simp [stmtMul, augInnerYStmt_len, Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => StaticInv n R B m ∧ PatEnc g m ∧ QMatEnc (augAdjPrefix R B g k) m ∧
      m rT7 = baseR n + k * n ∧
      (∀ a, a < 30 ∨ (54 ≤ a ∧ a < baseQ n) ∨ baseQ n + n * n ≤ a → m a = m0 a))
    (hInv_init := fun m ⟨hSt, hPat, hQ, h7, hfr⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update m rL0 0) rL0Rem n) :=
        memB_update (memB_update hSt.memB (by omega)) hn_le
      have hheq : ∀ a, a ≠ rL0 → a ≠ rL0Rem → Function.update (Function.update m rL0 0) rL0Rem n a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      refine ⟨staticInv_frame hSt hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        fun v => by rw [hheq _ (by unfold baseG; omega) (by unfold baseG; omega)]; exact hPat v,
        fun i j => by rw [hheq _ (by omega) (by omega)]; exact hQ i j,
        by rw [hheq _ (by omega) (by omega), h7],
        fun a ha => by rw [hheq a (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega), hfr a ha]⟩)
    (hInv_step := fun k hk m ⟨hSt, hPat, hQ, h7, hfr⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update m rL0 (k + 1)) rL0Rem (n - k - 1)) :=
        memB_update (memB_update hSt.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rL0 → a ≠ rL0Rem → Function.update (Function.update m rL0 (k + 1)) rL0Rem (n - k - 1) a = m a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      refine ⟨staticInv_frame hSt hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        fun v => by rw [hheq _ (by unfold baseG; omega) (by unfold baseG; omega)]; exact hPat v,
        fun i j => by rw [hheq _ (by omega) (by omega)]; exact hQ i j,
        by rw [hheq _ (by omega) (by omega), h7],
        fun a ha => by rw [hheq a (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega), hfr a ha]⟩)
    (hbody := fun v hv hc m ⟨⟨hSt, hPat, hQ, h7, hfr⟩, hmL0, hmL0R, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hc
      let vf : Fin n := ⟨v, hv⟩
      have hbg_ge : 64 ≤ baseG n := by unfold baseG; omega
      have hbr_ge : 64 ≤ baseR n := by unfold baseR; omega
      have hbg_le : baseG n + v ≤ valBound n := by have := baseG_add_n_le n; omega
      have hgv_le : (match g vf with | none => n | some x => x.val) ≤ n := by
        cases g vf with | none => dsimp; omega | some x => dsimp; have := x.isLt; omega
      -- Step 1: arrayLoad rT8 rBaseG rL0 rT9
      have e1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hc.seq_left
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hSt.rBG_eq]; have := baseG_add_n_le n; omega)
        (by rw [hmL0]; omega) (by rw [hSt.rBG_eq, hmL0]; exact hbg_le) (hSt.memB _)
        (by rw [hSt.rBG_eq, hmL0]; omega)
      rw [hSt.rBG_eq, hmL0, hPat vf] at e1
      let m1 := Function.update (Function.update m rT9 (baseG n + v)) rT8 (match g vf with | none => n | some x => x.val)
      have hm1B : MemB n m1 := memB_update (memB_update hSt.memB hbg_le) (by omega)
      have hm1_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → m1 a = m a := fun a h1 h2 => by
        dsimp only [m1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      -- Step 2: sub rT9 rN rT8
      have e2 := Exec.sub (P := P) (B := valBound n) (m := m1) hc.seq_right.seq_left
        (by omega) (by omega) (by omega) (by rw [hm1_eq _ (by omega) (by omega), hSt.rN_eq]; omega) (by simp [m1]; omega)
      rw [hm1_eq rN (by omega) (by omega), hSt.rN_eq,
          show m1 rT8 = (match g vf with | none => n | some x => x.val) by simp [m1]] at e2
      let m2 := Function.update m1 rT9 (n - match g vf with | none => n | some x => x.val)
      have hm2B : MemB n m2 := memB_update hm1B (by omega)
      have hm2_eq : ∀ a, a ≠ rT8 → a ≠ rT9 → m2 a = m a := fun a h1 h2 => by
        dsimp only [m2]; rw [Function.update_of_ne h2, hm1_eq a h1 h2]
      have hc_if := hc.seq_right.seq_right.seq_left
      have hc_add7 := hc.seq_right.seq_right.seq_right
      have hr7_next_le : baseR n + (v + 1) * n ≤ valBound n := by
        have := baseR_add_nn_le n
        have : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega)
        omega
      have hv_mul : (v + 1) * n = v * n + n := by ring
      cases hgv : g vf with
      | none =>
        -- n - n = 0: skip ifNz (= ifZero_true)
        have hif := Exec.ifZero_true (B := valBound n) (m := m2) hc_if
          (by omega) (by simp [stmtMul, augInnerYStmt_len, Stmt.seqs, Stmt.len]; omega)
          (by simp [m2, hgv]) Exec.nop
        have e_add := Exec.add (P := P) (B := valBound n) (m := m2) hc_add7
          (by omega) (by omega) (by omega)
          (by rw [hm2_eq _ (by omega) (by omega), h7]; omega)
          (by rw [hm2_eq _ (by omega) (by omega), hSt.rN_eq]; omega)
        rw [hm2_eq rT7 (by omega) (by omega), hm2_eq rN (by omega) (by omega), h7, hSt.rN_eq] at e_add
        let m_end := Function.update m2 rT7 (baseR n + v * n + n)
        have hmendB : MemB n m_end := memB_update hm2B (by omega)
        have hpres : ∀ a, a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → m_end a = m a := fun a h1 h2 h3 => by
          dsimp only [m_end]; rw [Function.update_of_ne h1, hm2_eq a h2 h3]
        refine ⟨m_end, 2 + (1 + ((1 + 0) + 1)), by omega,
          by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e1.seq (e2.seq (hif.seq e_add)),
          ⟨staticInv_frame hSt hmendB
            (fun r hr => hpres r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
            (fun a h1 _ => hpres a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
           fun u => by rw [hpres _ (by unfold baseG; omega) (by unfold baseG; omega) (by unfold baseG; omega)]; exact hPat u,
           fun i j => by
             rw [hpres _ (by omega) (by omega) (by omega), hQ i j]
             have hiff : (∃ u : Fin n, u.val < v + 1 ∧ u ∈ B ∧ g u = some i ∧ j ∉ B ∧ R u j = true ∧ i ≠ j) ↔
                    (∃ u : Fin n, u.val < v ∧ u ∈ B ∧ g u = some i ∧ j ∉ B ∧ R u j = true ∧ i ≠ j) := by
               constructor
               · rintro ⟨u, h1, h2, h3, h4, h5, h6⟩
                 have : u.val ≠ v := fun h => by rw [show u = vf from Fin.ext h, hgv] at h3; cases h3
                 exact ⟨u, by omega, h2, h3, h4, h5, h6⟩
               · rintro ⟨u, h1, h2, h3, h4, h5, h6⟩; exact ⟨u, by omega, h2, h3, h4, h5, h6⟩
             have hbeq : augAdjPrefix R B g v i j = augAdjPrefix R B g (v + 1) i j := by
               unfold augAdjPrefix; apply Bool.eq_iff_iff.2; simp only [Bool.or_eq_true, decide_eq_true_eq, hiff]
             exact congrArg (fun b => if b = true then 1 else 0) hbeq,
           by simp only [m_end, Function.update_self]; ring,
           fun a ha => by rw [hpres a (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega), hfr a ha]⟩,
          by rw [hpres _ (by omega) (by omega) (by omega), hmL0],
          by rw [hpres _ (by omega) (by omega) (by omega), hmL0R],
          by rw [hpres _ (by omega) (by omega) (by omega), hmZ],
          by rw [hpres _ (by omega) (by omega) (by omega), hm1]⟩
      | some gv =>
        have hvfB : vf ∈ B := by by_contra hnot; rw [hg_B vf hnot] at hgv; cases hgv
        have hc_th := hc_if.ifZero_else
        -- 3a: stmtMul rT10 rT8 rN rI rIRem
        have hgv_mul_le : gv.val * n ≤ valBound n := by
          have : gv.val * n ≤ n * n := Nat.mul_le_mul_right n (by omega); omega
        have hmul := hoare_mul (P := P) (base := base + 3 + 2 + 1 + 1) (n := n)
          (dst := rT10) (a := rT8) (b := rN) (idx := rI) (rem := rIRem) (A := gv.val) (Bv := n) (m0 := m2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (by omega) hn_le hgv_mul_le
        rcases hmul (by simpa [Stmt.len, Nat.add_assoc] using hc_th.seq_left) m2
          ⟨hm2B, by rw [hm2_eq _ (by omega) (by omega), hmZ], by rw [hm2_eq _ (by omega) (by omega), hm1],
           by simp [m2, m1, hgv], by rw [hm2_eq _ (by omega) (by omega), hSt.rN_eq], fun _ => rfl⟩ with
          ⟨m3, t_mul, ht_mul, e3, hm3B, hm3Z, hm31, hm3Res, hm3Fr⟩
        -- 3b: add rT10 rT10 rBaseQ
        have hm3_eq : ∀ a, a ≠ rI → a ≠ rIRem → a ≠ rT8 → a ≠ rT9 → a ≠ rT10 → m3 a = m a := fun a h1 h2 h3 h4 h5 => by
          rw [hm3Fr a h5 h1 h2, hm2_eq a h3 h4]
        have hm3_q : m3 rBaseQ = baseQ n := by rw [hm3_eq _ (by omega) (by omega) (by omega) (by omega) (by omega), hSt.rBQ_eq]
        have hqgvn_le : baseQ n + gv.val * n ≤ valBound n := by
          have : gv.val * n ≤ n * n := Nat.mul_le_mul_right n (by omega); omega
        have e4 := Exec.add (P := P) (B := valBound n) (m := m3)
          (by simpa [stmtMul, Stmt.len, Nat.add_assoc] using hc_th.seq_right.seq_left)
          (by omega) (by omega) (by omega) (by rw [hm3Res]; omega) (by rw [hm3_q]; omega)
        rw [hm3Res, hm3_q] at e4
        let m4 := Function.update m3 rT10 (gv.val * n + baseQ n)
        have hm4B : MemB n m4 := memB_update hm3B (by omega)
        have hm4_eq : ∀ a, a ≠ rI → a ≠ rIRem → a ≠ rT8 → a ≠ rT9 → a ≠ rT10 → m4 a = m a := fun a h1 h2 h3 h4 h5 => by
          dsimp only [m4]; rw [Function.update_of_ne h5, hm3_eq a h1 h2 h3 h4 h5]
        have hSt4 : StaticInv n R B m4 := staticInv_frame hSt hm4B
          (fun r hr => hm4_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hm4_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
        -- 3c: inner y-loop
        have hiy := hoare_augInnerY (P := P) (base := base + 3 + 2 + 1 + 1 + (stmtMul rT10 rT8 rN rI rIRem).len + 1)
          (n := n) (R := R) (B := B) (M := augAdjPrefix R B g v) (v := vf) (gv := gv) (m0 := m4)
          (by simp [stmtMul, Stmt.seqs, Stmt.len]; omega)
        rcases hiy (by simpa [stmtMul, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_th.seq_right.seq_right) m4
          ⟨hSt4, fun i j => by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hQ i j,
           by rw [hm4_eq _ (by omega) (by omega) (by omega) (by omega) (by omega), h7],
           by dsimp only [m4]; rw [Function.update_of_ne (by omega), hm3Fr rT8 (by omega) (by omega) (by omega)]; simp [m2, m1, hgv],
           by simp only [m4, Function.update_self]; ring,
           fun _ => rfl⟩ with
          ⟨m5, t_iy, ht_iy, e5, hSt5, hQ5, h5_7, _, _, hm5Fr⟩
        have h5_7' : m5 rT7 = baseR n + v * n := h5_7
        have hif := Exec.ifZero_false (B := valBound n) (m := m2) (m' := m5) hc_if
          (by omega) (by omega) (by simp [stmtMul, augInnerYStmt_len, Stmt.seqs, Stmt.len]; omega)
          (by simp [m2, hgv]; omega) (hm2B _) hSt5.rZ_eq
          (by simpa [stmtMul, augInnerYStmt_len, Stmt.seqs, Stmt.len, Nat.add_assoc] using e3.seq (e4.seq e5))
        -- Step 4: add rT7 rT7 rN
        have e_add := Exec.add (P := P) (B := valBound n) (m := m5) hc_add7
          (by omega) (by omega) (by omega) (by rw [h5_7']; omega) (by rw [hSt5.rN_eq]; omega)
        rw [h5_7', hSt5.rN_eq] at e_add
        let m_end := Function.update m5 rT7 (baseR n + v * n + n)
        have hmendB : MemB n m_end := memB_update hSt5.memB (by omega)
        have hpres : ∀ a, a < 30 ∨ a = rL0 ∨ a = rL0Rem ∨ (54 ≤ a ∧ a < baseQ n) ∨ baseQ n + n * n ≤ a → m_end a = m a := by
          intro a ha
          dsimp only [m_end]
          rw [Function.update_of_ne (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega),
              hm5Fr a (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega),
              hm4_eq a (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)
                (by rcases ha with h | h | h | ⟨h1, h2⟩ | h <;> omega)]
        refine ⟨m_end, 2 + (1 + ((1 + (t_mul + (1 + t_iy)) + 1) + 1)), by omega,
          by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using e1.seq (e2.seq (hif.seq e_add)),
          ⟨staticInv_frame hSt5 hmendB
            (fun r hr => by dsimp only [m_end]; rw [Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega)])
            (fun a h1 _ => by dsimp only [m_end]; rw [Function.update_of_ne (by unfold baseR at h1; omega)]),
           fun u => by rw [hpres _ (by right; right; right; left; unfold baseG baseQ; exact ⟨by omega, by omega⟩)]; exact hPat u,
           fun i j => by
             dsimp only [m_end]
             rw [Function.update_of_ne (by omega), hQ5 i j]
             unfold augAdjPrefix
             have hbeq : ((R i j || decide (∃ u : Fin n, u.val < v ∧ u ∈ B ∧ g u = some i ∧ j ∉ B ∧ R u j = true ∧ i ≠ j)) ||
                    decide (i = gv ∧ j ∉ B ∧ R vf j = true ∧ gv ≠ j)) =
                    (R i j || decide (∃ u : Fin n, u.val < v + 1 ∧ u ∈ B ∧ g u = some i ∧ j ∉ B ∧ R u j = true ∧ i ≠ j)) := by
               rw [Bool.or_assoc]; congr 1
               apply Bool.eq_iff_iff.2
               simp only [Bool.or_eq_true, decide_eq_true_eq]
               constructor
               · rintro (⟨u, h1, h2, h3, h4, h5, h6⟩ | ⟨rfl, h1, h2, h3⟩)
                 · exact ⟨u, by omega, h2, h3, h4, h5, h6⟩
                 · exact ⟨vf, by dsimp [vf]; omega, hvfB, hgv, h1, h2, h3⟩
               · rintro ⟨u, h1, h2, h3, h4, h5, h6⟩
                 by_cases huv : u.val < v
                 · exact Or.inl ⟨u, huv, h2, h3, h4, h5, h6⟩
                 · have hueq : u = vf := Fin.ext (by dsimp [vf]; omega)
                   rw [hueq, hgv] at h3; injection h3 with h3'
                   rw [hueq] at h5
                   exact Or.inr ⟨h3'.symm, h4, h5, by rwa [← h3'] at h6⟩
             exact congrArg (fun b => if b = true then 1 else 0) hbeq,
           by simp only [m_end, Function.update_self]; ring,
           fun a ha => by rw [hpres a (by rcases ha with h | h | h; exact Or.inl h; exact Or.inr (Or.inr (Or.inr (Or.inl h))); exact Or.inr (Or.inr (Or.inr (Or.inr h)))), hfr a ha]⟩,
          by rw [hpres _ (by right; left; rfl), hmL0],
          by rw [hpres _ (by right; right; left; rfl), hmL0R],
          by rw [hpres _ (by left; omega), hmZ],
          by rw [hpres _ (by left; omega), hm1]⟩)
  exact hfor.weaken
    (fun m ⟨hSt, hPat, hQ, h7, h0⟩ =>
      ⟨⟨hSt, hPat, fun i j => by simpa [augAdjPrefix] using hQ i j, by simpa using h7, fun a _ => h0 a⟩, hSt.rN_eq, hSt.rZ_eq, hSt.r1_eq⟩)
    (fun m ⟨⟨hSt, hPat, hQ, _, hfr⟩, _, _, _, _⟩ =>
      ⟨hSt, hPat, fun i j => by simpa [augAdjPrefix, augAdj, Fin.isLt] using hQ i j, hfr⟩)
    (by
      have : n * (36 * n + 16 + 4) = 36 * n * n + 20 * n := by ring
      omega)

set_option maxHeartbeats 2000000 in
/-- Full Hoare spec for `progBuildAugAndClose`: builds `Q = boolClosure (augAdj R B g)` at `baseQ n`
    and sets `rT0 := 1` iff `∀ x, boolClosure (augAdj R B g) x x = false`. -/
theorem hoare_buildAugAndClose {P : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)} {g : Fin n → Option (Fin n)} {m0 : ℕ → ℕ}
    (hg_B : ∀ v, v ∉ B → g v = none)
    (hbl : base + 130 ≤ valBound n) :
    Hoare P base (valBound n) progBuildAugAndClose
      (fun m => StaticInv n R B m ∧ PatEnc g m ∧ ∀ a, m a = m0 a)
      (fun m => StaticInv n R B m ∧ PatEnc g m ∧
        QMatEnc (boolClosure (augAdj R B g)) m ∧
        m rT0 = (if ∀ x : Fin n, boolClosure (augAdj R B g) x x = false then 1 else 0) ∧
        (∀ a, a < 30 ∨ (54 ≤ a ∧ a < baseQ n) ∨ baseQ n + n * n ≤ a → m a = m0 a))
      (16 * n * n * n + 70 * n * n + 60 * n + 40) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNN : rNN = 3 := rfl; have hrBR : rBaseR = 8 := rfl; have hrBQ : rBaseQ = 14 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT2 : rT2 = 38 := rfl; have hrT3 : rT3 = 39 := rfl; have hrT7 : rT7 = 43 := rfl
  have hr2N : r2N = 54 := rfl
  have hn_le : n ≤ valBound n := by have := valBound_ge_heapBase n; unfold heapBase at this; omega
  have hnn_le : n * n ≤ valBound n := by have := baseR_add_nn_le n; omega
  have hq_ge : 64 ≤ baseQ n := by unfold baseQ; omega
  have hq_le : baseQ n + n * n ≤ valBound n := baseQ_add_nn_le n
  intro hc m ⟨hSt, hPat, hm0⟩
  simp only [progBuildAugAndClose, Stmt.seqs] at hc
  -- Step 1: copy R to Q
  have hcb := hoare_copyBlock (P := P) (base := base) (n := n)
    (srcReg := rBaseR) (dstReg := rBaseQ) (lenReg := rNN)
    (idx := rI) (rem := rIRem) (tVal := rT0) (tAddr := rT1)
    (N := n * n) (srcAddr := baseR n) (dstAddr := baseQ n) (m0 := m)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold baseR; omega) (by omega) (baseR_add_nn_le n) hq_le
    (by left; unfold baseR baseQ; omega)
  rcases hcb hc.seq_left m ⟨hSt.memB, hSt.rZ_eq, hSt.r1_eq, hSt.rBR_eq, hSt.rBQ_eq, hSt.rNN_eq, fun _ => rfl⟩ with
    ⟨m1, t1, ht1, e1, hm1B, _, _, _, _, _, hm1Copy, hm1Fr⟩
  -- Step 2: mov rZ rT7 rBaseR
  have e2 := Exec.mov (P := P) (B := valBound n) (m := m1)
    (by simpa [stmtCopyBlock, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_left)
    (by omega) (by omega) (by omega)
    (by rw [hm1Fr _ (by omega) (by omega) (by omega) (by omega) (by left; omega), hSt.rZ_eq])
    (by rw [hm1Fr _ (by omega) (by omega) (by omega) (by omega) (by left; omega), hSt.rBR_eq]; unfold baseR; omega)
  rw [hm1Fr rBaseR (by omega) (by omega) (by omega) (by omega) (by left; omega), hSt.rBR_eq] at e2
  let m2 := Function.update m1 rT7 (baseR n)
  have hm2B : MemB n m2 := memB_update hm1B (by unfold baseR; omega)
  have hm2_eq : ∀ a, a < 30 ∨ (54 ≤ a ∧ a < baseQ n) ∨ baseQ n + n * n ≤ a → m2 a = m0 a := fun a ha => by
    dsimp only [m2]
    rw [Function.update_of_ne (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega),
        hm1Fr a (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega)
          (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega)
          (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega), hm0 a]
  have hSt2 : StaticInv n R B m2 := staticInv_frame hSt hm2B
    (fun r hr => by rw [hm2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega), ← hm0])
    (fun a h1 h2 => by rw [hm2_eq a (by right; left; unfold baseR baseAct baseQ at *; omega), ← hm0])
  have hQ2 : QMatEnc R m2 := fun i j => by
    have hij_lt : i.val * n + j.val < n * n := by
      calc i.val * n + j.val < i.val * n + n := by omega
      _ = (i.val + 1) * n := by ring
      _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
    dsimp only [m2]
    rw [Function.update_of_ne (by omega), show baseQ n + i.val * n + j.val = baseQ n + (i.val * n + j.val) by omega,
        hm1Copy _ hij_lt, show baseR n + (i.val * n + j.val) = baseR n + i.val * n + j.val by omega, hSt.R_mat i j]
  -- Step 3: outer v-loop
  have hv := hoare_augOuterV (P := P) (base := base + (stmtCopyBlock rBaseR rBaseQ rNN rI rIRem rT0 rT1).len + 1)
    (n := n) (R := R) (B := B) (g := g) (m0 := m2) hg_B (by rw [copyBlock_len_10]; omega)
  rcases hv (by simpa [augOuterVStmt, augInnerYStmt, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right.seq_left) m2
    ⟨hSt2, fun v => by rw [hm2_eq _ (by right; left; unfold baseG baseQ; omega), ← hm0]; exact hPat v,
     hQ2, by simp [m2], fun _ => rfl⟩ with
    ⟨m3, t3, ht3, e3, hSt3, hPat3, hQ3, hm3Fr⟩
  -- Step 4: progFloydWarshall rBaseQ
  have hc_rest4 := hc.seq_right.seq_right.seq_right
  have hfw' := hoare_floydWarshall (P := P)
    (base := base + (stmtCopyBlock rBaseR rBaseQ rNN rI rIRem rT0 rT1).len + 1 + augOuterVStmt.len)
    (n := n) (baseMatReg := rBaseQ) (matAddr := baseQ n) (a0 := augAdj R B g) (m0 := m3)
    (by omega) (by rw [copyBlock_len_10, augOuterVStmt_len]; omega) (by omega) hq_le
  rcases hfw' (by simpa [augOuterVStmt, augInnerYStmt, stmtCopyBlock, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_rest4.seq_left) m3
    ⟨hSt3.memB, hSt3.rN_eq, hSt3.rZ_eq, hSt3.r1_eq, hSt3.rBQ_eq, hQ3, fun _ => rfl⟩ with
    ⟨m4, t4, ht4, e4, hm4B, hm4N, hm4Z, hm41, hm4BQ, hQ4, hm4Fr⟩
  have hm4_pres : ∀ a, a < 30 ∨ (54 ≤ a ∧ a < baseQ n) ∨ baseQ n + n * n ≤ a → m4 a = m0 a := fun a ha => by
    rw [hm4Fr a (by rcases ha with h | ⟨h1, h2⟩ | h; exact Or.inl h
                    by_cases h64 : a < 64; exact Or.inr (Or.inr ⟨by omega, h64⟩); exact Or.inr (Or.inl ⟨by omega, Or.inl h2⟩)
                    exact Or.inr (Or.inl ⟨by omega, Or.inr h⟩)),
        hm3Fr a ha, hm2_eq a ha]
  have hSt4 : StaticInv n R B m4 := staticInv_frame hSt hm4B
    (fun r hr => by rw [hm4_pres r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega), ← hm0])
    (fun a h1 h2 => by rw [hm4_pres a (by right; left; unfold baseR baseAct baseQ at *; omega), ← hm0])
  -- Step 5: const rT0 1; mov rZ rT1 rBaseQ; diagonal check loop
  have hc_rest5 := hc_rest4.seq_right
  have e5 := Exec.const (P := P) (B := valBound n) (m := m4) hc_rest5.seq_left (by omega) (by omega)
  let m5 := Function.update m4 rT0 1
  have hm5B : MemB n m5 := memB_update hm4B (by omega)
  have e6 := Exec.mov (P := P) (B := valBound n) (m := m5) hc_rest5.seq_right.seq_left
    (by omega) (by omega) (by omega)
    (by simp [m5, hm4Z]) (by simp [m5, hm4BQ]; omega)
  rw [show m5 rBaseQ = baseQ n by simp [m5, hm4BQ]] at e6
  let m6 := Function.update m5 rT1 (baseQ n)
  have hm6B : MemB n m6 := memB_update hm5B (by omega)
  have hfor_diag := Hoare.forRange (P := P)
    (base := base + (stmtCopyBlock rBaseR rBaseQ rNN rI rIRem rT0 rT1).len + 1 + augOuterVStmt.len + (progFloydWarshall rBaseQ).len + 1 + 1)
    (rZ := rZ) (r1 := r1) (idx := rI) (rem := rIRem) (lim := rN) (B := valBound n) (N := n) (stepCap := 6)
    (body := .seqs [.arrayLoad rT2 rT1 rI rT3, .ifNz rZ rT2 (.const rT0 0) .nop, .add rT1 rT1 rN])
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_le
    (by simp [stmtCopyBlock, augOuterVStmt_len, progFloydWarshall, Stmt.seqs, Stmt.len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun k m => MemB n m ∧ m rN = n ∧ m rT1 = baseQ n + k * n ∧
      m rT0 = (if ∀ x : Fin n, x.val < k → boolClosure (augAdj R B g) x x = false then 1 else 0) ∧
      (∀ a, a ≠ rI → a ≠ rIRem → a ≠ rT0 → a ≠ rT1 → a ≠ rT2 → a ≠ rT3 → m a = m4 a))
    (hInv_init := fun m ⟨hmB, hN, h1, h0, hfr⟩ _ _ _ =>
      ⟨memB_update (memB_update hmB (by omega)) hn_le, by simp [hN], by simp [h1], by simp [h0],
       fun a h1 h2 h3 h4 h5 h6 => by rw [Function.update_of_ne h2, Function.update_of_ne h1, hfr a h1 h2 h3 h4 h5 h6]⟩)
    (hInv_step := fun k hk m ⟨hmB, hN, h1, h0, hfr⟩ _ _ _ _ =>
      ⟨memB_update (memB_update hmB (by omega)) (by omega), by simp [hN], by simp [h1], by simp [h0],
       fun a h1 h2 h3 h4 h5 h6 => by rw [Function.update_of_ne h2, Function.update_of_ne h1, hfr a h1 h2 h3 h4 h5 h6]⟩)
    (hbody := fun x hx hcb m ⟨⟨hmB, hN, h1, h0, hfr⟩, hmI, hmIR, hmZ, hm1⟩ => by
      simp only [Stmt.seqs] at hcb
      let xf : Fin n := ⟨x, hx⟩
      have hxx_lt : x * n + x < n * n := by
        calc x * n + x < x * n + n := by omega
        _ = (x + 1) * n := by ring
        _ ≤ n * n := Nat.mul_le_mul_right n (by omega)
      have hxx_le : baseQ n + x * n + x ≤ valBound n := by omega
      have ed1 := Exec.arrayLoad (P := P) (B := valBound n) (m := m) hcb.seq_left
        (by omega) (by omega) (by omega) (by omega) (by rw [h1]; omega) (by rw [hmI]; omega)
        (by rw [h1, hmI]; exact hxx_le) (hmB _) (by rw [h1, hmI]; omega)
      rw [h1, hmI, hfr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hQ4 xf xf] at ed1
      let md1 := Function.update (Function.update m rT3 (baseQ n + x * n + x)) rT2 (if boolClosure (augAdj R B g) xf xf then 1 else 0)
      have hmd1B : MemB n md1 := memB_update (memB_update hmB hxx_le) (by split_ifs <;> omega)
      have hmd1_eq : ∀ a, a ≠ rT2 → a ≠ rT3 → md1 a = m a := fun a h1 h2 => by
        dsimp only [md1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      have hxn_next_le : baseQ n + (x + 1) * n ≤ valBound n := by
        have : (x + 1) * n ≤ n * n := Nat.mul_le_mul_right n (by omega); omega
      have hx_mul : (x + 1) * n = x * n + n := by ring
      have hcb_len := copyBlock_len_10 rBaseR rBaseQ rNN rI rIRem rT0 rT1
      have hvo_len := augOuterVStmt_len
      have hfw_len := fwQ_len
      by_cases hdiag : boolClosure (augAdj R B g) xf xf = true
      · have ed2 := Exec.ifZero_false (B := valBound n) (m := md1) (m' := Function.update md1 rT0 0) hcb.seq_right.seq_left
          (by omega) (by omega) (by simp [Stmt.len]; omega) (by simp [md1, hdiag]) (hmd1B _)
          (by simp [md1, hmZ])
          (Exec.const (B := valBound n) (m := md1) hcb.seq_right.seq_left.ifZero_else (by omega) (by omega))
        let md2 := Function.update md1 rT0 0
        have hmd2B : MemB n md2 := memB_update hmd1B (by omega)
        have ed3 := Exec.add (P := P) (B := valBound n) (m := md2) hcb.seq_right.seq_right
          (by omega) (by omega) (by omega) (by simp [md2, md1, h1]; omega) (by simp [md2, md1, hN]; omega)
        rw [show md2 rT1 = baseQ n + x * n by simp [md2, md1, h1],
            show md2 rN = n by simp [md2, md1, hN]] at ed3
        let md3 := Function.update md2 rT1 (baseQ n + x * n + n)
        have hmd3B : MemB n md3 := memB_update hmd2B (by omega)
        have hnot_all : ¬(∀ u : Fin n, u.val < x + 1 → boolClosure (augAdj R B g) u u = false) := fun h => by
          have := h xf (by dsimp [xf]; omega); rw [hdiag] at this; cases this
        refine ⟨md3, 2 + ((1 + 1 + 1) + 1), by omega, by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using ed1.seq (ed2.seq ed3),
          ⟨hmd3B, by simp [md3, md2, md1, hN], by simp only [md3, Function.update_self]; ring,
           by rw [if_neg hnot_all]; simp [md3, md2],
           fun a h1 h2 h3 h4 h5 h6 => by dsimp only [md3, md2]; rw [Function.update_of_ne h4, Function.update_of_ne h3, hmd1_eq a h5 h6, hfr a h1 h2 h3 h4 h5 h6]⟩,
          by simp [md3, md2, md1, hmI], by simp [md3, md2, md1, hmIR],
          by simp [md3, md2, md1, hmZ], by simp [md3, md2, md1, hm1]⟩
      · have hdiagf : boolClosure (augAdj R B g) xf xf = false := Bool.eq_false_iff.2 hdiag
        have ed2 := Exec.ifZero_true (B := valBound n) (m := md1) hcb.seq_right.seq_left
          (by omega) (by simp [Stmt.len]; omega) (by simp [md1, hdiagf]) Exec.nop
        have ed3 := Exec.add (P := P) (B := valBound n) (m := md1) hcb.seq_right.seq_right
          (by omega) (by omega) (by omega) (by simp [md1, h1]; omega) (by simp [md1, hN]; omega)
        rw [show md1 rT1 = baseQ n + x * n by simp [md1, h1],
            show md1 rN = n by simp [md1, hN]] at ed3
        let md3 := Function.update md1 rT1 (baseQ n + x * n + n)
        have hmd3B : MemB n md3 := memB_update hmd1B (by omega)
        have hiff : (∀ u : Fin n, u.val < x + 1 → boolClosure (augAdj R B g) u u = false) ↔
            (∀ u : Fin n, u.val < x → boolClosure (augAdj R B g) u u = false) := by
          constructor
          · intro h u hu; exact h u (by omega)
          · intro h u hu
            by_cases hlt : u.val < x
            · exact h u hlt
            · rw [show u = xf from Fin.ext (by dsimp [xf]; omega)]; exact hdiagf
        refine ⟨md3, 2 + ((1 + 0) + 1), by omega, by simpa only [Stmt.seqs, Stmt.len, arrayLoad_len, ifNz_len] using ed1.seq (ed2.seq ed3),
          ⟨hmd3B, by simp [md3, md1, hN], by simp only [md3, Function.update_self]; ring,
           by rw [if_congr hiff rfl rfl]; simp [md3, md1, h0],
           fun a h1 h2 h3 h4 h5 h6 => by dsimp only [md3]; rw [Function.update_of_ne h4, hmd1_eq a h5 h6, hfr a h1 h2 h3 h4 h5 h6]⟩,
          by simp [md3, md1, hmI], by simp [md3, md1, hmIR],
          by simp [md3, md1, hmZ], by simp [md3, md1, hm1]⟩)
  rcases hfor_diag (by simpa [augOuterVStmt, augInnerYStmt, stmtCopyBlock, progFloydWarshall, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc_rest5.seq_right.seq_right) m6
    ⟨⟨hm6B, by simp [m6, m5, hm4N], by simp [m6], by simp [m6, m5],
      fun a _ _ h3 h4 _ _ => by dsimp only [m6, m5]; rw [Function.update_of_ne h4, Function.update_of_ne h3]⟩,
     by simp [m6, m5, hm4N], by simp [m6, m5, hm4Z], by simp [m6, m5, hm41]⟩ with
    ⟨m_end, t_diag, ht_diag, e_diag, ⟨hmendB, _, _, hmendT0, hmendFr⟩, _, _, _, _⟩
  have hseq := e1.seq (e2.seq (e3.seq (e4.seq (e5.seq (e6.seq e_diag)))))
  have hpres_end : ∀ a, a < 30 ∨ (54 ≤ a ∧ a < baseQ n) ∨ baseQ n + n * n ≤ a → m_end a = m0 a := fun a ha => by
    rw [hmendFr a (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega)
        (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega)
        (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega) (by rcases ha with h | ⟨h1, h2⟩ | h <;> omega),
        hm4_pres a ha]
  refine ⟨m_end, t1 + (1 + (t3 + (t4 + (1 + (1 + t_diag))))), ?_,
    by simpa [progBuildAugAndClose, augOuterVStmt, augInnerYStmt, stmtCopyBlock, progFloydWarshall, Stmt.seqs, Stmt.len, Nat.add_assoc] using hseq,
    staticInv_frame hSt hmendB
      (fun r hr => by rw [hpres_end r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega), ← hm0])
      (fun a h1 h2 => by rw [hpres_end a (by right; left; unfold baseR baseAct baseQ at *; omega), ← hm0]),
    fun v => by rw [hpres_end _ (by right; left; unfold baseG baseQ; omega), ← hm0]; exact hPat v,
    fun i j => by rw [hmendFr _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hQ4 i j,
    by simpa [Fin.isLt] using hmendT0, hpres_end⟩
  have h1 : n * (6 + 4) = 10 * n := by ring
  have h2 : 8 * (n * n) + 36 * n * n + 20 * n * n = 64 * n * n := by ring
  have h3 : 12 * n * n * n ≤ 16 * n * n * n := by nlinarith
  have h4 : 64 * n * n ≤ 70 * n * n := by nlinarith
  omega

end DeadlineDPRAM


