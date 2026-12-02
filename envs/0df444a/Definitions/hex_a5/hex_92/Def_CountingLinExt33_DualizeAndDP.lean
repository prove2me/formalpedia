-- Prove2me | Definitions.hex_a5.hex_92.Def_CountingLinExt33_DualizeAndDP
-- name    : CountingLinExt33_DualizeAndDP
-- status  : Definition
-- author  : @ogiekako
-- created : 2026-12-01T14:23:41.247138+00:00
-- url     : https://prove2.me/theorems/a5927fae-c98c-5af6-b870-1847da7014a1
-- title:
--   Dualization and weighted deadline DP RAM wrapper
-- statement:
--   Proves `hoare_dualizeAndDP`: selects an orientation $P' \in \{P, P^{\mathrm{op}}\}$ with $2|\mathrm{upperCore}(P',B)| \le |\mathrm{lowerCore}(P',B)| + |\mathrm{upperCore}(P',B)|$ and runs `progDFSRun` to output $e(P)$.
-- source:
--   STOC 2027 submission #725, Counting Linear Extensions Faster than 2^n, Sections 3-5

import Mathlib
import Definitions.hex_7a.hex_7d.Def_CountingLinExt33_DeadlineDPRAMDFS
import Theorems.hex_39.hex_7f.Thm_CountingLinExt33_duality

set_option autoImplicit false
set_option maxHeartbeats 2000000

/-!
# Shared Dualize-and-Deadline-DP Subroutine (`DualizeAndDP`)

Given `m 0 = n`, strict order matrix `R` at `baseR n`, and antichain indicator `B` at `baseB n`:
1. Runs `progSetupDP` to establish `StaticInv n R B m`.
2. Counts `|upperCore P B|` and `|lowerCore P B|`.
3. If `|lowerCore P B| < |upperCore P B|`, transposes `R` in-place (dualizing `P` to `dualOrder P`),
   so that the active poset `P' ∈ {P, dualOrder P}` satisfies
   `2 * (upperCore P' B).card ≤ (lowerCore P' B).card + (upperCore P' B).card`.
4. Runs `progDFSRun` to compute `extensionCount P' = extensionCount P` in `rAns`.
5. Moves `rAns` to register `0`.

Shared by both `CountingLinExt33.theorem_1` and `CountingLinExt33.deadline_dp_time`.
-/

namespace DualizeAndDP

open MinrankTW CountingLinExt33 CountingLinExt33.Main RAMLib DeadlineDP DeadlineDPRAM
open scoped Classical

/-! ## Program Definitions -/

def countUpLoInnerBody : Stmt :=
  .seqs [
    .arrayLoad rT1 rBaseB rJ rT2,
    .ifNz rZ rT1
      (.seqs [
        .arrayLoad rT2 rT6 rI rT3,
        .ifNz rZ rT2 (.const rT8 1) .nop,
        .arrayLoad rT2 rT7 rJ rT3,
        .ifNz rZ rT2 (.const rT9 1) .nop
      ])
      .nop,
    .add rT6 rT6 rN
  ]

def countUpLoOuterBody : Stmt :=
  .seqs [
    .arrayLoad rT0 rBaseB rI rT1,
    .ifZero rZ rT0
      (.seqs [
        .const rT8 0,
        .const rT9 0,
        stmtMul rT7 rI rN rK rKRem,
        .add rT7 rT7 rBaseR,
        .mov rZ rT6 rBaseR,
        .forRange rZ r1 rJ rJRem rN countUpLoInnerBody,
        .add rT10 rT10 rT8,
        .add rT11 rT11 rT9
      ])
      .nop
  ]

def progCountUpLo : Stmt :=
  .seqs [
    .const rT10 0,
    .const rT11 0,
    .forRange rZ r1 rI rIRem rN countUpLoOuterBody
  ]

def transposeInnerBody : Stmt :=
  .seqs [
    .arrayLoad rT0 rT7 rI rT1,
    .arrayStore rT6 rJ rT0 rT1,
    .add rT7 rT7 rN
  ]

def transposeOuterBody : Stmt :=
  .seqs [
    .mov rZ rT7 rBaseR,
    .forRange rZ r1 rJ rJRem rN transposeInnerBody,
    .add rT6 rT6 rN
  ]

def progTransposeR : Stmt :=
  .seqs [
    .mov rZ rT6 rBaseQ,
    .forRange rZ r1 rI rIRem rN transposeOuterBody,
    stmtCopyBlock rBaseQ rBaseR rNN rI rIRem rT0 rT1
  ]

def progDualizeAndDP : Stmt :=
  .seqs [
    progSetupDP,
    progCountUpLo,
    .sub rT12 rT10 rT11,
    .ifNz rZ rT12 progTransposeR .nop,
    progDFSRun,
    .mov rZ rN rAns
  ]

lemma countUpLoInnerBody_len : countUpLoInnerBody.len = 15 := by decide
lemma countUpLoOuterBody_len : countUpLoOuterBody.len = 39 := by decide
lemma progCountUpLo_len : progCountUpLo.len = 47 := by decide
lemma transposeInnerBody_len : transposeInnerBody.len = 5 := by decide
lemma transposeOuterBody_len : transposeOuterBody.len = 13 := by decide
lemma progTransposeR_len : progTransposeR.len = 30 := by decide

/-! ## Helper Lemmas for `upperCore` and `lowerCore` -/

lemma mem_upperCore_iff {n : ℕ} {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (B : Finset (Fin n)) (x : Fin n) :
    x ∈ upperCore P B ↔ x ∉ B ∧ ∃ v : Fin n, v ∈ B ∧ R v x = true := by
  unfold upperCore successors core
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, hR]
  constructor
  · rintro ⟨v, hvB, hxB, hvx⟩; exact ⟨hxB, v, hvB, hvx⟩
  · rintro ⟨hxB, v, hvB, hvx⟩; exact ⟨v, hvB, hxB, hvx⟩

lemma mem_lowerCore_iff {n : ℕ} {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (B : Finset (Fin n)) (x : Fin n) :
    x ∈ lowerCore P B ↔ x ∉ B ∧ ∃ v : Fin n, v ∈ B ∧ R x v = true := by
  unfold lowerCore predecessors core
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_sdiff, Finset.mem_univ, true_and, hR]
  constructor
  · rintro ⟨v, hvB, hxB, hxv⟩; exact ⟨hxB, v, hvB, hxv⟩
  · rintro ⟨hxB, v, hvB, hxv⟩; exact ⟨v, hvB, hxB, hxv⟩

lemma card_filter_lt_succ {n : ℕ} (p : Fin n → Prop) {k : ℕ} (hk : k < n) :
    (Finset.univ.filter (fun x : Fin n => x.val < k + 1 ∧ p x)).card =
      (Finset.univ.filter (fun x : Fin n => x.val < k ∧ p x)).card +
      (if p ⟨k, hk⟩ then 1 else 0) := by
  let kf : Fin n := ⟨k, hk⟩
  by_cases hpk : p kf
  · have heq : Finset.univ.filter (fun x : Fin n => x.val < k + 1 ∧ p x) =
        insert kf (Finset.univ.filter (fun x : Fin n => x.val < k ∧ p x)) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      constructor
      · rintro ⟨hlt, hpx⟩
        by_cases hxk : x.val < k
        · exact Or.inr ⟨hxk, hpx⟩
        · exact Or.inl (Fin.ext (by dsimp [kf]; omega))
      · rintro (rfl | ⟨hlt, hpx⟩)
        · exact ⟨by dsimp [kf]; omega, hpk⟩
        · exact ⟨by omega, hpx⟩
    rw [heq, Finset.card_insert_of_notMem (by simp [kf]), if_pos hpk]
  · have heq : Finset.univ.filter (fun x : Fin n => x.val < k + 1 ∧ p x) =
        Finset.univ.filter (fun x : Fin n => x.val < k ∧ p x) := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlt, hpx⟩
        by_cases hxk : x.val < k
        · exact ⟨hxk, hpx⟩
        · have : x = kf := Fin.ext (by dsimp [kf]; omega)
          subst this; exact absurd hpx hpk
      · rintro ⟨hlt, hpx⟩; exact ⟨by omega, hpx⟩
    rw [heq, if_neg hpk]; omega

/-! ## Hoare Triples for `progCountUpLo`, `progTransposeR`, `progDualizeAndDP` -/

/-- Hoare triple for `progCountUpLo`: computes `|upperCore P B|` in `rT10` and `|lowerCore P B|` in `rT11`. -/
theorem hoare_countUpLo {P_prog : List Instr} {base n : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v)
    (hbl : base + 60 ≤ valBound n) :
    Hoare P_prog base (valBound n) progCountUpLo
      (fun m => StaticInv n R B m)
      (fun m => StaticInv n R B m ∧
        m rT10 = (upperCore P B).card ∧ m rT11 = (lowerCore P B).card)
      (25 * n * n + 40 * n + 10) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrBR : rBaseR = 8 := rfl; have hrBB : rBaseB = 9 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrK : rK = 34 := rfl; have hrKRem : rKRem = 35 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT2 : rT2 = 38 := rfl; have hrT3 : rT3 = 39 := rfl
  have hrT6 : rT6 = 42 := rfl; have hrT7 : rT7 = 43 := rfl
  have hrT8 : rT8 = 44 := rfl; have hrT9 : rT9 = 45 := rfl
  have hrT10 : rT10 = 46 := rfl; have hrT11 : rT11 = 47 := rfl; have hr2N : r2N = 54 := rfl
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hn1_vb : n + 1 ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hnn_vb : n * n ≤ valBound n := by unfold heapBase at hhb_vb; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbr_vb : baseR n + n * n ≤ valBound n := by unfold baseR heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbb_vb : baseB n + n ≤ valBound n := by unfold baseB heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  intro hc m hSt
  have e1 := Exec.const (P := P_prog) (B := valBound n) (m := m) hc.seq_left (by omega) (by omega)
  let m1 := Function.update m rT10 0
  have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
  have e2 := Exec.const (P := P_prog) (B := valBound n) (m := m1) hc.seq_right.seq_left (by omega) (by omega)
  let m2 := Function.update m1 rT11 0
  have hm2B : MemB n m2 := memB_update hm1B (by omega)
  have hm2_eq : ∀ a, a ≠ rT10 → a ≠ rT11 → m2 a = m a := fun a h1 h2 => by
    dsimp only [m2, m1]; rw [Function.update_of_ne h2, Function.update_of_ne h1]
  have hSt2 : StaticInv n R B m2 := staticInv_frame hSt hm2B
    (fun r hr => hm2_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
    (fun a h1 _ => hm2_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
  have hfor_out := Hoare.forRange (P := P_prog) (base := base + 2) (rZ := rZ) (r1 := r1)
    (idx := rI) (rem := rIRem) (lim := rN) (B := valBound n) (N := n) (stepCap := 25 * n + 34)
    (body := countUpLoOuterBody)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_vb
    (by rw [countUpLoOuterBody_len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun x mx => StaticInv n R B mx ∧
      mx rT10 = (Finset.univ.filter (fun u : Fin n => u.val < x ∧ u ∈ upperCore P B)).card ∧
      mx rT11 = (Finset.univ.filter (fun u : Fin n => u.val < x ∧ u ∈ lowerCore P B)).card)
    (hInv_init := fun mx ⟨hStx, h10, h11⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mx rI 0) rIRem n) :=
        memB_update (memB_update hStx.memB (by omega)) hn_vb
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update mx rI 0) rIRem n a = mx a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hStx hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hheq _ (by omega) (by omega), h10], by rw [hheq _ (by omega) (by omega), h11]⟩)
    (hInv_step := fun x hx mx ⟨hStx, h10, h11⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mx rI (x + 1)) rIRem (n - x - 1)) :=
        memB_update (memB_update hStx.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update mx rI (x + 1)) rIRem (n - x - 1) a = mx a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hStx hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hheq _ (by omega) (by omega), h10], by rw [hheq _ (by omega) (by omega), h11]⟩)
    (hbody := fun x hx hcb mx ⟨⟨hStx, h10, h11⟩, hmI, hmIR, hmZx, hm1x⟩ => by
      let xf : Fin n := ⟨x, hx⟩
      have hBx : mx (baseB n + x) = if xf ∈ B then 1 else 0 := hStx.B_ind xf
      have h10_le : mx rT10 ≤ n := by
        rw [h10]; exact le_trans (Finset.card_le_univ _) (by simp)
      have h11_le : mx rT11 ≤ n := by
        rw [h11]; exact le_trans (Finset.card_le_univ _) (by simp)
      have eb1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := mx) hcb.seq_left
        (by omega) (by omega) (by omega) (by omega)
        (by rw [hStx.rBB_eq]; omega) (by rw [hmI]; omega) (by rw [hStx.rBB_eq, hmI]; omega)
        (by rw [hStx.rBB_eq, hmI, hBx]; split_ifs <;> omega) (by rw [hStx.rBB_eq, hmI]; unfold baseB; omega)
      rw [hStx.rBB_eq, hmI, hBx] at eb1
      let mb1 := Function.update (Function.update mx rT1 (baseB n + x)) rT0 (if xf ∈ B then 1 else 0)
      have hmb1B : MemB n mb1 := memB_update (memB_update hStx.memB (by omega)) (by split_ifs <;> omega)
      have hmb1_eq : ∀ a, a ≠ rT0 → a ≠ rT1 → mb1 a = mx a := fun a h1 h2 => by
        dsimp only [mb1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
      have hSt_b1 : StaticInv n R B mb1 := staticInv_frame hStx hmb1B
        (fun r hr => hmb1_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hmb1_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
      have hc_if := hcb.seq_right
      by_cases hxfB : xf ∈ B
      · have hif := Exec.ifZero_false (B := valBound n) (m := mb1) (m' := mb1) hc_if
          (by omega) (by omega) (by simp [countUpLoInnerBody_len, forRange_len, stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayLoad_len, mov_len]; omega)
          (by simp [mb1, hxfB]) (hmb1B _) (by rw [hmb1_eq rZ (by omega) (by omega), hmZx]) Exec.nop
        have hnotU : xf ∉ upperCore P B := fun h => ((mem_upperCore_iff hR B xf).mp h).1 hxfB
        have hnotL : xf ∉ lowerCore P B := fun h => ((mem_lowerCore_iff hR B xf).mp h).1 hxfB
        exact ⟨mb1, 2 + (1 + 0 + 1), by omega, eb1.seq hif,
          ⟨hSt_b1,
           by rw [hmb1_eq rT10 (by omega) (by omega), h10]
              have hcard := card_filter_lt_succ (fun u : Fin n => u ∈ upperCore P B) hx
              have hne : ¬ (⟨x, hx⟩ : Fin n) ∈ upperCore P B := hnotU
              rw [if_neg hne, add_zero] at hcard; convert hcard.symm,
           by rw [hmb1_eq rT11 (by omega) (by omega), h11]
              have hcard := card_filter_lt_succ (fun u : Fin n => u ∈ lowerCore P B) hx
              have hne : ¬ (⟨x, hx⟩ : Fin n) ∈ lowerCore P B := hnotL
              rw [if_neg hne, add_zero] at hcard; convert hcard.symm⟩,
          by rw [hmb1_eq _ (by omega) (by omega), hmI], by rw [hmb1_eq _ (by omega) (by omega), hmIR],
          hSt_b1.rZ_eq, hSt_b1.r1_eq⟩
      · have hct := hc_if.ifZero_then
        -- const rT8 0; const rT9 0
        have ec1 := Exec.const (P := P_prog) (B := valBound n) (m := mb1) hct.seq_left (by omega) (by omega)
        let mc1 := Function.update mb1 rT8 0
        have hmc1B : MemB n mc1 := memB_update hmb1B (by omega)
        have ec2 := Exec.const (P := P_prog) (B := valBound n) (m := mc1) hct.seq_right.seq_left (by omega) (by omega)
        let mc2 := Function.update mc1 rT9 0
        have hmc2B : MemB n mc2 := memB_update hmc1B (by omega)
        have hmc2_eq : ∀ a, a ≠ rT0 → a ≠ rT1 → a ≠ rT8 → a ≠ rT9 → mc2 a = mx a := fun a h1 h2 h3 h4 => by
          dsimp only [mc2, mc1]; rw [Function.update_of_ne h4, Function.update_of_ne h3, hmb1_eq a h1 h2]
        have hxn_le : x * n + n ≤ n * n := by
          have h1 : (x + 1) * n ≤ n * n := Nat.mul_le_mul_right n hx
          have h2 : (x + 1) * n = x * n + n := by ring
          omega
        -- stmtMul rT7 rI rN rK rKRem
        have hmul := hoare_mul (P := P_prog) (base := base + 2 + 3 + 2 + 2 + 2) (n := n)
          (dst := rT7) (a := rI) (b := rN) (idx := rK) (rem := rKRem) (A := x) (Bv := n) (m0 := mc2)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by decide) (by decide) (by decide) (by decide) (by decide)
          (by omega) hn_vb (by omega)
        rcases hmul (by simpa [Stmt.seqs, Stmt.len, arrayLoad_len, Nat.add_assoc] using hct.seq_right.seq_right.seq_left) mc2
          ⟨hmc2B, by rw [hmc2_eq rZ (by omega) (by omega) (by omega) (by omega), hmZx],
           by rw [hmc2_eq r1 (by omega) (by omega) (by omega) (by omega), hm1x],
           by rw [hmc2_eq rI (by omega) (by omega) (by omega) (by omega), hmI],
           by rw [hmc2_eq rN (by omega) (by omega) (by omega) (by omega), hStx.rN_eq], fun _ => rfl⟩ with
          ⟨mc3, t_mul, ht_mul, e_mul, hmc3B, _, _, hmc3_T7, hmc3Fr⟩
        have hmc3_eq : ∀ a, a ≠ rK → a ≠ rKRem → a ≠ rT0 → a ≠ rT1 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → mc3 a = mx a :=
          fun a h1 h2 h3 h4 h5 h6 h7 => by rw [hmc3Fr a h5 h1 h2, hmc2_eq a h3 h4 h6 h7]
        -- add rT7 rT7 rBaseR
        have hmc3_BR : mc3 rBaseR = baseR n := (hmc3_eq rBaseR (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)).trans hStx.rBR_eq
        have hcr3 := hct.seq_right.seq_right.seq_right
        have ec4 := Exec.add (P := P_prog) (B := valBound n) (m := mc3) hcr3.seq_left
          (by omega) (by omega) (by omega) (by rw [hmc3_T7]; omega) (by rw [hmc3_BR]; unfold baseR; omega)
        rw [hmc3_T7, hmc3_BR] at ec4
        let mc4 := Function.update mc3 rT7 (x * n + baseR n)
        have hmc4B : MemB n mc4 := memB_update hmc3B (by omega)
        -- mov rZ rT6 rBaseR
        have ec5 := Exec.mov (P := P_prog) (B := valBound n) (m := mc4) hcr3.seq_right.seq_left
          (by omega) (by omega) (by omega)
          (by dsimp only [mc4]; rw [Function.update_of_ne (by omega), hmc3_eq rZ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmZx])
          (by dsimp only [mc4]; rw [Function.update_of_ne (by omega), hmc3_BR]; unfold baseR; omega)
        rw [show mc4 rBaseR = baseR n by dsimp only [mc4]; rw [Function.update_of_ne (by omega), hmc3_BR]] at ec5
        let mc5 := Function.update mc4 rT6 (baseR n)
        have hmc5B : MemB n mc5 := memB_update hmc4B (by unfold baseR; omega)
        have hmc5_eq : ∀ a, a ≠ rK → a ≠ rKRem → a ≠ rT0 → a ≠ rT1 → a ≠ rT6 → a ≠ rT7 → a ≠ rT8 → a ≠ rT9 → mc5 a = mx a :=
          fun a h1 h2 h3 h4 h5 h6 h7 h8 => by dsimp only [mc5, mc4]; rw [Function.update_of_ne h5, Function.update_of_ne h6, hmc3_eq a h1 h2 h3 h4 h6 h7 h8]
        have hSt_c5 : StaticInv n R B mc5 := staticInv_frame hStx hmc5B
          (fun r hr => hmc5_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
          (fun a h1 _ => hmc5_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
        -- Inner forRange rJ = 0..n-1
        have hfor_in := Hoare.forRange (P := P_prog) (base := base + 2 + 3 + 2 + 2 + 2 + 8 + 1 + 1)
          (rZ := rZ) (r1 := r1) (idx := rJ) (rem := rJRem) (lim := rN) (B := valBound n) (N := n)
          (stepCap := 15) (body := countUpLoInnerBody)
          (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_vb
          (by rw [countUpLoInnerBody_len]; omega)
          (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          (Inv := fun v mv => StaticInv n R B mv ∧ mv rI = x ∧ mv rIRem = n - x ∧
            mv rT6 = baseR n + v * n ∧ mv rT7 = x * n + baseR n ∧
            mv rT8 = (if ∃ w : Fin n, w.val < v ∧ w ∈ B ∧ R w xf = true then 1 else 0) ∧
            mv rT9 = (if ∃ w : Fin n, w.val < v ∧ w ∈ B ∧ R xf w = true then 1 else 0) ∧
            mv rT10 = mx rT10 ∧ mv rT11 = mx rT11)
          (hInv_init := fun mv ⟨hStv, hIv, hIRv, h6, h7, h8, h9, h10v, h11v⟩ _ _ _ => by
            have hmB' : MemB n (Function.update (Function.update mv rJ 0) rJRem n) :=
              memB_update (memB_update hStv.memB (by omega)) hn_vb
            have hheq : ∀ a, a ≠ rJ → a ≠ rJRem → Function.update (Function.update mv rJ 0) rJRem n a = mv a :=
              fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
            exact ⟨staticInv_frame hStv hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
              (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
              by rw [hheq _ (by omega) (by omega), hIv], by rw [hheq _ (by omega) (by omega), hIRv],
              by rw [hheq _ (by omega) (by omega), h6], by rw [hheq _ (by omega) (by omega), h7],
              by rw [hheq _ (by omega) (by omega), h8], by rw [hheq _ (by omega) (by omega), h9],
              by rw [hheq _ (by omega) (by omega), h10v], by rw [hheq _ (by omega) (by omega), h11v]⟩)
          (hInv_step := fun v hv mv ⟨hStv, hIv, hIRv, h6, h7, h8, h9, h10v, h11v⟩ _ _ _ _ => by
            have hmB' : MemB n (Function.update (Function.update mv rJ (v + 1)) rJRem (n - v - 1)) :=
              memB_update (memB_update hStv.memB (by omega)) (by omega)
            have hheq : ∀ a, a ≠ rJ → a ≠ rJRem → Function.update (Function.update mv rJ (v + 1)) rJRem (n - v - 1) a = mv a :=
              fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
            exact ⟨staticInv_frame hStv hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
              (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
              by rw [hheq _ (by omega) (by omega), hIv], by rw [hheq _ (by omega) (by omega), hIRv],
              by rw [hheq _ (by omega) (by omega), h6], by rw [hheq _ (by omega) (by omega), h7],
              by rw [hheq _ (by omega) (by omega), h8], by rw [hheq _ (by omega) (by omega), h9],
              by rw [hheq _ (by omega) (by omega), h10v], by rw [hheq _ (by omega) (by omega), h11v]⟩)
          (hbody := fun v hv hcb_in mv ⟨⟨hStv, hIv, hIRv, h6, h7, h8, h9, h10v, h11v⟩, hmJ, hmJR, hmZv, hm1v⟩ => by
            let vf : Fin n := ⟨v, hv⟩
            have hvn_le : v * n + n ≤ n * n := by
              have h1 : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
              have h2 : (v + 1) * n = v * n + n := by ring
              omega
            have hBv : mv (baseB n + v) = if vf ∈ B then 1 else 0 := hStv.B_ind vf
            have ei1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := mv) hcb_in.seq_left
              (by omega) (by omega) (by omega) (by omega)
              (by rw [hStv.rBB_eq]; omega) (by rw [hmJ]; omega) (by rw [hStv.rBB_eq, hmJ]; omega)
              (by rw [hStv.rBB_eq, hmJ, hBv]; split_ifs <;> omega) (by rw [hStv.rBB_eq, hmJ]; unfold baseB; omega)
            rw [hStv.rBB_eq, hmJ, hBv] at ei1
            let mv1 := Function.update (Function.update mv rT2 (baseB n + v)) rT1 (if vf ∈ B then 1 else 0)
            have hmv1B : MemB n mv1 := memB_update (memB_update hStv.memB (by omega)) (by split_ifs <;> omega)
            have hmv1_eq : ∀ a, a ≠ rT1 → a ≠ rT2 → mv1 a = mv a := fun a h1 h2 => by
              dsimp only [mv1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
            have hSt_v1 : StaticInv n R B mv1 := staticInv_frame hStv hmv1B
              (fun r hr => hmv1_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
              (fun a h1 _ => hmv1_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
            have hc_ifv := hcb_in.seq_right.seq_left
            have hiffU : (∃ w : Fin n, w.val < v + 1 ∧ w ∈ B ∧ R w xf = true) ↔
                (∃ w : Fin n, w.val < v ∧ w ∈ B ∧ R w xf = true) ∨ (vf ∈ B ∧ R vf xf = true) := by
              constructor
              · rintro ⟨w, hwlt, hwB, hwR⟩
                by_cases hwv : w.val < v
                · exact Or.inl ⟨w, hwv, hwB, hwR⟩
                · have : w = vf := Fin.ext (by dsimp [vf]; omega)
                  subst this; exact Or.inr ⟨hwB, hwR⟩
              · rintro (⟨w, hwlt, hwB, hwR⟩ | ⟨hwB, hwR⟩)
                · exact ⟨w, by omega, hwB, hwR⟩
                · exact ⟨vf, by dsimp [vf]; omega, hwB, hwR⟩
            have hiffL : (∃ w : Fin n, w.val < v + 1 ∧ w ∈ B ∧ R xf w = true) ↔
                (∃ w : Fin n, w.val < v ∧ w ∈ B ∧ R xf w = true) ∨ (vf ∈ B ∧ R xf vf = true) := by
              constructor
              · rintro ⟨w, hwlt, hwB, hwR⟩
                by_cases hwv : w.val < v
                · exact Or.inl ⟨w, hwv, hwB, hwR⟩
                · have : w = vf := Fin.ext (by dsimp [vf]; omega)
                  subst this; exact Or.inr ⟨hwB, hwR⟩
              · rintro (⟨w, hwlt, hwB, hwR⟩ | ⟨hwB, hwR⟩)
                · exact ⟨w, by omega, hwB, hwR⟩
                · exact ⟨vf, by dsimp [vf]; omega, hwB, hwR⟩
            have hbrv : ∃ mv2 t_v, t_v ≤ 12 ∧
                Exec P_prog (base + 2 + 3 + 2 + 2 + 2 + 8 + 1 + 1 + 3 + 2)
                  (Stmt.ifNz rZ rT1 (.seqs [.arrayLoad rT2 rT6 rI rT3, .ifNz rZ rT2 (.const rT8 1) .nop,
                    .arrayLoad rT2 rT7 rJ rT3, .ifNz rZ rT2 (.const rT9 1) .nop]) .nop).len
                  (valBound n) mv1 mv2 t_v ∧
                StaticInv n R B mv2 ∧
                mv2 rT8 = (if ∃ w : Fin n, w.val < v + 1 ∧ w ∈ B ∧ R w xf = true then 1 else 0) ∧
                mv2 rT9 = (if ∃ w : Fin n, w.val < v + 1 ∧ w ∈ B ∧ R xf w = true then 1 else 0) ∧
                (∀ a, a ≠ rT2 → a ≠ rT3 → a ≠ rT8 → a ≠ rT9 → mv2 a = mv1 a) := by
              by_cases hvfB : vf ∈ B
              · have hc_vt := hc_ifv.ifZero_else
                have hmv1_6 : mv1 rT6 = baseR n + v * n := (hmv1_eq rT6 (by omega) (by omega)).trans h6
                have hmv1_I : mv1 rI = x := (hmv1_eq rI (by omega) (by omega)).trans hIv
                have hRvx : mv1 (baseR n + v * n + x) = if R vf xf = true then 1 else 0 := by
                  simpa [vf, xf] using hSt_v1.R_mat vf xf
                have ev1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := mv1) hc_vt.seq_left
                  (by omega) (by omega) (by omega) (by omega)
                  (by rw [hmv1_6]; omega) (by rw [hmv1_I]; omega) (by rw [hmv1_6, hmv1_I]; omega)
                  (by rw [hmv1_6, hmv1_I, hRvx]; split_ifs <;> omega) (by rw [hmv1_6, hmv1_I]; unfold baseR; omega)
                rw [hmv1_6, hmv1_I, hRvx] at ev1
                let ma1 := Function.update (Function.update mv1 rT3 (baseR n + v * n + x)) rT2 (if R vf xf = true then 1 else 0)
                have hma1B : MemB n ma1 := memB_update (memB_update hmv1B (by omega)) (by split_ifs <;> omega)
                have hma1_eq : ∀ a, a ≠ rT2 → a ≠ rT3 → ma1 a = mv1 a := fun a h1 h2 => by
                  dsimp only [ma1]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
                have hifU : ∃ ma2 t_u, t_u ≤ 3 ∧
                    Exec P_prog (base + 2 + 3 + 2 + 2 + 2 + 8 + 1 + 1 + 3 + 2 + 1 + 2)
                      (Stmt.ifNz rZ rT2 (.const rT8 1) .nop).len (valBound n) ma1 ma2 t_u ∧
                    MemB n ma2 ∧
                    ma2 rT8 = (if ∃ w : Fin n, w.val < v + 1 ∧ w ∈ B ∧ R w xf = true then 1 else 0) ∧
                    (∀ a, a ≠ rT8 → ma2 a = ma1 a) := by
                  by_cases hR : R vf xf = true
                  · have ec := Exec.const (P := P_prog) (B := valBound n) (m := ma1) hc_vt.seq_right.seq_left.ifZero_else (by omega) (by omega)
                    let ma2 := Function.update ma1 rT8 1
                    have hma2B : MemB n ma2 := memB_update hma1B (by omega)
                    have hif := Exec.ifZero_false (B := valBound n) (m := ma1) (m' := ma2) hc_vt.seq_right.seq_left
                      (by omega) (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                      (by simp [ma1, hR]) (hma1B _) (by dsimp only [ma2]; rw [Function.update_of_ne (by omega), hma1_eq rZ (by omega) (by omega), hSt_v1.rZ_eq]) ec
                    exact ⟨ma2, 1 + 1 + 1, by omega, by convert hif using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len],
                      hma2B, by dsimp only [ma2]; rw [Function.update_self, if_pos (hiffU.mpr (Or.inr ⟨hvfB, hR⟩))],
                      fun a ha => Function.update_of_ne ha _ _⟩
                  · have hif := Exec.ifZero_true (B := valBound n) (m := ma1) hc_vt.seq_right.seq_left
                      (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                      (by simp [ma1, hR]) Exec.nop
                    exact ⟨ma1, 1 + 0, by omega, by convert hif using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len],
                      hma1B, by rw [hma1_eq rT8 (by omega) (by omega), hmv1_eq rT8 (by omega) (by omega), h8]; exact if_congr (by rw [hiffU]; simp [hR]) rfl rfl,
                      fun _ _ => rfl⟩
                rcases hifU with ⟨ma2, t_u, ht_u, e_u, hma2B, hma2_8, hma2Fr⟩
                have hma2_7 : ma2 rT7 = x * n + baseR n := by rw [hma2Fr rT7 (by omega), hma1_eq rT7 (by omega) (by omega), hmv1_eq rT7 (by omega) (by omega), h7]
                have hma2_J : ma2 rJ = v := by rw [hma2Fr rJ (by omega), hma1_eq rJ (by omega) (by omega), hmv1_eq rJ (by omega) (by omega), hmJ]
                have hRxv : ma2 (x * n + baseR n + v) = if R xf vf = true then 1 else 0 := by
                  have hcomm : x * n + baseR n + v = baseR n + x * n + v := by omega
                  rw [hcomm, hma2Fr _ (by unfold baseR; omega), hma1_eq _ (by unfold baseR; omega) (by unfold baseR; omega)]
                  simpa [xf, vf] using hSt_v1.R_mat xf vf
                have ev3 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := ma2) hc_vt.seq_right.seq_right.seq_left
                  (by omega) (by omega) (by omega) (by omega)
                  (by rw [hma2_7]; omega) (by rw [hma2_J]; omega)
                  (by rw [hma2_7, hma2_J]; omega)
                  (by rw [hma2_7, hma2_J, hRxv]; split_ifs <;> omega) (by rw [hma2_7, hma2_J]; unfold baseR; omega)
                rw [hma2_7, hma2_J, hRxv] at ev3
                let ma3 := Function.update (Function.update ma2 rT3 (x * n + baseR n + v)) rT2 (if R xf vf = true then 1 else 0)
                have hma3B : MemB n ma3 := memB_update (memB_update hma2B (by omega)) (by split_ifs <;> omega)
                have hma3_eq : ∀ a, a ≠ rT2 → a ≠ rT3 → ma3 a = ma2 a := fun a h1 h2 => by
                  dsimp only [ma3]; rw [Function.update_of_ne h1, Function.update_of_ne h2]
                have hifL : ∃ ma4 t_l, t_l ≤ 3 ∧
                    Exec P_prog (base + 2 + 3 + 2 + 2 + 2 + 8 + 1 + 1 + 3 + 2 + 1 + 2 + 3 + 2)
                      (Stmt.ifNz rZ rT2 (.const rT9 1) .nop).len (valBound n) ma3 ma4 t_l ∧
                    MemB n ma4 ∧
                    ma4 rT9 = (if ∃ w : Fin n, w.val < v + 1 ∧ w ∈ B ∧ R xf w = true then 1 else 0) ∧
                    (∀ a, a ≠ rT9 → ma4 a = ma3 a) := by
                  by_cases hR : R xf vf = true
                  · have ec := Exec.const (P := P_prog) (B := valBound n) (m := ma3) hc_vt.seq_right.seq_right.seq_right.ifZero_else (by omega) (by omega)
                    let ma4 := Function.update ma3 rT9 1
                    have hma4B : MemB n ma4 := memB_update hma3B (by omega)
                    have hif := Exec.ifZero_false (B := valBound n) (m := ma3) (m' := ma4) hc_vt.seq_right.seq_right.seq_right
                      (by omega) (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                      (by simp [ma3, hR]) (hma3B _) (by dsimp only [ma4]; rw [Function.update_of_ne (by omega), hma3_eq rZ (by omega) (by omega), hma2Fr rZ (by omega), hma1_eq rZ (by omega) (by omega), hSt_v1.rZ_eq]) ec
                    exact ⟨ma4, 1 + 1 + 1, by omega, by convert hif using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len],
                      hma4B, by dsimp only [ma4]; rw [Function.update_self, if_pos (hiffL.mpr (Or.inr ⟨hvfB, hR⟩))],
                      fun a ha => Function.update_of_ne ha _ _⟩
                  · have hif := Exec.ifZero_true (B := valBound n) (m := ma3) hc_vt.seq_right.seq_right.seq_right
                      (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                      (by simp [ma3, hR]) Exec.nop
                    exact ⟨ma3, 1 + 0, by omega, by convert hif using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len],
                      hma3B, by rw [hma3_eq rT9 (by omega) (by omega), hma2Fr rT9 (by omega), hma1_eq rT9 (by omega) (by omega), hmv1_eq rT9 (by omega) (by omega), h9]; exact if_congr (by rw [hiffL]; simp [hR]) rfl rfl,
                      fun _ _ => rfl⟩
                rcases hifL with ⟨ma4, t_l, ht_l, e_l, hma4B, hma4_9, hma4Fr⟩
                have hma4_eq : ∀ a, a ≠ rT2 → a ≠ rT3 → a ≠ rT8 → a ≠ rT9 → ma4 a = mv1 a := fun a h1 h2 h3 h4 => by
                  rw [hma4Fr a h4, hma3_eq a h1 h2, hma2Fr a h3, hma1_eq a h1 h2]
                have e_seq4 : Exec P_prog (base + 2 + 3 + 2 + 2 + 2 + 8 + 1 + 1 + 3 + 2 + 1)
                    (Stmt.seqs [.arrayLoad rT2 rT6 rI rT3, .ifNz rZ rT2 (.const rT8 1) .nop,
                      .arrayLoad rT2 rT7 rJ rT3, .ifNz rZ rT2 (.const rT9 1) .nop]).len
                    (valBound n) mv1 ma4 (2 + (t_u + (2 + t_l))) := by
                  have e34 := ev3.seq (by convert e_l using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len])
                  have e24 := e_u.seq (by convert e34 using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len])
                  have e14 := ev1.seq (by convert e24 using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len])
                  convert e14 using 1 <;> simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]
                have hifv := Exec.ifZero_false (B := valBound n) (m := mv1) (m' := ma4) hc_ifv
                  (by omega) (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                  (by simp [mv1, hvfB]) (hmv1B _) (by rw [hma4_eq rZ (by omega) (by omega) (by omega) (by omega), hSt_v1.rZ_eq])
                  (by convert e_seq4 using 1; simp [Stmt.len, arrayLoad_len])
                have hSt_a4 : StaticInv n R B ma4 := staticInv_frame hSt_v1 hma4B
                  (fun r hr => hma4_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
                  (fun a h1 _ => hma4_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega))
                exact ⟨ma4, 1 + (2 + (t_u + (2 + t_l))) + 1, by omega,
                  by convert hifv using 1 <;> simp [Stmt.ifNz, Stmt.len, arrayLoad_len], hSt_a4,
                  by rw [hma4Fr rT8 (by omega), hma3_eq rT8 (by omega) (by omega), hma2_8], hma4_9, hma4_eq⟩
              · have hifv := Exec.ifZero_true (B := valBound n) (m := mv1) hc_ifv
                  (by omega) (by simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]; omega)
                  (by simp [mv1, hvfB]) Exec.nop
                exact ⟨mv1, 1 + 0, by omega, by convert hifv using 1 <;> simp [Stmt.ifNz, Stmt.len, arrayLoad_len],
                  hSt_v1,
                  by rw [hmv1_eq rT8 (by omega) (by omega), h8]; exact if_congr (by rw [hiffU]; simp [hvfB]) rfl rfl,
                  by rw [hmv1_eq rT9 (by omega) (by omega), h9]; exact if_congr (by rw [hiffL]; simp [hvfB]) rfl rfl,
                  fun _ _ _ _ _ => rfl⟩
            rcases hbrv with ⟨mv2, t_v, ht_v, e_v, hSt_v2, hmv2_8, hmv2_9, hmv2Fr⟩
            have hmv2_6 : mv2 rT6 = baseR n + v * n := by rw [hmv2Fr rT6 (by omega) (by omega) (by omega) (by omega), hmv1_eq rT6 (by omega) (by omega), h6]
            have ei3 := Exec.add (P := P_prog) (B := valBound n) (m := mv2) hcb_in.seq_right.seq_right
              (by omega) (by omega) (by omega) (by rw [hmv2_6]; omega) (by rw [hSt_v2.rN_eq]; exact hn_vb)
            rw [hmv2_6, hSt_v2.rN_eq] at ei3
            let mv3 := Function.update mv2 rT6 (baseR n + v * n + n)
            have hmv3B : MemB n mv3 := memB_update hSt_v2.memB (by omega)
            have hSt_v3 : StaticInv n R B mv3 := staticInv_frame hSt_v2 hmv3B
              (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
              (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
            have e_in_body := ei1.seq (e_v.seq (by convert ei3 using 1; simp [Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len]))
            refine ⟨mv3, 2 + (t_v + 1), by omega,
              by convert e_in_body using 1 <;> simp [countUpLoInnerBody, Stmt.ifNz, Stmt.seqs, Stmt.len, arrayLoad_len, hStv.r1_eq],
              ⟨hSt_v3,
               by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2Fr rI (by omega) (by omega) (by omega) (by omega), hmv1_eq rI (by omega) (by omega), hIv],
               by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2Fr rIRem (by omega) (by omega) (by omega) (by omega), hmv1_eq rIRem (by omega) (by omega), hIRv],
               by dsimp only [mv3]; rw [Function.update_self]; have : (v + 1) * n = v * n + n := by ring
                  omega,
               by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2Fr rT7 (by omega) (by omega) (by omega) (by omega), hmv1_eq rT7 (by omega) (by omega), h7],
               by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2_8],
               by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2_9],
               by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2Fr rT10 (by omega) (by omega) (by omega) (by omega), hmv1_eq rT10 (by omega) (by omega), h10v],
               by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2Fr rT11 (by omega) (by omega) (by omega) (by omega), hmv1_eq rT11 (by omega) (by omega), h11v]⟩,
              by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2Fr rJ (by omega) (by omega) (by omega) (by omega), hmv1_eq rJ (by omega) (by omega), hmJ],
              by dsimp only [mv3]; rw [Function.update_of_ne (by omega), hmv2Fr rJRem (by omega) (by omega) (by omega) (by omega), hmv1_eq rJRem (by omega) (by omega), hmJR],
              hSt_v3.rZ_eq, hSt_v3.r1_eq⟩)
        rcases hfor_in (by simpa [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayLoad_len, mov_len, Nat.add_assoc] using hcr3.seq_right.seq_right.seq_left) mc5
          ⟨⟨hSt_c5, by rw [hmc5_eq rI (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmI],
            by rw [hmc5_eq rIRem (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega), hmIR],
            by simp [mc5], by dsimp only [mc5]; rw [Function.update_of_ne (by omega)]; simp [mc4],
            by dsimp only [mc5, mc4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmc3Fr rT8 (by omega) (by omega) (by omega)]; dsimp only [mc2]; rw [Function.update_of_ne (by omega)]; simp [mc1],
            by dsimp only [mc5, mc4]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmc3Fr rT9 (by omega) (by omega) (by omega)]; simp [mc2],
            hmc5_eq rT10 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega),
            hmc5_eq rT11 (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)⟩,
           hSt_c5.rN_eq, hSt_c5.rZ_eq, hSt_c5.r1_eq⟩ with
          ⟨mc6, t_in, ht_in, e_in, ⟨hSt_c6, hmc6_I, hmc6_IR, _, _, hmc6_8, hmc6_9, hmc6_10, hmc6_11⟩, _, _, _, _⟩
        have hmc6_8' : mc6 rT8 = if xf ∈ upperCore P B then 1 else 0 := by
          rw [hmc6_8]
          refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro ⟨w, _, hwB, hwR⟩; exact (mem_upperCore_iff hR B xf).mpr ⟨hxfB, w, hwB, hwR⟩
          · intro h; rcases ((mem_upperCore_iff hR B xf).mp h).2 with ⟨w, hwB, hwR⟩; exact ⟨w, w.isLt, hwB, hwR⟩
        have hmc6_9' : mc6 rT9 = if xf ∈ lowerCore P B then 1 else 0 := by
          rw [hmc6_9]
          refine if_congr ⟨?_, ?_⟩ rfl rfl
          · rintro ⟨w, _, hwB, hwR⟩; exact (mem_lowerCore_iff hR B xf).mpr ⟨hxfB, w, hwB, hwR⟩
          · intro h; rcases ((mem_lowerCore_iff hR B xf).mp h).2 with ⟨w, hwB, hwR⟩; exact ⟨w, w.isLt, hwB, hwR⟩
        have h10_le : mx rT10 ≤ n := by
          rw [h10]; exact le_trans (Finset.card_le_univ _) (by simp)
        have h11_le : mx rT11 ≤ n := by
          rw [h11]; exact le_trans (Finset.card_le_univ _) (by simp)
        have hcr6 := hcr3.seq_right.seq_right.seq_right
        have ec7 := Exec.add (P := P_prog) (B := valBound n) (m := mc6) hcr6.seq_left
          (by omega) (by omega) (by omega) (by rw [hmc6_10]; omega) (by rw [hmc6_8']; split_ifs <;> omega)
        rw [hmc6_10, hmc6_8'] at ec7
        let mc7 := Function.update mc6 rT10 (mx rT10 + if xf ∈ upperCore P B then 1 else 0)
        have hmc7B : MemB n mc7 := memB_update hSt_c6.memB (by split_ifs <;> omega)
        have ec8 := Exec.add (P := P_prog) (B := valBound n) (m := mc7) hcr6.seq_right
          (by omega) (by omega) (by omega)
          (by dsimp only [mc7]; rw [Function.update_of_ne (by omega), hmc6_11]; omega)
          (by dsimp only [mc7]; rw [Function.update_of_ne (by omega), hmc6_9']; split_ifs <;> omega)
        rw [show mc7 rT11 = mx rT11 by dsimp only [mc7]; rw [Function.update_of_ne (by omega), hmc6_11],
            show mc7 rT9 = if xf ∈ lowerCore P B then 1 else 0 by dsimp only [mc7]; rw [Function.update_of_ne (by omega), hmc6_9']] at ec8
        let mc8 := Function.update mc7 rT11 (mx rT11 + if xf ∈ lowerCore P B then 1 else 0)
        have hmc8B : MemB n mc8 := memB_update hmc7B (by split_ifs <;> omega)
        have hSt_c8 : StaticInv n R B mc8 := staticInv_frame hSt_c6 hmc8B
          (fun r hr => by dsimp only [mc8, mc7]; rw [Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega), Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega)])
          (fun a h1 _ => by dsimp only [mc8, mc7]; rw [Function.update_of_ne (by unfold baseR at h1; omega), Function.update_of_ne (by unfold baseR at h1; omega)])
        have e_then : Exec P_prog (base + 2 + 3 + 2 + 2)
            (Stmt.seqs [.const rT8 0, .const rT9 0, stmtMul rT7 rI rN rK rKRem, .add rT7 rT7 rBaseR,
              .mov rZ rT6 rBaseR, .forRange rZ r1 rJ rJRem rN countUpLoInnerBody,
              .add rT10 rT10 rT8, .add rT11 rT11 rT9]).len
            (valBound n) mb1 mc8 (1 + (1 + (t_mul + (1 + (1 + (t_in + (1 + 1))))))) := by
          have e78 := ec7.seq ec8
          have e68 := e_in.seq (by convert e78 using 1 <;> simp [countUpLoInnerBody_len, forRange_len, stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayLoad_len, mov_len])
          have e58 := ec5.seq (by convert e68 using 1 <;> simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayLoad_len, mov_len])
          have e48 := ec4.seq (by convert e58 using 1 <;> simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayLoad_len])
          have e38 := e_mul.seq (by convert e48 using 1 <;> simp [stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayLoad_len])
          have e28 := ec2.seq (by convert e38 using 1 <;> simp [Stmt.seqs, Stmt.len, arrayLoad_len])
          have e18 := ec1.seq (by convert e28 using 1 <;> simp [Stmt.seqs, Stmt.len, arrayLoad_len])
          convert e18 using 1 <;> simp [countUpLoInnerBody_len, forRange_len, stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayLoad_len, mov_len, hr1]
        have hif := Exec.ifZero_true (B := valBound n) (m := mb1) hc_if
          (by omega) (by simp [countUpLoInnerBody_len, forRange_len, stmtMul, Stmt.forRange, Stmt.seqs, Stmt.len, arrayLoad_len, mov_len]; omega)
          (by simp [mb1, hxfB]) (by convert e_then using 1; simp [Stmt.len, arrayLoad_len])
        exact ⟨mc8, 2 + (1 + (1 + (1 + (t_mul + (1 + (1 + (t_in + (1 + 1)))))))),
          by have : n * (15 + 4) = 19 * n := (by ring); omega,
          eb1.seq hif,
          ⟨hSt_c8,
           by dsimp only [mc8, mc7]; rw [Function.update_of_ne (by omega), Function.update_self, h10]
              convert (card_filter_lt_succ (fun u : Fin n => u ∈ upperCore P B) hx).symm,
           by dsimp only [mc8]; rw [Function.update_self, h11]
              convert (card_filter_lt_succ (fun u : Fin n => u ∈ lowerCore P B) hx).symm⟩,
          by dsimp only [mc8, mc7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmc6_I],
          by dsimp only [mc8, mc7]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmc6_IR],
          hSt_c8.rZ_eq, hSt_c8.r1_eq⟩)
  rcases hfor_out (by simpa [Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_right) m2
    ⟨⟨hSt2, by dsimp only [m2, m1]; rw [Function.update_of_ne (by omega), Function.update_self]; simp,
      by simp [m2]⟩, hSt2.rN_eq, hSt2.rZ_eq, hSt2.r1_eq⟩ with
    ⟨m3, t_out, ht_out, e_out, ⟨hSt3, h10_3, h11_3⟩, _, _, _, _⟩
  have ht_all : 1 + (1 + t_out) ≤ 25 * n * n + 40 * n + 10 := by
    have : n * (25 * n + 34 + 4) = 25 * n * n + 38 * n := by ring
    omega
  exact ⟨m3, 1 + (1 + t_out), ht_all,
    by convert e1.seq (e2.seq (by convert e_out using 1; simp [Stmt.len])) using 1; simp [progCountUpLo, Stmt.seqs, Stmt.len],
    hSt3,
    by rw [h10_3]; congr 1; ext x; simp [x.isLt],
    by rw [h11_3]; congr 1; ext x; simp [x.isLt]⟩

/-- Hoare triple for `progTransposeR`: replaces `R` at `baseR n` with its transpose `fun u v => R v u`. -/
theorem hoare_transposeR {P_prog : List Instr} {base n : ℕ}
    {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hbl : base + 45 ≤ valBound n) :
    Hoare P_prog base (valBound n) progTransposeR
      (fun m => StaticInv n R B m)
      (fun m => StaticInv n (fun u v => R v u) B m)
      (18 * n * n + 15 * n + 15) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hr1 : r1 = 2 := rfl
  have hrNN : rNN = 3 := rfl; have hrNp1 : rNp1 = 4 := rfl
  have hrKL : rKeyLen = 5 := rfl; have hrRW : rRecW = 6 := rfl
  have hrBR : rBaseR = 8 := rfl; have hrBB : rBaseB = 9 := rfl
  have hrBA : rBaseAct = 10 := rfl; have hrBG : rBaseG = 12 := rfl
  have hrBC : rBaseCh = 13 := rfl; have hrBQ : rBaseQ = 14 := rfl
  have hrBK : rBaseKey = 15 := rfl; have hrHB : rHeapBase = 16 := rfl
  have hrI : rI = 30 := rfl; have hrIRem : rIRem = 31 := rfl
  have hrJ : rJ = 32 := rfl; have hrJRem : rJRem = 33 := rfl
  have hrT0 : rT0 = 36 := rfl; have hrT1 : rT1 = 37 := rfl
  have hrT6 : rT6 = 42 := rfl; have hrT7 : rT7 = 43 := rfl; have hr2N : r2N = 54 := rfl
  have hhb_vb : heapBase n ≤ valBound n := by have := valBound_ge_heapBase n; omega
  have hn_vb : n ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hn1_vb : n + 1 ≤ valBound n := by unfold heapBase at hhb_vb; omega
  have hnn_vb : n * n ≤ valBound n := by unfold heapBase at hhb_vb; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbr_vb : baseR n + n * n ≤ valBound n := by unfold baseR heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbq_vb : baseQ n + n * n ≤ valBound n := by unfold baseQ heapBase at *; have : 2 * n * n = n * n + n * n := (by ring); omega
  have hbr_bq : baseR n + n * n ≤ baseQ n := by unfold baseR baseQ; omega
  intro hc m hSt
  have e1 := Exec.mov (P := P_prog) (B := valBound n) (m := m) hc.seq_left
    (by omega) (by omega) (by omega) hSt.rZ_eq (by rw [hSt.rBQ_eq]; omega)
  rw [hSt.rBQ_eq] at e1
  let m1 := Function.update m rT6 (baseQ n)
  have hm1B : MemB n m1 := memB_update hSt.memB (by omega)
  have hSt1 : StaticInv n R B m1 := staticInv_frame hSt hm1B
    (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
    (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
  have hfor_out := Hoare.forRange (P := P_prog) (base := base + 1) (rZ := rZ) (r1 := r1)
    (idx := rI) (rem := rIRem) (lim := rN) (B := valBound n) (N := n) (stepCap := 9 * n + 8)
    (body := transposeOuterBody)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_vb
    (by rw [transposeOuterBody_len]; omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (Inv := fun u mu => StaticInv n R B mu ∧ mu rT6 = baseQ n + u * n ∧
      ∀ a b : Fin n, a.val < u → mu (baseQ n + a.val * n + b.val) = if R b a then 1 else 0)
    (hInv_init := fun mu ⟨hStu, h6u, hQu⟩ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mu rI 0) rIRem n) :=
        memB_update (memB_update hStu.memB (by omega)) hn_vb
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update mu rI 0) rIRem n a = mu a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hStu hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hheq _ (by omega) (by omega), h6u],
        fun a b ha => by rw [hheq _ (by unfold baseQ; omega) (by unfold baseQ; omega)]; exact hQu a b ha⟩)
    (hInv_step := fun u hu mu ⟨hStu, h6u, hQu⟩ _ _ _ _ => by
      have hmB' : MemB n (Function.update (Function.update mu rI (u + 1)) rIRem (n - u - 1)) :=
        memB_update (memB_update hStu.memB (by omega)) (by omega)
      have hheq : ∀ a, a ≠ rI → a ≠ rIRem → Function.update (Function.update mu rI (u + 1)) rIRem (n - u - 1) a = mu a :=
        fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
      exact ⟨staticInv_frame hStu hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
        (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
        by rw [hheq _ (by omega) (by omega), h6u],
        fun a b ha => by rw [hheq _ (by unfold baseQ; omega) (by unfold baseQ; omega)]; exact hQu a b ha⟩)
    (hbody := fun u hu hcb mu ⟨⟨hStu, h6u, hQu⟩, hmI, hmIR, hmZu, hm1u⟩ => by
      have hun_le : u * n + n ≤ n * n := by
        have h1 : (u + 1) * n ≤ n * n := Nat.mul_le_mul_right n hu
        have h2 : (u + 1) * n = u * n + n := by ring
        omega
      have eb1 := Exec.mov (P := P_prog) (B := valBound n) (m := mu) hcb.seq_left
        (by omega) (by omega) (by omega) hmZu (by rw [hStu.rBR_eq]; unfold baseR; omega)
      rw [hStu.rBR_eq] at eb1
      let mu1 := Function.update mu rT7 (baseR n)
      have hmu1B : MemB n mu1 := memB_update hStu.memB (by unfold baseR; omega)
      have hSt_u1 : StaticInv n R B mu1 := staticInv_frame hStu hmu1B
        (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
        (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
      have hfor_in := Hoare.forRange (P := P_prog) (base := base + 1 + 3 + 1)
        (rZ := rZ) (r1 := r1) (idx := rJ) (rem := rJRem) (lim := rN) (B := valBound n) (N := n)
        (stepCap := 5) (body := transposeInnerBody)
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) hn_vb
        (by rw [transposeInnerBody_len]; omega)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (Inv := fun v mv => StaticInv n R B mv ∧ mv rI = u ∧ mv rIRem = n - u ∧
          mv rT6 = baseQ n + u * n ∧ mv rT7 = baseR n + v * n ∧
          (∀ a b : Fin n, a.val < u → mv (baseQ n + a.val * n + b.val) = if R b a then 1 else 0) ∧
          (∀ b : Fin n, b.val < v → mv (baseQ n + u * n + b.val) = if R b ⟨u, hu⟩ then 1 else 0))
        (hInv_init := fun mv ⟨hStv, hIv, hIRv, h6v, h7v, hQv1, hQv2⟩ _ _ _ => by
          have hmB' : MemB n (Function.update (Function.update mv rJ 0) rJRem n) :=
            memB_update (memB_update hStv.memB (by omega)) hn_vb
          have hheq : ∀ a, a ≠ rJ → a ≠ rJRem → Function.update (Function.update mv rJ 0) rJRem n a = mv a :=
            fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
          exact ⟨staticInv_frame hStv hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
            (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
            by rw [hheq _ (by omega) (by omega), hIv], by rw [hheq _ (by omega) (by omega), hIRv],
            by rw [hheq _ (by omega) (by omega), h6v], by rw [hheq _ (by omega) (by omega), h7v],
            fun a b ha => by rw [hheq _ (by unfold baseQ; omega) (by unfold baseQ; omega)]; exact hQv1 a b ha,
            fun b hb => by rw [hheq _ (by unfold baseQ; omega) (by unfold baseQ; omega)]; exact hQv2 b hb⟩)
        (hInv_step := fun v hv mv ⟨hStv, hIv, hIRv, h6v, h7v, hQv1, hQv2⟩ _ _ _ _ => by
          have hmB' : MemB n (Function.update (Function.update mv rJ (v + 1)) rJRem (n - v - 1)) :=
            memB_update (memB_update hStv.memB (by omega)) (by omega)
          have hheq : ∀ a, a ≠ rJ → a ≠ rJRem → Function.update (Function.update mv rJ (v + 1)) rJRem (n - v - 1) a = mv a :=
            fun a h1 h2 => by rw [Function.update_of_ne h2, Function.update_of_ne h1]
          exact ⟨staticInv_frame hStv hmB' (fun r hr => hheq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega))
            (fun a h1 _ => hheq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega)),
            by rw [hheq _ (by omega) (by omega), hIv], by rw [hheq _ (by omega) (by omega), hIRv],
            by rw [hheq _ (by omega) (by omega), h6v], by rw [hheq _ (by omega) (by omega), h7v],
            fun a b ha => by rw [hheq _ (by unfold baseQ; omega) (by unfold baseQ; omega)]; exact hQv1 a b ha,
            fun b hb => by rw [hheq _ (by unfold baseQ; omega) (by unfold baseQ; omega)]; exact hQv2 b hb⟩)
        (hbody := fun v hv hcb_in mv ⟨⟨hStv, hIv, hIRv, h6v, h7v, hQv1, hQv2⟩, hmJ, hmJR, _, _⟩ => by
          have hvn_le : v * n + n ≤ n * n := by
            have h1 : (v + 1) * n ≤ n * n := Nat.mul_le_mul_right n hv
            have h2 : (v + 1) * n = v * n + n := by ring
            omega
          have hRvu : mv (baseR n + v * n + u) = if R ⟨v, hv⟩ ⟨u, hu⟩ then 1 else 0 := hStv.R_mat ⟨v, hv⟩ ⟨u, hu⟩
          have ei1 := Exec.arrayLoad (P := P_prog) (B := valBound n) (m := mv) hcb_in.seq_left
            (by omega) (by omega) (by omega) (by omega)
            (by rw [h7v]; omega) (by rw [hIv]; omega) (by rw [h7v, hIv]; omega)
            (by rw [h7v, hIv, hRvu]; split_ifs <;> omega) (by rw [h7v, hIv]; unfold baseR; omega)
          rw [h7v, hIv, hRvu] at ei1
          let mv1 := Function.update (Function.update mv rT1 (baseR n + v * n + u)) rT0 (if R ⟨v, hv⟩ ⟨u, hu⟩ then 1 else 0)
          have hmv1B : MemB n mv1 := memB_update (memB_update hStv.memB (by omega)) (by split_ifs <;> omega)
          have hmv1_6 : mv1 rT6 = baseQ n + u * n := by dsimp only [mv1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), h6v]
          have hmv1_J : mv1 rJ = v := by dsimp only [mv1]; rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hmJ]
          have ei2 := Exec.arrayStore (P := P_prog) (B := valBound n) (m := mv1) hcb_in.seq_right.seq_left
            (by omega) (by omega) (by omega) (by omega) (by decide)
            (by rw [hmv1_6]; omega) (by rw [hmv1_J]; omega) (by simp [mv1]; split_ifs <;> omega)
            (by rw [hmv1_6, hmv1_J]; omega)
          rw [hmv1_6, hmv1_J, show mv1 rT0 = if R ⟨v, hv⟩ ⟨u, hu⟩ then 1 else 0 by simp [mv1]] at ei2
          let mv2 := Function.update (Function.update mv1 rT1 (baseQ n + u * n + v)) (baseQ n + u * n + v) (if R ⟨v, hv⟩ ⟨u, hu⟩ then 1 else 0)
          have hmv2B : MemB n mv2 := memB_update (memB_update hmv1B (by omega)) (by split_ifs <;> omega)
          have hmv2_eq : ∀ a, a ≠ rT0 → a ≠ rT1 → a ≠ baseQ n + u * n + v → mv2 a = mv a := fun a h1 h2 h3 => by
            dsimp only [mv2, mv1]; rw [Function.update_of_ne h3, Function.update_of_ne h2, Function.update_of_ne h1, Function.update_of_ne h2]
          have hmv2_7 : mv2 rT7 = baseR n + v * n := (hmv2_eq rT7 (by omega) (by omega) (by unfold baseQ; omega)).trans h7v
          have hmv2_N : mv2 rN = n := (hmv2_eq rN (by omega) (by omega) (by unfold baseQ; omega)).trans hStv.rN_eq
          have ei3 := Exec.add (P := P_prog) (B := valBound n) (m := mv2) hcb_in.seq_right.seq_right
            (by omega) (by omega) (by omega) (by rw [hmv2_7]; omega) (by rw [hmv2_N]; exact hn_vb)
          rw [hmv2_7, hmv2_N] at ei3
          let mv3 := Function.update mv2 rT7 (baseR n + v * n + n)
          have hmv3B : MemB n mv3 := memB_update hmv2B (by omega)
          have hmv3_eq : ∀ a, a ≠ rT0 → a ≠ rT1 → a ≠ rT7 → a ≠ baseQ n + u * n + v → mv3 a = mv a := fun a h1 h2 h3 h4 => by
            dsimp only [mv3]; rw [Function.update_of_ne h3, hmv2_eq a h1 h2 h4]
          have hSt_v3 : StaticInv n R B mv3 := staticInv_frame hStv hmv3B
            (fun r hr => hmv3_eq r (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) (by unfold baseQ; rcases hr with ⟨_, _, _⟩ | _ <;> omega))
            (fun a h1 h2 => hmv3_eq a (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseR at h1; omega) (by unfold baseAct baseQ at *; omega))
          exact ⟨mv3, 2 + (2 + 1), le_rfl, ei1.seq (ei2.seq ei3),
            ⟨hSt_v3,
             (hmv3_eq rI (by omega) (by omega) (by omega) (by unfold baseQ; omega)).trans hIv,
             (hmv3_eq rIRem (by omega) (by omega) (by omega) (by unfold baseQ; omega)).trans hIRv,
             (hmv3_eq rT6 (by omega) (by omega) (by omega) (by unfold baseQ; omega)).trans h6v,
             by dsimp only [mv3]; rw [Function.update_self]; have : (v + 1) * n = v * n + n := (by ring)
                omega,
             fun a b ha => by
               have hne : baseQ n + a.val * n + b.val ≠ baseQ n + u * n + v := by
                 have h1 : (a.val + 1) * n ≤ u * n := Nat.mul_le_mul_right n ha
                 have h2 : (a.val + 1) * n = a.val * n + n := by ring
                 have := b.isLt; omega
               rw [hmv3_eq _ (by unfold baseQ; omega) (by unfold baseQ; omega) (by unfold baseQ; omega) hne]; exact hQv1 a b ha,
             fun b hb => by
               by_cases hbv : b.val = v
               · have hbe : b = ⟨v, hv⟩ := Fin.ext hbv
                 subst hbe; dsimp only [mv3]; rw [Function.update_of_ne (by unfold baseQ; omega)]; simp [mv2]
               · rw [hmv3_eq _ (by unfold baseQ; omega) (by unfold baseQ; omega) (by unfold baseQ; omega) (by omega)]; exact hQv2 b (by omega)⟩,
            (hmv3_eq rJ (by omega) (by omega) (by omega) (by unfold baseQ; omega)).trans hmJ,
            (hmv3_eq rJRem (by omega) (by omega) (by omega) (by unfold baseQ; omega)).trans hmJR,
            hSt_v3.rZ_eq, hSt_v3.r1_eq⟩)
      rcases hfor_in (by simpa [Stmt.seqs, Stmt.len, mov_len, Nat.add_assoc] using hcb.seq_right.seq_left) mu1
        ⟨⟨hSt_u1, by dsimp only [mu1]; rw [Function.update_of_ne (by omega), hmI],
          by dsimp only [mu1]; rw [Function.update_of_ne (by omega), hmIR],
          by dsimp only [mu1]; rw [Function.update_of_ne (by omega), h6u], by simp [mu1],
          fun a b ha => by dsimp only [mu1]; rw [Function.update_of_ne (by unfold baseQ; omega)]; exact hQu a b ha,
          fun _ hb => absurd hb (Nat.not_lt_zero _)⟩,
         hSt_u1.rN_eq, hSt_u1.rZ_eq, hSt_u1.r1_eq⟩ with
        ⟨mu2, t_in, ht_in, e_in, ⟨hSt_u2, hmu2_I, hmu2_IR, hmu2_6, _, hmu2_Q1, hmu2_Q2⟩, _, _, _, _⟩
      have eb3 := Exec.add (P := P_prog) (B := valBound n) (m := mu2) hcb.seq_right.seq_right
        (by omega) (by omega) (by omega) (by rw [hmu2_6]; omega) (by rw [hSt_u2.rN_eq]; exact hn_vb)
      rw [hmu2_6, hSt_u2.rN_eq] at eb3
      let mu3 := Function.update mu2 rT6 (baseQ n + u * n + n)
      have hmu3B : MemB n mu3 := memB_update hSt_u2.memB (by omega)
      have hSt_u3 : StaticInv n R B mu3 := staticInv_frame hSt_u2 hmu3B
        (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
        (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
      exact ⟨mu3, 1 + (t_in + 1), by omega,
        by convert eb1.seq (e_in.seq (by convert eb3 using 1; simp [transposeInnerBody_len, forRange_len, Stmt.len, mov_len])) using 1 <;> simp [transposeOuterBody, transposeInnerBody_len, forRange_len, Stmt.seqs, Stmt.len, mov_len, hSt_u2.r1_eq],
        ⟨hSt_u3, by dsimp only [mu3]; rw [Function.update_self]; have : (u + 1) * n = u * n + n := (by ring)
                    omega,
         fun a b ha => by
           dsimp only [mu3]; rw [Function.update_of_ne (by unfold baseQ; omega)]
           by_cases hau : a.val < u
           · exact hmu2_Q1 a b hau
           · have hae : a = ⟨u, hu⟩ := Fin.ext (by dsimp; omega)
             subst hae; exact hmu2_Q2 b b.isLt⟩,
        by dsimp only [mu3]; rw [Function.update_of_ne (by omega), hmu2_I],
        by dsimp only [mu3]; rw [Function.update_of_ne (by omega), hmu2_IR],
        hSt_u3.rZ_eq, hSt_u3.r1_eq⟩)
  rcases hfor_out (by simpa [Stmt.seqs, Stmt.len, mov_len, Nat.add_assoc] using hc.seq_right.seq_left) m1
    ⟨⟨hSt1, by simp [m1], fun _ _ ha => absurd ha (Nat.not_lt_zero _)⟩, hSt1.rN_eq, hSt1.rZ_eq, hSt1.r1_eq⟩ with
    ⟨m2, t_out, ht_out, e_out, ⟨hSt2, _, hm2Q⟩, _, _, _, _⟩
  -- stmtCopyBlock rBaseQ rBaseR rNN rI rIRem rT0 rT1
  have hcb := hoare_copyBlock (P := P_prog) (base := base + 1 + 19) (n := n)
    (srcReg := rBaseQ) (dstReg := rBaseR) (lenReg := rNN) (idx := rI) (rem := rIRem) (tVal := rT0) (tAddr := rT1)
    (N := n * n) (srcAddr := baseQ n) (dstAddr := baseR n) (m0 := m2)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by unfold baseQ; omega) (by unfold baseR; omega) hbq_vb hbr_vb (Or.inr hbr_bq)
  rcases hcb (by simpa [transposeOuterBody_len, forRange_len, Stmt.seqs, Stmt.len, mov_len, Nat.add_assoc] using hc.seq_right.seq_right) m2
    ⟨hSt2.memB, hSt2.rZ_eq, hSt2.r1_eq, hSt2.rBQ_eq, hSt2.rBR_eq, hSt2.rNN_eq, fun _ => rfl⟩ with
    ⟨m3, t_cb, ht_cb, e_cb, hm3B, _, _, _, _, _, hm3_dst, hm3Fr⟩
  have hSt3 : StaticInv n (fun u v => R v u) B m3 := {
    memB := hm3B
    rN_eq := (hm3Fr rN (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rN_eq
    rZ_eq := (hm3Fr rZ (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rZ_eq
    r1_eq := (hm3Fr r1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.r1_eq
    rNN_eq := (hm3Fr rNN (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rNN_eq
    rNp1_eq := (hm3Fr rNp1 (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rNp1_eq
    r2N_eq := (hm3Fr r2N (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.r2N_eq
    rKL_eq := (hm3Fr rKeyLen (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rKL_eq
    rRW_eq := (hm3Fr rRecW (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rRW_eq
    rBR_eq := (hm3Fr rBaseR (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rBR_eq
    rBB_eq := (hm3Fr rBaseB (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rBB_eq
    rBA_eq := (hm3Fr rBaseAct (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rBA_eq
    rBG_eq := (hm3Fr rBaseG (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rBG_eq
    rBC_eq := (hm3Fr rBaseCh (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rBC_eq
    rBQ_eq := (hm3Fr rBaseQ (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rBQ_eq
    rBK_eq := (hm3Fr rBaseKey (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rBK_eq
    rHB_eq := (hm3Fr rHeapBase (by omega) (by omega) (by omega) (by omega) (Or.inl (by unfold baseR; omega))).trans hSt2.rHB_eq
    R_mat := fun u v => by
      have huv : u.val * n + v.val < n * n := by
        have h1 : (u.val + 1) * n ≤ n * n := Nat.mul_le_mul_right n u.isLt
        have h2 : (u.val + 1) * n = u.val * n + n := by ring
        have := v.isLt; omega
      rw [show baseR n + u.val * n + v.val = baseR n + (u.val * n + v.val) by omega,
          hm3_dst (u.val * n + v.val) huv,
          show baseQ n + (u.val * n + v.val) = baseQ n + u.val * n + v.val by omega]
      exact hm2Q u v u.isLt
    B_ind := fun u => by
      rw [hm3Fr _ (by unfold baseB; omega) (by unfold baseB; omega) (by unfold baseB; omega) (by unfold baseB; omega) (Or.inr (by unfold baseR baseB; omega))]
      exact hSt2.B_ind u
  }
  have ht_all : 1 + (t_out + t_cb) ≤ 18 * n * n + 15 * n + 15 := by
    have h1 : n * (9 * n + 8 + 4) = 9 * n * n + 12 * n := by ring
    have h2 : 8 * (n * n) = 8 * n * n := by ring
    have h3 : 9 * n * n + 8 * n * n ≤ 18 * n * n := by nlinarith
    omega
  exact ⟨m3, 1 + (t_out + t_cb), ht_all,
    by convert e1.seq (e_out.seq (by convert e_cb using 1; simp [transposeOuterBody_len, forRange_len, Stmt.len, mov_len])) using 1; simp [progTransposeR, Stmt.seqs, Stmt.len, mov_len],
    hSt3⟩

private lemma extensionCount_le_valBound {n : ℕ} (P : PartialOrder (Fin n)) :
    extensionCount P ≤ valBound n := by
  have h1 : extensionCount P ≤ n.factorial := by
    unfold extensionCount
    have hsub : (@FCP.Order.LinearExtensions (Fin n) _ P) ⊆ Set.univ := Set.subset_univ _
    calc (@FCP.Order.LinearExtensions (Fin n) _ P).ncard
        ≤ (Set.univ : Set (Fin n ≃ Fin (Fintype.card (Fin n)))).ncard :=
          Set.ncard_le_ncard hsub (Set.toFinite _)
      _ = Fintype.card (Fin n ≃ Fin (Fintype.card (Fin n))) := by
          rw [Set.ncard_univ, Nat.card_eq_fintype_card]
      _ = Fintype.card (Equiv.Perm (Fin n)) := by
          simp only [Fintype.card_fin]
      _ = n.factorial := by simp [Fintype.card_perm]
  have h2 : ∀ m : ℕ, m.factorial ≤ (m + 1) ^ m := by
    intro m
    induction m with
    | zero => simp
    | succ k ih =>
      rw [Nat.factorial_succ, pow_succ]
      have hpow : (k + 1) ^ k ≤ (k + 2) ^ k := Nat.pow_le_pow_left (by omega) k
      calc (k + 1) * k.factorial ≤ (k + 1) * (k + 1) ^ k := Nat.mul_le_mul_left _ ih
        _ ≤ (k + 1) * (k + 2) ^ k := Nat.mul_le_mul_left _ hpow
        _ = (k + 2) ^ k * (k + 1) := by ring
        _ ≤ (k + 2) ^ k * (k + 2) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (n + 1) ^ n ≤ (n + 2) ^ (3 * n + 8) := by
    calc (n + 1) ^ n ≤ (n + 2) ^ n := Nat.pow_le_pow_left (by omega) n
      _ ≤ (n + 2) ^ (3 * n + 8) := Nat.pow_le_pow_right (by omega) (by omega)
  have h4 : (n + 2) ^ (3 * n + 8) ≤ valBound n := by
    unfold valBound; omega
  exact le_trans h1 (le_trans (h2 n) (le_trans h3 h4))

lemma progSetupDP_len_da : progSetupDP.len = 24 := by decide
lemma progDFSRun_len_da : progDFSRun.len = 746 := by decide
lemma progDualizeAndDP_len : progDualizeAndDP.len = 851 := by decide

/-- Top-level Hoare triple for `progDualizeAndDP`:
    automatically dualizes `P` if `|lowerCore P B| < |upperCore P B|` and runs `progDFSRun`,
    returning `extensionCount P` in register `0` in `O(n^5 * (1 + totalStates P' B))` steps. -/
theorem hoare_dualizeAndDP {P_prog : List Instr} {base n : ℕ}
    {P : PartialOrder (Fin n)} {R : Fin n → Fin n → Bool} {B : Finset (Fin n)}
    (hR : ∀ u v, R u v = true ↔ P.lt u v) (hB : Antichain P B)
    (hbl : base + 1200 ≤ valBound n) :
    ∃ (P' : PartialOrder (Fin n)),
      (P' = P ∨ P' = dualOrder P) ∧
      2 * (upperCore P' B).card ≤ (lowerCore P' B).card + (upperCore P' B).card ∧
      Hoare P_prog base (valBound n) progDualizeAndDP
        (fun m => MemB n m ∧ m rN = n ∧
          (∀ u v : Fin n, m (baseR n + u.val * n + v.val) = if R u v then 1 else 0) ∧
          (∀ u : Fin n, m (baseB n + u.val) = if u ∈ B then 1 else 0))
        (fun m => m 0 = extensionCount P)
        ((1 + totalStates P' B) * (17 * n ^ 5 + 180 * n ^ 4 + 800 * n ^ 3 + 1500 * n ^ 2 + 1200 * n + 600) +
          60 * n * n + 120 * n + 100) := by
  have hB1000 := valBound_ge_1000 n
  have hrN : rN = 0 := rfl; have hrZ : rZ = 1 := rfl; have hrAns : rAns = 7 := rfl
  have hrT10 : rT10 = 46 := rfl; have hrT11 : rT11 = 47 := rfl; have hrT12 : rT12 = 48 := rfl
  have hr2N : r2N = 54 := rfl
  have hdu := duality n P B
  have hec_vb : extensionCount P ≤ valBound n := extensionCount_le_valBound P
  by_cases hcmp : (lowerCore P B).card < (upperCore P B).card
  · refine ⟨dualOrder P, Or.inr rfl, ?_, ?_⟩
    · rw [hdu.2.2.1, hdu.2.2.2.1]; omega
    · intro hc m ⟨hmB, hmN, hR_enc, hB_enc⟩
      have hsu := hoare_setupDP (P_prog := P_prog) (base := base) (n := n) (R := R) (B := B) (m0 := m) (by omega)
      rcases hsu hc.seq_left m ⟨hmB, hmN, hR_enc, hB_enc, fun _ => rfl⟩ with ⟨m1, t_su, ht_su, e_su, hSt1, _, _⟩
      have hcnt := hoare_countUpLo (P_prog := P_prog) (base := base + 24) (n := n) (P := P) (R := R) (B := B) hR (by omega)
      rcases hcnt (by simpa [progSetupDP_len_da, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_left) m1 hSt1 with
        ⟨m2, t_cnt, ht_cnt, e_cnt, hSt2, hm2_10, hm2_11⟩
      have hc2 := hc.seq_right.seq_right
      have esub := Exec.sub (P := P_prog) (B := valBound n) (m := m2) hc2.seq_left
        (by omega) (by omega) (by omega) (hSt2.memB _) (hSt2.memB _)
      rw [hm2_10, hm2_11] at esub
      let m3 := Function.update m2 rT12 ((upperCore P B).card - (lowerCore P B).card)
      have hm3B : MemB n m3 := memB_update hSt2.memB (by have := Finset.card_le_univ (upperCore P B); have := valBound_ge_heapBase n; unfold heapBase at this; simp at *; omega)
      have hSt3 : StaticInv n R B m3 := staticInv_frame hSt2 hm3B
        (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
        (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
      have htr := hoare_transposeR (P_prog := P_prog) (base := base + 24 + 47 + 1 + 1) (n := n) (R := R) (B := B) (by omega)
      rcases htr (by simpa [progSetupDP_len_da, progCountUpLo_len, Stmt.ifNz, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc2.seq_right.seq_left.ifZero_else) m3 hSt3 with
        ⟨m4, t_tr, ht_tr, e_tr, hSt4⟩
      have hif := Exec.ifZero_false (B := valBound n) (m := m3) (m' := m4) hc2.seq_right.seq_left
        (by omega) (by omega) (by simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, Stmt.ifNz, Stmt.seqs, Stmt.len]; omega)
        (by simp [m3]; omega) (hm3B _) hSt4.rZ_eq e_tr
      have hR_dual : ∀ u v, R v u = true ↔ (dualOrder P).lt u v := fun u v => by
        rw [hR v u]; rfl
      have hdfs := hoare_dfsRun (P_prog := P_prog) (base := base + 24 + 47 + 1 + 32) (n := n)
        (P := dualOrder P) (R := fun u v => R v u) (B := B) hR_dual (hdu.2.1.mpr hB) (by omega)
      rcases hdfs (by simpa [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, Stmt.ifNz, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc2.seq_right.seq_right.seq_left) m4 hSt4 with
        ⟨m5, t_dfs, ht_dfs, e_dfs, hm5Ans, hm5Z⟩
      have hm5Ans' : m5 rAns = extensionCount P := hm5Ans.trans hdu.1
      have emov := Exec.mov (P := P_prog) (B := valBound n) (m := m5) hc2.seq_right.seq_right.seq_right
        (by omega) (by omega) (by omega) hm5Z (by rw [hm5Ans']; exact hec_vb)
      rw [hm5Ans'] at emov
      refine ⟨Function.update m5 rN (extensionCount P), t_su + (t_cnt + (1 + ((1 + t_tr + 1) + (t_dfs + 1)))), ?_, ?_, by simp [hrN]⟩
      · have : 25 * n * n + 18 * n * n + 16 * n * n ≤ 60 * n * n := by nlinarith
        omega
      · convert e_su.seq (by convert e_cnt.seq (by convert esub.seq (hif.seq (by convert e_dfs.seq (by convert emov using 1; simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len]) using 1; simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len])) using 1; simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len]) using 1; simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len]) using 1
        simp [progDualizeAndDP, progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len, mov_len, hrZ]
  · refine ⟨P, Or.inl rfl, by omega, ?_⟩
    intro hc m ⟨hmB, hmN, hR_enc, hB_enc⟩
    have hsu := hoare_setupDP (P_prog := P_prog) (base := base) (n := n) (R := R) (B := B) (m0 := m) (by omega)
    rcases hsu hc.seq_left m ⟨hmB, hmN, hR_enc, hB_enc, fun _ => rfl⟩ with ⟨m1, t_su, ht_su, e_su, hSt1, _, _⟩
    have hcnt := hoare_countUpLo (P_prog := P_prog) (base := base + 24) (n := n) (P := P) (R := R) (B := B) hR (by omega)
    rcases hcnt (by simpa [progSetupDP_len_da, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc.seq_right.seq_left) m1 hSt1 with
      ⟨m2, t_cnt, ht_cnt, e_cnt, hSt2, hm2_10, hm2_11⟩
    have hc2 := hc.seq_right.seq_right
    have esub := Exec.sub (P := P_prog) (B := valBound n) (m := m2) hc2.seq_left
      (by omega) (by omega) (by omega) (hSt2.memB _) (hSt2.memB _)
    rw [hm2_10, hm2_11] at esub
    let m3 := Function.update m2 rT12 ((upperCore P B).card - (lowerCore P B).card)
    have hm3B : MemB n m3 := memB_update hSt2.memB (by omega)
    have hSt3 : StaticInv n R B m3 := staticInv_frame hSt2 hm3B
      (fun r hr => Function.update_of_ne (by rcases hr with ⟨_, _, _⟩ | _ <;> omega) _ _)
      (fun a h1 _ => Function.update_of_ne (by unfold baseR at h1; omega) _ _)
    have hif := Exec.ifZero_true (B := valBound n) (m := m3) hc2.seq_right.seq_left
      (by omega) (by simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, Stmt.ifNz, Stmt.seqs, Stmt.len]; omega)
      (by simp [m3]; omega) Exec.nop
    have hdfs := hoare_dfsRun (P_prog := P_prog) (base := base + 24 + 47 + 1 + 32) (n := n)
      (P := P) (R := R) (B := B) hR hB (by omega)
    rcases hdfs (by simpa [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, Stmt.ifNz, Stmt.seqs, Stmt.len, Nat.add_assoc] using hc2.seq_right.seq_right.seq_left) m3 hSt3 with
      ⟨m5, t_dfs, ht_dfs, e_dfs, hm5Ans, hm5Z⟩
    have emov := Exec.mov (P := P_prog) (B := valBound n) (m := m5) hc2.seq_right.seq_right.seq_right
      (by omega) (by omega) (by omega) hm5Z (by rw [hm5Ans]; exact hec_vb)
    rw [hm5Ans] at emov
    refine ⟨Function.update m5 rN (extensionCount P), t_su + (t_cnt + (1 + ((1 + 0) + (t_dfs + 1)))), ?_, ?_, by simp [hrN]⟩
    · have : 25 * n * n + 16 * n * n ≤ 60 * n * n := by nlinarith
      omega
    · convert e_su.seq (by convert e_cnt.seq (by convert esub.seq (hif.seq (by convert e_dfs.seq (by convert emov using 1; simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len]) using 1; simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len])) using 1; simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len]) using 1; simp [progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len]) using 1
      simp [progDualizeAndDP, progSetupDP_len_da, progCountUpLo_len, progTransposeR_len, progDFSRun_len_da, Stmt.ifNz, Stmt.seqs, Stmt.len, mov_len, hrZ]

end DualizeAndDP


