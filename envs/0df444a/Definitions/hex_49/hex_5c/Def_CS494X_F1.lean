-- Prove2me | Definitions.hex_49.hex_5c.Def_CS494X_F1
-- name    : CS494X_F1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:06.056138+00:00
-- url     : https://prove2.me/theorems/495c7f9b-074f-5748-bf77-c46dd05e8c7c
-- title:
--   Catalytic sorting machine library, part F1
-- statement:
--   Part of the machine-checked library behind the fast catalytic sorting algorithm (Corollary 1.3 / Corollary 3.3 of the source).
--
--   The library builds the algorithm on the source's three-index-tape catalytic machine model in layers:
--
--   1. a structured-code compiler with exact step counts;
--   2. a word machine with $112$ words of $W$ bits, whose word operations cost $O(W+S)$ machine steps, together with block moves of $W$ bits between the input or catalytic tape and a word;
--   3. a generic SIMD evaluator for layered vector circuits of symmetric gates, based on Cook's register recursion;
--   4. a sorting vector circuit made of a recursive columnsort network and a constant-depth comparator;
--   5. a clean-memory sorting routine for very long keys.
--
--   This unit contains definitions and supporting lemmas only. The final theorem imports the last unit of the chain.
-- source:
--   Morrison Orozco, Sheffield, Williams, Computing faster with a full memory, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/494.pdf, Section 3.3 (Corollary 1.3 / 3.3, fast catalytic sorting)

import Definitions.hex_52.hex_d2.Def_CS494X_D2
import Definitions.hex_c0.hex_f0.Def_CS494X_C2

set_option maxHeartbeats 4000000


section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def Hi (d : Wd) (j : Wd) : Prop := j = d ∨ (36 ≤ j.val ∧ j.val ≤ 38)
section
variable {x : List Bool} {W S : ℕ}
def logP (d a : Wd) : Prog := seqs [opsP [.copy 36 a, .zero d, .shr 36 36, .nez 37 36],
  .loop 37 (opsP [.inc d, .shr 36 36, .nez 37 36])]
theorem logP_fw (d a : Wd) (h36 : d ≠ 36) (h37 : d ≠ 37) (s : St) (hA : s.w a < 2 ^ W)
    (hW1 : 1 ≤ W) :
    Fw x W S (logP d a) s (fun s' => Fr (Hi d) s s' ∧ s'.w d = Nat.log 2 (s.w a))
      ((W + 2) * (4 * opCost W S)) := by
  have hctl := ctl_le_op W S
  obtain ⟨A, hAdef⟩ : ∃ A, s.w a = A := ⟨_, rfl⟩
  rw [hAdef] at hA ⊢
  refine fw_seq_le (c2 := (W + 1) * (4 * opCost W S)) (ops_fw_le (Hi d) 4
    [.copy 36 a, .zero d, .shr 36 36, .nez 37 36]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;> simp [OkOp, Hi],
      rfl, by simp, le_rfl⟩ s) ?_
    (by rw [show (W + 2) * (4 * opCost W S) = 4 * opCost W S + (W + 1) * (4 * opCost W S) by ring])
  rintro s1 ⟨rfl, hf1⟩
  have e36 : (applyAll x W [.copy 36 a, .zero d, .shr 36 36, .nez 37 36] s).w 36 = A / 2 := by
    simp [applyAll_cons, Op.apply, Ne.symm h36, hAdef]
  have ed : (applyAll x W [.copy 36 a, .zero d, .shr 36 36, .nez 37 36] s).w d = 0 := by
    simp [applyAll_cons, Op.apply, h36, h37]
  have e37 : (applyAll x W [.copy 36 a, .zero d, .shr 36 36, .nez 37 36] s).w 37 =
      if A / 2 = 0 then 0 else 1 := by
    simp [applyAll_cons, Op.apply, Ne.symm h37, Ne.symm h36, hAdef]
  set s1 := applyAll x W [.copy 36 a, .zero d, .shr 36 36, .nez 37 36] s with hs1
  let I : St → Prop := fun u => Fr (Hi d) s u ∧ u.w 36 = A / 2 ^ (u.w d + 1) ∧
    2 ^ u.w d ≤ max A 1 ∧ u.w 37 = (if u.w 36 = 0 then 0 else 1) ∧ u.w d < W
  have hI0 : I s1 := ⟨hf1, by rw [e36, ed]; simp, by rw [ed]; simp, by rw [e37, e36],
    by rw [ed]; omega⟩
  refine fw_mono (fw_loop (k := 37) I (fun u => W - u.w d) (3 * opCost W S) hI0 ?_) ?_ ?_
  · intro u ⟨hf, h36u, hpw, h37u, hdW⟩ hodd
    have hne : u.w 36 ≠ 0 := by intro h; rw [h37u, if_pos h] at hodd; simp at hodd
    have hle : 2 ^ (u.w d + 1) ≤ A := by
      by_contra hc
      have : A / 2 ^ (u.w d + 1) = 0 := Nat.div_eq_of_lt (by omega)
      exact hne (h36u.trans this)
    have hdW' : u.w d + 1 < W := by
      by_contra hc
      have : 2 ^ W ≤ 2 ^ (u.w d + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    have hdlt : u.w d + 1 < 2 ^ W := lt_trans hdW' Nat.lt_two_pow_self
    refine fw_mono (ops_fw_le (Hi d) 3 [.inc d, .shr 36 36, .nez 37 36]
      ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> simp [OkOp, Hi],
        rfl, by simp, le_rfl⟩ u) ?_ le_rfl
    rintro u' ⟨rfl, hf'⟩
    have v1 : (applyAll x W [.inc d, .shr 36 36, .nez 37 36] u).w d = u.w d + 1 := by
      simp [applyAll_cons, Op.apply, h36, h37]; exact Nat.mod_eq_of_lt hdlt
    have v2 : (applyAll x W [.inc d, .shr 36 36, .nez 37 36] u).w 36 = u.w 36 / 2 := by
      simp [applyAll_cons, Op.apply, Ne.symm h36]
    have v3 : (applyAll x W [.inc d, .shr 36 36, .nez 37 36] u).w 37 =
        if u.w 36 / 2 = 0 then 0 else 1 := by
      simp [applyAll_cons, Op.apply, Ne.symm h37, Ne.symm h36]
    refine ⟨⟨hf.trans hf', ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [v2, v1, h36u, Nat.div_div_eq_div_mul, ← pow_succ]
    · rw [v1]; exact le_trans hle (le_max_left _ _)
    · rw [v3, v2]
    · rw [v1]; exact hdW'
    · show W - _ < W - _
      rw [v1]; omega
  · rintro u ⟨⟨hf, h36u, hpw, h37u, hdW⟩, h0⟩
    refine ⟨hf, ?_⟩
    have hz : u.w 36 = 0 := by
      by_contra hc; rw [h37u, if_neg hc] at h0; simp at h0
    rw [hz] at h36u
    have hlt : A < 2 ^ (u.w d + 1) := by
      by_contra hc
      have : 1 ≤ A / 2 ^ (u.w d + 1) := (Nat.one_le_div_iff (by positivity)).2 (by omega)
      omega
    rcases Nat.eq_zero_or_pos A with hA0 | hA0
    · rw [hA0]; simp
      rw [hA0] at hpw; simp at hpw
      by_contra hc
      have : 2 ^ 1 ≤ 2 ^ u.w d := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    · rw [max_eq_left hA0] at hpw
      exact (Nat.log_eq_of_pow_le_of_lt_pow hpw hlt).symm
  · show (W - s1.w d + 1) * (3 * opCost W S + ctlCost) ≤ (W + 1) * (4 * opCost W S)
    rw [ed]
    exact Nat.mul_le_mul (by omega) (by omega)
def powP (d a : Wd) : Prog := seqs [opsP [.zero d, .inc d, .copy 36 a, .nez 37 36],
  .loop 37 (opsP [.shl d d, .dec 36, .nez 37 36])]
theorem powP_fw (d a : Wd) (h36 : d ≠ 36) (h37 : d ≠ 37) (had : a ≠ d) (s : St)
    (hA : s.w a < W) :
    Fw x W S (powP d a) s (fun s' => Fr (Hi d) s s' ∧ s'.w d = 2 ^ s.w a)
      ((W + 2) * (4 * opCost W S)) := by
  have hctl := ctl_le_op W S
  obtain ⟨A, hAdef⟩ : ∃ A, s.w a = A := ⟨_, rfl⟩
  rw [hAdef] at hA ⊢
  have hAW : A < 2 ^ W := lt_trans hA Nat.lt_two_pow_self
  have h1W : 1 < 2 ^ W := Nat.one_lt_two_pow (by omega)
  refine fw_seq_le (c2 := (W + 1) * (4 * opCost W S)) (ops_fw_le (Hi d) 4
    [.zero d, .inc d, .copy 36 a, .nez 37 36]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;> simp [OkOp, Hi],
      rfl, by simp, le_rfl⟩ s) ?_
    (by rw [show (W + 2) * (4 * opCost W S) = 4 * opCost W S + (W + 1) * (4 * opCost W S) by ring])
  rintro s1 ⟨rfl, hf1⟩
  have e36 : (applyAll x W [.zero d, .inc d, .copy 36 a, .nez 37 36] s).w 36 = A := by
    simp [applyAll_cons, Op.apply, Ne.symm h36, hAdef, had]
  have ed : (applyAll x W [.zero d, .inc d, .copy 36 a, .nez 37 36] s).w d = 1 := by
    simp [applyAll_cons, Op.apply, h36, h37]; omega
  have e37 : (applyAll x W [.zero d, .inc d, .copy 36 a, .nez 37 36] s).w 37 =
      if A = 0 then 0 else 1 := by
    simp [applyAll_cons, Op.apply, Ne.symm h37, Ne.symm h36, hAdef, had]
  set s1 := applyAll x W [.zero d, .inc d, .copy 36 a, .nez 37 36] s with hs1
  let I : St → Prop := fun u => Fr (Hi d) s u ∧ u.w d = 2 ^ (A - u.w 36) ∧ u.w 36 ≤ A ∧
    u.w 37 = (if u.w 36 = 0 then 0 else 1)
  have hI0 : I s1 := ⟨hf1, by rw [ed, e36]; simp, by rw [e36], by rw [e37, e36]⟩
  refine fw_mono (fw_loop (k := 37) I (fun u => u.w 36) (3 * opCost W S) hI0 ?_) ?_ ?_
  · intro u ⟨hf, hdu, hle, h37u⟩ hodd
    have hne : u.w 36 ≠ 0 := by intro h; rw [h37u, if_pos h] at hodd; simp at hodd
    refine fw_mono (ops_fw_le (Hi d) 3 [.shl d d, .dec 36, .nez 37 36]
      ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> simp [OkOp, Hi],
        rfl, by simp, le_rfl⟩ u) ?_ le_rfl
    rintro u' ⟨rfl, hf'⟩
    have hdec : (u.w 36 + (2 ^ W - 1)) % 2 ^ W = u.w 36 - 1 := dec_mod (by omega) (by omega)
    have hpw : 2 * 2 ^ (A - u.w 36) < 2 ^ W := by
      rw [← pow_succ']; exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    have v1 : (applyAll x W [.shl d d, .dec 36, .nez 37 36] u).w d = 2 ^ (A - (u.w 36 - 1)) := by
      simp [applyAll_cons, Op.apply, h36, h37, hdu]
      rw [Nat.mod_eq_of_lt hpw, ← pow_succ']; congr 1; omega
    have v2 : (applyAll x W [.shl d d, .dec 36, .nez 37 36] u).w 36 = u.w 36 - 1 := by
      simp [applyAll_cons, Op.apply, Ne.symm h36, hdec]
    have v3 : (applyAll x W [.shl d d, .dec 36, .nez 37 36] u).w 37 =
        if u.w 36 - 1 = 0 then 0 else 1 := by
      simp [applyAll_cons, Op.apply, Ne.symm h37, Ne.symm h36, hdec]
    refine ⟨⟨hf.trans hf', ?_, ?_, ?_⟩, ?_⟩
    · rw [v1, v2]
    · rw [v2]; omega
    · rw [v3, v2]
    · show _ < u.w 36
      rw [v2]; omega
  · rintro u ⟨⟨hf, hdu, hle, h37u⟩, h0⟩
    refine ⟨hf, ?_⟩
    have hz : u.w 36 = 0 := by
      by_contra hc; rw [h37u, if_neg hc] at h0; simp at h0
    rw [hdu, hz]; simp
  · show (s1.w 36 + 1) * (3 * opCost W S + ctlCost) ≤ (W + 1) * (4 * opCost W S)
    rw [e36]
    exact Nat.mul_le_mul (by omega) (by omega)
theorem cs_le_succ (c j : ℕ) : Net.cs c j ≤ Net.cs c (j + 1) := by
  simp only [Net.cs]; omega
theorem cs_mono (c : ℕ) {j k : ℕ} (h : j ≤ k) : Net.cs c j ≤ Net.cs c k :=
  monotone_nat_of_le_succ (cs_le_succ c) h
def csP (d c k : Wd) : Prog := seqs [opsP [.copy d c, .copy 36 k, .nez 37 36],
  .loop 37 (opsP [.copy 38 d, .dec 38, .dec 38, .shr 38 38, .add d d 38, .dec 36, .nez 37 36])]
theorem csP_fw (d c k : Wd) (h36 : d ≠ 36) (h37 : d ≠ 37) (h38 : d ≠ 38) (hkd : k ≠ d) (s : St)
    (hC : 2 ≤ s.w c) (hK : s.w k < 2 ^ W) (hcs : Net.cs (s.w c) (s.w k) < 2 ^ W) :
    Fw x W S (csP d c k) s (fun s' => Fr (Hi d) s s' ∧ s'.w d = Net.cs (s.w c) (s.w k))
      ((s.w k + 2) * (8 * opCost W S)) := by
  have hctl := ctl_le_op W S
  obtain ⟨C, hCdef⟩ : ∃ C, s.w c = C := ⟨_, rfl⟩
  obtain ⟨Kk, hKdef⟩ : ∃ Kk, s.w k = Kk := ⟨_, rfl⟩
  rw [hCdef, hKdef] at hcs ⊢
  rw [hCdef] at hC
  rw [hKdef] at hK
  refine fw_seq_le (c2 := (Kk + 1) * (8 * opCost W S)) (ops_fw_le (Hi d) 3
    [.copy d c, .copy 36 k, .nez 37 36]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl <;> simp [OkOp, Hi],
      rfl, by simp, le_rfl⟩ s) ?_
    (by rw [show (Kk + 2) * (8 * opCost W S) = 8 * opCost W S + (Kk + 1) * (8 * opCost W S) by ring]
        omega)
  rintro s1 ⟨rfl, hf1⟩
  have e36 : (applyAll x W [.copy d c, .copy 36 k, .nez 37 36] s).w 36 = Kk := by
    simp [applyAll_cons, Op.apply, Ne.symm h36, hKdef, hkd]
  have ed : (applyAll x W [.copy d c, .copy 36 k, .nez 37 36] s).w d = C := by
    simp [applyAll_cons, Op.apply, h36, h37, hCdef]
  have e37 : (applyAll x W [.copy d c, .copy 36 k, .nez 37 36] s).w 37 =
      if Kk = 0 then 0 else 1 := by
    simp [applyAll_cons, Op.apply, Ne.symm h37, Ne.symm h36, hKdef, hkd]
  set s1 := applyAll x W [.copy d c, .copy 36 k, .nez 37 36] s with hs1
  let I : St → Prop := fun u => Fr (Hi d) s u ∧ u.w d = Net.cs C (Kk - u.w 36) ∧ u.w 36 ≤ Kk ∧
    u.w 37 = (if u.w 36 = 0 then 0 else 1)
  have hI0 : I s1 := ⟨hf1, by rw [ed, e36]; simp [Net.cs], by rw [e36], by rw [e37, e36]⟩
  refine fw_mono (fw_loop (k := 37) I (fun u => u.w 36) (7 * opCost W S) hI0 ?_) ?_ ?_
  · intro u ⟨hf, hdu, hle, h37u⟩ hodd
    have hne : u.w 36 ≠ 0 := by intro h; rw [h37u, if_pos h] at hodd; simp at hodd
    refine fw_mono (ops_fw_le (Hi d) 7
      [.copy 38 d, .dec 38, .dec 38, .shr 38 38, .add d d 38, .dec 36, .nez 37 36]
      ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [OkOp, Hi], rfl, by simp, le_rfl⟩ u) ?_ le_rfl
    rintro u' ⟨rfl, hf'⟩
    set v := Net.cs C (Kk - u.w 36) with hv
    have hv2 : 2 ≤ v := le_trans hC (cs_ge _ _)
    have hvn : Net.cs C (Kk - (u.w 36 - 1)) = v + (v - 2) / 2 := by
      rw [show Kk - (u.w 36 - 1) = (Kk - u.w 36) + 1 by omega]; rfl
    have hnext : v + (v - 2) / 2 < 2 ^ W := by
      rw [← hvn]; exact lt_of_le_of_lt (cs_mono C (by omega)) hcs
    have hdec : (u.w 36 + (2 ^ W - 1)) % 2 ^ W = u.w 36 - 1 := dec_mod (by omega) (by omega)
    have hvW : v < 2 ^ W := by omega
    have d1 : (v + (2 ^ W - 1)) % 2 ^ W = v - 1 := dec_mod (by omega) hvW
    have d2 : (v - 1 + (2 ^ W - 1)) % 2 ^ W = v - 2 := by
      rw [dec_mod (by omega) (by omega)]; omega
    have v1 : (applyAll x W [.copy 38 d, .dec 38, .dec 38, .shr 38 38, .add d d 38, .dec 36,
        .nez 37 36] u).w d = Net.cs C (Kk - (u.w 36 - 1)) := by
      simp [applyAll_cons, Op.apply, h36, h37, h38, Ne.symm h38, hdu, ← hv, d1, d2]
      rw [hvn]; exact Nat.mod_eq_of_lt hnext
    have v2 : (applyAll x W [.copy 38 d, .dec 38, .dec 38, .shr 38 38, .add d d 38, .dec 36,
        .nez 37 36] u).w 36 = u.w 36 - 1 := by
      simp [applyAll_cons, Op.apply, Ne.symm h36, hdec]
    have v3 : (applyAll x W [.copy 38 d, .dec 38, .dec 38, .shr 38 38, .add d d 38, .dec 36,
        .nez 37 36] u).w 37 = if u.w 36 - 1 = 0 then 0 else 1 := by
      simp [applyAll_cons, Op.apply, Ne.symm h37, Ne.symm h36, hdec]
    refine ⟨⟨hf.trans hf', v1.trans (by rw [v2]), ?_, ?_⟩, ?_⟩
    · rw [v2]; omega
    · rw [v3, v2]
    · show _ < u.w 36
      rw [v2]; omega
  · rintro u ⟨⟨hf, hdu, hle, h37u⟩, h0⟩
    refine ⟨hf, ?_⟩
    have hz : u.w 36 = 0 := by
      by_contra hc; rw [h37u, if_neg hc] at h0; simp at h0
    rw [hdu, hz]; simp
  · show (s1.w 36 + 1) * (7 * opCost W S + ctlCost) ≤ (Kk + 1) * (8 * opCost W S)
    rw [e36]
    exact Nat.mul_le_mul le_rfl (by omega)
end
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
section
variable {x : List Bool} {W S : ℕ}
theorem cs_mono_c (k : ℕ) {c c' : ℕ} (h : c ≤ c') : Net.cs c k ≤ Net.cs c' k :=
  monotone_nat_of_le_succ (fun c => RCP.cs_mono_step c k) h
def F8 (j : Wd) : Prop := j = 8 ∨ (36 ≤ j.val ∧ j.val ≤ 39) ∨ j = 45
def c0P : Prog := seqs [opsP (ldcL 8 4), seqs [csP 45 8 7, opsP [.lt 39 45 44]],
  .loop 39 (seqs [opsP [.inc 8], csP 45 8 7, opsP [.lt 39 45 44]])]
theorem c0P_fw (s : St) (K L1 c0 : ℕ) (h7 : s.w 7 = K) (h44 : s.w 44 = L1) (hc4 : 4 ≤ c0)
    (hc0 : L1 ≤ Net.cs c0 K) (hmin : ∀ c, 4 ≤ c → c < c0 → Net.cs c K < L1)
    (hcsW : Net.cs c0 K < 2 ^ W) (hKW : K < 2 ^ W) (hW : 3 ≤ W) :
    Fw x W S c0P s (fun s' => Fr F8 s s' ∧ s'.w 8 = c0)
      (5 * opCost W S + (K + 3) * (8 * opCost W S) + (c0 + 1) * ((K + 5) * (8 * opCost W S))) := by
  have hctl := ctl_le_op W S
  have h8W : (8 : ℕ) ≤ 2 ^ W := le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hW)
  have hc0W : c0 < 2 ^ W := lt_of_le_of_lt (le_trans (cs_ge _ _) le_rfl) hcsW
  have hokF : ∀ d : Wd, F8 d → ∀ o ∈ ldcL d 4, OkOp F8 o := fun d hd => ldcL_ok F8 d hd 4
  refine fw_seq_le (c2 := (K + 3) * (8 * opCost W S) + (c0 + 1) * ((K + 5) * (8 * opCost W S)))
    (ops_fw_le F8 5 (ldcL 8 4) ⟨ldcL_ok F8 8 (Or.inl rfl) 4, ldcL_noStk _ _, by simp [ldcL],
      by rw [ldcL_length]⟩ s) ?_ (by rw [add_assoc])
  rintro s1 ⟨rfl, hf1⟩
  rw [applyAll_ldc _ _ _ (by omega)] at hf1 ⊢
  set s1 := s.set 8 4 with hs1
  have e8 : s1.w 8 = 4 := by simp [hs1]
  have e7 : s1.w 7 = K := by simp [hs1, h7]
  have e44 : s1.w 44 = L1 := by simp [hs1, h44]
  have step : ∀ u : St, Fr F8 s u → u.w 7 = K → u.w 44 = L1 → 4 ≤ u.w 8 → u.w 8 ≤ c0 →
      Fw x W S (seqs [csP 45 8 7, opsP [.lt 39 45 44]]) u (fun u' => Fr F8 s u' ∧
        u'.w 8 = u.w 8 ∧ u'.w 7 = K ∧ u'.w 44 = L1 ∧
        u'.w 39 = if Net.cs (u.w 8) K < L1 then 1 else 0) ((K + 3) * (8 * opCost W S)) := by
    intro u hu u7 u44 u84 u8c
    refine fw_seq_le (c2 := opCost W S) (csP_fw (x := x) (S := S) 45 8 7 (by decide) (by decide)
      (by decide) (by decide) u (by omega) (by rw [u7]; exact hKW)
      (by rw [u7]; exact lt_of_le_of_lt (cs_mono_c K u8c) hcsW)) ?_ (by
        rw [u7, show (K + 3) * (8 * opCost W S) = (K + 2) * (8 * opCost W S) + 8 * opCost W S by ring]
        omega)
    rintro u1 ⟨hf, v45⟩
    refine fw_mono (ops_fw_le F8 1 [.lt 39 45 44]
      ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, F8], rfl, by simp, le_rfl⟩ u1) ?_ (by simp)
    rintro u2 ⟨rfl, hf2⟩
    have k : ∀ j : Wd, ¬ Hi 45 j → u1.w j = u.w j := fun j h => hf.w j h
    refine ⟨(hu.trans (hf.mono (fun j hj => by
      rcases hj with rfl | h
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl ⟨h.1, by omega⟩)))).trans hf2, ?_, ?_, ?_, ?_⟩
    · simp [applyAll_cons, Op.apply]; exact k 8 (by unfold Hi; decide)
    · simp [applyAll_cons, Op.apply]; rw [k 7 (by unfold Hi; decide), u7]
    · simp [applyAll_cons, Op.apply]; rw [k 44 (by unfold Hi; decide), u44]
    · simp [applyAll_cons, Op.apply, v45, k 44 (by unfold Hi; decide), u44, u7]
  have hK1 : s1.w 7 = K := e7
  refine fw_seq_le (c2 := (c0 + 1) * ((K + 5) * (8 * opCost W S)))
    (step s1 hf1 e7 e44 (by omega) (by omega)) ?_ le_rfl
  rintro s2 ⟨hf2, v8, v7, v44, v39⟩
  rw [e8] at v8 v39
  let I : St → Prop := fun u => Fr F8 s u ∧ 4 ≤ u.w 8 ∧ u.w 8 ≤ c0 ∧
    u.w 39 = if Net.cs (u.w 8) K < L1 then 1 else 0
  have kk : ∀ u : St, Fr F8 s u → u.w 7 = K ∧ u.w 44 = L1 := fun u h =>
    ⟨by rw [h.w 7 (by unfold F8; decide), h7], by rw [h.w 44 (by unfold F8; decide), h44]⟩
  have hI0 : I s2 := ⟨hf2, by omega, by omega, by rw [v39, v8]⟩
  refine fw_mono (fw_loop (k := 39) I (fun u => c0 - u.w 8) ((K + 4) * (8 * opCost W S)) hI0 ?_)
    (fun u h => ⟨h.1.1, ?_⟩) ?_
  · intro u ⟨hf, h4, hc, h39⟩ hodd
    have hlt : Net.cs (u.w 8) K < L1 := by
      by_contra hn; rw [h39, if_neg hn] at hodd; simp at hodd
    have hne : u.w 8 < c0 := by
      rcases Nat.lt_or_ge (u.w 8) c0 with h | h
      · exact h
      · have : u.w 8 = c0 := by omega
        rw [this] at hlt; omega
    refine fw_seq_le (c2 := (K + 3) * (8 * opCost W S)) (ops_fw_le F8 1 [.inc 8]
      ⟨by intro o ho; simp at ho; subst ho; simp [OkOp, F8], rfl, by simp, le_rfl⟩ u) ?_
      (by rw [show (K + 4) * (8 * opCost W S) = 8 * opCost W S + (K + 3) * (8 * opCost W S) by ring]
          omega)
    rintro u1 ⟨rfl, hf1'⟩
    have w8 : (applyAll x W [.inc 8] u).w 8 = u.w 8 + 1 := by
      simp [applyAll_cons, Op.apply]; exact Nat.mod_eq_of_lt (by omega)
    have F1 := hf.trans hf1'
    refine fw_mono (step _ F1 (kk _ F1).1 (kk _ F1).2 (by omega) (by omega)) ?_ le_rfl
    rintro u2 ⟨hf2', y8, -, -, y39⟩
    rw [w8] at y8 y39
    refine ⟨⟨hf2', by omega, by omega, by rw [y39, y8]⟩, ?_⟩
    show c0 - u2.w 8 < c0 - u.w 8
    omega
  · obtain ⟨⟨hf, h4, hc, h39⟩, h0⟩ := h
    have hn : ¬ Net.cs (u.w 8) K < L1 := by
      intro hl; rw [h39, if_pos hl] at h0; simp at h0
    by_contra hne
    exact hn (hmin _ h4 (by omega))
  · show (c0 - s2.w 8 + 1) * ((K + 4) * (8 * opCost W S) + ctlCost) ≤ _
    exact Nat.mul_le_mul (by omega)
      (by rw [show (K + 5) * (8 * opCost W S) = (K + 4) * (8 * opCost W S) + 8 * opCost W S by ring]
          omega)
def F9 (j : Wd) : Prop := j = 9 ∨ j = 39 ∨ j = 46 ∨ j = 47
def lqP : Prog := seqs [opsP [.zero 9, .copy 46 2, .inc 46, .copy 47 5, .lt 39 47 46],
  .loop 39 (opsP [.inc 9, .shl 47 47, .shl 47 47, .lt 39 47 46])]
theorem lqP_fw (s : St) (B V q0 : ℕ) (h2 : s.w 2 = B) (h5 : s.w 5 = V)
    (hq : B + 1 ≤ 2 ^ q0 * 2 ^ q0 * V) (hmin : ∀ q, q < q0 → 2 ^ q * 2 ^ q * V < B + 1)
    (h4 : 4 * (B + 1) ≤ 2 ^ W) (hq0 : q0 < 2 ^ W) :
    Fw x W S lqP s (fun s' => Fr F9 s s' ∧ s'.w 9 = q0)
      (5 * opCost W S + (q0 + 1) * (5 * opCost W S)) := by
  have hctl := ctl_le_op W S
  refine fw_seq_le (c2 := (q0 + 1) * (5 * opCost W S)) (ops_fw_le F9 5
    [.zero 9, .copy 46 2, .inc 46, .copy 47 5, .lt 39 47 46]
    ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl | rfl <;> simp [OkOp, F9],
      rfl, by simp, le_rfl⟩ s) ?_ le_rfl
  rintro s1 ⟨rfl, hf1⟩
  have hB : B + 1 < 2 ^ W := by omega
  have e9 : (applyAll x W [.zero 9, .copy 46 2, .inc 46, .copy 47 5, .lt 39 47 46] s).w 9 = 0 := by
    simp [applyAll_cons, Op.apply]
  have e46 : (applyAll x W [.zero 9, .copy 46 2, .inc 46, .copy 47 5, .lt 39 47 46] s).w 46 =
      B + 1 := by
    simp [applyAll_cons, Op.apply, h2]; exact Nat.mod_eq_of_lt hB
  have e47 : (applyAll x W [.zero 9, .copy 46 2, .inc 46, .copy 47 5, .lt 39 47 46] s).w 47 = V := by
    simp [applyAll_cons, Op.apply, h5]
  have e39 : (applyAll x W [.zero 9, .copy 46 2, .inc 46, .copy 47 5, .lt 39 47 46] s).w 39 =
      if V < B + 1 then 1 else 0 := by
    simp [applyAll_cons, Op.apply, h5, h2, Nat.mod_eq_of_lt hB]
  set s1 := applyAll x W [.zero 9, .copy 46 2, .inc 46, .copy 47 5, .lt 39 47 46] s with hs1
  let I : St → Prop := fun u => Fr F9 s u ∧ u.w 9 ≤ q0 ∧ u.w 47 = 2 ^ u.w 9 * 2 ^ u.w 9 * V ∧
    u.w 46 = B + 1 ∧ u.w 39 = if u.w 47 < B + 1 then 1 else 0
  have hI0 : I s1 := ⟨hf1, by rw [e9]; omega, by rw [e47, e9]; simp, e46, by rw [e39, e47]⟩
  refine fw_mono (fw_loop (k := 39) I (fun u => q0 - u.w 9) (4 * opCost W S) hI0 ?_)
    (fun u h => ⟨h.1.1, ?_⟩) ?_
  · intro u ⟨hf, hq', h47, h46, h39⟩ hodd
    have hlt : u.w 47 < B + 1 := by
      by_contra hn; rw [h39, if_neg hn] at hodd; simp at hodd
    have hne : u.w 9 < q0 := by
      rcases Nat.lt_or_ge (u.w 9) q0 with h | h
      · exact h
      · have : u.w 9 = q0 := by omega
        rw [this] at h47; omega
    refine fw_mono (ops_fw_le F9 4 [.inc 9, .shl 47 47, .shl 47 47, .lt 39 47 46]
      ⟨by intro o ho; simp at ho; rcases ho with rfl | rfl | rfl | rfl <;> simp [OkOp, F9],
        rfl, by simp, le_rfl⟩ u) ?_ le_rfl
    rintro u' ⟨rfl, hf'⟩
    have m1 : 2 * u.w 47 % 2 ^ W = 2 * u.w 47 := Nat.mod_eq_of_lt (by omega)
    have m2 : 2 * (2 * u.w 47) % 2 ^ W = 2 * (2 * u.w 47) := Nat.mod_eq_of_lt (by omega)
    have v9 : (applyAll x W [.inc 9, .shl 47 47, .shl 47 47, .lt 39 47 46] u).w 9 = u.w 9 + 1 := by
      simp [applyAll_cons, Op.apply]; exact Nat.mod_eq_of_lt (by omega)
    have v47 : (applyAll x W [.inc 9, .shl 47 47, .shl 47 47, .lt 39 47 46] u).w 47 =
        2 * (2 * u.w 47) := by
      simp [applyAll_cons, Op.apply, m1, m2]
    have v46 : (applyAll x W [.inc 9, .shl 47 47, .shl 47 47, .lt 39 47 46] u).w 46 = B + 1 := by
      simp [applyAll_cons, Op.apply, h46]
    have v39 : (applyAll x W [.inc 9, .shl 47 47, .shl 47 47, .lt 39 47 46] u).w 39 =
        if 2 * (2 * u.w 47) < B + 1 then 1 else 0 := by
      simp [applyAll_cons, Op.apply, m1, m2, h46]
    refine ⟨⟨hf.trans hf', by rw [v9]; omega, by rw [v47, v9, h47]; ring, v46,
      by rw [v39, v47]⟩, ?_⟩
    show q0 - _ < q0 - _
    rw [v9]; omega
  · obtain ⟨⟨hf, hq', h47, h46, h39⟩, h0⟩ := h
    have hn : ¬ u.w 47 < B + 1 := by
      intro hl; rw [h39, if_pos hl] at h0; simp at h0
    by_contra hne
    exact hn (by rw [h47]; exact hmin _ (by omega))
  · show (q0 - s1.w 9 + 1) * (4 * opCost W S + ctlCost) ≤ _
    rw [e9]
    exact Nat.mul_le_mul (by omega) (by omega)
def bv : ℕ → List Bool → ℕ
  | a, [] => a
  | a, bt :: l => bv (2 * a + bt.toNat) l
def bitOps (d : Wd) : List Bool → List Op
  | [] => []
  | bt :: l => (if bt then [.shl d d, .inc d] else [.shl d d]) ++ bitOps d l
theorem bv_ge (a : ℕ) (l : List Bool) : a ≤ bv a l := by
  induction l generalizing a with
  | nil => exact le_rfl
  | cons bt l ih => exact le_trans (by omega) (ih _)
theorem set_set (s : St) (d : Wd) (v v' : ℕ) : (s.set d v).set d v' = s.set d v' := by
  cases s; simp [St.set]
theorem set_self' (s : St) (d : Wd) : s.set d (s.w d) = s := by
  cases s; simp [St.set]
theorem bitOps_apply (d : Wd) (l : List Bool) (s : St) (h : bv (s.w d) l < 2 ^ W) :
    applyAll x W (bitOps d l) s = s.set d (bv (s.w d) l) := by
  induction l generalizing s with
  | nil => simp [bitOps, bv, set_self']
  | cons bt l ih =>
    have hge := bv_ge (2 * s.w d + bt.toNat) l
    simp only [bitOps, bv] at h ⊢
    rw [applyAll_app]
    have hlt : 2 * s.w d + bt.toNat < 2 ^ W := lt_of_le_of_lt hge h
    have hs : applyAll x W (if bt then [Op.shl d d, Op.inc d] else [Op.shl d d]) s =
        s.set d (2 * s.w d + bt.toNat) := by
      cases bt
      · simp at hlt
        simp [applyAll_cons, Op.apply, Nat.mod_eq_of_lt hlt]
      · simp at hlt
        simp [applyAll_cons, Op.apply, set_set, Nat.mod_eq_of_lt hlt,
          Nat.mod_eq_of_lt (show 2 * s.w d < 2 ^ W by omega)]
    rw [hs, ih _ (by simpa using h)]
    simp [set_set]
theorem bitOps_ok (D : Wd → Prop) (d : Wd) (hd : D d) (l : List Bool) :
    ∀ o ∈ bitOps d l, OkOp D o := by
  induction l with
  | nil => simp [bitOps]
  | cons bt l ih =>
    intro o ho
    simp only [bitOps, List.mem_append] at ho
    rcases ho with h | h
    · cases bt <;> simp at h <;> (try rcases h with rfl | rfl) <;> (try subst h) <;> exact hd
    · exact ih o h
theorem bitOps_noStk (d : Wd) (l : List Bool) : (bitOps d l).all (fun o => !isStk o) = true := by
  induction l with
  | nil => rfl
  | cons bt l ih => cases bt <;> simp_all [bitOps, isStk]
theorem bitOps_len (d : Wd) (l : List Bool) : (bitOps d l).length ≤ 2 * l.length := by
  induction l with
  | nil => simp [bitOps]
  | cons bt l ih => cases bt <;> simp [bitOps] <;> omega
def vmBits : List Bool := [true, false, false, false, false, false, false, false, true, true,
  true, true, false, false, true, true, false, true, true, false, false, false, false, false,
  false, true, true]
theorem vecMask_eq : vecMask = bv 0 vmBits := by
  simp [vecMask, Finset.sum_range_succ, isVec, bv, vmBits]
def vmP : Prog := opsP (.zero 32 :: bitOps 32 vmBits)
theorem vmP_fw (s : St) (hW : 27 ≤ W) :
    Fw x W S vmP s (fun s' => s' = s.set 32 vecMask) (60 * opCost W S) := by
  have hl : (Op.zero 32 :: bitOps 32 vmBits).length ≤ 60 := by
    have := bitOps_len 32 vmBits; simp [vmBits] at this ⊢; omega
  refine fw_mono (ops_fw_le (fun j => j = 32) 60 _ ⟨?_, ?_, by simp, hl⟩ s) ?_ le_rfl
  · intro o ho; simp only [List.mem_cons] at ho
    rcases ho with rfl | h
    · simp [OkOp]
    · exact bitOps_ok (fun j => j = 32) 32 rfl _ o h
  · simp only [List.all_cons]; rw [bitOps_noStk]; rfl
  · rintro s' ⟨rfl, -⟩
    have hv : vecMask < 2 ^ 27 := by rw [vecMask_eq]; decide
    have h27 : (2 : ℕ) ^ 27 ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
    rw [applyAll_cons]
    simp only [Op.apply]
    rw [bitOps_apply 32 vmBits _ (by simp; rw [← vecMask_eq]; omega)]
    simp [set_set, ← vecMask_eq]
end
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def scrB (j : Wd) : Bool :=
  (36 ≤ j.val && j.val ≤ 39) || (45 ≤ j.val && j.val ≤ 47) || (55 ≤ j.val && j.val ≤ 57)
def Ag (s t : St) : Prop := (∀ j, scrB j = false → s.w j = t.w j) ∧ s.dirty = t.dirty ∧ s.stk = t.stk
theorem Ag.refl (s : St) : Ag s s := ⟨fun _ _ => rfl, rfl, rfl⟩
def opOkB : Op → Bool
  | .zero d | .inc d | .dec d => !scrB d
  | .add d a b | .sub d a b | .band d a b | .bor d a b | .bxor d a b | .lt d a b =>
    !scrB d && !scrB a && !scrB b
  | .copy d a | .shl d a | .shr d a | .eqz d a | .nez d a => !scrB d && !scrB a
  | _ => false
section
variable {x : List Bool} {W S : ℕ}
theorem op_ag (o : Op) (ho : opOkB o = true) (s t : St) (h : Ag s t) :
    Ag (o.apply x W s) (o.apply x W t) := by
  obtain ⟨h1, h2, h3⟩ := h
  cases o <;> simp only [opOkB, Bool.and_eq_true, Bool.not_eq_true', Bool.false_eq_true] at ho
  all_goals
    try casesm* _ ∧ _
    refine ⟨fun j hj => ?_, by simp [Op.apply, h2], by simp [Op.apply, h3]⟩
    simp only [Op.apply, set_w]
    simp (disch := assumption) only [h1]
theorem ops_ag (l : List Op) (hl : ∀ o ∈ l, opOkB o = true) (s t : St) (h : Ag s t) :
    Ag (applyAll x W l s) (applyAll x W l t) := by
  induction l generalizing s t with
  | nil => exact h
  | cons o l ih =>
    simp only [applyAll_cons]
    exact ih (fun o' h' => hl o' (by simp [h'])) _ _ (op_ag o (hl o (by simp)) s t h)
theorem opOkB_stk (o : Op) (h : opOkB o = true) : isStk o = false := by
  cases o <;> simp_all [opOkB, isStk]
theorem ne_scr {d j : Wd} (hd : scrB d = false) (hj : scrB j = true) : d ≠ j := by
  rintro rfl; rw [hd] at hj; exact Bool.false_ne_true hj
theorem ag_set {s t s' : St} {D : Wd → Prop} {d : Wd} {v : ℕ} (h : Ag s t) (hf : Fr D s s')
    (hD : ∀ j, D j → j = d ∨ scrB j = true) (hv : s'.w d = v) : Ag s' (t.set d v) := by
  refine ⟨fun j hj => ?_, by rw [hf.2.1, h.2.1]; rfl, by rw [hf.2.2, h.2.2]; rfl⟩
  rw [set_w]
  split_ifs with hjd
  · subst hjd; exact hv
  · have : ¬ D j := fun hD' => by
      rcases hD j hD' with h' | h'
      · exact hjd h'
      · rw [hj] at h'; exact Bool.false_ne_true h'
    rw [hf.1 j this, h.1 j hj]
def opDst : Op → Wd
  | .zero d | .inc d | .dec d | .add d _ _ | .sub d _ _ | .band d _ _ | .bor d _ _ | .bxor d _ _
  | .lt d _ _ | .copy d _ | .shl d _ | .shr d _ | .eqz d _ | .nez d _ => d
  | _ => 0
theorem op_set (o : Op) (h : opOkB o = true) (t : St) :
    o.apply x W t = t.set (opDst o) ((o.apply x W t).w (opDst o)) := by
  cases o <;> simp_all [opOkB, Op.apply, opDst, set_set]
inductive Mc
  | op1 (o : Op) (v : ℕ)
  | ldc (d : Wd) (k : ℕ)
  | log (d a : Wd) (v : ℕ)
  | pow (d a : Wd) (v : ℕ)
  | mul (d a c : Wd) (v : ℕ)
  | cs (d c k : Wd) (v : ℕ)
  | c0 (c : ℕ)
  | lq (q : ℕ)
  | vm
def Mc.prog : Mc → Prog
  | .op1 o _ => .op o
  | .ldc d k => opsP (ldcL d k)
  | .log d a _ => logP d a
  | .pow d a _ => powP d a
  | .mul d a c _ => mulB d a c
  | .cs d c k _ => csP d c k
  | .c0 _ => c0P
  | .lq _ => lqP
  | .vm => vmP
def Mc.dst : Mc → Wd
  | .op1 o _ => opDst o
  | .ldc d _ | .log d _ _ | .pow d _ _ | .mul d _ _ _ | .cs d _ _ _ => d
  | .c0 _ => 8
  | .lq _ => 9
  | .vm => 32
def Mc.val : Mc → ℕ
  | .op1 _ v | .ldc _ v | .log _ _ v | .pow _ _ v | .mul _ _ _ v | .cs _ _ _ v => v
  | .c0 c => c
  | .lq q => q
  | .vm => vecMask
def Mc.ev (m : Mc) (t : St) : St := t.set m.dst m.val
def Mc.ok (x : List Bool) (W S B : ℕ) : Mc → St → Prop
  | .op1 o v, t => opOkB o = true ∧ (o.apply x W t).w (opDst o) = v ∧ v < 2 ^ W ∧ opCost W S ≤ B
  | .ldc d k, _ => scrB d = false ∧ k < 2 ^ W ∧ (k + 1) * opCost W S ≤ B
  | .log d a v, t => scrB d = false ∧ scrB a = false ∧ t.w a < 2 ^ W ∧ 1 ≤ W ∧
      Nat.log 2 (t.w a) = v ∧ (W + 2) * (4 * opCost W S) ≤ B
  | .pow d a v, t => scrB d = false ∧ scrB a = false ∧ a ≠ d ∧ t.w a < W ∧ 2 ^ t.w a = v ∧
      (W + 2) * (4 * opCost W S) ≤ B
  | .mul d a c v, t => scrB d = false ∧ scrB a = false ∧ scrB c = false ∧ t.w a < 2 ^ W ∧
      t.w c < 2 ^ W ∧ t.w a * t.w c = v ∧ v < 2 ^ W ∧ (W + 2) * (8 * opCost W S) ≤ B
  | .cs d c k v, t => scrB d = false ∧ scrB c = false ∧ scrB k = false ∧ k ≠ d ∧ 2 ≤ t.w c ∧
      t.w k < 2 ^ W ∧ Net.cs (t.w c) (t.w k) = v ∧ v < 2 ^ W ∧ (t.w k + 2) * (8 * opCost W S) ≤ B
  | .c0 c, t => 4 ≤ c ∧ t.w 44 ≤ Net.cs c (t.w 7) ∧
      (∀ c', 4 ≤ c' → c' < c → Net.cs c' (t.w 7) < t.w 44) ∧ Net.cs c (t.w 7) < 2 ^ W ∧
      t.w 7 < 2 ^ W ∧ 3 ≤ W ∧
      5 * opCost W S + (t.w 7 + 3) * (8 * opCost W S) + (c + 1) * ((t.w 7 + 5) * (8 * opCost W S)) ≤ B
  | .lq q, t => t.w 2 + 1 ≤ 2 ^ q * 2 ^ q * t.w 5 ∧ (∀ q', q' < q → 2 ^ q' * 2 ^ q' * t.w 5 < t.w 2 + 1) ∧
      4 * (t.w 2 + 1) ≤ 2 ^ W ∧ q < 2 ^ W ∧ 5 * opCost W S + (q + 1) * (5 * opCost W S) ≤ B
  | .vm, _ => 27 ≤ W ∧ 60 * opCost W S ≤ B
theorem s36 : scrB 36 = true := by decide
theorem s37 : scrB 37 = true := by decide
theorem s38 : scrB 38 = true := by decide
theorem vecMask_lt : vecMask < 2 ^ 27 := by rw [vecMask_eq]; decide
theorem mc_val_lt (B : ℕ) (m : Mc) (t : St) (hok : m.ok x W S B t) : m.val < 2 ^ W := by
  cases m with
  | op1 o v => exact hok.2.2.1
  | ldc d k => exact hok.2.1
  | log d a v => rw [Mc.val, ← hok.2.2.2.2.1]; exact lt_of_le_of_lt (Nat.log_le_self _ _) hok.2.2.1
  | pow d a v =>
    rw [Mc.val, ← hok.2.2.2.2.1]; exact Nat.pow_lt_pow_right (by norm_num) hok.2.2.2.1
  | mul d a c v => exact hok.2.2.2.2.2.2.1
  | cs d c k v => exact hok.2.2.2.2.2.2.2.1
  | c0 c => exact lt_of_le_of_lt (cs_ge _ _) hok.2.2.2.1
  | lq q => exact hok.2.2.2.1
  | vm => exact lt_of_lt_of_le vecMask_lt (Nat.pow_le_pow_right (by norm_num) hok.1)
theorem mc_fw (B : ℕ) (m : Mc) (s t : St) (h : Ag s t) (hok : m.ok x W S B t) :
    Fw x W S m.prog s (fun s' => Ag s' (m.ev t)) B := by
  have e := h.1
  cases m with
  | op1 o v =>
    obtain ⟨hk, hv, _, hc⟩ := hok
    refine fw_mono (fw_op' o (opOkB_stk o hk) s) (fun s' hs' => ?_) hc
    rw [hs']
    have := op_ag (x := x) (W := W) o hk s t h
    rw [op_set (x := x) (W := W) o hk t, hv] at this
    exact this
  | ldc d k =>
    obtain ⟨hd, hk, hc⟩ := hok
    have hl : ∀ o ∈ ldcL d k, opOkB o = true := by
      intro o ho; simp only [ldcL, List.mem_cons, List.mem_replicate] at ho
      rcases ho with rfl | ⟨_, rfl⟩ <;> simp [opOkB, hd]
    refine fw_mono (fw_ops (ldcL d k) (by simpa using fun o ho => opOkB_stk o (hl o ho))
      (by simp [ldcL]) s) (fun s' hs' => ?_) (by rw [ldcL_length]; exact hc)
    rw [hs']
    have := ops_ag (x := x) (W := W) _ hl s t h
    rw [applyAll_ldc d k t hk] at this
    exact this
  | log d a v =>
    obtain ⟨hd, ha, hA, hW, hv, hc⟩ := hok
    rw [← e a ha] at hA
    refine fw_mono (logP_fw d a (ne_scr hd s36) (ne_scr hd s37) s hA hW) (fun s' hs' => ?_) hc
    refine ag_set h hs'.1 (fun j hj => ?_) (by show s'.w d = v; rw [hs'.2, e a ha, hv])
    rcases hj with hj | hj
    · exact Or.inl hj
    · right; simp only [scrB]; simp [hj.1, show j.val ≤ 39 by omega]
  | pow d a v =>
    obtain ⟨hd, ha, had, hA, hv, hc⟩ := hok
    rw [← e a ha] at hA
    refine fw_mono (powP_fw d a (ne_scr hd s36) (ne_scr hd s37) had s hA) (fun s' hs' => ?_) hc
    refine ag_set h hs'.1 (fun j hj => ?_) (by show s'.w d = v; rw [hs'.2, e a ha, hv])
    rcases hj with hj | hj
    · exact Or.inl hj
    · right; simp only [scrB]; simp [hj.1, show j.val ≤ 39 by omega]
  | mul d a c v =>
    obtain ⟨hd, ha, hc', hA, hC, hv, hvW, hc⟩ := hok
    have hAC : s.w a * s.w c < 2 ^ W := by rw [e a ha, e c hc', hv]; exact hvW
    rw [← e a ha] at hA
    rw [← e c hc'] at hC
    have hTd : ¬ TM d := fun h' => by
      have : scrB d = true := by simp only [scrB]; simp [TM] at h'; simp [h'.1, show d.val ≤ 57 by omega]
      rw [hd] at this; exact Bool.false_ne_true this
    have ha56 : a ≠ 56 := ne_scr ha (by decide)
    refine fw_mono (mulB_spec x W S d a c hTd ha56 s hA hC hAC) (fun s' hs' => ?_) (le_trans ?_ hc)
    · obtain ⟨⟨h1, h2, _, h4, h5, _⟩, _⟩ := hs'
      refine ag_set (D := fun j => j = d ∨ TM j) h ⟨fun i hi => ?_, h4, h5⟩ (fun j hj => ?_)
        (by show s'.w d = v; rw [h1, e a ha, e c hc', hv])
      · exact h2 i (fun h' => hi (Or.inl h')) (fun h' => hi (Or.inr h'))
      · rcases hj with hj | hj
        · exact Or.inl hj
        · right; simp only [TM] at hj; simp only [scrB]; simp [hj.1, show j.val ≤ 57 by omega]
    · have : Nat.size (s.w c) ≤ W := Nat.size_le.mpr hC
      exact Nat.mul_le_mul_right _ (by omega)
  | cs d c k v =>
    obtain ⟨hd, hc', hk, hkd, hC, hK, hv, hvW, hc⟩ := hok
    have hcs : Net.cs (s.w c) (s.w k) < 2 ^ W := by rw [e c hc', e k hk, hv]; exact hvW
    rw [← e c hc'] at hC
    rw [← e k hk] at hK hc
    refine fw_mono (csP_fw d c k (ne_scr hd s36) (ne_scr hd s37) (ne_scr hd s38) hkd s hC hK hcs)
      (fun s' hs' => ?_) hc
    refine ag_set h hs'.1 (fun j hj => ?_) (by show s'.w d = v; rw [hs'.2, e c hc', e k hk, hv])
    rcases hj with hj | hj
    · exact Or.inl hj
    · right; simp only [scrB]; simp [hj.1, show j.val ≤ 39 by omega]
  | c0 c =>
    obtain ⟨h4, h1, hmin, hcs, hK, hW, hc⟩ := hok
    have e7 := e 7 (by decide)
    have e44 := e 44 (by decide)
    refine fw_mono (c0P_fw s (t.w 7) (t.w 44) c e7 e44 h4 h1 hmin hcs hK hW) (fun s' hs' => ?_) hc
    refine ag_set h hs'.1 (fun j hj => ?_) hs'.2
    rcases hj with hj | hj | hj
    · exact Or.inl hj
    · right; simp only [scrB]; simp [hj.1, hj.2]
    · right; subst hj; decide
  | lq q =>
    obtain ⟨hq, hmin, h4, hq0, hc⟩ := hok
    refine fw_mono (lqP_fw s (t.w 2) (t.w 5) q (e 2 (by decide)) (e 5 (by decide)) hq hmin h4 hq0)
      (fun s' hs' => ?_) hc
    refine ag_set h hs'.1 (fun j hj => ?_) hs'.2
    rcases hj with hj | hj | hj | hj
    · exact Or.inl hj
    all_goals (right; subst hj; decide)
  | vm =>
    obtain ⟨hW, hc⟩ := hok
    refine fw_mono (vmP_fw s hW) (fun s' hs' => ?_) hc
    rw [hs']
    exact ag_set (D := fun j => j = 32) h ⟨fun i hi => by simp [hi], rfl, rfl⟩
      (fun j hj => Or.inl hj) (by simp; rfl)
def runOk (x : List Bool) (W S B : ℕ) : List Mc → St → Prop
  | [], _ => True
  | m :: ms, t => m.ok x W S B t ∧ runOk x W S B ms (m.ev t)
def evAll : List Mc → St → St
  | [], t => t
  | m :: ms, t => evAll ms (m.ev t)
theorem mcs_fw (B : ℕ) (ms : List Mc) (hne : ms ≠ []) (s t : St) (h : Ag s t)
    (hok : runOk x W S B ms t) :
    Fw x W S (seqs (ms.map Mc.prog)) s (fun s' => Ag s' (evAll ms t)) (ms.length * B) := by
  induction ms generalizing s t with
  | nil => exact absurd rfl hne
  | cons m ms ih =>
    cases ms with
    | nil =>
      simpa [seqs, evAll] using mc_fw B m s t h hok.1
    | cons m2 ms2 =>
      refine fw_seq_le (mc_fw B m s t h hok.1) (fun s' hs' => ih (by simp) s' _ hs' hok.2) ?_
      simp only [List.length_cons]; ring_nf; omega
theorem evAll_lt (B : ℕ) (ms : List Mc) (t : St) (ht : ∀ j, t.w j < 2 ^ W)
    (hok : runOk x W S B ms t) : ∀ j, (evAll ms t).w j < 2 ^ W := by
  induction ms generalizing t with
  | nil => exact ht
  | cons m ms ih =>
    refine ih _ (fun j => ?_) hok.2
    simp only [Mc.ev, set_w]; split_ifs
    · exact mc_val_lt B m t hok.1
    · exact ht j
end
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
structure SV where
  n : ℕ
  b : ℕ
  L : ℕ
  W : ℕ
  M : ℕ
  lW : ℕ
  ln : ℕ
  llK : ℕ
  K2h : ℕ
  K : ℕ
  L1 : ℕ
  c0 : ℕ
  lq : ℕ
  q2 : ℕ
  lW1 : ℕ
  flg : ℕ
  sb : ℕ
  fs : ℕ
  lx : ℕ
  g : ℕ
  Q : ℕ
  X : ℕ
  lN : ℕ
  MW : ℕ
  K2 : ℕ
  F : ℕ
  D19 : ℕ
  D : ℕ
  LS1 : ℕ
  LS2 : ℕ
  LS : ℕ
  sz : ℕ
  N : ℕ
  P : ℕ
  nb : ℕ
  NP : ℕ
  sz2 : ℕ
  r1 : ℕ
  XMW : ℕ
  NXM : ℕ
  r2 : ℕ
  NPP : ℕ
  NP2 : ℕ
  r3 : ℕ
  r4 : ℕ
  r5 : ℕ
  r6 : ℕ
  M2 : ℕ
  NM2 : ℕ
  r7 : ℕ
  NG : ℕ
  NG2 : ℕ
  HPL : ℕ
  D1 : ℕ
  HP : ℕ
  deriving Inhabited
def msOf (v : SV) : List Mc := [
  .ldc 50 16, .mul 5 0 50 v.W, .log 6 5 v.lW, .log 43 1 v.ln, .log 7 43 v.llK,
  .op1 (.shr 7 7) v.K2h, .op1 (.shr 7 7) v.K, .op1 (.copy 44 43) v.ln, .op1 (.inc 44) v.L1,
  .c0 v.c0, .lq v.lq, .op1 (.copy 48 9) v.lq, .op1 (.shl 48 48) v.q2, .op1 (.copy 49 6) v.lW,
  .op1 (.inc 49) v.lW1, .op1 (.lt 43 48 49) v.flg, .op1 (.sub 50 49 48) v.sb, .mul 51 43 50 v.fs,
  .op1 (.add 10 48 51) v.lx, .pow 11 8 v.g, .pow 12 9 v.Q, .pow 13 10 v.X, .cs 14 8 7 v.lN,
  .pow 15 49 v.MW, .op1 (.copy 31 7) v.K, .op1 (.shl 31 31) v.K2, .pow 35 31 v.F, .ldc 50 19,
  .mul 30 35 50 v.D19, .op1 (.copy 16 30) v.D19, .op1 (.inc 16) v.D, .op1 (.copy 19 49) v.lW1,
  .op1 (.add 17 14 8) v.LS1, .ldc 50 5, .op1 (.add 17 17 50) v.LS2, .op1 (.add 17 17 10) v.LS,
  .pow 21 17 v.sz, .pow 33 14 v.N, .mul 34 12 12 v.P, .mul 20 1 2 v.nb, .mul 52 33 11 v.NP,
  .op1 (.copy 23 21) v.sz, .op1 (.shl 23 23) v.sz2, .op1 (.shl 23 23) v.r1, .mul 50 13 15 v.XMW,
  .mul 51 52 50 v.NXM, .op1 (.add 24 23 51) v.r2, .mul 51 52 34 v.NPP, .op1 (.shl 51 51) v.NP2,
  .op1 (.add 25 24 51) v.r3, .op1 (.add 26 25 51) v.r4, .op1 (.add 27 26 51) v.r5,
  .op1 (.add 28 27 51) v.r6, .mul 50 15 15 v.M2, .mul 51 52 50 v.NM2, .op1 (.add 29 28 51) v.r7,
  .mul 51 52 11 v.NG, .op1 (.shl 51 51) v.NG2, .op1 (.add 22 29 51) v.HPL,
  .op1 (.copy 54 16) v.D, .op1 (.inc 54) v.D1, .mul 18 22 54 v.HP, .vm]
theorem msOf_len (v : SV) : (msOf v).length = 63 := rfl
theorem msOf_prog (v v' : SV) : (msOf v).map Mc.prog = (msOf v').map Mc.prog := rfl
section
variable {x : List Bool} {S : ℕ}
set_option maxRecDepth 20000 in
theorem ms_ok (v : SV) (B : ℕ) (st0 : St)
    (h0 : st0.w 0 = v.L) (h1 : st0.w 1 = v.n) (h2 : st0.w 2 = v.b) (hM : 2 ^ v.W = v.M)
    (eW : v.L * 16 = v.W) (elW : Nat.log 2 v.W = v.lW) (eln : Nat.log 2 v.n = v.ln)
    (ellK : Nat.log 2 v.ln = v.llK) (eK2h : v.llK / 2 = v.K2h) (eK : v.K2h / 2 = v.K)
    (eL1 : v.L1 = v.ln + 1) (eq2 : v.q2 = 2 * v.lq) (elW1 : v.lW1 = v.lW + 1)
    (eflg : (if v.q2 < v.lW1 then 1 else 0) = v.flg) (esb : (v.lW1 + (v.M - v.q2)) % v.M = v.sb)
    (efs : v.flg * v.sb = v.fs) (elx : (v.q2 + v.fs) % v.M = v.lx) (eg : 2 ^ v.c0 = v.g)
    (eQ : 2 ^ v.lq = v.Q) (eX : 2 ^ v.lx = v.X) (elN : Net.cs v.c0 v.K = v.lN)
    (eMW : 2 ^ v.lW1 = v.MW) (eK2 : v.K2 = 2 * v.K) (eF : 2 ^ v.K2 = v.F)
    (eD19 : v.F * 19 = v.D19) (eD : v.D = v.D19 + 1) (eLS1 : v.LS1 = v.lN + v.c0)
    (eLS2 : v.LS2 = v.LS1 + 5) (eLS : v.LS = v.LS2 + v.lx) (esz : 2 ^ v.LS = v.sz)
    (eN : 2 ^ v.lN = v.N) (eP : v.Q * v.Q = v.P) (enb : v.n * v.b = v.nb)
    (eNP : v.N * v.g = v.NP) (esz2 : v.sz2 = 2 * v.sz) (er1 : v.r1 = 2 * v.sz2)
    (eXMW : v.X * v.MW = v.XMW) (eNXM : v.NP * v.XMW = v.NXM) (er2 : v.r2 = v.r1 + v.NXM)
    (eNPP : v.NP * v.P = v.NPP) (eNP2 : v.NP2 = 2 * v.NPP) (er3 : v.r3 = v.r2 + v.NP2)
    (er4 : v.r4 = v.r3 + v.NP2) (er5 : v.r5 = v.r4 + v.NP2) (er6 : v.r6 = v.r5 + v.NP2)
    (eM2 : v.MW * v.MW = v.M2) (eNM2 : v.NP * v.M2 = v.NM2) (er7 : v.r7 = v.r6 + v.NM2)
    (eNG : v.NP * v.g = v.NG) (eNG2 : v.NG2 = 2 * v.NG) (eHPL : v.HPL = v.r7 + v.NG2)
    (eD1 : v.D1 = v.D + 1) (eHP : v.HPL * v.D1 = v.HP)
    (bHP : v.HP < v.M) (bHPL : v.HPL ≤ v.HP) (bD1 : v.D1 ≤ v.HP) (bXMW : v.XMW ≤ v.NXM)
    (bM2 : v.M2 ≤ v.NM2) (bP : v.P ≤ v.NPP) (bNP : v.NP ≤ v.NPP) (bg : v.g ≤ v.NP)
    (bN : v.N ≤ v.NP) (bQ : v.Q ≤ v.P) (bX : v.X ≤ v.XMW) (bMW : v.MW ≤ v.M2) (bK2 : v.K2 < v.F)
    (bLS : v.LS < v.sz) (bLSW : v.LS < v.W) (bc0 : v.c0 ≤ v.lN) (bc4 : 4 ≤ v.c0)
    (bq2 : v.q2 ≤ v.lx) (blW1W : v.lW1 < v.W) (bK2W : v.K2 < v.W) (bsb : v.sb < v.M)
    (bfs : v.fs ≤ v.sb) (bflg : v.flg ≤ 1) (bnb : v.nb < v.M) (bn : v.n < v.M) (bW : v.W < v.M)
    (blW : v.lW ≤ v.W) (bln : v.ln < v.W) (bllK : v.llK ≤ v.ln) (bW27 : 27 ≤ v.W)
    (bM : 100 ≤ v.M)
    (c0a : v.L1 ≤ Net.cs v.c0 v.K) (c0b : ∀ c', 4 ≤ c' → c' < v.c0 → Net.cs c' v.K < v.L1)
    (lqa : v.b + 1 ≤ 2 ^ v.lq * 2 ^ v.lq * v.W)
    (lqb : ∀ q', q' < v.lq → 2 ^ q' * 2 ^ q' * v.W < v.b + 1) (lqc : 4 * (v.b + 1) ≤ v.M)
    (k1 : opCost v.W S ≤ B) (k17 : (16 + 1) * opCost v.W S ≤ B)
    (k20 : (19 + 1) * opCost v.W S ≤ B) (k6 : (5 + 1) * opCost v.W S ≤ B)
    (k4 : (v.W + 2) * (4 * opCost v.W S) ≤ B) (k8 : (v.W + 2) * (8 * opCost v.W S) ≤ B)
    (kcs : (v.K + 2) * (8 * opCost v.W S) ≤ B)
    (kc0 : 5 * opCost v.W S + (v.K + 3) * (8 * opCost v.W S) +
      (v.c0 + 1) * ((v.K + 5) * (8 * opCost v.W S)) ≤ B)
    (klq : 5 * opCost v.W S + (v.lq + 1) * (5 * opCost v.W S) ≤ B)
    (kvm : 60 * opCost v.W S ≤ B) :
    runOk x v.W S B (msOf v) st0 := by
  simp (config := { decide := true }) only [msOf, runOk, Mc.ok, Mc.ev, Mc.dst, Mc.val, opDst,
    opOkB, Op.apply, set_w, h0, h1, h2, hM, if_true, if_false, true_and, and_true]
  and_intros
  all_goals first
    | omega
    | (rw [Nat.mod_eq_of_lt (by omega)]; omega)
end
end RC
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def svOf (n b : ℕ) : SV :=
  let p := prmOf n b
  let W := Wof n b
  let M := 2 ^ W
  let lW := Nat.log 2 W
  let ln := Nat.log 2 n
  let lq := lqof n b
  let q2 := 2 * lq
  let lW1 := lW + 1
  let flg := if q2 < lW1 then 1 else 0
  let sb := (lW1 + (M - q2)) % M
  let K := Kof n
  let F := 2 ^ (2 * K)
  let D := F * 19 + 1
  let sz := 2 ^ p.LS
  let NP := p.N * p.g
  let r1 := 2 * (2 * sz)
  let NXM := NP * (p.X * p.MW)
  let NP2 := 2 * (NP * p.P)
  let NM2 := NP * (p.MW * p.MW)
  let r7 := r1 + NXM + NP2 + NP2 + NP2 + NP2 + NM2
  let HPL := r7 + 2 * (NP * p.g)
  { n := n, b := b, L := Lof n b, W := W, M := M, lW := lW, ln := ln, llK := Nat.log 2 ln,
    K2h := Nat.log 2 ln / 2, K := K, L1 := ln + 1, c0 := c0of n, lq := lq, q2 := q2, lW1 := lW1,
    flg := flg, sb := sb, fs := flg * sb, lx := lxof n b, g := p.g, Q := p.Q, X := p.X,
    lN := p.lN, MW := p.MW, K2 := 2 * K, F := F, D19 := F * 19, D := D,
    LS1 := p.lN + c0of n, LS2 := p.lN + c0of n + 5, LS := p.LS, sz := sz, N := p.N, P := p.P,
    nb := n * b, NP := NP, sz2 := 2 * sz, r1 := r1, XMW := p.X * p.MW, NXM := NXM,
    r2 := r1 + NXM, NPP := NP * p.P, NP2 := NP2, r3 := r1 + NXM + NP2,
    r4 := r1 + NXM + NP2 + NP2, r5 := r1 + NXM + NP2 + NP2 + NP2,
    r6 := r1 + NXM + NP2 + NP2 + NP2 + NP2,
    M2 := p.MW * p.MW, NM2 := NM2, r7 := r7, NG := NP * p.g, NG2 := 2 * (NP * p.g), HPL := HPL,
    D1 := D + 1, HP := HPL * (D + 1) }
theorem sz_eq (p : Prm) (h : p.c0 ≤ p.lN) : p.sz = 2 ^ p.LS := by
  simp only [Prm.sz, Prm.NGr, Prm.g, Prm.X, Prm.LS]
  rw [show p.lN + p.c0 + 5 + p.lx = (p.lN - p.c0) + p.c0 + p.c0 + 5 + p.lx by omega]
  simp only [pow_add]; ring
theorem NP_eq (p : Prm) (h : p.c0 ≤ p.lN) : p.NP = p.N * p.g := by
  simp only [Prm.NP, Prm.NGr, Prm.g, Prm.N]
  rw [show p.lN = (p.lN - p.c0) + p.c0 by omega, Nat.add_sub_cancel]
  simp only [pow_add]; try ring
theorem F_eq (K : ℕ) : 2 ^ (2 * K) = 4 ^ K := by rw [pow_mul]; norm_num
theorem sv_D (n b : ℕ) : (svOf n b).D = (prmOf n b).depth := by
  show 2 ^ (2 * Kof n) * 19 + 1 = 19 * 4 ^ Kof n + 1
  rw [F_eq]; ring
theorem sv_HPL (n b : ℕ) (h : (prmOf n b).c0 ≤ (prmOf n b).lN) :
    (svOf n b).HPL = (prmOf n b).HPL := by
  have e1 := sz_eq _ h
  have e2 := NP_eq _ h
  show _ = 4 * (prmOf n b).sz + (prmOf n b).NP * ((prmOf n b).X * (prmOf n b).MW +
    8 * ((prmOf n b).Q * (prmOf n b).Q) + (prmOf n b).MW * (prmOf n b).MW + 2 * (prmOf n b).g)
  rw [e1, e2]
  simp only [svOf, Prm.P]; ring
theorem sv_HP (n b : ℕ) (h : (prmOf n b).c0 ≤ (prmOf n b).lN) :
    (svOf n b).HP = (prmOf n b).HP := by
  have e1 := sv_HPL n b h
  have e2 := sv_D n b
  show (svOf n b).HPL * ((svOf n b).D + 1) = ((prmOf n b).depth + 1) * (prmOf n b).HPL
  rw [e1, e2, mul_comm]
theorem sv_rB (n b : ℕ) (h : (prmOf n b).c0 ≤ (prmOf n b).lN) :
    (prmOf n b).rB 1 = (svOf n b).r1 ∧ (prmOf n b).rB 2 = (svOf n b).r2 ∧
    (prmOf n b).rB 3 = (svOf n b).r3 ∧ (prmOf n b).rB 4 = (svOf n b).r4 ∧
    (prmOf n b).rB 5 = (svOf n b).r5 ∧ (prmOf n b).rB 6 = (svOf n b).r6 ∧
    (prmOf n b).rB 7 = (svOf n b).r7 := by
  have e1 := sz_eq _ h
  have e2 := NP_eq _ h
  simp only [Prm.rB, Finset.sum_range_succ, Finset.sum_range_zero, Prm.cnt, Prm.Ms, Prm.Xs,
    e1, e2, svOf, Prm.P]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp <;> ring
theorem two_pow_gt (m : ℕ) (h : 2 ≤ m) : m + 1 < 2 ^ m := by
  induction m with
  | zero => omega
  | succ k ih =>
    rcases Nat.lt_or_ge k 2 with hk | hk
    · interval_cases k <;> simp_all
    · have := ih hk; rw [pow_succ]; omega
end RC
end CS494S
end

section
set_option autoImplicit false
set_option linter.unusedSimpArgs false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.EV CS494S.EVA
def zeroW : List Wd := [36, 37, 38, 39, 45, 46, 47, 55, 56, 57]
def zeroL : List Op := zeroW.map Op.zero
def instSetupP : Prog := .seq (seqs ((msOf default).map Mc.prog)) (opsP zeroL)
section
variable {x : List Bool} {W : ℕ}
theorem zeros_apply (l : List Wd) (s : St) :
    (∀ j, (applyAll x W (l.map Op.zero) s).w j = if j ∈ l then 0 else s.w j) ∧
    (applyAll x W (l.map Op.zero) s).dirty = s.dirty ∧
    (applyAll x W (l.map Op.zero) s).stk = s.stk := by
  induction l generalizing s with
  | nil => simp [applyAll]
  | cons d l ih =>
    obtain ⟨h1, h2, h3⟩ := ih (Op.apply x W s (.zero d))
    simp only [Op.apply] at h1 h2 h3
    simp only [List.map_cons, applyAll_cons, Op.apply]
    refine ⟨fun j => ?_, by rw [h2]; rfl, by rw [h3]; rfl⟩
    rw [h1 j, set_w]
    by_cases hj : j = d <;> by_cases hl : j ∈ l <;> simp [hj, hl]
theorem scr_mem (j : Wd) : (j ∈ zeroW) = (scrB j = true) := by
  revert j; decide
theorem evAll_dirty (ms : List Mc) (t : St) :
    (evAll ms t).dirty = t.dirty ∧ (evAll ms t).stk = t.stk := by
  induction ms generalizing t with
  | nil => exact ⟨rfl, rfl⟩
  | cons m ms ih => exact ih _
theorem cost_facts (W K ln c0 lq op : ℕ) (hW : 27 ≤ W) (hc0 : c0 + 1 ≤ ln + 5) (hlq : lq ≤ W) :
    op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (16 + 1) * op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (19 + 1) * op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (5 + 1) * op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (W + 2) * (4 * op) ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (W + 2) * (8 * op) ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    (K + 2) * (8 * op) ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    5 * op + (K + 3) * (8 * op) + (c0 + 1) * ((K + 5) * (8 * op)) ≤
      8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    5 * op + (lq + 1) * (5 * op) ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    60 * op ≤ 8 * (W + 6) * (K + 6) * (ln + 6) * op ∧
    63 * (8 * (W + 6) * (K + 6) * (ln + 6) * op) + 10 * op ≤
      10 ^ 5 * (W + 1) * (K + 1) * (ln + 5) * op := by
  obtain ⟨Z, hZ⟩ : ∃ Z, (W + 6) * (K + 6) * (ln + 6) = Z := ⟨_, rfl⟩
  have eB : 8 * (W + 6) * (K + 6) * (ln + 6) * op = (8 * Z) * op := by rw [← hZ]; ring
  rw [eB]
  have h1 : (K + 6) * (ln + 6) ≥ 36 := by nlinarith
  have hWZ : 33 * 36 ≤ Z := by rw [← hZ]; nlinarith
  have hW2 : W + 6 ≤ Z := by rw [← hZ, mul_assoc]; nlinarith
  have hK2 : (K + 6) * (ln + 6) ≤ Z := by rw [← hZ, mul_assoc]; nlinarith
  have hK3 : K + 6 ≤ (K + 6) * (ln + 6) := by nlinarith
  have hc : (c0 + 1) * (K + 5) ≤ (ln + 5) * (K + 5) := Nat.mul_le_mul_right _ hc0
  have hc' : 29 + 8 * K + 8 * ((ln + 5) * (K + 5)) ≤ 8 * ((K + 6) * (ln + 6)) := by nlinarith
  have hfin : Z ≤ 72 * ((W + 1) * (K + 1) * (ln + 5)) := by
    rw [← hZ]
    have a1 : W + 6 ≤ 6 * (W + 1) := by omega
    have a2 : K + 6 ≤ 6 * (K + 1) := by omega
    have a3 : ln + 6 ≤ 2 * (ln + 5) := by omega
    calc (W + 6) * (K + 6) * (ln + 6) ≤ (6 * (W + 1)) * (6 * (K + 1)) * (2 * (ln + 5)) :=
          Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
      _ = 72 * ((W + 1) * (K + 1) * (ln + 5)) := by ring
  have m : ∀ a : ℕ, a ≤ 8 * Z → a * op ≤ 8 * Z * op := fun a ha => Nat.mul_le_mul_right _ ha
  refine ⟨?_, m _ (by omega), m _ (by omega), m _ (by omega), ?_, ?_, ?_, ?_, ?_, m _ (by omega), ?_⟩
  · exact le_trans (by simp) (m 1 (by omega))
  · rw [show (W + 2) * (4 * op) = (4 * (W + 2)) * op by ring]; exact m _ (by omega)
  · rw [show (W + 2) * (8 * op) = (8 * (W + 2)) * op by ring]; exact m _ (by omega)
  · rw [show (K + 2) * (8 * op) = (8 * (K + 2)) * op by ring]; exact m _ (by omega)
  · rw [show 5 * op + (K + 3) * (8 * op) + (c0 + 1) * ((K + 5) * (8 * op)) =
      (29 + 8 * K + 8 * ((c0 + 1) * (K + 5))) * op by ring]; exact m _ (by omega)
  · rw [show 5 * op + (lq + 1) * (5 * op) = (10 + 5 * lq) * op by ring]; exact m _ (by omega)
  · rw [show 63 * (8 * Z * op) + 10 * op = (504 * Z + 10) * op by ring,
      show 10 ^ 5 * (W + 1) * (K + 1) * (ln + 5) * op =
        (10 ^ 5 * ((W + 1) * (K + 1) * (ln + 5))) * op by ring]
    exact Nat.mul_le_mul_right _ (by omega)
theorem lx_val (W q2 lW1 : ℕ) (hq : q2 < 2 ^ W) (hl : lW1 < 2 ^ W) :
    (q2 + (if q2 < lW1 then 1 else 0) * ((lW1 + (2 ^ W - q2)) % 2 ^ W)) % 2 ^ W = max q2 lW1 := by
  generalize 2 ^ W = M at *
  split_ifs with hc
  · rw [show lW1 + (M - q2) = (lW1 - q2) + M by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show lW1 - q2 < M by omega), one_mul, show q2 + (lW1 - q2) = lW1 by omega,
      Nat.mod_eq_of_lt hl, max_eq_right hc.le]
  · rw [zero_mul, add_zero, Nat.mod_eq_of_lt hq, max_eq_left (by omega)]

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 20000 in
theorem instSetup_spec' (n b : ℕ) (keys : List ℕ) (hn : 0 < n) (hb : 0 < b)
    (hreg : ¬ regL n (Wof n b)) (z : List Bool) (hz : z.length = capC n b)
    (st : St) (h : SCtx n b (Lof n b) (Wof n b) z st) :
    ∃ st' c, Run (encodeKeys n b keys) (Wof n b) (Sof n) instSetupP st st' c ∧
      InvC n b st' ∧ (∀ i, st'.w i < 2 ^ Wof n b) ∧ st'.stk = [] ∧ st'.dirty = z ∧
      st'.w 16 = (prmOf n b).depth ∧ st'.w 17 = (prmOf n b).LS ∧ st'.w 18 = (prmOf n b).HP ∧
      st'.w 19 = (prmOf n b).kap ∧ st'.w 20 = baseOf n b ∧ c ≤ cSetupC n b := by
  have hok := prmOf_ok' n b hn hb hreg
  have hcap := capC_lt' n b hn hb hreg
  obtain ⟨hroom, hszc, hhpc, _⟩ := cap_ge n b
  have hW16 := RCN.W16 n b
  have hnb := RCN.nb_lt n b
  have hlnL := RCN.log_n_le n b
  have hKl := RCP.K_le n
  have hc0s := RCN.c0_small n
  have hL2 : 2 ≤ Lof n b := by
    have : 0 < Nat.log 2 (n + b) := Nat.log_pos (by norm_num) (by omega)
    unfold Lof; omega
  have hWL : Wof n b = 16 * Lof n b := rfl
  have hLW : 2 ^ Lof n b ≤ 2 ^ Wof n b := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hW27 : 27 ≤ Wof n b := by omega
  have hMpos : 2 ^ 27 ≤ 2 ^ Wof n b := Nat.pow_le_pow_right (by norm_num) hW27
  have hWlt : Wof n b < 2 ^ Wof n b := Nat.lt_two_pow_self
  have hlogW2 : 2 ≤ Nat.log 2 (Wof n b) := Nat.le_log_of_pow_le (by norm_num) (by omega)
  have hlogWle : 2 ^ Nat.log 2 (Wof n b) ≤ Wof n b := Nat.pow_log_le_self 2 (by omega)
  have hlW1 : Nat.log 2 (Wof n b) + 1 < Wof n b :=
    lt_of_lt_of_le (two_pow_gt _ hlogW2) hlogWle
  have hLSW : (prmOf n b).LS < Wof n b :=
    (Nat.pow_lt_pow_iff_right (by norm_num)).mp (lt_of_le_of_lt hszc hcap)
  have hq2 : 2 * lqof n b ≤ lxof n b := le_max_left _ _
  have hlx : lxof n b ≤ (prmOf n b).LS := by
    show lxof n b ≤ (prmOf n b).lN + c0of n + 5 + lxof n b; omega
  have hc0lN : c0of n ≤ (prmOf n b).lN := hok.c0_le
  have hpos : ∀ k, 1 ≤ 2 ^ k := fun k => Nat.one_le_two_pow
  have hNP : 1 ≤ (prmOf n b).N * (prmOf n b).g := Nat.mul_le_mul (hpos _) (hpos _)
  have hPp : 1 ≤ (prmOf n b).P := Nat.mul_le_mul (hpos _) (hpos _)
  have hHP := sv_HP n b hc0lN
  have hHPL := sv_HPL n b hc0lN
  have hHPL1 : 1 ≤ (svOf n b).HPL := by
    show 1 ≤ 2 * (2 * 2 ^ (prmOf n b).LS) + _ + _ + _ + _ + _ + _ + _
    have := hpos (prmOf n b).LS; omega
  have hcf := cost_facts (Wof n b) (Kof n) (Nat.log 2 n) (c0of n) (lqof n b) (opCost (Wof n b) (Sof n))
    hW27 (by omega) (by omega)
  obtain ⟨k1, k17, k20, k6, k4, k8, kcs, kc0, klq, kvm, ktot⟩ := hcf
  have hR := ms_ok (x := encodeKeys n b keys) (S := Sof n) (svOf n b)
    (8 * (Wof n b + 6) * (Kof n + 6) * (Nat.log 2 n + 6) * opCost (Wof n b) (Sof n)) st
    h.w0 h.w1 h.w2 rfl (by show Lof n b * 16 = 16 * Lof n b; ring) rfl rfl rfl rfl
    (by show Nat.log 2 (Nat.log 2 n) / 2 / 2 = Kof n; unfold Kof; omega)
    rfl rfl rfl rfl rfl rfl
    (lx_val (Wof n b) (2 * lqof n b) (Nat.log 2 (Wof n b) + 1) (by omega) (by omega))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (by show (svOf n b).HP < 2 ^ Wof n b; rw [hHP]; omega)
    (Nat.le_mul_of_pos_right _ (by show 0 < (svOf n b).D + 1; omega)) (Nat.le_mul_of_pos_left _ (show 0 < (svOf n b).HPL by omega))
    (Nat.le_mul_of_pos_left _ hNP) (Nat.le_mul_of_pos_left _ hNP) (Nat.le_mul_of_pos_left _ hNP)
    (Nat.le_mul_of_pos_right _ hPp) (Nat.le_mul_of_pos_left _ (hpos _))
    (Nat.le_mul_of_pos_right _ (hpos _)) (Nat.le_mul_of_pos_left _ (hpos _))
    (Nat.le_mul_of_pos_right _ (hpos _)) (Nat.le_mul_of_pos_left _ (hpos _))
    Nat.lt_two_pow_self Nat.lt_two_pow_self hLSW hc0lN hok.c0_ge hq2 hlW1
    (by show 2 * Kof n < Wof n b; omega)
    (Nat.mod_lt _ (by omega))
    (by show (if _ then 1 else 0) * (svOf n b).sb ≤ (svOf n b).sb; split_ifs <;> simp)
    (by show (if _ then 1 else 0) ≤ 1; split_ifs <;> simp)
    (by show n * b < 2 ^ Wof n b; unfold baseOf at hroom; omega)
    (by show n < 2 ^ Wof n b; omega) hWlt (Nat.log_le_self 2 (Wof n b)) (by show Nat.log 2 n < Wof n b; omega)
    (Nat.log_le_self 2 (Nat.log 2 n)) hW27 (by show 100 ≤ 2 ^ Wof n b; omega)
    (by show Nat.log 2 n + 1 ≤ Net.cs (c0of n) (Kof n); have := RCP.c0_spec n; omega)
    (by
      intro c' h4 hlt
      have hm := Nat.find_min (c0_exists n (Kof n)) hlt
      show Net.cs c' (Kof n) < Nat.log 2 n + 1
      simp only [not_and, not_lt] at hm
      have := hm h4; omega)
    (RCP.lq_spec n b)
    (by
      intro q' hlt
      have hm := Nat.find_min (lq_exists b (Wof n b) (by unfold Wof Lof; omega)) hlt
      show 2 ^ q' * 2 ^ q' * Wof n b < b + 1
      omega)
    (by
      show 4 * (b + 1) ≤ 2 ^ Wof n b
      have : 4 * 2 ^ Lof n b ≤ 2 ^ Wof n b := by
        rw [show 4 * 2 ^ Lof n b = 2 ^ (Lof n b + 2) by rw [pow_add]; ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      omega)
    k1 k17 k20 k6 k4 k8 kcs kc0 klq kvm
  have hF : Fw (encodeKeys n b keys) (Wof n b) (Sof n) instSetupP st
      (fun s' => ∃ s1, Ag s1 (evAll (msOf (svOf n b)) st) ∧
        s' = applyAll (encodeKeys n b keys) (Wof n b) zeroL s1)
      (63 * (8 * (Wof n b + 6) * (Kof n + 6) * (Nat.log 2 n + 6) * opCost (Wof n b) (Sof n)) +
        10 * opCost (Wof n b) (Sof n)) := by
    unfold instSetupP
    rw [msOf_prog default (svOf n b)]
    have h1 := mcs_fw (x := encodeKeys n b keys) (W := Wof n b) (S := Sof n) _ (msOf (svOf n b))
      (by simp [msOf]) st st (Ag.refl st) hR
    rw [msOf_len] at h1
    exact fw_seq h1 (fun s1 hs1 => fw_mono (fw_ops zeroL rfl (by simp [zeroL, zeroW]) s1)
      (fun s' hs' => ⟨s1, hs1, hs'⟩) (by rfl))
  obtain ⟨st', c, hrun, ⟨s1, hag, rfl⟩, hc⟩ := hF
  obtain ⟨hz1, hz2, hz3⟩ := zeros_apply (x := encodeKeys n b keys) (W := Wof n b) zeroW s1
  have hT : ∀ j, scrB j = false →
      (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w j = (evAll (msOf (svOf n b)) st).w j := by
    intro j hj
    have hm : j ∉ zeroW := by rw [scr_mem, hj]; simp
    rw [show zeroL = zeroW.map Op.zero from rfl, hz1 j, if_neg hm]
    exact hag.1 j hj
  have hdT := evAll_dirty (msOf (svOf n b)) st
  have hdirty : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).dirty = z := by
    rw [show zeroL = zeroW.map Op.zero from rfl, hz2, hag.2.1, hdT.1, h.dirty]
  have hstk : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).stk = [] := by
    rw [show zeroL = zeroW.map Op.zero from rfl, hz3, hag.2.2, hdT.2, h.stk]
  have hlogW1 : 1 ≤ Nat.log 2 (Wof n b) := by omega
  have hrB := sv_rB n b hc0lN
  have hsz := sz_eq (prmOf n b) hc0lN
  have hD := sv_D n b
  have w16 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 16 = (prmOf n b).depth := by
    rw [hT 16 (by decide), ← hD]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
  have w17 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 17 = (prmOf n b).LS := by
    rw [hT 17 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  have w18 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 18 = (prmOf n b).HP := by
    rw [hT 18 (by decide), ← hHP]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
  have w19 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 19 = (prmOf n b).kap := by
    rw [hT 19 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
    show Nat.log 2 (Wof n b) + 1 = max 2 (Nat.log 2 (Wof n b) + 1)
    omega
  have w20 : (applyAll (encodeKeys n b keys) (Wof n b) zeroL s1).w 20 = baseOf n b := by
    rw [hT 20 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  refine ⟨_, c, hrun, ⟨hok, hreg, hn, hb, by rw [hdirty, hz], ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ?_, ?_, ?_, w16, w17, w18, w19, w20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ?_, hstk, hdirty, w16, w17, w18, w19, w20, ?_⟩
  · rw [hT 0 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact h.w0
  · rw [hT 1 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact h.w1
  · rw [hT 2 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact h.w2
  · rw [hT 3 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact h.w3
  · rw [hT 5 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 6 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 7 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 8 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 9 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 10 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 11 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 12 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 13 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 14 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 15 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 21 (by decide), hsz]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 22 (by decide), ← hHPL]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
  · intro r
    fin_cases r
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.2.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.2.2.2.1.symm
    · refine (hT _ (by simp [scrB])).trans ?_; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact hrB.2.2.2.2.2.2.symm
  · rw [hT 30 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
    show 2 ^ (2 * Kof n) * 19 = 19 * 4 ^ Kof n
    rw [F_eq]; ring
  · rw [hT 31 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 32 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false])
  · rw [hT 33 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 34 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); rfl
  · rw [hT 35 (by decide)]; (simp (config := { decide := true }) only [msOf, evAll, Mc.ev, Mc.dst, Mc.val, opDst, set_w, if_true, if_false, ite_true, ite_false]); exact F_eq _
  · intro i
    rw [show zeroL = zeroW.map Op.zero from rfl, hz1 i]
    split_ifs with hi
    · exact Nat.two_pow_pos _
    · have hi' : scrB i = false := by rw [scr_mem] at hi; simpa using hi
      rw [hag.1 i hi']
      exact evAll_lt _ _ st h.bound hR i
  · exact le_trans hc ktot
end
end RC
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort CS494S.RCE CS494S.EVA
theorem ec_of_invC (n b : ℕ) (st : St) (hI : InvC n b st) : EC (prmOf n b) (Wof n b) st := by
  have hcap := RC.capC_lt' n b hI.n_pos hI.b_pos hI.creg
  set p := prmOf n b with hp
  have hok := hI.ok
  have hsz : p.sz = 2 ^ p.LS := p.sz_eq hok.c0_le
  have hcapE : capC n b = baseOf n b + (2 ^ (Nat.log 2 p.W + 1) *
      (16 * p.kap * 2 ^ p.LS * (p.depth + 1) + p.HP) + 8 * p.W) := rfl
  have hk2 : 2 ≤ p.kap := le_max_left _ _
  have hm2 : 2 ≤ 2 ^ (Nat.log 2 p.W + 1) := by
    have : 2 ^ 1 ≤ 2 ^ (Nat.log 2 p.W + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    simpa using this
  have hL1 : 1 ≤ 2 ^ p.LS := Nat.one_le_two_pow
  have hA : 64 * (p.depth + 1) ≤ 2 ^ (Nat.log 2 p.W + 1) * (16 * p.kap * 2 ^ p.LS * (p.depth + 1) + p.HP) := by
    have h1 : 32 * (p.depth + 1) ≤ 16 * p.kap * 2 ^ p.LS * (p.depth + 1) := by
      have : 32 ≤ 16 * p.kap * 2 ^ p.LS := by nlinarith
      exact Nat.mul_le_mul_right _ this
    nlinarith
  have hB : 2 ^ p.LS ≤ 2 ^ (Nat.log 2 p.W + 1) * (16 * p.kap * 2 ^ p.LS * (p.depth + 1) + p.HP) := by
    have h1 : 2 ^ p.LS ≤ 16 * p.kap * 2 ^ p.LS * (p.depth + 1) := by
      have : 1 ≤ 16 * p.kap * (p.depth + 1) := by nlinarith
      nlinarith
    nlinarith
  have hW : (prmOf n b).W = Wof n b := rfl
  have hszW : p.sz < 2 ^ Wof n b := by rw [hsz]; omega
  refine ⟨hok, rfl, hI.w5, hI.w7, hI.w8, hI.w9, hI.w10, hI.w11, hI.w12, hI.w13, hI.w16, hI.w34,
    hszW, ?_, by omega, ⟨?_, ?_⟩⟩
  · have : 2 ^ p.LS < 2 ^ Wof n b := by omega
    exact (Nat.pow_lt_pow_iff_right (by norm_num)).mp this
  · rw [hI.w20, hI.dlen, hcapE, hW]; omega
  · rw [hI.dlen]; exact hcap
theorem log_depth_le (K ℓ : ℕ) (h : ℓ ≤ 19 * 4 ^ K + 1) : Nat.log 2 ℓ ≤ 2 * K + 5 := by
  have h1 : ℓ ≤ 2 ^ (2 * K + 5) := by
    have : 2 ^ (2 * K + 5) = 32 * 4 ^ K := by
      rw [pow_add, pow_mul]; norm_num; ring
    have : 1 ≤ 4 ^ K := Nat.one_le_pow _ _ (by norm_num)
    omega
  calc Nat.log 2 ℓ ≤ Nat.log 2 (2 ^ (2 * K + 5)) := Nat.log_mono_right h1
    _ = 2 * K + 5 := Nat.log_pow (by norm_num) _
theorem tcost_le (n b ℓ : ℕ) (hℓ : ℓ ≤ (prmOf n b).depth) :
    TCost (prmOf n b).K ℓ (Wof n b) (Sof n) ≤ cDof n b := by
  have hL := log_depth_le (Kof n) ℓ hℓ
  have hco : ctlCost ≤ opCost (Wof n b) (Sof n) := RCE.ctl_le_op
  set o := opCost (Wof n b) (Sof n) with ho
  set K := Kof n with hK
  have hKK : (prmOf n b).K = K := rfl
  rw [hKK]
  unfold TCost KC cDof
  rw [← hK, ← ho]
  simp only [U]
  rw [← ho]
  have hq : K + 1 ≤ (K + 1) ^ 2 := by nlinarith
  have hq2 : (K + 2) * (K + 2) ≤ 4 * (K + 1) ^ 2 := by nlinarith
  have hU : o + ctlCost ≤ 2 * o := by omega
  have t1 : 1000 * (Nat.log 2 ℓ + 2) * (o + ctlCost) ≤ 14000 * ((K + 1) ^ 2 * o) := by
    calc 1000 * (Nat.log 2 ℓ + 2) * (o + ctlCost) ≤ 1000 * (2 * K + 7) * (2 * o) :=
          Nat.mul_le_mul (by omega) hU
      _ = 2000 * ((2 * K + 7) * o) := by ring
      _ ≤ 2000 * (7 * ((K + 1) ^ 2 * o)) := by
          apply Nat.mul_le_mul_left
          have : 2 * K + 7 ≤ 7 * (K + 1) ^ 2 := by nlinarith
          calc (2 * K + 7) * o ≤ (7 * (K + 1) ^ 2) * o := Nat.mul_le_mul_right _ this
            _ = 7 * ((K + 1) ^ 2 * o) := by ring
      _ = 14000 * ((K + 1) ^ 2 * o) := by ring
  have t2 : (K + 2) * (K + 2) * (101 * (o + ctlCost)) ≤ 808 * ((K + 1) ^ 2 * o) := by
    calc (K + 2) * (K + 2) * (101 * (o + ctlCost)) ≤ (4 * (K + 1) ^ 2) * (101 * (2 * o)) :=
          Nat.mul_le_mul hq2 (by omega)
      _ = 808 * ((K + 1) ^ 2 * o) := by ring
  have t3 : o ≤ (K + 1) ^ 2 * o := Nat.le_mul_of_pos_left _ (by positivity)
  have t4 : 800000 * ((K + 1) ^ 2 * o) ≤
      10 ^ 5 * (K + 1) ^ 2 * (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) * o := by
    calc 800000 * ((K + 1) ^ 2 * o) = 10 ^ 5 * (K + 1) ^ 2 * 8 * o := by ring
      _ ≤ 10 ^ 5 * (K + 1) ^ 2 * (Nat.log 2 n + Nat.log 2 (Wof n b) + 8) * o := by
          apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_left; omega
  omega
theorem dEdgeP_ok (n b : ℕ) (x : List Bool) :
    let p := prmOf n b
    Desc x (Wof n b) (Sof n) (InvC n b) RCE.dEdgeProg
      (fun st => 1 ≤ st.w 40 ∧ st.w 40 ≤ p.vc.depth ∧ st.w 41 < p.vc.size (st.w 40) ∧
        st.w 42 < p.vc.fanin (st.w 40) (st.w 41))
      (fun st st' => st'.w 43 = p.vc.src (st.w 40) (st.w 41) (st.w 42) ∧
        st'.w 44 = selCode (p.vc.sel (st.w 40) (st.w 41) (st.w 42)) ∧
        st'.w 45 = selLane (p.vc.sel (st.w 40) (st.w 41) (st.w 42))) (cDof n b) := by
  intro p st ⟨hI, ⟨h1, hd, hi, hk⟩, hb⟩
  have ec := ec_of_invC n b st hI
  obtain ⟨s', c, hr, ⟨q43, q44, q45, qfr, qda, qdi, qst, qb⟩, hc⟩ :=
    dEdgeProg_fw (x := x) (S := Sof n) ec h1 hd hi hk hb
  exact ⟨s', c, hr, ⟨⟨q43, q44, q45⟩, qfr, qda, qdi, qst, qb⟩, le_trans hc (tcost_le n b _ hd)⟩
end RC
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
namespace RC
open CatalyticSorting494.Sorting CS494S.Sort
theorem descs_ok' (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n) (hb : 0 < b)
    (hreg : ¬ regL n (Wof n b)) :
    let p := prmOf n b
    EvalHyp (encodeKeys n b keys) (Wof n b) (Sof n) (InvC n b) p.vc (p.iv keys) p.om
      (sortedOutput b keys) p.heapPos p.LS p.HP p.kap (baseOf n b) (cDof n b)
      dSizeP dNodeP RCE.dEdgeProg dInP dOutP :=
  ⟨(prmOf n b).pure (prmOf_ok' n b hn hb hreg) keys hk (baseOf n b) le_rfl,
    fun st st' h hl hI => InvC.stable n b st st' h hl hI,
    dSizeP_ok _ n b, dNodeP_ok _ n b, dEdgeP_ok n b _, dInP_ok n b keys hk, dOutP_ok _ n b⟩
end RC
end CS494S
end

section
set_option autoImplicit false
namespace CS494S
open CatalyticSorting494.Sorting CS494S.Sort
def instSetup : Prog := RC.instSetupP
def dSizeC : Prog := RC.dSizeP
def dNodeC : Prog := RC.dNodeP
def dEdgeC : Prog := RCE.dEdgeProg
def dInC : Prog := RC.dInP
def dOutC : Prog := RC.dOutP
theorem prmOf_ok (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) :
    (prmOf n b).Ok :=
  RC.prmOf_ok' n b hn hb hreg
theorem capC_lt (n b : ℕ) (hn : 0 < n) (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) :
    capC n b < 2 ^ Wof n b :=
  RC.capC_lt' n b hn hb hreg
theorem instSetup_spec (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n)
    (hb : 0 < b) (hreg : ¬ regL n (Wof n b)) (z : List Bool) (hz : z.length = capC n b)
    (st : St) (h : SCtx n b (Lof n b) (Wof n b) z st) :
    let p := prmOf n b
    ∃ st' c, Run (encodeKeys n b keys) (Wof n b) (Sof n) instSetup st st' c ∧
      InvC n b st' ∧ (∀ i, st'.w i < 2 ^ Wof n b) ∧ st'.stk = [] ∧ st'.dirty = z ∧
      st'.w 16 = p.depth ∧ st'.w 17 = p.LS ∧ st'.w 18 = p.HP ∧ st'.w 19 = p.kap ∧
      st'.w 20 = baseOf n b ∧ c ≤ cSetupC n b :=
  RC.instSetup_spec' n b keys hn hb hreg z hz st h
theorem descs_ok (n b : ℕ) (keys : List ℕ) (hk : IsKeyList n b keys) (hn : 0 < n) (hb : 0 < b)
    (hreg : ¬ regL n (Wof n b)) :
    let p := prmOf n b
    EvalHyp (encodeKeys n b keys) (Wof n b) (Sof n) (InvC n b) p.vc (p.iv keys) p.om
      (sortedOutput b keys) p.heapPos p.LS p.HP p.kap (baseOf n b) (cDof n b)
      dSizeC dNodeC dEdgeC dInC dOutC :=
  RC.descs_ok' n b keys hk hn hb hreg
end CS494S
end


