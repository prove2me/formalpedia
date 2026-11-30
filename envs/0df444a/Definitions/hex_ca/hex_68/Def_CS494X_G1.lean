-- Prove2me | Definitions.hex_ca.hex_68.Def_CS494X_G1
-- name    : CS494X_G1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T18:32:12.695539+00:00
-- url     : https://prove2.me/theorems/ca685433-a781-5a6f-bf61-1423c984fde2
-- title:
--   Catalytic sorting machine library, part G1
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


