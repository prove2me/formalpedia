-- Prove2me | Definitions.hex_5a.hex_00.Def_CommutativeRankNC_Approximation_UC_PrintA
-- name    : CommutativeRankNC_Approximation_UC_PrintA
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T12:22:53.282747+00:00
-- url     : https://prove2.me/theorems/5a0075e5-5d86-5284-b64c-5fd7386bdc11
-- title:
--   Counter-machine library for printing circuits (part 1)
-- statement:
--   A library of counter-machine routines with exact specifications: clearing, copying, addition, subtraction, multiplication, powers of two, division, binary printing and for-loops; a compiler of index expressions $E$ (including bounded iteration) into counter-machine code; and the bookkeeping facts on array offsets and linear indices of `circuitOf`.
--
--   These are the building blocks of the printer that writes the description of `circuitOf P N` in logarithmic space.
-- source:
--   Lakhani–Mukhopadhyay, Approximating commutative rank of matrix spaces in NC, Section 5.3 (circuit implementation, pp. 23–24); infrastructure for the uniform-circuit construction behind Theorem 1.1

import Definitions.hex_6c.hex_a1.Def_CommutativeRankNC_Approximation_UC_Sem
import Definitions.hex_6d.hex_2f.Def_CommutativeRankNC_Approximation_UC_CM
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CommutativeRankNC.Approximation.UC.PR
open CommutativeRankNC.Approximation UC
theorem ex_seq {W : ℕ} {c₁ c₂ : Cmd} {s s₁ s₂ : CState} (h₁ : ExecB W c₁ s s₁)
    (h₂ : ExecB W c₂ s₁ s₂) : ExecB W (.seq c₁ c₂) s s₂ := .seq _ _ _ _ _ h₁ h₂
def clr (r : ℕ) : Cmd := .loop r (.dec r)
theorem clr_spec (W r : ℕ) (s : CState) : ∃ s', ExecB W (clr r) s s' ∧
    s'.regs = Function.update s.regs r 0 ∧ s'.out = s.out := by
  induction h : s.regs r generalizing s with
  | zero =>
    refine ⟨s, .loopDone _ _ _ h, ?_, rfl⟩
    rw [← h, Function.update_eq_self]
  | succ n ih =>
    have hd := ExecB.dec (W := W) r s
    obtain ⟨s', h', hr, ho⟩ := ih ⟨Function.update s.regs r (s.regs r - 1), s.out⟩
      (by simp [h])
    refine ⟨s', .loopStep _ _ _ _ _ (by omega) hd h', ?_, ho⟩
    rw [hr]; simp
def xfer2 (src d t : ℕ) : Cmd := .loop src (.seq (.dec src) (.seq (.inc d) (.inc t)))
theorem xfer2_spec (W src d t : ℕ) (hsd : src ≠ d) (hst : src ≠ t) (hdt : d ≠ t)
    (s : CState) (hb1 : s.regs d + s.regs src < 2 ^ W) (hb2 : s.regs t + s.regs src < 2 ^ W) :
    ∃ s', ExecB W (xfer2 src d t) s s' ∧ s'.out = s.out ∧
      s'.regs = Function.update (Function.update (Function.update s.regs src 0) d
        (s.regs d + s.regs src)) t (s.regs t + s.regs src) := by
  induction h : s.regs src generalizing s with
  | zero =>
    refine ⟨s, .loopDone _ _ _ h, rfl, ?_⟩
    funext r; simp only [Function.update_apply]; split_ifs <;> simp_all
  | succ n ih =>
    have e1 := ExecB.dec (W := W) src s
    set s1 : CState := ⟨Function.update s.regs src (s.regs src - 1), s.out⟩
    have e2 := ExecB.inc (W := W) d s1 (by simp [s1, Function.update_of_ne (Ne.symm hsd)]; omega)
    set s2 : CState := ⟨Function.update s1.regs d (s1.regs d + 1), s1.out⟩
    have e3 := ExecB.inc (W := W) t s2 (by
      simp [s2, s1, Function.update_of_ne (Ne.symm hst), Function.update_of_ne (Ne.symm hdt)]; omega)
    set s3 : CState := ⟨Function.update s2.regs t (s2.regs t + 1), s2.out⟩
    have h3 : s3.regs src = n := by
      simp [s3, s2, s1, Function.update_of_ne hst, Function.update_of_ne hsd, h]
    have hd3 : s3.regs d = s.regs d + 1 := by
      simp [s3, s2, s1, Function.update_of_ne hdt, Function.update_of_ne (Ne.symm hsd)]
    have ht3 : s3.regs t = s.regs t + 1 := by
      simp [s3, s2, s1, Function.update_of_ne (Ne.symm hdt), Function.update_of_ne (Ne.symm hst)]
    obtain ⟨s', h', ho, hr⟩ := ih s3 (by omega) (by omega) h3
    refine ⟨s', .loopStep _ _ _ _ _ (by omega) (ex_seq e1 (ex_seq e2 e3)) h', ho, ?_⟩
    rw [hr, hd3, ht3]
    funext r; simp only [Function.update_apply, s3, s2, s1]; split_ifs <;> omega
def xfer1 (src d : ℕ) : Cmd := .loop src (.seq (.dec src) (.inc d))
theorem xfer1_spec (W src d : ℕ) (hsd : src ≠ d)
    (s : CState) (hb1 : s.regs d + s.regs src < 2 ^ W) :
    ∃ s', ExecB W (xfer1 src d) s s' ∧ s'.out = s.out ∧
      s'.regs = Function.update (Function.update s.regs src 0) d (s.regs d + s.regs src) := by
  induction h : s.regs src generalizing s with
  | zero =>
    refine ⟨s, .loopDone _ _ _ h, rfl, ?_⟩
    funext r; simp only [Function.update_apply]; split_ifs <;> simp_all
  | succ n ih =>
    have e1 := ExecB.dec (W := W) src s
    set s1 : CState := ⟨Function.update s.regs src (s.regs src - 1), s.out⟩
    have e2 := ExecB.inc (W := W) d s1 (by simp [s1, Function.update_of_ne (Ne.symm hsd)]; omega)
    set s2 : CState := ⟨Function.update s1.regs d (s1.regs d + 1), s1.out⟩
    have h3 : s2.regs src = n := by simp [s2, s1, Function.update_of_ne hsd, h]
    have hd3 : s2.regs d = s.regs d + 1 := by
      simp [s2, s1, Function.update_of_ne (Ne.symm hsd)]
    obtain ⟨s', h', ho, hr⟩ := ih s2 (by omega) h3
    refine ⟨s', .loopStep _ _ _ _ _ (by omega) (ex_seq e1 e2) h', ho, ?_⟩
    rw [hr, hd3]
    funext r; simp only [Function.update_apply, s2, s1]; split_ifs <;> omega
def addTo (d src t : ℕ) : Cmd := .seq (clr t) (.seq (xfer2 src d t) (xfer1 t src))
theorem addTo_spec (W d src t : ℕ) (hsd : src ≠ d) (hst : src ≠ t) (hdt : d ≠ t)
    (s : CState) (hb : s.regs d + s.regs src < 2 ^ W) :
    ∃ s', ExecB W (addTo d src t) s s' ∧ s'.out = s.out ∧
      s'.regs d = s.regs d + s.regs src ∧ ∀ r, r ≠ d → r ≠ t → s'.regs r = s.regs r := by
  obtain ⟨s1, e1, r1, o1⟩ := clr_spec W t s
  obtain ⟨s2, e2, o2, r2⟩ := xfer2_spec W src d t hsd hst hdt s1
    (by rw [r1]; simp [Function.update_of_ne hdt, Function.update_of_ne hst]; omega)
    (by rw [r1]; simp [Function.update_of_ne hst]; omega)
  obtain ⟨s3, e3, o3, r3⟩ := xfer1_spec W t src (Ne.symm hst) s2
    (by rw [r2]; simp [Function.update_of_ne hsd, Function.update_of_ne hst, r1,
        Function.update_of_ne (Ne.symm hst), Function.update_of_ne (Ne.symm hdt)]; omega)
  refine ⟨s3, ex_seq e1 (ex_seq e2 e3), by rw [o3, o2, o1], ?_, ?_⟩
  · rw [r3, r2, r1]; simp [Function.update_apply, hsd, hdt, Ne.symm hsd, hst, Ne.symm hst]
  · intro r hrd hrt
    rw [r3, r2, r1]; simp only [Function.update_apply]; split_ifs <;> simp_all
def cpy (d src t : ℕ) : Cmd := .seq (clr d) (addTo d src t)
theorem cpy_spec (W d src t : ℕ) (hsd : src ≠ d) (hst : src ≠ t) (hdt : d ≠ t)
    (s : CState) (hb : s.regs src < 2 ^ W) :
    ∃ s', ExecB W (cpy d src t) s s' ∧ s'.out = s.out ∧
      s'.regs d = s.regs src ∧ ∀ r, r ≠ d → r ≠ t → s'.regs r = s.regs r := by
  obtain ⟨s1, e1, r1, o1⟩ := clr_spec W d s
  obtain ⟨s2, e2, o2, d2, f2⟩ := addTo_spec W d src t hsd hst hdt s1
    (by rw [r1]; simp [Function.update_of_ne hsd]; omega)
  refine ⟨s2, ex_seq e1 e2, by rw [o2, o1], ?_, ?_⟩
  · rw [d2, r1]; simp [Function.update_of_ne hsd]
  · intro r hrd hrt; rw [f2 r hrd hrt, r1]; simp [Function.update_of_ne hrd]
def subFrom (d src t1 t2 : ℕ) : Cmd := .seq (cpy t2 src t1) (.loop t2 (.seq (.dec t2) (.dec d)))
theorem decloop_spec (W t d : ℕ) (htd : t ≠ d) (s : CState) :
    ∃ s', ExecB W (.loop t (.seq (.dec t) (.dec d))) s s' ∧ s'.out = s.out ∧
      s'.regs = Function.update (Function.update s.regs t 0) d (s.regs d - s.regs t) := by
  induction h : s.regs t generalizing s with
  | zero =>
    refine ⟨s, .loopDone _ _ _ h, rfl, ?_⟩
    funext r; simp only [Function.update_apply]; split_ifs <;> simp_all
  | succ n ih =>
    have e1 := ExecB.dec (W := W) t s
    set s1 : CState := ⟨Function.update s.regs t (s.regs t - 1), s.out⟩
    have e2 := ExecB.dec (W := W) d s1
    set s2 : CState := ⟨Function.update s1.regs d (s1.regs d - 1), s1.out⟩
    have h3 : s2.regs t = n := by simp [s2, s1, Function.update_of_ne htd, h]
    have hd3 : s2.regs d = s.regs d - 1 := by
      simp [s2, s1, Function.update_of_ne (Ne.symm htd)]
    obtain ⟨s', h', ho, hr⟩ := ih s2 h3
    refine ⟨s', .loopStep _ _ _ _ _ (by omega) (ex_seq e1 e2) h', ho, ?_⟩
    rw [hr, hd3]
    funext r; simp only [Function.update_apply, s2, s1]; split_ifs <;> omega
theorem subFrom_spec (W d src t1 t2 : ℕ) (h1 : d ≠ src) (h2 : d ≠ t1) (h3 : d ≠ t2)
    (h4 : src ≠ t1) (h5 : src ≠ t2) (h6 : t1 ≠ t2)
    (s : CState) (hb : s.regs src < 2 ^ W) :
    ∃ s', ExecB W (subFrom d src t1 t2) s s' ∧ s'.out = s.out ∧
      s'.regs d = s.regs d - s.regs src ∧ ∀ r, r ≠ d → r ≠ t1 → r ≠ t2 → s'.regs r = s.regs r := by
  obtain ⟨s1, e1, o1, d1, f1⟩ := cpy_spec W t2 src t1 h5 h4 (Ne.symm h6) s hb
  obtain ⟨s2, e2, o2, r2⟩ := decloop_spec W t2 d (Ne.symm h3) s1
  refine ⟨s2, ex_seq e1 e2, by rw [o2, o1], ?_, ?_⟩
  · rw [r2]; simp [d1, f1 d h3 h2]
  · intro r hrd ht1 ht2; rw [r2]; simp [Function.update_of_ne hrd, Function.update_of_ne ht2,
      f1 r ht2 ht1]
def mulM (d a b t1 t2 : ℕ) : Cmd :=
  .seq (clr d) (.seq (cpy t2 b t1) (.loop t2 (.seq (.dec t2) (addTo d a t1))))
theorem mulloop_spec (W d a t1 t2 : ℕ) (h1 : d ≠ a) (h2 : d ≠ t1) (h3 : d ≠ t2)
    (h4 : a ≠ t1) (h5 : a ≠ t2) (h6 : t1 ≠ t2) (s : CState)
    (hb : s.regs d + s.regs a * s.regs t2 < 2 ^ W) :
    ∃ s', ExecB W (.loop t2 (.seq (.dec t2) (addTo d a t1))) s s' ∧ s'.out = s.out ∧
      s'.regs d = s.regs d + s.regs a * s.regs t2 ∧ s'.regs t2 = 0 ∧
      ∀ r, r ≠ d → r ≠ t1 → r ≠ t2 → s'.regs r = s.regs r := by
  induction h : s.regs t2 generalizing s with
  | zero =>
    exact ⟨s, .loopDone _ _ _ h, rfl, by simp, h, fun _ _ _ _ => rfl⟩
  | succ n ih =>
    have e1 := ExecB.dec (W := W) t2 s
    set s1 : CState := ⟨Function.update s.regs t2 (s.regs t2 - 1), s.out⟩
    obtain ⟨s2, e2, o2, d2, f2⟩ := addTo_spec W d a t1 (Ne.symm h1) h4 h2 s1 (by
      simp [s1, Function.update_of_ne h3, Function.update_of_ne h5]
      have : s.regs a ≤ s.regs a * s.regs t2 := by rw [h]; exact Nat.le_mul_of_pos_right _ (by omega)
      omega)
    have ht : s2.regs t2 = n := by rw [f2 t2 (Ne.symm h3) (Ne.symm h6)]; simp [s1, h]
    have ha : s2.regs a = s.regs a := by
      rw [f2 a (Ne.symm h1) h4]; simp [s1, Function.update_of_ne h5]
    have hd : s2.regs d = s.regs d + s.regs a := by rw [d2]; simp [s1, Function.update_of_ne h3,
      Function.update_of_ne h5]
    obtain ⟨s', h', ho, hd', ht', hf'⟩ := ih s2 (by rw [hd, ha, ht]; rw [h, Nat.mul_succ] at hb; omega) ht
    refine ⟨s', .loopStep _ _ _ _ _ (by omega) (ex_seq e1 e2) h', by rw [ho, o2], ?_, ht', ?_⟩
    · rw [hd', hd, ha]; ring
    · intro r hd1 ht1 ht2
      rw [hf' r hd1 ht1 ht2, f2 r hd1 ht1]; simp [s1, Function.update_of_ne ht2]
theorem mulM_spec (W d a b t1 t2 : ℕ) (h1 : d ≠ a) (h2 : d ≠ t1) (h3 : d ≠ t2)
    (h4 : a ≠ t1) (h5 : a ≠ t2) (h6 : t1 ≠ t2) (h7 : b ≠ d) (h8 : b ≠ t1) (h9 : b ≠ t2)
    (s : CState) (hb : s.regs a * s.regs b < 2 ^ W) (hb' : s.regs b < 2 ^ W) :
    ∃ s', ExecB W (mulM d a b t1 t2) s s' ∧ s'.out = s.out ∧
      s'.regs d = s.regs a * s.regs b ∧ ∀ r, r ≠ d → r ≠ t1 → r ≠ t2 → s'.regs r = s.regs r := by
  obtain ⟨s1, e1, r1, o1⟩ := clr_spec W d s
  obtain ⟨s2, e2, o2, d2, f2⟩ := cpy_spec W t2 b t1 h9 h8 (Ne.symm h6) s1
    (by rw [r1]; simp [Function.update_of_ne h7]; omega)
  have ha : s2.regs a = s.regs a := by rw [f2 a h5 h4, r1]; simp [Function.update_of_ne (Ne.symm h1)]
  have hd : s2.regs d = 0 := by rw [f2 d h3 h2, r1]; simp
  have ht : s2.regs t2 = s.regs b := by rw [d2, r1]; simp [Function.update_of_ne h7]
  obtain ⟨s3, e3, o3, d3, -, f3⟩ := mulloop_spec W d a t1 t2 h1 h2 h3 h4 h5 h6 s2
    (by rw [hd, ha, ht]; omega)
  refine ⟨s3, ex_seq e1 (ex_seq e2 e3), by rw [o3, o2, o1], by rw [d3, hd, ha, ht]; ring, ?_⟩
  intro r hd1 ht1 ht2
  rw [f3 r hd1 ht1 ht2, f2 r ht2 ht1, r1]; simp [Function.update_of_ne hd1]
def pow2M (d a t1 t2 t3 : ℕ) : Cmd :=
  .seq (clr d) (.seq (.inc d) (.seq (cpy t2 a t1)
    (.loop t2 (.seq (.dec t2) (.seq (cpy t3 d t1) (addTo d t3 t1))))))
theorem powloop_spec (W d t1 t2 t3 : ℕ) (h2 : d ≠ t1) (h3 : d ≠ t2) (h4 : d ≠ t3)
    (h6 : t1 ≠ t2) (h7 : t1 ≠ t3) (h8 : t2 ≠ t3) (s : CState)
    (hb : s.regs d * 2 ^ s.regs t2 < 2 ^ W) :
    ∃ s', ExecB W (.loop t2 (.seq (.dec t2) (.seq (cpy t3 d t1) (addTo d t3 t1)))) s s' ∧
      s'.out = s.out ∧ s'.regs d = s.regs d * 2 ^ s.regs t2 ∧
      ∀ r, r ≠ d → r ≠ t1 → r ≠ t2 → r ≠ t3 → s'.regs r = s.regs r := by
  induction h : s.regs t2 generalizing s with
  | zero => exact ⟨s, .loopDone _ _ _ h, rfl, by simp, fun _ _ _ _ _ => rfl⟩
  | succ n ih =>
    have e1 := ExecB.dec (W := W) t2 s
    set s1 : CState := ⟨Function.update s.regs t2 (s.regs t2 - 1), s.out⟩
    have hle : s.regs d ≤ s.regs d * 2 ^ s.regs t2 := Nat.le_mul_of_pos_right _ (by positivity)
    obtain ⟨s2, e2, o2, d2, f2⟩ := cpy_spec W t3 d t1 h4 h2 (Ne.symm h7) s1
      (by simp [s1, Function.update_of_ne h3]; omega)
    have hd2 : s2.regs d = s.regs d := by
      rw [f2 d h4 h2]; simp [s1, Function.update_of_ne h3]
    obtain ⟨s3, e3, o3, d3, f3⟩ := addTo_spec W d t3 t1 (Ne.symm h4) (Ne.symm h7) h2 s2
      (by
        rw [hd2, d2]; simp [s1, Function.update_of_ne h3]; rw [h, pow_succ] at hb
        have : s.regs d * 2 ≤ s.regs d * (2 ^ n * 2) :=
          Nat.mul_le_mul_left _ (by have := Nat.one_le_two_pow (n := n); omega)
        omega)
    have hd3 : s3.regs d = s.regs d * 2 := by
      rw [d3, hd2, d2]; simp [s1, Function.update_of_ne h3]; ring
    have ht3 : s3.regs t2 = n := by
      rw [f3 t2 (Ne.symm h3) (Ne.symm h6), f2 t2 h8 (Ne.symm h6)]; simp [s1, h]
    obtain ⟨s', h', ho, hd', hf'⟩ := ih s3 (by
      rw [hd3, ht3]; rw [h, pow_succ] at hb
      have : s.regs d * 2 * 2 ^ n = s.regs d * (2 ^ n * 2) := by ring
      omega) ht3
    refine ⟨s', .loopStep _ _ _ _ _ (by omega) (ex_seq e1 (ex_seq e2 e3)) h',
      by rw [ho, o3, o2], ?_, ?_⟩
    · rw [hd', hd3]; ring
    · intro r a1 a2 a3 a4
      rw [hf' r a1 a2 a3 a4, f3 r a1 a2, f2 r a4 a2]; simp [s1, Function.update_of_ne a3]
theorem pow2M_spec (W d a t1 t2 t3 : ℕ) (h1 : d ≠ a) (h2 : d ≠ t1) (h3 : d ≠ t2) (h4 : d ≠ t3)
    (h5 : a ≠ t1) (h5' : a ≠ t2) (h5'' : a ≠ t3)
    (h6 : t1 ≠ t2) (h7 : t1 ≠ t3) (h8 : t2 ≠ t3)
    (s : CState) (hb : 2 ^ s.regs a < 2 ^ W) :
    ∃ s', ExecB W (pow2M d a t1 t2 t3) s s' ∧ s'.out = s.out ∧
      s'.regs d = 2 ^ s.regs a ∧ ∀ r, r ≠ d → r ≠ t1 → r ≠ t2 → r ≠ t3 → s'.regs r = s.regs r := by
  have hab : s.regs a < 2 ^ W := lt_of_le_of_lt (Nat.lt_two_pow_self).le hb
  obtain ⟨s1, e1, r1, o1⟩ := clr_spec W d s
  have e2 := ExecB.inc (W := W) d s1 (by
    rw [r1]; simpa using lt_of_le_of_lt (Nat.one_le_two_pow) hb)
  set s2 : CState := ⟨Function.update s1.regs d (s1.regs d + 1), s1.out⟩
  obtain ⟨s3, e3, o3, d3, f3⟩ := cpy_spec W t2 a t1 h5' h5 (Ne.symm h6) s2
    (by simp [s2, r1, Function.update_of_ne (Ne.symm h1)]; exact hab)
  have hd3 : s3.regs d = 1 := by rw [f3 d h3 h2]; simp [s2, r1]
  have ht3 : s3.regs t2 = s.regs a := by
    rw [d3]; simp [s2, r1, Function.update_of_ne (Ne.symm h1)]
  obtain ⟨s4, e4, o4, d4, f4⟩ := powloop_spec W d t1 t2 t3 h2 h3 h4 h6 h7 h8 s3
    (by rw [hd3, ht3]; simpa using hb)
  refine ⟨s4, ex_seq e1 (ex_seq e2 (ex_seq e3 e4)), by rw [o4, o3]; simp [s2, o1], ?_, ?_⟩
  · rw [d4, hd3, ht3]; ring
  · intro r a1 a2 a3 a4
    rw [f4 r a1 a2 a3 a4, f3 r a3 a2]; simp [s2, r1, Function.update_of_ne a1]
end CommutativeRankNC.Approximation.UC.PR
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CommutativeRankNC.Approximation.UC.PR
open CommutativeRankNC.Approximation UC QAlgorithms.LocalHamiltonian
def incs (r : ℕ) : ℕ → Cmd
  | 0 => .skip
  | n + 1 => .seq (incs r n) (.inc r)
theorem incs_spec (W r : ℕ) : ∀ (n : ℕ) (s : CState), s.regs r + n < 2 ^ W →
    ∃ s', ExecB W (incs r n) s s' ∧ s'.out = s.out ∧
      s'.regs = Function.update s.regs r (s.regs r + n)
  | 0, s, _ => ⟨s, .skip s, rfl, by simp⟩
  | n + 1, s, h => by
    obtain ⟨s1, x1, o1, r1⟩ := incs_spec W r n s (by omega)
    have x2 := ExecB.inc (W := W) r s1 (by rw [r1, Function.update_self]; omega)
    refine ⟨_, ex_seq x1 x2, o1, ?_⟩
    rw [r1, Function.update_idem, Function.update_self, Nat.add_assoc]
def flagM (f b rm u t1 t2 : ℕ) : Cmd :=
  .seq (clr f) (.seq (cpy u b t1) (.seq (subFrom u rm t1 t2)
    (.ifz b .skip (.ifz u (.inc f) .skip))))
theorem flagM_spec (W f b rm u t1 t2 : ℕ)
    (hd : [f, b, rm, u, t1, t2].Nodup) (s : CState)
    (hb : s.regs b < 2 ^ W) (hr : s.regs rm < 2 ^ W)
    (h1 : s.regs b ≠ 0 → s.regs b ≤ s.regs rm → 1 < 2 ^ W) :
    ∃ s', ExecB W (flagM f b rm u t1 t2) s s' ∧ s'.out = s.out ∧
      s'.regs f = (if s.regs b ≠ 0 ∧ s.regs b ≤ s.regs rm then 1 else 0) ∧
      ∀ r, r ≠ f → r ≠ u → r ≠ t1 → r ≠ t2 → s'.regs r = s.regs r := by
  obtain ⟨s1, x1, r1, o1⟩ := clr_spec W f s
  obtain ⟨s2, x2, o2, v2, f2⟩ := cpy_spec W u b t1 (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) s1
    (by rw [r1]; simp [Function.update_of_ne (show b ≠ f by rintro rfl; simp at hd)]; exact hb)
  have hrm2 : s2.regs rm = s.regs rm := by
    rw [f2 rm (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), r1]; simp [Function.update_of_ne (show rm ≠ f by rintro rfl; simp at hd)]
  obtain ⟨s3, x3, o3, v3, f3⟩ := subFrom_spec W u rm t1 t2 (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd)
    (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) s2 (by rw [hrm2]; exact hr)
  have hu3 : s3.regs u = s.regs b - s.regs rm := by
    rw [v3, v2, hrm2, r1]; simp [Function.update_of_ne (show b ≠ f by rintro rfl; simp at hd)]
  have hb3 : s3.regs b = s.regs b := by
    rw [f3 b (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), f2 b (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), r1]
    simp [Function.update_of_ne (show b ≠ f by rintro rfl; simp at hd)]
  have hf3 : s3.regs f = 0 := by
    rw [f3 f (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), f2 f (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), r1]; simp
  have fr3 : ∀ r, r ≠ f → r ≠ u → r ≠ t1 → r ≠ t2 → s3.regs r = s.regs r := by
    intro r q1 q2 q3 q4; rw [f3 r q2 q3 q4, f2 r q2 q3, r1]; simp [Function.update_of_ne q1]
  by_cases hb0 : s.regs b = 0
  · refine ⟨s3, ex_seq x1 (ex_seq x2 (ex_seq x3 (.ifzZero _ _ _ _ _ (by rw [hb3, hb0])
      (.skip _)))), by rw [o3, o2, o1], by simp [hf3, hb0], fr3⟩
  · by_cases hle : s.regs b ≤ s.regs rm
    · have hu0 : s3.regs u = 0 := by rw [hu3]; omega
      have x4 := ExecB.inc (W := W) f s3 (by rw [hf3]; exact h1 hb0 hle)
      refine ⟨_, ex_seq x1 (ex_seq x2 (ex_seq x3 (.ifzPos _ _ _ _ _ (by rw [hb3]; exact hb0)
        (.ifzZero _ _ _ _ _ hu0 x4)))), by simp [o3, o2, o1], by simp [hf3, hb0, hle], ?_⟩
      intro r q1 q2 q3 q4; simp [Function.update_of_ne q1, fr3 r q1 q2 q3 q4]
    · have hu0 : s3.regs u ≠ 0 := by rw [hu3]; omega
      refine ⟨s3, ex_seq x1 (ex_seq x2 (ex_seq x3 (.ifzPos _ _ _ _ _ (by rw [hb3]; exact hb0)
        (.ifzPos _ _ _ _ _ hu0 (.skip _))))), by rw [o3, o2, o1], by simp [hf3, hle], fr3⟩
def divBody (q rm b f u t1 t2 : ℕ) : Cmd :=
  .seq (subFrom rm b t1 t2) (.seq (.inc q) (flagM f b rm u t1 t2))
theorem divloop_spec (W q rm b f u t1 t2 : ℕ) (hd : [q, rm, b, f, u, t1, t2].Nodup) :
    ∀ (m : ℕ) (s : CState), s.regs rm = m → s.regs b < 2 ^ W → s.regs q + m < 2 ^ W →
      s.regs f = (if s.regs b ≠ 0 ∧ s.regs b ≤ s.regs rm then 1 else 0) →
      ∃ s', ExecB W (.loop f (divBody q rm b f u t1 t2)) s s' ∧ s'.out = s.out ∧
        s'.regs q = s.regs q + (if s.regs b = 0 then 0 else m / s.regs b) ∧
        s'.regs rm = (if s.regs b = 0 then m else m % s.regs b) ∧
        ∀ r, r ≠ q → r ≠ rm → r ≠ f → r ≠ u → r ≠ t1 → r ≠ t2 → s'.regs r = s.regs r := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro s hm hb hq hf
  by_cases hc : s.regs b ≠ 0 ∧ s.regs b ≤ s.regs rm
  · have hf1 : s.regs f ≠ 0 := by rw [hf, if_pos hc]; omega
    obtain ⟨s1, x1, o1, v1, f1⟩ := subFrom_spec W rm b t1 t2 (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd)
      (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) s hb
    have hq1 : s1.regs q = s.regs q := f1 q (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd)
    have x2 := ExecB.inc (W := W) q s1 (by rw [hq1]; omega)
    set s2 : CState := ⟨Function.update s1.regs q (s1.regs q + 1), s1.out⟩
    have hb2 : s2.regs b = s.regs b := by
      simp [s2, Function.update_of_ne (show b ≠ q by rintro rfl; simp at hd)]
      exact f1 b (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd)
    have hrm2 : s2.regs rm = s.regs rm - s.regs b := by
      simp [s2, Function.update_of_ne (show rm ≠ q by rintro rfl; simp at hd), v1]
    obtain ⟨s3, x3, o3, v3, f3⟩ := flagM_spec W f b rm u t1 t2 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true, or_false, not_or] at hd ⊢; tauto)
        s2 (by rw [hb2]; exact hb) (by rw [hrm2]; omega) (by intro _ _; omega)
    have hb3 : s3.regs b = s.regs b := by
      rw [f3 b (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), hb2]
    have hrm3 : s3.regs rm = m - s.regs b := by
      rw [f3 rm (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), hrm2, hm]
    have hq3 : s3.regs q = s.regs q + 1 := by
      rw [f3 q (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd)]; simp [s2, hq1]
    obtain ⟨s', x', o', v', w', f'⟩ := ih (m - s.regs b) (by omega) s3 hrm3
      (by rw [hb3]; exact hb) (by rw [hq3]; omega) (by rw [v3, hb3, hrm3, hb2, hrm2, hm])
    refine ⟨s', .loopStep _ _ _ _ _ hf1 (ex_seq x1 (ex_seq x2 x3)) x', by
      rw [o', o3]; simp [s2, o1], ?_, ?_, ?_⟩
    · rw [v', hb3, hq3, if_neg hc.1, if_neg hc.1]
      have : m / s.regs b = (m - s.regs b) / s.regs b + 1 := by
        conv_lhs => rw [← Nat.sub_add_cancel (show s.regs b ≤ m by omega)]
        rw [Nat.add_div_right _ (by omega)]
      omega
    · rw [w', hb3, if_neg hc.1, if_neg hc.1]
      rw [← Nat.mod_eq_sub_mod (by omega)]
    · intro r r1 r2 r3 r4 r5 r6
      rw [f' r r1 r2 r3 r4 r5 r6, f3 r r3 r4 r5 r6]
      simp [s2, Function.update_of_ne r1]; exact f1 r r2 r5 r6
  · have hf0 : s.regs f = 0 := by rw [hf, if_neg hc]
    refine ⟨s, .loopDone _ _ _ hf0, rfl, ?_, ?_, fun _ _ _ _ _ _ _ => rfl⟩
    · split_ifs with h0
      · rfl
      · have : m < s.regs b := by rw [← hm]; push Not at hc; exact hc h0
        simp [Nat.div_eq_of_lt this]
    · split_ifs with h0
      · exact hm
      · have : m < s.regs b := by rw [← hm]; push Not at hc; exact hc h0
        rw [Nat.mod_eq_of_lt this, hm]
def divM (q rm a b f u t1 t2 : ℕ) : Cmd :=
  .seq (cpy rm a t1) (.seq (clr q) (.seq (flagM f b rm u t1 t2)
    (.loop f (divBody q rm b f u t1 t2))))
theorem divM_spec (W q rm a b f u t1 t2 : ℕ) (hd : [q, rm, a, b, f, u, t1, t2].Nodup)
    (s : CState) (ha : s.regs a < 2 ^ W) (hb : s.regs b < 2 ^ W) :
    ∃ s', ExecB W (divM q rm a b f u t1 t2) s s' ∧ s'.out = s.out ∧
      s'.regs q = s.regs a / s.regs b ∧ s'.regs rm = s.regs a % s.regs b ∧
      ∀ r, r ≠ q → r ≠ rm → r ≠ f → r ≠ u → r ≠ t1 → r ≠ t2 → s'.regs r = s.regs r := by
  obtain ⟨s1, x1, o1, v1, f1⟩ := cpy_spec W rm a t1 (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) s ha
  obtain ⟨s2, x2, r2, o2⟩ := clr_spec W q s1
  have hb2 : s2.regs b = s.regs b := by
    rw [r2]; simp [Function.update_of_ne (show b ≠ q by rintro rfl; simp at hd)]; exact f1 b (by rintro rfl; simp at hd) (by rintro rfl; simp at hd)
  have hrm2 : s2.regs rm = s.regs a := by
    rw [r2]; simp [Function.update_of_ne (show rm ≠ q by rintro rfl; simp at hd), v1]
  obtain ⟨s3, x3, o3, v3, f3⟩ := flagM_spec W f b rm u t1 t2 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true, or_false, not_or] at hd ⊢; tauto)
      s2 (by rw [hb2]; exact hb) (by rw [hrm2]; exact ha)
      (by intro h0 hle; rw [hb2] at h0; rw [hb2, hrm2] at hle; omega)
  have hb3 : s3.regs b = s.regs b := by rw [f3 b (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), hb2]
  have hrm3 : s3.regs rm = s.regs a := by
    rw [f3 rm (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), hrm2]
  have hq3 : s3.regs q = 0 := by rw [f3 q (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd) (by rintro rfl; simp at hd), r2]; simp
  obtain ⟨s4, x4, o4, v4, w4, f4⟩ := divloop_spec W q rm b f u t1 t2 (by simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true, or_false, not_or] at hd ⊢; tauto)
      (s.regs a) s3 hrm3 (by rw [hb3]; exact hb) (by rw [hq3]; omega)
      (by rw [v3, hb3, hrm3, hb2, hrm2])
  refine ⟨s4, ex_seq x1 (ex_seq x2 (ex_seq x3 x4)), by rw [o4, o3, o2, o1], ?_, ?_, ?_⟩
  · rw [v4, hq3, hb3]; split_ifs with h0 <;> simp [h0]
  · rw [w4, hb3]; split_ifs with h0 <;> simp [h0]
  · intro r q1 q2 q3 q4 q5 q6
    rw [f4 r q1 q2 q3 q4 q5 q6, f3 r q3 q4 q5 q6, r2]
    simp [Function.update_of_ne q1]; exact f1 r q2 q5
theorem bits_of_ne_zero (v : ℕ) (hv : v ≠ 0) :
    Nat.bits v = decide (v % 2 = 1) :: Nat.bits (v / 2) := by
  rcases Nat.mod_two_eq_zero_or_one v with h | h
  · have hv2 : v / 2 ≠ 0 := by omega
    have : v = 2 * (v / 2) := by omega
    conv_lhs => rw [this]
    rw [Nat.bit0_bits _ hv2]; simp [h]
  · have : v = 2 * (v / 2) + 1 := by omega
    conv_lhs => rw [this]
    rw [Nat.bit1_bits]; simp [h]
def pbLoop (x : ℕ) : Cmd :=
  .loop x (.seq (.emit true) (.seq (clr (x+1)) (.seq (.inc (x+1)) (.seq (.inc (x+1))
    (.seq (divM (x+2) (x+3) x (x+1) (x+4) (x+5) (x+6) (x+7))
    (.seq (.ifz (x+3) (.emit false) (.emit true)) (cpy x (x+2) (x+6))))))))
theorem pbLoop_spec (W x : ℕ) (hW : 4 ≤ 2 ^ W) :
    ∀ (v : ℕ) (s : CState), s.regs x = v → v < 2 ^ W →
      ∃ s', ExecB W (pbLoop x) s s' ∧
        s'.out = s.out ++ (Nat.bits v).flatMap (fun β => [true, β]) ∧
        ∀ r, (r < x ∨ x + 8 ≤ r) → s'.regs r = s.regs r := by
  intro v
  induction v using Nat.strong_induction_on with
  | _ v ih =>
  intro s hv hvW
  by_cases h0 : v = 0
  · subst h0; exact ⟨s, .loopDone _ _ _ hv, by simp, fun _ _ => rfl⟩
  · have x1 := ExecB.emit (W := W) true s
    set s1 : CState := ⟨s.regs, s.out ++ [true]⟩
    obtain ⟨s2, x2, r2, o2⟩ := clr_spec W (x+1) s1
    have x3 := ExecB.inc (W := W) (x+1) s2 (by rw [r2]; simp only [Function.update_self]; omega)
    set s3 : CState := ⟨Function.update s2.regs (x+1) (s2.regs (x+1) + 1), s2.out⟩
    have x4 := ExecB.inc (W := W) (x+1) s3 (by simp [s3, r2]; omega)
    set s4 : CState := ⟨Function.update s3.regs (x+1) (s3.regs (x+1) + 1), s3.out⟩
    have hx4 : s4.regs x = v := by simp [s4, s3, r2, s1, hv]
    have h24 : s4.regs (x+1) = 2 := by simp [s4, s3, r2]
    obtain ⟨s5, x5, o5, q5, m5, f5⟩ := divM_spec W (x+2) (x+3) x (x+1) (x+4) (x+5) (x+6) (x+7)
      (by simp only [List.nodup_nil, List.nodup_cons, List.mem_cons, List.mem_singleton, List.not_mem_nil, List.nodup_nil, not_false_eq_true, and_true,
        or_false, not_or]; omega) s4 (by rw [hx4]; exact hvW) (by rw [h24]; omega)
    rw [hx4, h24] at q5 m5
    have x6 : ExecB W (.ifz (x+3) (.emit false) (.emit true)) s5
        ⟨s5.regs, s5.out ++ [decide (v % 2 = 1)]⟩ := by
      rcases Nat.mod_two_eq_zero_or_one v with h | h
      · exact .ifzZero _ _ _ _ _ (by rw [m5, h]) (by simpa [h] using ExecB.emit (W := W) false s5)
      · exact .ifzPos _ _ _ _ _ (by rw [m5, h]; omega) (by simpa [h] using ExecB.emit (W := W) true s5)
    obtain ⟨s7, x7, o7, v7, f7⟩ := cpy_spec W x (x+2) (x+6) (by omega) (by omega) (by omega)
      ⟨s5.regs, s5.out ++ [decide (v % 2 = 1)]⟩ (by simp [q5]; omega)
    have hx7 : s7.regs x = v / 2 := by rw [v7]; simp [q5]
    obtain ⟨s', x', o', f'⟩ := ih (v / 2) (by omega) s7 hx7 (by omega)
    refine ⟨s', .loopStep _ _ _ _ _ (by omega)
      (ex_seq x1 (ex_seq x2 (ex_seq x3 (ex_seq x4 (ex_seq x5 (ex_seq x6 x7)))))) x', ?_, ?_⟩
    · rw [o', o7, bits_of_ne_zero v h0]; simp [o5, s4, s3, o2, s1]
    · intro r hr
      have q1 : r ≠ x := by omega
      have q2 : r ≠ x + 1 := by omega
      have q3 : r ≠ x + 2 := by omega
      have q4 : r ≠ x + 3 := by omega
      have q5' : r ≠ x + 4 := by omega
      have q6 : r ≠ x + 5 := by omega
      have q7 : r ≠ x + 6 := by omega
      have q8 : r ≠ x + 7 := by omega
      rw [f' r hr, f7 r q1 q7]
      simp only
      rw [f5 r q3 q4 q5' q6 q7 q8]
      simp [s4, s3, r2, s1, Function.update_of_ne q2]
def printBin (r x : ℕ) : Cmd :=
  .seq (cpy x r (x+1)) (.seq (pbLoop x) (.seq (.emit false) (.emit false)))
theorem printBin_spec (W r x : ℕ) (hrx : r < x) (hW : 4 ≤ 2 ^ W) (s : CState)
    (hv : s.regs r < 2 ^ W) :
    ∃ s', ExecB W (printBin r x) s s' ∧ s'.out = s.out ++ encBin (s.regs r) ∧
      ∀ r', r' < x → s'.regs r' = s.regs r' := by
  obtain ⟨s1, x1, o1, v1, f1⟩ := cpy_spec W x r (x+1) (by omega) (by omega) (by omega) s hv
  obtain ⟨s2, x2, o2, f2⟩ := pbLoop_spec W x hW _ s1 v1 hv
  have x3 := ExecB.emit (W := W) false s2
  have x4 := ExecB.emit (W := W) false ⟨s2.regs, s2.out ++ [false]⟩
  refine ⟨_, ex_seq x1 (ex_seq x2 (ex_seq x3 x4)), ?_, ?_⟩
  · simp [o2, o1, encBin]
  · intro r' hr'; simp only; rw [f2 r' (Or.inl hr'), f1 r' (by omega) (by omega)]
def forL (i rem : ℕ) (body : Cmd) : Cmd := .loop rem (.seq body (.seq (.inc i) (.dec rem)))
theorem forL_spec (W i rem : ℕ) (hir : i ≠ rem) (body : Cmd) (Good : CState → Prop)
    (f : ℕ → List Bool)
    (hbody : ∀ s, Good s → 0 < s.regs rem → ∃ s', ExecB W body s s' ∧ Good s' ∧
      s'.regs i = s.regs i ∧ s'.regs rem = s.regs rem ∧ s'.out = s.out ++ f (s.regs i))
    (hG : ∀ s, Good s → Good ⟨Function.update (Function.update s.regs i (s.regs i + 1)) rem
      (s.regs rem - 1), s.out⟩) :
    ∀ (m : ℕ) (s : CState), s.regs rem = m → Good s → s.regs i + m < 2 ^ W →
      ∃ s', ExecB W (forL i rem body) s s' ∧ Good s' ∧
        s'.out = s.out ++ (List.range' (s.regs i) m).flatMap f ∧
        s'.regs i = s.regs i + m ∧ s'.regs rem = 0 := by
  intro m
  induction m with
  | zero => intro s hm hg _; exact ⟨s, .loopDone _ _ _ hm, hg, by simp, by simp, hm⟩
  | succ m ih =>
    intro s hm hg hb
    obtain ⟨s1, x1, g1, i1, r1, o1⟩ := hbody s hg (by omega)
    have x2 := ExecB.inc (W := W) i s1 (by rw [i1]; omega)
    set s2 : CState := ⟨Function.update s1.regs i (s1.regs i + 1), s1.out⟩
    have x3 := ExecB.dec (W := W) rem s2
    set s3 : CState := ⟨Function.update s2.regs rem (s2.regs rem - 1), s2.out⟩
    have hs3 : s3 = ⟨Function.update (Function.update s1.regs i (s1.regs i + 1)) rem
        (s1.regs rem - 1), s1.out⟩ := by
      simp [s3, s2, Function.update_of_ne (Ne.symm hir)]
    have g3 : Good s3 := by rw [hs3]; exact hG s1 g1
    have hi3 : s3.regs i = s.regs i + 1 := by
      simp [s3, s2, Function.update_of_ne hir, i1]
    have hr3 : s3.regs rem = m := by simp [s3, s2, Function.update_of_ne (Ne.symm hir), r1, hm]
    obtain ⟨s', x', g', o', i', r'⟩ := ih s3 hr3 g3 (by omega)
    refine ⟨s', .loopStep _ _ _ _ _ (by omega) (ex_seq x1 (ex_seq x2 x3)) x', g', ?_, ?_, r'⟩
    · rw [o', hi3, List.range'_succ]; simp [s3, s2, o1, i1]
    · rw [i', hi3]; omega
end CommutativeRankNC.Approximation.UC.PR
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CommutativeRankNC.Approximation.UC.PR
open CommutativeRankNC.Approximation UC
theorem fmax_ge_init (g : ℕ → ℕ) : ∀ (l : List ℕ) (a : ℕ),
    a ≤ l.foldl (fun mx j => max mx (g j)) a
  | [], a => le_rfl
  | x :: l, a => le_trans (le_max_left a (g x)) (fmax_ge_init g l _)
theorem fmax_ge (g : ℕ → ℕ) : ∀ (l : List ℕ) (a j : ℕ), j ∈ l →
    g j ≤ l.foldl (fun mx j => max mx (g j)) a
  | [], a, j, h => by simp at h
  | x :: l, a, j, h => by
    rcases List.mem_cons.1 h with rfl | h
    · exact le_trans (le_max_right a (g j)) (fmax_ge_init g l _)
    · exact fmax_ge g l _ j h
theorem fmax_mono (g h : ℕ → ℕ) (hgh : ∀ j, g j ≤ h j) : ∀ (l : List ℕ) (a b : ℕ), a ≤ b →
    l.foldl (fun mx j => max mx (g j)) a ≤ l.foldl (fun mx j => max mx (h j)) b
  | [], a, b, hab => hab
  | x :: l, a, b, hab => fmax_mono g h hgh l _ _ (max_le_max hab (hgh x))
def istep (f : E) (N : ℕ) (σ : List ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (f.eval N (p.1 :: p.2 :: σ), p.2 + 1)
theorem istep_snd (f : E) (N : ℕ) (σ : List ℕ) (x : ℕ) :
    ∀ j, ((istep f N σ)^[j] (x, 0)).2 = j
  | 0 => rfl
  | j + 1 => by rw [Function.iterate_succ_apply', istep, istep_snd f N σ x j]
theorem iter_eval (n f x : E) (N : ℕ) (σ : List ℕ) :
    (E.iter n f x).eval N σ = ((istep f N σ)^[n.eval N σ] (x.eval N σ, 0)).1 := rfl
def lm (N : ℕ) : List ℕ → E → ℕ
  | _, .N => N
  | σ, .v i => σ.getD i 0
  | _, .c k => k
  | σ, .add a b => max (a.eval N σ + b.eval N σ) (max (lm N σ a) (lm N σ b))
  | σ, .sub a b => max (lm N σ a) (lm N σ b)
  | σ, .mul a b => max (a.eval N σ * b.eval N σ) (max (lm N σ a) (lm N σ b))
  | σ, .div a b => max (lm N σ a) (lm N σ b)
  | σ, .mod a b => max (lm N σ a) (lm N σ b)
  | σ, .pow2 a => max (2 ^ a.eval N σ) (lm N σ a)
  | σ, .lt a b x y => max (max (lm N σ a) (lm N σ b))
      (if a.eval N σ < b.eval N σ then lm N σ x else lm N σ y)
  | σ, .iter n f x => max (max (lm N σ n) (lm N σ x))
      ((List.range (n.eval N σ)).foldl (fun mx j =>
        max mx (lm N (((istep f N σ)^[j] (x.eval N σ, 0)).1 :: j :: σ) f)) 0)
theorem eval_le_lm (N : ℕ) : ∀ (e : E) (σ : List ℕ), e.eval N σ ≤ lm N σ e
  | .N, σ => le_rfl
  | .v i, σ => le_rfl
  | .c k, σ => le_rfl
  | .add a b, σ => le_max_left _ _
  | .sub a b, σ => by
    simp only [E.eval, lm]; exact le_trans (Nat.sub_le _ _) (le_trans (eval_le_lm N a σ) (le_max_left _ _))
  | .mul a b, σ => le_max_left _ _
  | .div a b, σ => by
    simp only [E.eval, lm]; exact le_trans (Nat.div_le_self _ _) (le_trans (eval_le_lm N a σ) (le_max_left _ _))
  | .mod a b, σ => by
    simp only [E.eval, lm]; exact le_trans (Nat.mod_le _ _) (le_trans (eval_le_lm N a σ) (le_max_left _ _))
  | .pow2 a, σ => le_max_left _ _
  | .lt a b x y, σ => by
    simp only [E.eval, lm]
    split_ifs
    · exact le_trans (eval_le_lm N x σ) (le_max_right _ _)
    · exact le_trans (eval_le_lm N y σ) (le_max_right _ _)
  | .iter n f x, σ => by
    rw [iter_eval]; simp only [lm]
    rcases h : n.eval N σ with _ | k
    · simp only [Function.iterate_zero, id]
      exact le_trans (eval_le_lm N x σ) (le_trans (le_max_right _ _) (le_max_left _ _))
    · rw [Function.iterate_succ_apply']
      conv_lhs => rw [istep]
      refine le_trans ?_ (le_max_right _ _)
      have := istep_snd f N σ (x.eval N σ) k
      refine le_trans ?_ (fmax_ge _ _ 0 k (by simp))
      rw [this]; exact eval_le_lm N f _
theorem lm_le_maxv (N : ℕ) : ∀ (e : E) (σ : List ℕ), lm N σ e ≤ e.maxv N σ
  | .N, σ => le_rfl
  | .v i, σ => le_rfl
  | .c k, σ => le_rfl
  | .add a b, σ => max_le_max le_rfl (max_le_max (lm_le_maxv N a σ) (lm_le_maxv N b σ))
  | .sub a b, σ => max_le_max (lm_le_maxv N a σ) (lm_le_maxv N b σ)
  | .mul a b, σ => max_le_max le_rfl (max_le_max (lm_le_maxv N a σ) (lm_le_maxv N b σ))
  | .div a b, σ => max_le_max (lm_le_maxv N a σ) (lm_le_maxv N b σ)
  | .mod a b, σ => max_le_max (lm_le_maxv N a σ) (lm_le_maxv N b σ)
  | .pow2 a, σ => max_le_max le_rfl (lm_le_maxv N a σ)
  | .lt a b x y, σ => by
    simp only [lm, E.maxv]
    refine max_le_max (max_le_max (lm_le_maxv N a σ) (lm_le_maxv N b σ)) ?_
    split_ifs
    · exact le_trans (lm_le_maxv N x σ) (le_max_left _ _)
    · exact le_trans (lm_le_maxv N y σ) (le_max_right _ _)
  | .iter n f x, σ => by
    simp only [lm, E.maxv]
    refine max_le_max (max_le_max (lm_le_maxv N n σ) (lm_le_maxv N x σ)) ?_
    exact fmax_mono _ _ (fun j => lm_le_maxv N f _) _ 0 0 le_rfl
def nvE : E → ℕ
  | .N => 0
  | .v i => i + 1
  | .c _ => 0
  | .add a b => max (nvE a) (nvE b)
  | .sub a b => max (nvE a) (nvE b)
  | .mul a b => max (nvE a) (nvE b)
  | .div a b => max (nvE a) (nvE b)
  | .mod a b => max (nvE a) (nvE b)
  | .pow2 a => (nvE a)
  | .lt a b x y => max (max (nvE a) (nvE b)) (max (nvE x) (nvE y))
  | .iter n f x => max (max (nvE n) (nvE x)) ((nvE f) - 2)
def vrIter (vr : ℕ → ℕ) (sb : ℕ) (i : ℕ) : ℕ :=
  if i = 0 then sb + 1 else if i = 1 then sb + 2 else vr (i - 2)
def compE (nr : ℕ) : (ℕ → ℕ) → E → ℕ → ℕ → Cmd
  | _, .N, dst, sb => cpy dst nr sb
  | vr, .v i, dst, sb => cpy dst (vr i) sb
  | _, .c k, dst, _ => .seq (clr dst) (incs dst k)
  | vr, .add a b, dst, sb => .seq (.seq (compE nr vr a sb (sb+2)) (compE nr vr b (sb+1) (sb+2)))
      (.seq (cpy dst sb (sb+2)) (addTo dst (sb+1) (sb+2)))
  | vr, .sub a b, dst, sb => .seq (.seq (compE nr vr a sb (sb+2)) (compE nr vr b (sb+1) (sb+2)))
      (.seq (cpy dst sb (sb+2)) (subFrom dst (sb+1) (sb+2) (sb+3)))
  | vr, .mul a b, dst, sb => .seq (.seq (compE nr vr a sb (sb+2)) (compE nr vr b (sb+1) (sb+2)))
      (mulM dst sb (sb+1) (sb+2) (sb+3))
  | vr, .div a b, dst, sb => .seq (.seq (compE nr vr a sb (sb+2)) (compE nr vr b (sb+1) (sb+2)))
      (divM dst (sb+2) sb (sb+1) (sb+3) (sb+4) (sb+5) (sb+6))
  | vr, .mod a b, dst, sb => .seq (.seq (compE nr vr a sb (sb+2)) (compE nr vr b (sb+1) (sb+2)))
      (divM (sb+2) dst sb (sb+1) (sb+3) (sb+4) (sb+5) (sb+6))
  | vr, .pow2 a, dst, sb => .seq (compE nr vr a sb (sb+1)) (pow2M dst sb (sb+1) (sb+2) (sb+3))
  | vr, .lt a b x y, dst, sb =>
      .seq (.seq (compE nr vr a sb (sb+2)) (compE nr vr b (sb+1) (sb+2)))
      (.seq (subFrom (sb+1) sb (sb+2) (sb+3))
        (.ifz (sb+1) (compE nr vr y dst (sb+2)) (compE nr vr x dst (sb+2))))
  | vr, .iter n f x, dst, sb =>
      .seq (compE nr vr n sb (sb+3)) (.seq (compE nr vr x (sb+1) (sb+3)) (.seq (clr (sb+2))
        (.seq (.loop sb (.seq (compE nr (vrIter vr sb) f (sb+3) (sb+4))
          (.seq (cpy (sb+1) (sb+3) (sb+4)) (.seq (.inc (sb+2)) (.dec sb)))))
        (cpy dst (sb+1) (sb+3)))))
def CSpec (W nr : ℕ) (e : E) : Prop :=
  ∀ (vr : ℕ → ℕ) (N : ℕ) (σ : List ℕ) (dst sb : ℕ) (s : CState),
    dst < sb → nr < sb → nr ≠ dst → (∀ i < (nvE e), vr i < sb ∧ vr i ≠ dst) →
    s.regs nr = N → (∀ i < (nvE e), s.regs (vr i) = σ.getD i 0) → lm N σ e < 2 ^ W →
    ∃ s', ExecB W (compE nr vr e dst sb) s s' ∧ s'.out = s.out ∧ s'.regs dst = e.eval N σ ∧
      ∀ r < sb, r ≠ dst → s'.regs r = s.regs r
theorem pair_spec (W nr : ℕ) (a b : E) (ha : CSpec W nr a) (hb : CSpec W nr b)
    (vr : ℕ → ℕ) (N : ℕ) (σ : List ℕ) (sb : ℕ) (s : CState) (hnr : nr < sb)
    (hv : ∀ i < max (nvE a) (nvE b), vr i < sb)
    (hN : s.regs nr = N) (hσ : ∀ i < max (nvE a) (nvE b), s.regs (vr i) = σ.getD i 0)
    (hla : lm N σ a < 2 ^ W) (hlb : lm N σ b < 2 ^ W) :
    ∃ s', ExecB W (.seq (compE nr vr a sb (sb+2)) (compE nr vr b (sb+1) (sb+2))) s s' ∧
      s'.out = s.out ∧ s'.regs sb = a.eval N σ ∧ s'.regs (sb+1) = b.eval N σ ∧
      ∀ r < sb, s'.regs r = s.regs r := by
  obtain ⟨s1, x1, o1, d1, f1⟩ := ha vr N σ sb (sb+2) s (by omega) (by omega) (by omega)
    (fun i hi => ⟨by have := hv i (by omega); omega, by have := hv i (by omega); omega⟩)
    hN (fun i hi => hσ i (by omega)) hla
  obtain ⟨s2, x2, o2, d2, f2⟩ := hb vr N σ (sb+1) (sb+2) s1 (by omega) (by omega) (by omega)
    (fun i hi => ⟨by have := hv i (by omega); omega, by have := hv i (by omega); omega⟩)
    (by rw [f1 nr (by omega) (by omega)]; exact hN)
    (fun i hi => by have := hv i (by omega); rw [f1 _ (by omega) (by omega)]; exact hσ i (by omega))
    hlb
  refine ⟨s2, ex_seq x1 x2, by rw [o2, o1], by rw [f2 sb (by omega) (by omega)]; exact d1, d2, ?_⟩
  intro r hr; rw [f2 r (by omega) (by omega), f1 r (by omega) (by omega)]
theorem nodup_div (dst sb : ℕ) (h : dst < sb) :
    [dst, sb+2, sb, sb+1, sb+3, sb+4, sb+5, sb+6].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]; omega
theorem nodup_mod (dst sb : ℕ) (h : dst < sb) :
    [sb+2, dst, sb, sb+1, sb+3, sb+4, sb+5, sb+6].Nodup := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, List.nodup_nil,
    not_false_eq_true, and_true]; omega
theorem vrIter_lt (vr : ℕ → ℕ) (sb m : ℕ) (h : ∀ i < m, vr i < sb) :
    ∀ i < m + 2, vrIter vr sb i < sb + 3 := by
  intro i hi; unfold vrIter
  split_ifs with h0 h1
  · omega
  · omega
  · have := h (i - 2) (by omega); omega
theorem vrIter_val (vr : ℕ → ℕ) (sb m : ℕ) (t : CState) (acc j : ℕ) (σ : List ℕ)
    (h1 : t.regs (sb+1) = acc) (h2 : t.regs (sb+2) = j) (h : ∀ i < m, t.regs (vr i) = σ.getD i 0) :
    ∀ i < m + 2, t.regs (vrIter vr sb i) = (acc :: j :: σ).getD i 0 := by
  intro i hi; unfold vrIter
  split_ifs with h0 h1'
  · subst h0; simpa using h1
  · subst h1'; simpa using h2
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 2 := ⟨i - 2, by omega⟩
    simp only [List.getD_cons_succ, Nat.add_sub_cancel]; exact h i' (by omega)
theorem istep_succ (f : E) (N : ℕ) (σ : List ℕ) (x j : ℕ) :
    ((istep f N σ)^[j+1] (x, 0)).1 = f.eval N (((istep f N σ)^[j] (x, 0)).1 :: j :: σ) := by
  rw [Function.iterate_succ_apply']
  conv_lhs => rw [istep]
  rw [istep_snd]
theorem compE_spec (W nr : ℕ) : ∀ e : E, CSpec W nr e := by
  intro e
  induction e with
  | N =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm] at hl
    obtain ⟨s1, x1, o1, d1, f1⟩ := cpy_spec W dst nr sb hnd (by omega) (by omega) s (by omega)
    exact ⟨s1, x1, o1, by rw [d1, hN]; rfl, fun r hr hrd => f1 r hrd (by omega)⟩
  | v i =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm] at hl
    have hi := hv i (by simp [nvE])
    have hs := hσ i (by simp [nvE])
    obtain ⟨s1, x1, o1, d1, f1⟩ := cpy_spec W dst (vr i) sb hi.2 (by omega) (by omega) s
      (by rw [hs]; exact hl)
    exact ⟨s1, x1, o1, by rw [d1, hs]; rfl, fun r hr hrd => f1 r hrd (by omega)⟩
  | c k =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm] at hl
    obtain ⟨s1, x1, r1, o1⟩ := clr_spec W dst s
    obtain ⟨s2, x2, o2, r2⟩ := incs_spec W dst k s1 (by rw [r1]; simp; exact hl)
    refine ⟨s2, ex_seq x1 x2, by rw [o2, o1], by rw [r2, r1]; simp [E.eval], fun r hr hrd => ?_⟩
    rw [r2, r1]; simp [Function.update_of_ne hrd]
  | add a b iha ihb =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm, max_lt_iff] at hl
    obtain ⟨hab, hla, hlb⟩ := hl
    have ea := eval_le_lm N a σ
    have eb := eval_le_lm N b σ
    obtain ⟨s1, x1, o1, a1, b1, f1⟩ := pair_spec W nr a b iha ihb vr N σ sb s hnr
      (fun i hi => (hv i hi).1) hN hσ hla hlb
    obtain ⟨s2, x2, o2, d2, f2⟩ := cpy_spec W dst sb (sb+2) (by omega) (by omega) (by omega) s1
      (by rw [a1]; omega)
    obtain ⟨s3, x3, o3, d3, f3⟩ := addTo_spec W dst (sb+1) (sb+2) (by omega) (by omega) (by omega) s2
      (by rw [d2, a1, f2 (sb+1) (by omega) (by omega), b1]; exact hab)
    refine ⟨s3, ex_seq x1 (ex_seq x2 x3), by rw [o3, o2, o1], ?_, ?_⟩
    · rw [d3, d2, a1, f2 (sb+1) (by omega) (by omega), b1]; rfl
    · intro r hr hrd; rw [f3 r hrd (by omega), f2 r hrd (by omega), f1 r hr]
  | sub a b iha ihb =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm, max_lt_iff] at hl
    obtain ⟨hla, hlb⟩ := hl
    have ea := eval_le_lm N a σ
    have eb := eval_le_lm N b σ
    obtain ⟨s1, x1, o1, a1, b1, f1⟩ := pair_spec W nr a b iha ihb vr N σ sb s hnr
      (fun i hi => (hv i hi).1) hN hσ hla hlb
    obtain ⟨s2, x2, o2, d2, f2⟩ := cpy_spec W dst sb (sb+2) (by omega) (by omega) (by omega) s1
      (by rw [a1]; omega)
    obtain ⟨s3, x3, o3, d3, f3⟩ := subFrom_spec W dst (sb+1) (sb+2) (sb+3) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) s2
      (by rw [f2 (sb+1) (by omega) (by omega), b1]; omega)
    refine ⟨s3, ex_seq x1 (ex_seq x2 x3), by rw [o3, o2, o1], ?_, ?_⟩
    · rw [d3, d2, a1, f2 (sb+1) (by omega) (by omega), b1]; rfl
    · intro r hr hrd; rw [f3 r hrd (by omega) (by omega), f2 r hrd (by omega), f1 r hr]
  | mul a b iha ihb =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm, max_lt_iff] at hl
    obtain ⟨hab, hla, hlb⟩ := hl
    have ea := eval_le_lm N a σ
    have eb := eval_le_lm N b σ
    obtain ⟨s1, x1, o1, a1, b1, f1⟩ := pair_spec W nr a b iha ihb vr N σ sb s hnr
      (fun i hi => (hv i hi).1) hN hσ hla hlb
    obtain ⟨s2, x2, o2, d2, f2⟩ := mulM_spec W dst sb (sb+1) (sb+2) (sb+3) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s1
      (by rw [a1, b1]; exact hab) (by rw [b1]; omega)
    refine ⟨s2, ex_seq x1 x2, by rw [o2, o1], by rw [d2, a1, b1]; rfl, ?_⟩
    intro r hr hrd; rw [f2 r hrd (by omega) (by omega), f1 r hr]
  | div a b iha ihb =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm, max_lt_iff] at hl
    obtain ⟨hla, hlb⟩ := hl
    have ea := eval_le_lm N a σ
    have eb := eval_le_lm N b σ
    obtain ⟨s1, x1, o1, a1, b1, f1⟩ := pair_spec W nr a b iha ihb vr N σ sb s hnr
      (fun i hi => (hv i hi).1) hN hσ hla hlb
    obtain ⟨s2, x2, o2, d2, -, f2⟩ := divM_spec W dst (sb+2) sb (sb+1) (sb+3) (sb+4) (sb+5) (sb+6)
      (nodup_div dst sb hdst) s1 (by rw [a1]; omega) (by rw [b1]; omega)
    refine ⟨s2, ex_seq x1 x2, by rw [o2, o1], by rw [d2, a1, b1]; rfl, ?_⟩
    intro r hr hrd
    rw [f2 r hrd (by omega) (by omega) (by omega) (by omega) (by omega), f1 r hr]
  | mod a b iha ihb =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm, max_lt_iff] at hl
    obtain ⟨hla, hlb⟩ := hl
    have ea := eval_le_lm N a σ
    have eb := eval_le_lm N b σ
    obtain ⟨s1, x1, o1, a1, b1, f1⟩ := pair_spec W nr a b iha ihb vr N σ sb s hnr
      (fun i hi => (hv i hi).1) hN hσ hla hlb
    obtain ⟨s2, x2, o2, -, d2, f2⟩ := divM_spec W (sb+2) dst sb (sb+1) (sb+3) (sb+4) (sb+5) (sb+6)
      (nodup_mod dst sb hdst) s1 (by rw [a1]; omega) (by rw [b1]; omega)
    refine ⟨s2, ex_seq x1 x2, by rw [o2, o1], by rw [d2, a1, b1]; rfl, ?_⟩
    intro r hr hrd
    rw [f2 r (by omega) hrd (by omega) (by omega) (by omega) (by omega), f1 r hr]
  | pow2 a iha =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm, max_lt_iff] at hl
    obtain ⟨hp, hla⟩ := hl
    obtain ⟨s1, x1, o1, a1, f1⟩ := iha vr N σ sb (sb+1) s (by omega) (by omega) (by omega)
      (fun i hi => ⟨by have := (hv i hi).1; omega, by have := (hv i hi).1; omega⟩) hN hσ hla
    obtain ⟨s2, x2, o2, d2, f2⟩ := pow2M_spec W dst sb (sb+1) (sb+2) (sb+3) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) s1
      (by rw [a1]; exact hp)
    refine ⟨s2, ex_seq x1 x2, by rw [o2, o1], by rw [d2, a1]; rfl, ?_⟩
    intro r hr hrd
    rw [f2 r hrd (by omega) (by omega) (by omega), f1 r (by omega) (by omega)]
  | lt a b x y iha ihb ihx ihy =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    simp only [lm, max_lt_iff] at hl
    obtain ⟨⟨hla, hlb⟩, hlxy⟩ := hl
    have ea := eval_le_lm N a σ
    have eb := eval_le_lm N b σ
    have hvab : ∀ i < max (nvE a) (nvE b), vr i < sb := fun i hi =>
      (hv i (lt_of_lt_of_le hi (le_max_left _ _))).1
    have hσab : ∀ i < max (nvE a) (nvE b), s.regs (vr i) = σ.getD i 0 := fun i hi =>
      hσ i (lt_of_lt_of_le hi (le_max_left _ _))
    have hvx : ∀ i < nvE x, vr i < sb ∧ vr i ≠ dst := fun i hi =>
      hv i (lt_of_lt_of_le hi (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hσx : ∀ i < nvE x, s.regs (vr i) = σ.getD i 0 := fun i hi =>
      hσ i (lt_of_lt_of_le hi (le_trans (le_max_left _ _) (le_max_right _ _)))
    have hvy : ∀ i < nvE y, vr i < sb ∧ vr i ≠ dst := fun i hi =>
      hv i (lt_of_lt_of_le hi (le_trans (le_max_right _ _) (le_max_right _ _)))
    have hσy : ∀ i < nvE y, s.regs (vr i) = σ.getD i 0 := fun i hi =>
      hσ i (lt_of_lt_of_le hi (le_trans (le_max_right _ _) (le_max_right _ _)))
    obtain ⟨s1, x1, o1, a1, b1, f1⟩ := pair_spec W nr a b iha ihb vr N σ sb s hnr
      hvab hN hσab hla hlb
    obtain ⟨s2, x2, o2, d2, f2⟩ := subFrom_spec W (sb+1) sb (sb+2) (sb+3) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) s1 (by rw [a1]; omega)
    rw [b1, a1] at d2
    have hN2 : s2.regs nr = N := by rw [f2 nr (by omega) (by omega) (by omega), f1 nr hnr]; exact hN
    by_cases hab : a.eval N σ < b.eval N σ
    · rw [if_pos hab] at hlxy
      obtain ⟨s3, x3, o3, d3, f3⟩ := ihx vr N σ dst (sb+2) s2 (by omega) (by omega) hnd
        (fun i hi => ⟨by have := (hvx i hi).1; omega, (hvx i hi).2⟩) hN2
        (fun i hi => by
          have := (hvx i hi).1
          rw [f2 _ (by omega) (by omega) (by omega), f1 _ this]; exact hσx i hi) hlxy
      refine ⟨s3, ex_seq x1 (ex_seq x2 (ExecB.ifzPos _ _ _ _ _ (by omega) x3)), by rw [o3, o2, o1],
        by rw [d3]; simp only [E.eval, if_pos hab], ?_⟩
      intro r hr hrd
      rw [f3 r (by omega) hrd, f2 r (by omega) (by omega) (by omega), f1 r hr]
    · rw [if_neg hab] at hlxy
      obtain ⟨s3, x3, o3, d3, f3⟩ := ihy vr N σ dst (sb+2) s2 (by omega) (by omega) hnd
        (fun i hi => ⟨by have := (hvy i hi).1; omega, (hvy i hi).2⟩) hN2
        (fun i hi => by
          have := (hvy i hi).1
          rw [f2 _ (by omega) (by omega) (by omega), f1 _ this]; exact hσy i hi) hlxy
      refine ⟨s3, ex_seq x1 (ex_seq x2 (ExecB.ifzZero _ _ _ _ _ (by omega) x3)), by rw [o3, o2, o1],
        by rw [d3]; simp only [E.eval, if_neg hab], ?_⟩
      intro r hr hrd
      rw [f3 r (by omega) hrd, f2 r (by omega) (by omega) (by omega), f1 r hr]
  | iter n f x ihn ihf ihx =>
    intro vr N σ dst sb s hdst hnr hnd hv hN hσ hl
    have hle := eval_le_lm N (E.iter n f x) σ
    have hl0 := hl
    simp only [lm, max_lt_iff] at hl
    obtain ⟨⟨hln, hlx⟩, hlf⟩ := hl
    have en := eval_le_lm N n σ
    have hvn : ∀ i < nvE n, vr i < sb := fun i hi =>
      (hv i (lt_of_lt_of_le hi (le_trans (le_max_left _ _) (le_max_left _ _)))).1
    have hσn : ∀ i < nvE n, s.regs (vr i) = σ.getD i 0 := fun i hi =>
      hσ i (lt_of_lt_of_le hi (le_trans (le_max_left _ _) (le_max_left _ _)))
    have hvx : ∀ i < nvE x, vr i < sb := fun i hi =>
      (hv i (lt_of_lt_of_le hi (le_trans (le_max_right _ _) (le_max_left _ _)))).1
    have hσx : ∀ i < nvE x, s.regs (vr i) = σ.getD i 0 := fun i hi =>
      hσ i (lt_of_lt_of_le hi (le_trans (le_max_right _ _) (le_max_left _ _)))
    have hvf : ∀ i < nvE f - 2, vr i < sb := fun i hi =>
      (hv i (lt_of_lt_of_le hi (le_max_right _ _))).1
    have hσf : ∀ i < nvE f - 2, s.regs (vr i) = σ.getD i 0 := fun i hi =>
      hσ i (lt_of_lt_of_le hi (le_max_right _ _))
    obtain ⟨s1, x1, o1, d1, f1⟩ := ihn vr N σ sb (sb+3) s (by omega) (by omega) (by omega)
      (fun i hi => ⟨by have := hvn i hi; omega, by have := hvn i hi; omega⟩) hN hσn hln
    obtain ⟨s2, x2, o2, d2, f2⟩ := ihx vr N σ (sb+1) (sb+3) s1 (by omega) (by omega) (by omega)
      (fun i hi => ⟨by have := hvx i hi; omega, by have := hvx i hi; omega⟩)
      (by rw [f1 nr (by omega) (by omega)]; exact hN)
      (fun i hi => by
        have := hvx i hi
        rw [f1 _ (by omega) (by omega)]; exact hσx i hi) hlx
    obtain ⟨s3, x3, r3, o3⟩ := clr_spec W (sb+2) s2
    have key : ∀ k (t : CState) (j : ℕ), t.regs sb = k → j + k = n.eval N σ → t.regs (sb+2) = j →
        t.regs (sb+1) = ((istep f N σ)^[j] (x.eval N σ, 0)).1 → t.regs nr = N →
        (∀ i < nvE f - 2, t.regs (vr i) = σ.getD i 0) →
        ∃ t', ExecB W (.loop sb (.seq (compE nr (vrIter vr sb) f (sb+3) (sb+4))
          (.seq (cpy (sb+1) (sb+3) (sb+4)) (.seq (.inc (sb+2)) (.dec sb))))) t t' ∧
          t'.out = t.out ∧
          t'.regs (sb+1) = ((istep f N σ)^[n.eval N σ] (x.eval N σ, 0)).1 ∧
          ∀ r < sb, t'.regs r = t.regs r := by
      intro k
      induction k with
      | zero =>
        intro t j hk hj h2 h1 hN' hσ'
        have : j = n.eval N σ := by omega
        subst this
        exact ⟨t, ExecB.loopDone _ _ _ hk, rfl, h1, fun r hr => rfl⟩
      | succ k ih =>
        intro t j hk hj h2 h1 hN' hσ'
        have hjlt : j < n.eval N σ := by omega
        have hlfj : lm N (((istep f N σ)^[j] (x.eval N σ, 0)).1 :: j :: σ) f < 2 ^ W :=
          lt_of_le_of_lt (fmax_ge (fun j => lm N (((istep f N σ)^[j] (x.eval N σ, 0)).1 :: j :: σ) f)
            (List.range (n.eval N σ)) 0 j (List.mem_range.2 hjlt)) hlf
        have efj := eval_le_lm N f (((istep f N σ)^[j] (x.eval N σ, 0)).1 :: j :: σ)
        obtain ⟨u1, y1, p1, e1, g1⟩ := ihf (vrIter vr sb) N
          (((istep f N σ)^[j] (x.eval N σ, 0)).1 :: j :: σ) (sb+3) (sb+4) t
          (by omega) (by omega) (by omega)
          (fun i hi => by
            have := vrIter_lt vr sb (nvE f - 2) hvf i (by omega); exact ⟨by omega, by omega⟩)
          hN' (fun i hi => vrIter_val vr sb (nvE f - 2) t _ j σ h1 h2 hσ' i (by omega)) hlfj
        obtain ⟨u2, y2, p2, d2', g2⟩ := cpy_spec W (sb+1) (sb+3) (sb+4) (by omega) (by omega)
          (by omega) u1 (by rw [e1]; omega)
        have hu2j : u2.regs (sb+2) = j := by
          rw [g2 _ (by omega) (by omega), g1 _ (by omega) (by omega), h2]
        have xi := ExecB.inc (W := W) (sb+2) u2 (by rw [hu2j]; omega)
        have xd := ExecB.dec (W := W) sb
          ⟨Function.update u2.regs (sb+2) (u2.regs (sb+2) + 1), u2.out⟩
        have hsb : u2.regs sb = k + 1 := by
          rw [g2 _ (by omega) (by omega), g1 _ (by omega) (by omega), hk]
        obtain ⟨t', z, o', a', f'⟩ := ih ⟨Function.update (Function.update u2.regs (sb+2)
            (u2.regs (sb+2) + 1)) sb (Function.update u2.regs (sb+2) (u2.regs (sb+2) + 1) sb - 1),
            u2.out⟩ (j+1)
          (by dsimp only; rw [Function.update_self, Function.update_of_ne (show sb ≠ sb + 2 by omega),
                hsb]; rfl)
          (by omega)
          (by dsimp only; rw [Function.update_of_ne (show sb + 2 ≠ sb by omega), Function.update_self,
                hu2j])
          (by
            dsimp only
            rw [Function.update_of_ne (show sb + 1 ≠ sb by omega),
              Function.update_of_ne (show sb + 1 ≠ sb + 2 by omega), d2', e1, istep_succ])
          (by
            dsimp only
            rw [Function.update_of_ne (show nr ≠ sb by omega),
              Function.update_of_ne (show nr ≠ sb + 2 by omega),
              g2 _ (by omega) (by omega), g1 _ (by omega) (by omega), hN'])
          (fun i hi => by
            have := hvf i hi
            dsimp only
            rw [Function.update_of_ne (show vr i ≠ sb by omega),
              Function.update_of_ne (show vr i ≠ sb + 2 by omega),
              g2 _ (by omega) (by omega), g1 _ (by omega) (by omega)]; exact hσ' i hi)
        refine ⟨t', ExecB.loopStep _ _ _ _ _ (by omega) (ex_seq y1 (ex_seq y2 (ex_seq xi xd))) z,
          by rw [o']; simp [p2, p1], a', fun r hr => ?_⟩
        rw [f' r hr]
        dsimp only
        rw [Function.update_of_ne (show r ≠ sb by omega),
          Function.update_of_ne (show r ≠ sb + 2 by omega)]
        rw [g2 _ (by omega) (by omega), g1 _ (by omega) (by omega)]
    have h3sb : s3.regs sb = n.eval N σ := by
      rw [r3, Function.update_of_ne (show sb ≠ sb + 2 by omega), f2 sb (by omega) (by omega), d1]
    obtain ⟨s4, x4, o4, a4, f4⟩ := key _ s3 0 h3sb (by omega) (by rw [r3]; simp)
      (by rw [r3, Function.update_of_ne (show sb + 1 ≠ sb + 2 by omega), d2]; rfl)
      (by rw [r3, Function.update_of_ne (show nr ≠ sb + 2 by omega), f2 nr (by omega) (by omega),
        f1 nr (by omega) (by omega)]; exact hN)
      (fun i hi => by
        have := hvf i hi
        rw [r3, Function.update_of_ne (show vr i ≠ sb + 2 by omega), f2 _ (by omega) (by omega),
          f1 _ (by omega) (by omega)]; exact hσf i hi)
    rw [iter_eval] at hle
    obtain ⟨s5, x5, o5, d5, f5⟩ := cpy_spec W dst (sb+1) (sb+3) (by omega) (by omega) (by omega) s4
      (by rw [a4]; omega)
    refine ⟨s5, ex_seq x1 (ex_seq x2 (ex_seq x3 (ex_seq x4 x5))), by rw [o5, o4, o3, o2, o1],
      by rw [d5, a4, iter_eval], fun r hr hrd => ?_⟩
    rw [f5 r hrd (by omega), f4 r hr, r3, Function.update_of_ne (show r ≠ sb + 2 by omega),
      f2 r (by omega) (by omega), f1 r (by omega) (by omega)]
end CommutativeRankNC.Approximation.UC.PR
end
section
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace CommutativeRankNC.Approximation.UC.PR
open CommutativeRankNC.Approximation UC KarpLiptonOM QAlgorithms.LocalHamiltonian
theorem indices_length : ∀ ds : List ℕ, (indices ds).length = ds.prod
  | [] => rfl
  | d :: ds => by
    simp only [indices, List.length_flatMap, List.length_map, indices_length ds, List.prod_cons]
    rw [List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
theorem range_mul_flatMap (P : ℕ) : ∀ d : ℕ,
    (List.range d).flatMap (fun i => (List.range P).map (fun x => i * P + x)) = List.range (d * P)
  | 0 => by simp
  | d + 1 => by
    rw [List.range_succ, List.flatMap_append, range_mul_flatMap P d, Nat.succ_mul, List.range_add]
    simp
theorem lin_indices : ∀ ds : List ℕ, (indices ds).map (lin ds) = List.range ds.prod
  | [] => rfl
  | d :: ds => by
    simp only [indices, List.map_flatMap, List.map_map, List.prod_cons]
    have : ∀ i, List.map (lin (d :: ds) ∘ fun x => i :: x) (indices ds) =
        (List.range ds.prod).map (fun x => i * ds.prod + x) := by
      intro i
      rw [← lin_indices ds, List.map_map]
      rfl
    simp only [this]
    exact range_mul_flatMap _ d
theorem mem_indices : ∀ (ds idx : List ℕ), idx ∈ indices ds → List.Forall₂ (· < ·) idx ds
  | [], idx, h => by simp [indices] at h; subst h; exact List.Forall₂.nil
  | d :: ds, idx, h => by
    simp only [indices, List.mem_flatMap, List.mem_range, List.mem_map] at h
    obtain ⟨i, hi, t, ht, rfl⟩ := h
    exact List.Forall₂.cons hi (mem_indices ds t ht)
theorem indices_mem : ∀ (ds idx : List ℕ), List.Forall₂ (· < ·) idx ds → idx ∈ indices ds
  | [], idx, h => by cases h; simp [indices]
  | d :: ds, idx, h => by
    cases h with
    | cons h1 h2 =>
      simp only [indices, List.mem_flatMap, List.mem_range, List.mem_map]
      exact ⟨_, h1, _, indices_mem ds _ h2, rfl⟩
theorem lin_lt : ∀ (ds idx : List ℕ), List.Forall₂ (· < ·) idx ds → lin ds idx < ds.prod
  | [], idx, h => by cases h; simp [lin]
  | d :: ds, idx, h => by
    cases h with
    | cons h1 h2 =>
      rename_i i idx'
      have := lin_lt ds idx' h2
      simp only [lin, List.headD_cons, List.tail_cons, List.prod_cons]
      calc i * ds.prod + lin ds idx' < i * ds.prod + ds.prod := by omega
        _ = (i + 1) * ds.prod := by ring
        _ ≤ d * ds.prod := Nat.mul_le_mul_right _ h1
theorem lin_getElem (ds : List ℕ) (k : ℕ) (hk : k < (indices ds).length) :
    lin ds (indices ds)[k] = k := by
  have h1 : ((indices ds).map (lin ds))[k]'(by simpa using hk) = lin ds (indices ds)[k] :=
    List.getElem_map _
  rw [← h1]
  simp only [lin_indices, List.getElem_range]
theorem offN_succ (P : Prog) (N b : ℕ) (hb : b < P.decls.length) :
    offN P N (b + 1) = offN P N b + (P.decls[b]).sizeN N := by
  simp only [offN, List.take_add_one, List.getElem?_eq_getElem hb, Option.toList_some,
    List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  ring
theorem offN_le_succ (P : Prog) (N b : ℕ) : offN P N b ≤ offN P N (b + 1) := by
  by_cases hb : b < P.decls.length
  · rw [offN_succ P N b hb]; omega
  · simp only [offN]
    rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
theorem offN_mono (P : Prog) (N : ℕ) {a b : ℕ} (h : a ≤ b) : offN P N a ≤ offN P N b := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (offN_le_succ P N _)
theorem N_le_offN (P : Prog) (N a : ℕ) : N ≤ offN P N a := by simp [offN]
theorem gatesN_length (P : Prog) (N : ℕ) :
    (gatesN P N).length = offN P N P.decls.length - N := by
  simp only [gatesN, List.length_flatMap, List.length_map, indices_length, offN, List.take_length]
  have : ∀ (l : List Decl) (k : ℕ), (List.map (fun a => (a.1.dimsN N).prod) (l.zipIdx k)).sum =
      (List.map (fun d => Decl.sizeN d N) l).sum := by
    intro l; induction l with
    | nil => intro k; rfl
    | cons d l ih => intro k; simp [List.zipIdx_cons, ih, Decl.sizeN]
  rw [this]; omega
theorem offN_size_le (P : Prog) (N b : ℕ) (hb : b < P.decls.length) :
    offN P N b + (P.decls[b]).sizeN N ≤ N + (gatesN P N).length := by
  rw [← offN_succ P N b hb, gatesN_length]
  have := offN_mono P N (show b + 1 ≤ P.decls.length by omega)
  have := N_le_offN P N P.decls.length
  omega
theorem resolve_lt (P : Prog) (N a cur : ℕ) (σ : List ℕ) (r : Ref) (w : ℕ)
    (h : r.resolve P N a cur σ = some w) : w < offN P N a + cur := by
  cases r with
  | inp e =>
    simp only [Ref.resolve] at h
    split_ifs at h with h1
    · cases h; have := N_le_offN P N a; omega
  | arr b es =>
    simp only [Ref.resolve] at h
    rcases hd : P.decls[b]? with _ | d
    · rw [hd] at h; simp at h
    · rw [hd] at h
      simp only at h
      split_ifs at h with h1
      cases h
      obtain ⟨hb, hd'⟩ := List.getElem?_eq_some_iff.1 hd
      have hl := lin_lt _ _ h1.1
      rcases h1.2 with h2 | ⟨rfl, h2⟩
      · have := offN_succ P N b hb
        have := offN_mono P N (show b + 1 ≤ a by omega)
        rw [hd'] at *
        simp only [Decl.sizeN] at *
        omega
      · omega
theorem gate_refs_lt (P : Prog) (N a cur : ℕ) (σ : List ℕ) :
    ∀ (body : Body), ∀ r ∈ (body.gate P N a cur σ).refs, r < offN P N a + cur
  | .const b => by simp [Body.gate, Gate.refs]
  | .not x => by
    simp only [Body.gate]
    rcases h : x.resolve P N a cur σ with _ | w
    · simp [Gate.refs]
    · simp only [Gate.refs, List.mem_singleton]; rintro r rfl; exact resolve_lt P N a cur σ x _ h
  | .and x y => by
    simp only [Body.gate]
    rcases h : x.resolve P N a cur σ with _ | w <;> rcases h' : y.resolve P N a cur σ with _ | w'
    · simp [Gate.refs]
    · simp [Gate.refs]
    · simp [Gate.refs]
    · simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact resolve_lt P N a cur σ x _ h
      · exact resolve_lt P N a cur σ y _ h'
  | .or x y => by
    simp only [Body.gate]
    rcases h : x.resolve P N a cur σ with _ | w <;> rcases h' : y.resolve P N a cur σ with _ | w'
    · simp [Gate.refs]
    · simp [Gate.refs]
    · simp [Gate.refs]
    · simp only [Gate.refs, List.mem_cons, List.not_mem_nil, or_false]
      rintro r (rfl | rfl)
      · exact resolve_lt P N a cur σ x _ h
      · exact resolve_lt P N a cur σ y _ h'
  | .ite e₁ e₂ t f => by
    simp only [Body.gate]
    split_ifs
    · exact gate_refs_lt P N a cur σ t
    · exact gate_refs_lt P N a cur σ f
theorem sanitize_id (N : ℕ) (gs : List Gate)
    (h : ∀ i (hi : i < gs.length), ∀ r ∈ (gs[i]).refs, r < N + i) : sanitize N gs = gs := by
  unfold sanitize
  apply List.ext_getElem (by simp)
  intro i h1 h2
  rw [List.getElem_mapIdx, if_pos (h i h2)]
theorem flatten_wf : ∀ (bs : List (List Gate)) (base : ℕ),
    (∀ a (ha : a < bs.length) k (hk : k < bs[a].length), ∀ r ∈ (bs[a][k]).refs,
      r < base + ((bs.take a).map List.length).sum + k) →
    ∀ i (hi : i < bs.flatten.length), ∀ r ∈ (bs.flatten[i]).refs, r < base + i
  | [], base, h, i, hi => by simp at hi
  | b :: bs, base, h, i, hi => by
    intro r hr
    simp only [List.flatten_cons] at hr hi
    by_cases hib : i < b.length
    · rw [List.getElem_append_left hib] at hr
      have := h 0 (by simp) i hib r hr
      simpa using this
    · rw [List.getElem_append_right (by omega)] at hr
      have := flatten_wf bs (base + b.length) (fun a ha k hk r hr => by
        have := h (a + 1) (by simp; omega) k hk r hr
        simp only [List.take_succ_cons, List.map_cons, List.sum_cons, List.getElem_cons_succ] at this
        omega) (i - b.length) (by rw [List.length_append] at hi; omega) r hr
      omega
theorem gatesN_wf (P : Prog) (N : ℕ) :
    ∀ i (hi : i < (gatesN P N).length), ∀ r ∈ ((gatesN P N)[i]).refs, r < N + i := by
  have hdef : gatesN P N = (P.decls.zipIdx.map fun da =>
      (indices (da.1.dimsN N)).map fun idx => da.1.body.gate P N da.2 (lin (da.1.dimsN N) idx) idx).flatten := by
    rw [gatesN, List.flatMap_def]
  rw [hdef]
  apply flatten_wf
  intro a ha k hk r hr
  simp only [List.length_map, List.length_zipIdx] at ha
  simp only [List.getElem_map, List.getElem_zipIdx, zero_add] at hk hr
  have h1 := gate_refs_lt P N a _ _ _ r hr
  rw [lin_getElem _ _ (by simpa using hk)] at h1
  have hlen : ∀ (l : List Decl) (k : ℕ), (l.zipIdx k).map (List.length ∘ fun da =>
      (indices (da.1.dimsN N)).map fun idx => da.1.body.gate P N da.2 (lin (da.1.dimsN N) idx) idx) =
      l.map (Decl.sizeN · N) := by
    intro l; induction l with
    | nil => intro k; rfl
    | cons d l ih => intro k; simp [List.zipIdx_cons, ih, indices_length, Decl.sizeN]
  have h2 : ((List.take a (P.decls.zipIdx.map fun da =>
      (indices (da.1.dimsN N)).map fun idx => da.1.body.gate P N da.2 (lin (da.1.dimsN N) idx) idx)).map
        List.length).sum = offN P N a - N := by
    rw [List.map_take, List.map_map, hlen P.decls 0, ← List.map_take]; simp [offN]
  rw [h2]
  have := N_le_offN P N a
  omega
theorem circ_sanitize (P : Prog) (N j : ℕ) (hj : j < outSize P N) :
    sanitize N (gatesN P N ++ [.or (offN P N P.out + j) (offN P N P.out + j)]) =
      gatesN P N ++ [.or (offN P N P.out + j) (offN P N P.out + j)] := by
  apply sanitize_id
  intro i hi r hr
  simp only [List.length_append, List.length_singleton] at hi
  by_cases hiG : i < (gatesN P N).length
  · rw [List.getElem_append_left hiG] at hr
    exact gatesN_wf P N i hiG r hr
  · rw [List.getElem_append_right (by omega)] at hr
    have hi' : i = (gatesN P N).length := by omega
    simp only [Gate.refs, List.getElem_singleton, List.mem_cons, List.not_mem_nil, or_false,
      or_self] at hr
    subst hr
    unfold outSize at hj
    rcases hd : P.decls[P.out]? with _ | d
    · rw [hd] at hj; simp at hj
    · rw [hd] at hj
      obtain ⟨hb, hd'⟩ := List.getElem?_eq_some_iff.1 hd
      have := offN_size_le P N P.out hb
      rw [hd'] at this
      simp only at hj
      omega
theorem encode_circuitOf (P : Prog) (N : ℕ) :
    encodeCircuit (circuitOf P N) = encBin N ++ encBin (outSize P N) ++
      (List.range (outSize P N)).flatMap (fun j => encBin ((gatesN P N).length + 1) ++
        ((gatesN P N).flatMap encodeGate ++
          ([true, true] ++ encBin (offN P N P.out + j) ++ encBin (offN P N P.out + j)))) := by
  simp only [encodeCircuit, circuitOf, List.length_map, List.length_range, List.flatMap_map]
  congr 1
  apply List.flatMap_congr
  intro j hj
  rw [List.mem_range] at hj
  simp only [mkCircuit, circ_sanitize P N j hj, List.length_append, List.length_singleton,
    List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, encodeGate]
theorem outSize_le (P : Prog) (N : ℕ) : outSize P N ≤ (gatesN P N).length := by
  unfold outSize
  rcases hd : P.decls[P.out]? with _ | d
  · simp
  · obtain ⟨hb, hd'⟩ := List.getElem?_eq_some_iff.1 hd
    have h1 := offN_size_le P N P.out hb
    have h2 := N_le_offN P N P.out
    rw [hd'] at h1
    show d.sizeN N ≤ _
    omega
theorem circuitSize_circuitOf (P : Prog) (N : ℕ) :
    circuitSize (circuitOf P N) = outSize P N * ((gatesN P N).length + 2) := by
  simp only [circuitSize, circuitOf, List.map_map]
  have : ∀ j ∈ List.range (outSize P N), ((fun c : Circuit N => c.gates.length + 1) ∘
      (fun j => mkCircuit N (gatesN P N ++ [.or (offN P N P.out + j) (offN P N P.out + j)]))) j =
      (gatesN P N).length + 2 := by
    intro j hj
    rw [List.mem_range] at hj
    simp only [Function.comp, mkCircuit, circ_sanitize P N j hj, List.length_append,
      List.length_singleton]
  rw [List.map_congr_left this, List.map_const', List.sum_replicate, List.length_range, smul_eq_mul]
end CommutativeRankNC.Approximation.UC.PR
end


