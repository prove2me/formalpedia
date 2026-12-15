-- Prove2me | Definitions.hex_7b.hex_65.Def_NCTBatch086
-- name    : NCTBatch086
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:21:51.809538+00:00
-- url     : https://prove2.me/theorems/7b65bf16-5489-500c-a73e-9c5511598e9e
-- title:
--   Arithmetic and iteration for polynomial time programs
-- statement:
--   Canonical binary strings support arithmetic and comparison. The bounded iteration construction composes successive evaluations with a polynomial bound on the total running time.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Cost/TreeBits.lean
--   Companion modules in the same revision include MIPRE.Foundations.Cost.Iterates, MIPRE.Foundations.Cost.BinaryArithmetic, MIPRE.Foundations.Cost.BinaryCompare, MIPRE.Foundations.Cost.SizeProgram, MIPRE.Foundations.Cost.While.

import Definitions.hex_9b.hex_64.Def_NCTBatch078
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_ef.hex_51.Def_NCTSof10

/- MIPRE.Foundations.Cost.Iterates -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Recording a polynomially bounded sequence of iterates -/

namespace MIPRE.Cost

open PolyTimeFun Polynomial

variable {α : Type*} [SizedEncoding α]

/-- Print the initial point and each subsequent iterate, up to the unary budget. -/
def recordIterates (f : α → α) (u : Unary) (a : α) : List α :=
  List.ofFn (fun i : Fin u.length => f^[i] a)

@[simp] theorem recordIterates_nil (f : α → α) (a : α) : recordIterates f [] a = [] := rfl

theorem recordIterates_cons (f : α → α) (u : Unary) (a : α) :
    recordIterates f (() :: u) a = a :: recordIterates f u (f a) := by
  rw [recordIterates, List.ofFn_succ]
  congr 1

def recordStep (f : α → α) (s : α × List α) (_ : Unit) : α × List α :=
  (f s.1, s.1 :: s.2)

theorem fold_recordStep (f : α → α) (u : Unary) (a : α) (acc : List α) :
    u.foldl (recordStep f) (a, acc) =
      (f^[u.length] a, (recordIterates f u a).reverse ++ acc) := by
  induction u generalizing a acc with
  | nil => simp
  | cons x u ih =>
    cases x
    rw [List.foldl_cons]
    change u.foldl (recordStep f) (f a, a :: acc) = _
    rw [ih, recordIterates_cons]
    simp only [List.length_cons, Function.iterate_succ_apply, List.reverse_cons,
      List.append_assoc, List.singleton_append]

theorem esize_recordIterates (f : α → α) (B : Polynomial ℕ)
    (hB : ∀ n a, esize (f^[n] a) ≤ B.eval (esize a)) (u : Unary) (a : α) :
    esize (recordIterates f u a) ≤ u.length * (B.eval (esize a) + 1) + 1 := by
  have bound (l : List α) (hl : ∀ x ∈ l, esize x ≤ B.eval (esize a)) :
      esize l ≤ l.length * (B.eval (esize a) + 1) + 1 := by
    induction l with
    | nil => simp
    | cons x l ih =>
      have hx := hl x (by simp)
      have ht := ih (fun y hy => hl y (by simp [hy]))
      rw [esize_list_cons, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega
  apply (bound _ ?_).trans_eq (by simp [recordIterates])
  intro x hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  exact hB i a

noncomputable def recordStepProg (f : PolyTimeFun α α) :
    PolyTimeFun ((α × List α) × Unit) (α × List α) :=
  (f.comp (fst.comp fst)).pair (cons (fst.comp fst) (snd.comp fst))

/-- Any uniformly polynomially size-bounded orbit can be printed in polynomial time.
The iteration count is unary, and the bound must hold on every raw input. -/
noncomputable def recordIteratesProg (f : PolyTimeFun α α) (B : Polynomial ℕ)
    (hB : ∀ n a, esize ((f : α → α)^[n] a) ≤ B.eval (esize a)) :
    PolyTimeFun (Unary × α) (List α) :=
  let scan := foldl (recordStepProg f) (B + X * (B + 1) + X + 2) (by
    intro l s pre post hl
    rcases s with ⟨a, acc⟩
    change esize (pre.foldl (recordStep f) (a, acc)) ≤ _
    rw [fold_recordStep, esize_prod]
    have ha := hB pre.length a
    have hr := esize_recordIterates f B hB pre a
    have he := esize_list_append (recordIterates f pre a).reverse acc
    rw [esize_list_reverse] at he
    have hpre : pre.length ≤ esize (l, a, acc) := by
      have hp := congrArg List.length hl
      have hh := length_le_esize_list l
      simp only [esize_prod, List.length_append] at *
      omega
    have haa : esize a ≤ esize (l, a, acc) := by simp only [esize_prod]; omega
    have hacc : esize acc ≤ esize (l, a, acc) := by simp only [esize_prod]; omega
    have hb := polynomial_eval_mono B haa
    have hm := Nat.mul_le_mul hpre (Nat.add_le_add_right hb 1)
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
      Polynomial.eval_one, Polynomial.eval_ofNat]
    omega)
  congr (reverse.comp (snd.comp (scan.comp (fst.pair (snd.pair (const []))))))
    (fun p => recordIterates f p.1 p.2) (by
      rintro ⟨u, a⟩
      change (u.foldl (recordStep f) (a, [])).2.reverse = _
      rw [fold_recordStep]
      simp)

@[simp] theorem recordIteratesProg_apply (f : PolyTimeFun α α) (B : Polynomial ℕ)
    (hB : ∀ n a, esize ((f : α → α)^[n] a) ≤ B.eval (esize a)) (u : Unary) (a : α) :
    recordIteratesProg f B hB (u, a) = recordIterates f u a := rfl

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.BinaryArithmetic -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Canonical binary arithmetic

The parameter algorithms use binary integers, even when their values are much
larger than the available work space. These programs manipulate binary digits
directly. In particular, converting a bit string to a natural number normalizes
its encoding without expanding its value to unary.
-/

namespace MIPRE.Cost

open PolyTimeFun Polynomial

/-- Prepend a digit, suppressing the noncanonical representation of zero. -/
noncomputable def PolyTimeFun.natBit : PolyTimeFun (Bool × ℕ) ℕ :=
  let raw := ite fst (cons (const true) (natBits.comp snd))
    ((casesList (const []) (cons (const false) (natBits.comp fst))).comp
      (snd.pair (natBits.comp snd)))
  cast raw (fun p => Nat.bit p.1 p.2) (by
    rintro ⟨b, n⟩
    change encode (Nat.bit b n).bits = encode (raw (b, n))
    cases b with
    | true => simp [raw, Nat.bit_val]
    | false =>
      by_cases hn : n = 0
      · subst n; rfl
      · have hne : n.bits ≠ [] := by
          intro h
          have := bitsVal_bits n
          rw [h] at this
          exact hn this.symm
        cases hbits : n.bits with
        | nil => exact False.elim (hne hbits)
        | cons b bs => simp [raw, Nat.bit_val, Nat.bit0_bits n hn, hbits])

@[simp] theorem PolyTimeFun.natBit_apply (p : Bool × ℕ) : natBit p = Nat.bit p.1 p.2 := rfl

theorem esize_natBit_le (b : Bool) (n : ℕ) : esize (Nat.bit b n) ≤ esize n + 4 := by
  by_cases hn : n = 0
  · subst n; cases b <;> decide
  · change esize (Nat.bit b n).bits ≤ esize n.bits + 4
    rw [Nat.bits_append_bit n b (by simp [hn])]
    cases b <;> simp only [esize_true_cons, esize_false_cons] <;> omega

/-- Read and normalize an arbitrary little-endian bit string. -/
noncomputable def PolyTimeFun.bitsValue : PolyTimeFun BitStr ℕ :=
  let step := natBit.comp (snd.pair fst)
  congr ((foldlAdd step (C 4) (by
    intro n b
    simpa [step] using esize_natBit_le b n)).comp (reverse.pair (const 0)))
    bitsVal (by
      intro l
      change l.reverse.foldl (fun n b => Nat.bit b n) 0 = l.foldr Nat.bit 0
      exact List.foldl_reverse)

@[simp] theorem PolyTimeFun.bitsValue_apply (l : BitStr) : bitsValue l = bitsVal l := rfl

/-- Binary borrow, used on the nonzero canonical representation. -/
def decBits : BitStr → BitStr
  | [] => []
  | true :: l => false :: l
  | false :: l => true :: decBits l

theorem decBits_split (j : ℕ) (rest : BitStr) :
    decBits (List.replicate j false ++ true :: rest) =
      List.replicate j true ++ false :: rest := by
  induction j with
  | zero => rfl
  | succ j ih => simp [List.replicate_succ, decBits, ih]

theorem split_bits_of_ne_zero (n : ℕ) (hn : n ≠ 0) :
    ∃ j rest, n.bits = List.replicate j false ++ true :: rest := by
  apply exists_split_of_any
  by_contra h
  have hz : n.bits.any id = false := by cases h' : n.bits.any id <;> simp_all
  have hv := (bitsVal_eq_zero_iff _).mpr hz
  rw [bitsVal_bits] at hv
  exact hn hv

theorem bitsVal_decBits (n : ℕ) : bitsVal (decBits n.bits) = n - 1 := by
  by_cases hn : n = 0
  · subst n; rfl
  · obtain ⟨j, rest, he⟩ := split_bits_of_ne_zero n hn
    have hv := bitsVal_replicate_true_append j rest
    rw [← he, bitsVal_bits] at hv
    rw [he, decBits_split]
    omega

/-- The existing borrow machine, with its missing zero case supplied. Its
output need not be canonical; `bitsValue` subsequently normalizes it. -/
noncomputable def PolyTimeFun.predBits : PolyTimeFun ℕ BitStr where
  toFun n := decBits n.bits
  code := .elim 0 .nil (.let_ (.var 2) Prog.decProg)
  closed := by
    simp only [Prog.WellScoped]
    exact ⟨by omega, trivial, by omega, Prog.decProg_wellScoped.mono (by omega) _⟩
  timeBound := (X + 2) * (10 * X + 60) + X + 3
  computes n := by
    by_cases hn : n = 0
    · subst n
      exact ⟨2, by simp, Eval.elim_nil (by rfl) (Eval.nil _)⟩
    · obtain ⟨j, rest, he⟩ := split_bits_of_ne_zero n hn
      obtain ⟨t, ht, hr⟩ := Prog.decProg_runs j rest
      have hr' : Prog.decProg.Runs (encode n) (encode (decBits n.bits)) t := by
        change Prog.decProg.Runs (encode n.bits) _ t
        rw [he, decBits_split]
        exact hr
      have hnenc : ∃ a b, (encode n : Data) = .cons a b := by
        have hne : n.bits ≠ [] := by simp [he]
        cases hb : n.bits with
        | nil => exact False.elim (hne hb)
        | cons b bs => exact ⟨Data.ofBool b, encode bs, by change encode n.bits = _; rw [hb]; rfl⟩
      obtain ⟨a, b, henc⟩ := hnenc
      refine ⟨esize n + 1 + t + 1 + 1, ?_, ?_⟩
      · have hs : esize n = 2 * j + (encode rest).size + 4 := by
          change (encode n.bits).size = _
          rw [he, size_encode_replicate_false_append]
        have hj : j ≤ esize n := by omega
        rw [← hs] at ht
        have ht' := ht.trans (Nat.mul_le_mul_right (10 * esize n + 60) (by omega : j + 2 ≤ esize n + 2))
        simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_ofNat]
        omega
      · exact Eval.elim_cons (by simpa using henc)
          (Eval.let_ (Eval.var_of_get (i := 2) (v := encode n) (by rfl))
            (Eval.append_of_wellScoped hr' Prog.decProg_wellScoped [a, b, encode n]))

@[simp] theorem PolyTimeFun.predBits_apply (n : ℕ) : predBits n = decBits n.bits := rfl

/-- Saturating predecessor of a binary integer. -/
noncomputable def PolyTimeFun.predN : PolyTimeFun ℕ ℕ :=
  congr (bitsValue.comp predBits) (fun n => n - 1) (by intro n; exact bitsVal_decBits n)

@[simp] theorem PolyTimeFun.predN_apply (n : ℕ) : predN n = n - 1 := rfl

theorem fold_addUnary (u : Unary) (n : ℕ) :
    u.foldl (fun k _ => k + 1) n = n + u.length := by
  induction u generalizing n with
  | nil => simp
  | cons a u ih => simp [ih]; omega

/-- Add a unary offset to a binary integer. -/
noncomputable def PolyTimeFun.addUnary : PolyTimeFun (ℕ × Unary) ℕ :=
  congr ((foldlAdd (inc.comp fst) (C 4) (by
    intro n u
    simpa using esize_succ_le n)).comp (snd.pair fst))
    (fun p => p.1 + p.2.length) (by intro p; exact fold_addUnary p.2 p.1)

@[simp] theorem PolyTimeFun.addUnary_apply (p : ℕ × Unary) :
    addUnary p = p.1 + p.2.length := rfl

theorem fold_subUnary (u : Unary) (n : ℕ) :
    u.foldl (fun k _ => k - 1) n = n - u.length := by
  induction u generalizing n with
  | nil => simp
  | cons a u ih => simp [ih]; omega

/-- Subtract a unary offset from a binary integer, saturating at zero. The
intermediate values are bounded by the initial integer, in binary size. -/
noncomputable def PolyTimeFun.subUnary : PolyTimeFun (ℕ × Unary) ℕ :=
  let step : PolyTimeFun (ℕ × Unit) ℕ := predN.comp fst
  congr ((foldl step (C 4 * X + 1) (by
    intro l n pre post h
    change esize (pre.foldl (fun k _ => k - 1) n) ≤ _
    rw [fold_subUnary]
    have hs := esize_nat_le (n - pre.length)
    have hm := Nat.size_le_size (Nat.sub_le n pre.length)
    have hn := size_le_esize_nat n
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_one, esize_prod]
    omega)).comp (snd.pair fst))
    (fun p => p.1 - p.2.length) (by intro p; exact fold_subUnary p.2 p.1)

@[simp] theorem PolyTimeFun.subUnary_apply (p : ℕ × Unary) :
    subUnary p = p.1 - p.2.length := rfl

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.BinaryCompare -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Polynomial-time comparison of binary natural numbers

The comparison scans coefficient bits directly, padding only by the supplied
bit-string lengths. It never expands a binary number to unary.
-/

namespace MIPRE.Cost

open Polynomial PolyTimeFun

def compareStep (acc : Bool) (p : Bool × Bool) : Bool :=
  if p.1 then (if p.2 then acc else false) else (if p.2 then true else acc)

theorem compare_fold (a b : BitStr) (acc : Bool) (h : a.length = b.length) :
    (a.zip b).foldl compareStep acc = true ↔
      bitsVal a < bitsVal b ∨ (bitsVal a = bitsVal b ∧ acc = true) := by
  induction a generalizing b acc with
  | nil =>
    have hb : b = [] := List.length_eq_zero_iff.mp h.symm
    subst b
    simp
  | cons a as ih =>
    cases b with
    | nil => simp at h
    | cons b bs =>
      simp only [List.zip_cons_cons, List.foldl_cons]
      rw [ih bs _ (by simpa using h)]
      cases a <;> cases b <;> cases acc <;>
        simp [compareStep, bitsVal_cons, Nat.bit] <;> omega

theorem bitsVal_append_false (a : BitStr) (n : ℕ) :
    bitsVal (a ++ List.replicate n false) = bitsVal a := by
  induction a with
  | nil =>
    induction n with
    | zero => rfl
    | succ n ih => simpa [List.replicate_succ, bitsVal_cons, Nat.bit] using ih
  | cons b a ih => simp only [List.cons_append, bitsVal_cons, ih]

theorem esize_bool_le (b : Bool) : esize b ≤ 3 := by cases b <;> decide

noncomputable def compareStepProg : PolyTimeFun (Bool × (Bool × Bool)) Bool :=
  ite (fst.comp snd) (ite (snd.comp snd) fst (const false))
    (ite (snd.comp snd) (const true) fst)

theorem compareStepProg_apply (b : Bool) (p : Bool × Bool) :
    compareStepProg (b, p) = compareStep b p := rfl

/-- Compare arbitrary little-endian strings, allowing leading zeroes. -/
noncomputable def PolyTimeFun.leBits : PolyTimeFun (BitStr × BitStr) Bool :=
  let scan := foldlAdd compareStepProg 3 (by
    intro s a
    have hb := esize_bool_le (compareStepProg (s, a))
    simp only [Polynomial.eval_ofNat]
    omega)
  let a : PolyTimeFun (BitStr × BitStr) BitStr :=
    append.comp (fst.pair (replicate.comp ((length.comp snd).pair (const false))))
  let b : PolyTimeFun (BitStr × BitStr) BitStr :=
    append.comp (snd.pair (replicate.comp ((length.comp fst).pair (const false))))
  congr (scan.comp ((zip.comp (a.pair b)).pair (const true)))
    (fun p => decide (bitsVal p.1 ≤ bitsVal p.2)) (by
      intro p
      simp only [scan, a, b, comp_apply, foldlAdd_apply, pair_apply, zip_apply,
        append_apply, fst_apply, snd_apply, replicate_apply, length_apply,
        length_unary, const_apply, compareStepProg_apply]
      apply Bool.eq_iff_iff.mpr
      rw [compare_fold _ _ true (by simp [Nat.add_comm])]
      simp only [bitsVal_append_false, and_true, decide_eq_true_eq]
      omega)

@[simp] theorem PolyTimeFun.leBits_apply (p : BitStr × BitStr) :
    leBits p = decide (bitsVal p.1 ≤ bitsVal p.2) := rfl

/-- Binary natural comparison, with a global polynomial cost in the encodings. -/
noncomputable def PolyTimeFun.leNat : PolyTimeFun (ℕ × ℕ) Bool :=
  let bits : PolyTimeFun ℕ BitStr := ofEncodeEq Nat.bits (fun _ => rfl)
  congr (leBits.comp ((bits.comp fst).pair (bits.comp snd)))
    (fun p => decide (p.1 ≤ p.2)) (by intro p; simp only [comp_apply, leBits_apply,
      pair_apply, bits, ofEncodeEq_apply, fst_apply, snd_apply, bitsVal_bits])

@[simp] theorem PolyTimeFun.leNat_apply (p : ℕ × ℕ) : leNat p = decide (p.1 ≤ p.2) := rfl

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.SizeProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Encoded size as an ambient polynomial-time program -/

namespace MIPRE.Cost.PolyTimeFun

open Polynomial

/-- Count the actual encoded tree size in unary. The output size is linear in
the supplied encoding, including for arbitrary malformed object-level programs. -/
noncomputable def encodedSizeU (α : Type*) [SizedEncoding α] : PolyTimeFun α Unary where
  toFun a := unary (esize a)
  code := Prog.sizeProg
  closed := Prog.sizeProg_wellScoped
  timeBound := (X + 1) * (5 * X + 20) + X + 6
  computes a := by
    obtain ⟨t, ht, hr⟩ := Prog.sizeProg_runs (encode a)
    refine ⟨t, ?_, ?_⟩
    · simpa only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_ofNat, esize] using ht
    · simpa only [encode_unary, esize] using hr

@[simp] theorem encodedSizeU_apply {α : Type*} [SizedEncoding α] (a : α) :
    encodedSizeU α a = unary (esize a) := rfl

end MIPRE.Cost.PolyTimeFun

end

/- MIPRE.Foundations.Cost.While -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Iterating a polynomial-time step, and running programs in sequence

Two program combinators for routines whose running time is not polynomial in the size of their
input, such as the computation of `(λn + 1)^μ` from binary `λ, n, μ`:

* `whileProg f` iterates a total step `f : Data → Bool × Data` from a state, continuing on
  `(true, s')` with the state `s'` and stopping on `(false, r)` with the result `r`; a run of
  `N + 1` steps costs the sum of the steps' bounds (`whileProg_runs`);
* `seqProg p q` runs `q` on the output of `p` (`seqProg_runs`).
-/

namespace MIPRE.Cost

open PolyTimeFun

/-- Iterate the step `f` until it stops. -/
def whileProg (f : PolyTimeFun Data (Bool × Data)) : Prog := .loop f.code

theorem whileProg_closed (f : PolyTimeFun Data (Bool × Data)) : (whileProg f).WellScoped 1 :=
  ⟨Nat.zero_lt_one, f.closed⟩

/-- **A run of the loop** through the states `s 0, …, s N`, stopping at `s N` with `r`. -/
theorem whileProg_runs (f : PolyTimeFun Data (Bool × Data)) (N : ℕ) (s : ℕ → Data) (r : Data)
    (hcont : ∀ i < N, f (s i) = (true, s (i + 1))) (hstop : f (s N) = (false, r)) :
    ∃ t ≤ ∑ i ∈ Finset.range (N + 1), (f.timeBound.eval (s i).size + 1),
      (whileProg f).Runs (s 0) r t := by
  induction N generalizing s with
  | zero =>
    obtain ⟨t, ht, hr⟩ := f.computes (s 0)
    rw [hstop] at hr
    refine ⟨t + 1, by simpa using ht, ?_⟩
    exact Eval.loop_stop (b := f.code) (env := [s 0]) (r := r) hr
  | succ N ih =>
    obtain ⟨t₀, ht₀, h₀⟩ := f.computes (s 0)
    rw [hcont 0 (by omega)] at h₀
    obtain ⟨t, ht, hrun⟩ := ih (fun i => s (i + 1)) (fun i hi => hcont (i + 1) (by omega)) hstop
    refine ⟨t₀ + t + 1, ?_, Eval.loop_step (x := .nil) (y := .nil) h₀ hrun⟩
    rw [Finset.sum_range_succ']
    simp only [esize_data] at ht₀
    have : ∑ i ∈ Finset.range (N + 1), (f.timeBound.eval (s (i + 1)).size + 1) ≥ t := ht
    omega

/-- Run `q` on the output of `p`. -/
def seqProg (p q : Prog) : Prog := .let_ p q

theorem seqProg_closed {p q : Prog} (hp : p.WellScoped 1) (hq : q.WellScoped 1) :
    (seqProg p q).WellScoped 1 :=
  ⟨hp, hq.mono (by omega) _⟩

theorem seqProg_runs {p q : Prog} (hq : q.WellScoped 1) {x y r : Data} {s t : ℕ}
    (hp : p.Runs x y s) (hq' : q.Runs y r t) : (seqProg p q).Runs x r (s + t + 1) :=
  Eval.let_ hp (Eval.append_of_wellScoped hq' hq [x])

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.TreeBits -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The closure library, part VI: the bits of a tree

The preorder serialization `Data.toBits` of a tree, as a program (`toBitsProg`, a
stack-driven traversal after `sizeProg`) and as a polynomial-time function
(`PolyTimeFun.toBits`). This is how the describer of the succinct Cook–Levin theorem obtains
the symbol strings of the interpreter machine's fixed input tapes — `S d = bits d.toBits` —
from the data `d` (`planning/succinct-cook-levin.md`, S3).
-/

namespace MIPRE.Cost

open Polynomial

namespace Prog

/-- Body of `toBitsProg`: the state is `cons stack acc`, `stack` a list of pending subtrees
and `acc` the bits produced so far, reversed. Pop a subtree: `nil` emits `0`; `cons a b` emits
`1` and pushes `a` then `b`. Stop with `acc` when the stack is empty. -/
def tbStop : Prog := .cons .nil (.var 1)

/-- The step on a `nil` subtree: emit `0`. -/
def tbNil : Prog := .cons (.cons .nil .nil) (.cons (.var 1) (.cons .nil (.var 3)))

/-- The step on a `cons` subtree: emit `1` and push the children. -/
def tbCons : Prog :=
  .cons (.cons .nil .nil)
    (.cons (.cons (.var 0) (.cons (.var 1) (.var 3))) (.cons (.const (.cons .nil .nil)) (.var 5)))

/-- The body of the serialization loop. -/
def toBitsBody : Prog := .elim 0 .nil (.elim 0 tbStop (.elim 0 tbNil tbCons))

theorem toBitsBody_wellScoped : toBitsBody.WellScoped 1 := by
  simp [toBitsBody, tbStop, tbNil, tbCons, WellScoped]

theorem toBitsBody_stop (acc : BitStr) :
    Eval [.cons (.list []) (encode acc)] toBitsBody (.cons .nil (encode acc)) (esize acc + 5) := by
  have e := Eval.elim_cons (env := [Data.cons (.list []) (encode acc)]) (i := 0)
    (n := .nil) (a := .list []) (b := encode acc) (by simp)
    (Eval.elim_nil (i := 0) (c := .elim 0 tbNil tbCons) (by simp)
      (show Eval _ tbStop _ _ from
        Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := encode acc) (by simp))))
  exact e.cast_cost (by simp only [esize]; omega)

theorem toBitsBody_step_nil (rest : List Data) (acc : BitStr) :
    Eval [.cons (.list (.nil :: rest)) (encode acc)] toBitsBody
      (.cons (.cons .nil .nil) (.cons (.list rest) (encode (false :: acc))))
      ((Data.list rest).size + esize acc + 12) := by
  have e := Eval.elim_cons (env := [Data.cons (.list (.nil :: rest)) (encode acc)]) (i := 0)
    (n := .nil) (a := .list (.nil :: rest)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (n := tbStop) (a := .nil) (b := .list rest) (by simp)
      (Eval.elim_nil (i := 0) (c := tbCons) (by simp)
        (show Eval _ tbNil _ _ from
          Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
            (Eval.cons (Eval.var_of_get (i := 1) (v := .list rest) (by simp))
              (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 3) (v := encode acc) (by simp)))))))
  exact e.cast_cost (by simp only [esize]; omega)

theorem toBitsBody_step_cons (a b : Data) (rest : List Data) (acc : BitStr) :
    Eval [.cons (.list (.cons a b :: rest)) (encode acc)] toBitsBody
      (.cons (.cons .nil .nil) (.cons (.list (a :: b :: rest)) (encode (true :: acc))))
      (a.size + b.size + (Data.list rest).size + esize acc + 18) := by
  have e := Eval.elim_cons (env := [Data.cons (.list (.cons a b :: rest)) (encode acc)]) (i := 0)
    (n := .nil) (a := .list (.cons a b :: rest)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (n := tbStop) (a := .cons a b) (b := .list rest) (by simp)
      (Eval.elim_cons (i := 0) (n := tbNil) (a := a) (b := b) (by simp)
        (show Eval _ tbCons _ _ from
          Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
            (Eval.cons
              (Eval.cons (Eval.var_of_get (i := 0) (v := a) (by simp))
                (Eval.cons (Eval.var_of_get (i := 1) (v := b) (by simp))
                  (Eval.var_of_get (i := 3) (v := .list rest) (by simp))))
              (Eval.cons (Eval.const _ (.cons .nil .nil))
                (Eval.var_of_get (i := 5) (v := encode acc) (by simp)))))))
  exact e.cast_cost (by simp only [esize, Data.size_cons, Data.size_nil]; omega)

/-- The invariant of the serialization loop for the target bits `target`: the state is
`cons stack acc` with `reverse acc ++ toBits stack₁ ++ … = target`. -/
def toBitsInv (target : BitStr) (s : Data) : Prop :=
  ∃ (st : List Data) (acc : BitStr), s = .cons (.list st) (encode acc) ∧
    acc.reverse ++ (st.map Data.toBits).flatten = target

theorem toBitsLoop_runs (d : Data) (env : Env) (s : Data) (hs : toBitsInv d.toBits s) :
    ∃ t ≤ (Data.stackMeasure s + 1) * (8 * d.size + 21),
      ∃ acc : BitStr, acc.reverse = d.toBits ∧ Eval (s :: env) (.loop toBitsBody) (encode acc) t := by
  have key := Eval.loop_of_invariant toBitsBody_wellScoped env (toBitsInv d.toBits) Data.stackMeasure
    (fun r => ∃ acc : BitStr, acc.reverse = d.toBits ∧ r = encode acc) (8 * d.size + 20) ?_ s hs
  · obtain ⟨r, t, ht, ⟨acc, hacc, rfl⟩, hrun⟩ := key
    exact ⟨t, ht, acc, hacc, hrun⟩
  · rintro s ⟨st, acc, rfl, hk⟩
    -- the length bookkeeping
    have hlen : acc.length + Data.sumSize st = d.size := by
      have := congrArg List.length hk
      simp only [List.length_append, List.length_reverse, List.length_flatten, List.map_map,
        Data.length_toBits] at this
      rw [← this]
      congr 1
      clear hk this
      induction st with
      | nil => rfl
      | cons t st ih => simp [Data.sumSize_cons, ih, Data.length_toBits, List.sum_cons]
    have hacc : esize acc ≤ 4 * acc.length + 1 := esize_bitStr_le acc
    have hsz : (Data.list st).size = Data.sumSize st + st.length + 1 := Data.size_list_eq st
    have hst := Data.length_le_sumSize st
    rcases st with _ | ⟨t, rest⟩
    · left
      refine ⟨encode acc, esize acc + 5, ?_, toBitsBody_stop acc, acc, ?_, rfl⟩
      · simp only [Data.sumSize_nil, List.length_nil] at hlen; omega
      · simpa using hk
    · right
      simp only [Data.sumSize_cons] at hlen
      have hsz' : (Data.list rest).size = Data.sumSize rest + rest.length + 1 := Data.size_list_eq rest
      have hrest := Data.length_le_sumSize rest
      rcases t with _ | ⟨a, b⟩
      · refine ⟨.nil, .nil, _, _, ?_, toBitsBody_step_nil rest acc, ⟨rest, false :: acc, rfl, ?_⟩, ?_⟩
        · simp only [Data.size_nil] at hlen; omega
        · simpa [Data.toBits] using hk
        · simp only [Data.stackMeasure, Data.nodeSum_list, Data.sumSize_cons, Data.size_nil]; omega
      · refine ⟨.nil, .nil, _, _, ?_, toBitsBody_step_cons a b rest acc,
          ⟨a :: b :: rest, true :: acc, rfl, ?_⟩, ?_⟩
        · simp only [Data.size_cons] at hlen; omega
        · simpa [Data.toBits] using hk
        · simp only [Data.stackMeasure, Data.nodeSum_list, Data.sumSize_cons, Data.size_cons]; omega

/-- The bits of a tree: `toBitsProg` on `d` computes `encode d.toBits`. -/
def toBitsProg : Prog :=
  .let_ (.cons (.cons (.var 0) .nil) .nil) (.let_ (.loop toBitsBody) revProg)

theorem toBitsProg_wellScoped : toBitsProg.WellScoped 1 :=
  ⟨⟨⟨Nat.zero_lt_one, trivial⟩, trivial⟩,
    ⟨⟨Nat.zero_lt_succ 1, toBitsBody_wellScoped.mono (by omega) _⟩, revProg_wellScoped.mono (by omega) _⟩⟩

theorem toBitsProg_runs (d : Data) :
    ∃ t ≤ (d.size + 2) * (13 * d.size + 41), toBitsProg.Runs d (encode d.toBits) t := by
  obtain ⟨t₁, ht₁, acc, hacc, h₁⟩ := toBitsLoop_runs d [d] (.cons (.list [d]) (encode ([] : BitStr)))
    ⟨[d], [], rfl, by simp⟩
  have hlen : acc.length = d.size := by rw [← List.length_reverse, hacc, Data.length_toBits]
  obtain ⟨t₂, ht₂, h₂⟩ := revProg_runs (acc.map Data.ofBool)
  have hsz : (Data.list (acc.map Data.ofBool)).size ≤ 4 * d.size + 1 := by
    rw [← encode_bitStr_eq_list, ← hlen]; exact esize_bitStr_le acc
  refine ⟨d.size + 1 + 1 + 1 + 1 + 1 + (t₁ + t₂ + 1) + 1, ?_, ?_⟩
  · simp only [Data.stackMeasure, Data.nodeSum_list, Data.sumSize_cons, Data.sumSize_nil,
      Nat.add_zero] at ht₁
    simp only [List.length_map, hlen] at ht₂
    have hA : t₂ ≤ (d.size + 2) * (4 * d.size + 14) :=
      ht₂.trans (Nat.mul_le_mul_left _ (by omega))
    have hB : t₁ ≤ (d.size + 1) * (8 * d.size + 21) := ht₁
    have hC : (d.size + 1) * (8 * d.size + 21) ≤ (d.size + 2) * (8 * d.size + 21) :=
      Nat.mul_le_mul_right _ (by omega)
    have hD : (d.size + 2) * (4 * d.size + 14) + (d.size + 2) * (8 * d.size + 21) +
        (d.size + 2) * (d.size + 6) = (d.size + 2) * (13 * d.size + 41) := by ring
    have hE : 2 * (d.size + 6) ≤ (d.size + 2) * (d.size + 6) := Nat.mul_le_mul_right _ (by omega)
    omega
  · have hpre := Eval.cons (Eval.cons (Eval.var_of_get (env := [d]) (i := 0) (v := d) (by simp))
      (Eval.nil [d])) (Eval.nil [d])
    have h₁' : Eval (Data.cons (.cons d .nil) .nil :: [d]) (.loop toBitsBody) (encode acc) t₁ := h₁
    have h₂' : Eval (encode acc :: Data.cons (.cons d .nil) .nil :: [d]) revProg (encode d.toBits) t₂ := by
      rw [← hacc, encode_bitStr_eq_list, encode_bitStr_eq_list, List.map_reverse]
      exact Eval.append_of_wellScoped h₂ revProg_wellScoped _
    exact Eval.let_ hpre (Eval.let_ h₁' h₂')

end Prog

/-- The bits of a tree, in polynomial time. -/
noncomputable def PolyTimeFun.toBits : PolyTimeFun Data BitStr where
  toFun := Data.toBits
  code := Prog.toBitsProg
  closed := Prog.toBitsProg_wellScoped
  timeBound := (X + 2) * (13 * X + 41)
  computes d := by
    obtain ⟨t, ht, hrun⟩ := Prog.toBitsProg_runs d
    exact ⟨t, by simpa using ht, hrun⟩

@[simp] theorem PolyTimeFun.toBits_apply (d : Data) : PolyTimeFun.toBits d = d.toBits := rfl

end MIPRE.Cost

end


