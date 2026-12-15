-- Prove2me | Definitions.hex_d5.hex_51.Def_NCTSof14
-- name    : NCTSof14
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:20:55.792326+00:00
-- url     : https://prove2.me/theorems/d55104c2-6797-5327-aa4e-57e044475d20
-- title:
--   Arithmetic on encoded verifier data
-- statement:
--   The numeric and list operations implement finite size calculations with explicit growth bounds. These estimates control the size of the tables and the running time of the compiled verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Halting/Arith.lean
--   Companion modules in the same revision include MIPRE.Foundations.Cost.Numeric, MIPRE.Foundations.Halting.Lists, MIPRE.Foundations.Cost.Growth.

import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Nat.Size
import Mathlib.Tactic.Linarith
import Definitions.hex_ef.hex_51.Def_NCTSof10
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_13.hex_79.Def_NCTSof13
import Definitions.hex_13.hex_38.Def_NCTSof03

/- MIPRE.Foundations.Cost.Numeric -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The closure library, part IV: binary numbers

Programs on binary numbers presented as bit strings (LSB first, as in `Nat.bits`), used by
the bit-query program of the recursive compression argument: the zero test
(`isZeroProg`) and decrement (`decProg`). Decrement flips the leading `false`s to `true`
and the first `true` to `false`; it may leave a non-canonical representation (trailing
`false`s), which is why the specifications are in terms of the *value* `bitsVal` of a bit
string rather than `Nat.bits`.

Costs: every list walk is quadratic in this model (the loop state is rebuilt each
iteration, copying the tail), so bounds have the form `(iterations + 1) · (S + c)` with `S`
dominating the sizes involved.
-/

namespace MIPRE.Cost

/-! ## Bit strings as data -/

@[simp] theorem Data.ofBool_false : Data.ofBool false = .nil := rfl

@[simp] theorem Data.ofBool_true : Data.ofBool true = .cons .nil .nil := rfl

@[simp] theorem encode_bool (b : Bool) : encode b = Data.ofBool b := rfl

@[simp] theorem encode_bitStr_nil : encode ([] : BitStr) = Data.nil := rfl

@[simp] theorem encode_bitStr_cons (b : Bool) (l : BitStr) :
    encode (b :: l) = Data.cons (Data.ofBool b) (encode l) := rfl

theorem encode_bitStr_eq_list (l : BitStr) : encode l = Data.list (l.map Data.ofBool) :=
  Data.ofList_eq_list _ _

theorem size_encode_replicate_true (j : ℕ) :
    (encode (List.replicate j true)).size = 4 * j + 1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [List.replicate_succ, encode_bitStr_cons, Data.size_cons, Data.ofBool_true,
      Data.size_nil, ih]
    omega

theorem size_encode_replicate_false_append (j : ℕ) (rest : BitStr) :
    (encode (List.replicate j false ++ true :: rest)).size = 2 * j + (encode rest).size + 4 := by
  induction j with
  | zero =>
    simp only [List.replicate_zero, List.nil_append, encode_bitStr_cons, Data.size_cons,
      Data.ofBool_true, Data.size_nil]
    omega
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append, encode_bitStr_cons, Data.size_cons,
      Data.ofBool_false, Data.size_nil, ih]
    omega

theorem size_encode_false_cons_replicate_true (j : ℕ) :
    (encode (false :: List.replicate j true)).size = 4 * j + 3 := by
  simp only [encode_bitStr_cons, Data.size_cons, Data.ofBool_false, Data.size_nil,
    size_encode_replicate_true]
  omega

/-- The value of a bit string (LSB first), canonical or not. -/
def bitsVal (l : BitStr) : ℕ := l.foldr Nat.bit 0

@[simp] theorem bitsVal_nil : bitsVal [] = 0 := rfl

@[simp] theorem bitsVal_cons (b : Bool) (l : BitStr) :
    bitsVal (b :: l) = Nat.bit b (bitsVal l) := rfl

theorem bitsVal_bits (n : ℕ) : bitsVal n.bits = n := Nat.foldr_bit_bits n

theorem bitsVal_eq_zero_iff (l : BitStr) : bitsVal l = 0 ↔ l.any id = false := by
  induction l with
  | nil => simp
  | cons b l ih =>
    cases b <;> simp [Nat.bit_val, ih]

theorem bitsVal_replicate_true_append (j : ℕ) (rest : BitStr) :
    bitsVal (List.replicate j true ++ false :: rest) + 1 =
      bitsVal (List.replicate j false ++ true :: rest) := by
  induction j with
  | zero => simp [Nat.bit_val]
  | succ j ih =>
    simp only [List.replicate_succ, List.cons_append, bitsVal_cons, Nat.bit_val,
      Bool.toNat_false, Bool.toNat_true]
    omega

/-- A bit string with a `true` bit splits as `false^j ++ true :: rest`. -/
theorem exists_split_of_any (l : BitStr) (h : l.any id = true) :
    ∃ j rest, l = List.replicate j false ++ true :: rest := by
  induction l with
  | nil => simp at h
  | cons b l ih =>
    cases b with
    | true => exact ⟨0, l, rfl⟩
    | false =>
      simp only [List.any_cons, id, Bool.false_or] at h
      obtain ⟨j, rest, rfl⟩ := ih h
      exact ⟨j + 1, rest, by simp [List.replicate_succ]⟩

namespace Prog

/-! ## Zero test -/

/-- Body of `isZeroProg`: walk the bits; stop with `nil` (zero) at the end, with
`cons nil nil` (nonzero) at the first `true` bit. -/
def isZeroBody : Prog :=
  .elim 0 (.cons .nil .nil)
    (.elim 0 (.cons (.cons .nil .nil) (.var 1)) (.cons .nil (.cons .nil .nil)))

/-- `isZeroProg` on a bit string computes `encode (l.any id)`: `nil` iff the value is zero. -/
def isZeroProg : Prog := .loop isZeroBody

theorem isZeroBody_wellScoped : isZeroBody.WellScoped 1 := by
  simp [isZeroBody, WellScoped]

theorem isZeroProg_wellScoped : isZeroProg.WellScoped 1 :=
  ⟨Nat.zero_lt_one, isZeroBody_wellScoped⟩

theorem isZeroBody_stop : Eval [encode ([] : BitStr)] isZeroBody (.cons .nil .nil) 4 :=
  Eval.elim_nil (env := [encode ([] : BitStr)]) (i := 0)
    (c := .elim 0 (.cons (.cons .nil .nil) (.var 1)) (.cons .nil (.cons .nil .nil))) (by simp)
    (Eval.cons (Eval.nil _) (Eval.nil _))

theorem isZeroBody_false (l : BitStr) :
    Eval [encode (false :: l)] isZeroBody (.cons (.cons .nil .nil) (encode l))
      ((encode l).size + 7) := by
  have e := Eval.elim_cons (env := [encode (false :: l)]) (i := 0) (n := .cons .nil .nil)
    (a := .nil) (b := encode l) (by simp)
    (Eval.elim_nil (i := 0) (c := .cons .nil (.cons .nil .nil)) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
        (Eval.var_of_get (i := 1) (v := encode l) (by simp))))
  exact e.cast_cost (by omega)

theorem isZeroBody_true (l : BitStr) :
    Eval [encode (true :: l)] isZeroBody (.cons .nil (.cons .nil .nil)) 7 :=
  Eval.elim_cons (env := [encode (true :: l)]) (i := 0) (n := .cons .nil .nil)
    (a := .cons .nil .nil) (b := encode l) (by simp)
    (Eval.elim_cons (i := 0) (n := .cons (.cons .nil .nil) (.var 1)) (a := .nil) (b := .nil)
      (by simp)
      (Eval.cons (Eval.nil _) (Eval.cons (Eval.nil _) (Eval.nil _))))

theorem isZeroProg_runs (l : BitStr) (env : Env) (S : ℕ) (hS : (encode l).size ≤ S) :
    ∃ t ≤ (l.length + 1) * (S + 8),
      Eval (encode l :: env) isZeroProg (encode (l.any id)) t := by
  induction l with
  | nil =>
    refine ⟨5, ?_, ?_⟩
    · simp only [List.length_nil, Nat.zero_add, Nat.one_mul]; omega
    · simpa [isZeroProg] using Eval.loop_stop
        (Eval.append_of_wellScoped isZeroBody_stop isZeroBody_wellScoped env)
  | cons b l ih =>
    cases b with
    | false =>
      have hS' : (encode l).size ≤ S := by
        simp only [encode_bitStr_cons, Data.size_cons, Data.ofBool_false, Data.size_nil] at hS
        omega
      obtain ⟨t, ht, hrun⟩ := ih hS'
      refine ⟨(encode l).size + 7 + t + 1, ?_, ?_⟩
      · have h2 : (l.length + 1 + 1) * (S + 8) = (l.length + 1) * (S + 8) + (S + 8) :=
          Nat.succ_mul _ _
        simp only [List.length_cons]
        omega
      · have hstep := Eval.append_of_wellScoped (isZeroBody_false l) isZeroBody_wellScoped env
        have := Eval.loop_step hstep hrun
        simpa [isZeroProg] using this
    | true =>
      refine ⟨8, ?_, ?_⟩
      · have h1 : S + 8 ≤ ((true :: l).length + 1) * (S + 8) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · have := Eval.loop_stop
          (Eval.append_of_wellScoped (isZeroBody_true l) isZeroBody_wellScoped env)
        simpa [isZeroProg] using this

/-! ## Decrement -/

/-- Body of the first phase of `decProg`: on state `cons bits acc`, a leading `false` bit
is turned into a `true` pushed on `acc`; at the first `true` bit the loop stops with the pair
`cons (false :: acc) rest`, which the second phase (`revOntoProg`) reverses onto `rest`. -/
def decBody : Prog :=
  .elim 0 .nil (.elim 0 (.cons .nil (.cons (.var 1) .nil))
    (.elim 0 (.cons (.cons .nil .nil) (.cons (.var 1) (.cons (.cons .nil .nil) (.var 3))))
      (.cons .nil (.cons (.cons .nil (.var 5)) (.var 3)))))

/-- `decProg` on the bits of a nonzero number computes the bits of its predecessor. -/
def decProg : Prog := .let_ (.cons (.var 0) .nil) (.let_ (.loop decBody) revOntoProg)

theorem decBody_wellScoped : decBody.WellScoped 1 := by
  simp [decBody, WellScoped]

theorem decProg_wellScoped : decProg.WellScoped 1 :=
  ⟨⟨Nat.zero_lt_one, trivial⟩,
    ⟨⟨Nat.zero_lt_succ 1, decBody_wellScoped.mono (by omega) _⟩,
      revOntoProg_wellScoped.mono (by omega) _⟩⟩

theorem decBody_false (l acc : BitStr) :
    Eval [.cons (encode (false :: l)) (encode acc)] decBody
      (.cons (.cons .nil .nil) (.cons (encode l) (encode (true :: acc))))
      ((encode l).size + (encode acc).size + 14) := by
  have e := Eval.elim_cons (env := [Data.cons (encode (false :: l)) (encode acc)]) (i := 0)
    (n := .nil) (a := encode (false :: l)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (n := .cons .nil (.cons (.var 1) .nil)) (a := .nil)
      (b := encode l) (by simp)
      (Eval.elim_nil (i := 0) (c := .cons .nil (.cons (.cons .nil (.var 5)) (.var 3)))
        (by simp)
        (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
          (Eval.cons (Eval.var_of_get (i := 1) (v := encode l) (by simp))
            (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
              (Eval.var_of_get (i := 3) (v := encode acc) (by simp)))))))
  exact e.cast_cost (by omega)

theorem decBody_true (l acc : BitStr) :
    Eval [.cons (encode (true :: l)) (encode acc)] decBody
      (.cons .nil (.cons (encode (false :: acc)) (encode l)))
      ((encode l).size + (encode acc).size + 10) := by
  have e := Eval.elim_cons (env := [Data.cons (encode (true :: l)) (encode acc)]) (i := 0)
    (n := .nil) (a := encode (true :: l)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (n := .cons .nil (.cons (.var 1) .nil)) (a := .cons .nil .nil)
      (b := encode l) (by simp)
      (Eval.elim_cons (i := 0)
        (n := .cons (.cons .nil .nil) (.cons (.var 1) (.cons (.cons .nil .nil) (.var 3))))
        (a := .nil) (b := .nil) (by simp)
        (Eval.cons (Eval.nil _)
          (Eval.cons
            (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 5) (v := encode acc) (by simp)))
            (Eval.var_of_get (i := 3) (v := encode l) (by simp))))))
  exact e.cast_cost (by omega)

/-- The first phase of `decProg` on `false^j ++ true :: rest` with accumulator `true^i`. The
slack `S` must cover the growth of the accumulator: each converted bit adds two nodes. -/
theorem decLoop_runs (j : ℕ) (rest : BitStr) (i : ℕ) (env : Env) (S : ℕ)
    (hS : 2 * j + (encode rest).size + 4 + (4 * i + 1) + 2 * j ≤ S) :
    ∃ t ≤ (j + 1) * (S + 15),
      Eval (.cons (encode (List.replicate j false ++ true :: rest))
          (encode (List.replicate i true)) :: env) (.loop decBody)
        (.cons (encode (false :: List.replicate (i + j) true)) (encode rest)) t := by
  induction j generalizing i with
  | zero =>
    refine ⟨(encode rest).size + (encode (List.replicate i true)).size + 10 + 1, ?_, ?_⟩
    · rw [size_encode_replicate_true]
      simp only [Nat.zero_add, Nat.one_mul]
      omega
    · have := Eval.loop_stop
        (Eval.append_of_wellScoped (decBody_true rest (List.replicate i true))
          decBody_wellScoped env)
      simpa using this
  | succ j ih =>
    have hS' : 2 * j + (encode rest).size + 4 + (4 * (i + 1) + 1) + 2 * j ≤ S := by omega
    obtain ⟨t, ht, hrun⟩ := ih (i + 1) hS'
    refine ⟨(encode (List.replicate j false ++ true :: rest)).size +
        (encode (List.replicate i true)).size + 14 + t + 1, ?_, ?_⟩
    · rw [size_encode_replicate_false_append, size_encode_replicate_true]
      have h2 : (j + 1 + 1) * (S + 15) = (j + 1) * (S + 15) + (S + 15) := Nat.succ_mul _ _
      omega
    · have hstep := Eval.append_of_wellScoped
        (decBody_false (List.replicate j false ++ true :: rest) (List.replicate i true))
        decBody_wellScoped env
      have hrun' : Eval (Data.cons (encode (List.replicate j false ++ true :: rest))
          (encode (true :: List.replicate i true)) :: env) (.loop decBody)
          (.cons (encode (false :: List.replicate (i + (j + 1)) true)) (encode rest)) t := by
        rw [show i + (j + 1) = i + 1 + j by omega]
        simpa [List.replicate_succ] using hrun
      have := Eval.loop_step hstep hrun'
      simpa [List.replicate_succ] using this

theorem decProg_runs (j : ℕ) (rest : BitStr) :
    ∃ t ≤ (j + 2) * (10 * (2 * j + (encode rest).size + 4) + 60),
      decProg.Runs (encode (List.replicate j false ++ true :: rest))
        (encode (List.replicate j true ++ false :: rest)) t := by
  have hl : (encode (List.replicate j false ++ true :: rest)).size =
      2 * j + (encode rest).size + 4 :=
    size_encode_replicate_false_append j rest
  have hp : (encode (false :: List.replicate j true)).size = 4 * j + 3 :=
    size_encode_false_cons_replicate_true j
  -- phase 1, from the empty accumulator
  obtain ⟨t₁, ht₁, h₁⟩ := decLoop_runs j rest 0 [encode (List.replicate j false ++ true :: rest)]
    (4 * j + (encode rest).size + 5) (by omega)
  -- phase 2: reverse `false :: true^j` onto `rest`
  obtain ⟨t₂, ht₂, h₂⟩ := revOntoProg_runs ((false :: List.replicate j true).map Data.ofBool)
    (rest.map Data.ofBool)
    [Data.cons (encode (List.replicate j false ++ true :: rest)) .nil,
      encode (List.replicate j false ++ true :: rest)]
    (4 * j + 3 + (encode rest).size)
    (le_of_eq (by rw [← encode_bitStr_eq_list, ← encode_bitStr_eq_list, hp]))
  refine ⟨(encode (List.replicate j false ++ true :: rest)).size + 1 + 1 + 1 +
    (t₁ + t₂ + 1) + 1, ?_, ?_⟩
  · have hA : t₁ ≤ (j + 2) * (4 * j + (encode rest).size + 20) :=
      ht₁.trans (Nat.mul_le_mul (by omega) (by omega))
    have hB : t₂ ≤ (j + 2) * (4 * j + (encode rest).size + 15) :=
      ht₂.trans (le_of_eq (by simp only [List.length_map, List.length_cons,
        List.length_replicate]; ring))
    have hC : (j + 2) * (4 * j + (encode rest).size + 20) +
        (j + 2) * (4 * j + (encode rest).size + 15) +
        (j + 2) * (2 * j + (encode rest).size + 9) =
        (j + 2) * (10 * j + 3 * (encode rest).size + 44) := by ring
    have hD : (j + 2) * (10 * j + 3 * (encode rest).size + 44) ≤
        (j + 2) * (10 * (2 * j + (encode rest).size + 4) + 60) :=
      Nat.mul_le_mul_left _ (by omega)
    have hE : 2 * j + (encode rest).size + 9 ≤ (j + 2) * (2 * j + (encode rest).size + 9) :=
      Nat.le_mul_of_pos_left _ (by omega)
    omega
  · have hpre := Eval.cons
      (Eval.var_of_get (env := [encode (List.replicate j false ++ true :: rest)]) (i := 0)
        (v := encode (List.replicate j false ++ true :: rest)) (by simp))
      (Eval.nil [encode (List.replicate j false ++ true :: rest)])
    have h₁' : Eval (Data.cons (encode (List.replicate j false ++ true :: rest)) .nil ::
        [encode (List.replicate j false ++ true :: rest)]) (.loop decBody)
        (.cons (encode (false :: List.replicate j true)) (encode rest)) t₁ := by
      simpa using h₁
    have h₂' : Eval (Data.cons (encode (false :: List.replicate j true)) (encode rest) ::
        [Data.cons (encode (List.replicate j false ++ true :: rest)) .nil,
          encode (List.replicate j false ++ true :: rest)]) revOntoProg
        (encode (List.replicate j true ++ false :: rest)) t₂ := by
      simpa [encode_bitStr_eq_list, List.map_append, List.map_cons, List.map_replicate,
        List.reverse_cons, List.reverse_replicate] using h₂
    exact Eval.let_ hpre (Eval.let_ h₁' h₂')

end Prog

/-! ## The next level index -/

theorem encode_two_mul_add_one (n : ℕ) :
    encode (2 * n + 1) = Data.cons (.cons .nil .nil) (encode n) := by
  have h : (2 * n + 1).bits = true :: n.bits := by
    rw [← Nat.bit_true_apply]
    exact Nat.bits_append_bit n true (fun _ => rfl)
  show encode (2 * n + 1).bits = _
  rw [h]
  rfl

theorem size_two_mul_add_one (n : ℕ) : Nat.size (2 * n + 1) = Nat.size n + 1 := by
  rw [← Nat.bit_true_apply, Nat.size_bit (by rw [Nat.bit_true_apply]; omega)]

/-- `n ↦ 2 n + 1` on binary numerals: prepend a `true` bit. This is the "next level"
map of the recursive compression argument (the paper's `n + 1` would need a carry
propagation; `2 n + 1` is one node). -/
noncomputable def PolyTimeFun.next : PolyTimeFun ℕ ℕ where
  toFun n := 2 * n + 1
  code := .cons (.const (.cons .nil .nil)) (.var 0)
  closed := ⟨trivial, Nat.zero_lt_one⟩
  timeBound := Polynomial.X + Polynomial.C 5
  computes n := by
    refine ⟨3 + (esize n + 1) + 1, ?_, ?_⟩
    · simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]; omega
    · rw [encode_two_mul_add_one]
      exact Eval.cons (Eval.const _ _)
        (Eval.var_of_get (env := [encode n]) (i := 0) (v := encode n) (by simp))

@[simp] theorem PolyTimeFun.next_apply (n : ℕ) : PolyTimeFun.next n = 2 * n + 1 := rfl

end MIPRE.Cost

end

/- MIPRE.Foundations.Halting.Lists -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Bounded walks over lists, in the ambient model

The programs with which the wrapper decider of `Halting/Wrapper.lean` performs the paper's
format checks: the questions must be bit strings of the sampler's length, the answers bit
strings within the answer-length budget, and equal questions must carry equal answers. All of
them walk their input under a *budget*, so that their cost is the budget times the size of the
input — the shape `T · (|input| + 1)` of `Decider.TimeBoundAt` — rather than a power of it.

* `Prog.bitWalkProg`: on `cons l u`, walk `l` against the budget `u` (a list, typically a unary
  numeral), checking that each element passed is a bit; the result is `nil` on a non-bit
  element, and otherwise the pair of what remains of `l` and of `u` (`Data.bitWalk`). Both
  format checks read off it: `|l| = |u|` is the result `cons nil nil`, `|l| ≤ |u|` a result
  `cons nil _`.
* `Prog.eqBitsProg`: equality of two bit lists (`Data.eqBits`).
* `Prog.normBinProg`: the normalization `Data.normBin` of a parameter, by a walk recording the
  last bit seen (`Data.canonWalk`).

Every walk copies the remainder of the lists at each step, which is what the ambient model
charges; the cost bounds are `(budget + 1) · (S + c)` for `S` the size of the input.
-/

namespace MIPRE.Cost

namespace Data

/-- The length of the right spine: the length of a list. -/
def spine : Data → ℕ
  | nil => 0
  | cons _ r => spine r + 1

@[simp] theorem spine_nil : spine nil = 0 := rfl
@[simp] theorem spine_cons (a r : Data) : spine (cons a r) = spine r + 1 := rfl

theorem spine_ofNat (n : ℕ) : spine (ofNat n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ofNat, ih]

theorem spine_le_size (d : Data) : spine d ≤ d.size := by
  induction d with
  | nil => simp
  | cons a r _ ih => have := size_pos a; simp only [spine_cons, size_cons]; omega

/-- The bit an element denotes: `nil` is `false`, anything else `true`. -/
def bitOf : Data → Bool
  | nil => false
  | cons _ _ => true

@[simp] theorem bitOf_ofBool (b : Bool) : bitOf (ofBool b) = b := by cases b <;> rfl

/-- Walk `l` against the budget `u`, checking that every element passed is a bit: `nil` on a
non-bit, otherwise the pair of the remainders. -/
def bitWalk : Data → Data → Data
  | nil, u => cons nil u
  | cons h l', nil => cons (cons h l') nil
  | cons h l', cons _ u' => if isBit h then bitWalk l' u' else nil

/-- On a bit list and a list budget: the walk stops with the remainders. -/
theorem bitWalk_encode (x : BitStr) (u : List Data) :
    bitWalk (encode x) (list u) =
      cons (encode (x.drop u.length)) (list (u.drop x.length)) := by
  induction x generalizing u with
  | nil => simp [bitWalk, encode_bitStr_nil]
  | cons b x ih =>
    cases u with
    | nil => simp [bitWalk, encode_bitStr_cons]
    | cons c u => simp [bitWalk, encode_bitStr_cons, ih]

/-- Equality of two bit lists, element by element. -/
def eqBits : Data → Data → Bool
  | nil, nil => true
  | cons h₁ l₁, cons h₂ l₂ => (bitOf h₁ == bitOf h₂) && eqBits l₁ l₂
  | _, _ => false

/-- On unary numerals, `eqBits` is equality of the numbers: every element is `nil`, so the
walk compares only the lengths. -/
theorem eqBits_ofNat (a b : ℕ) : eqBits (ofNat a) (ofNat b) = decide (a = b) := by
  induction a generalizing b with
  | zero => cases b <;> simp [eqBits, ofNat]
  | succ a ih =>
    cases b with
    | zero => simp [eqBits, ofNat]
    | succ b => simp [eqBits, ofNat, ih, bitOf]

theorem eqBits_encode (x y : BitStr) : eqBits (encode x) (encode y) = (x == y) := by
  induction x generalizing y with
  | nil => cases y <;> simp [eqBits, encode_bitStr_nil, encode_bitStr_cons]
  | cons b x ih =>
    cases y with
    | nil => simp [eqBits, encode_bitStr_nil, encode_bitStr_cons]
    | cons c y => simp [eqBits, encode_bitStr_cons, ih]

/-- The walk of the normalization: `last` records whether the string so far is empty or ends
in `true`. -/
def canonWalk : Data → Bool → Bool
  | nil, last => last
  | cons nil r, _ => canonWalk r false
  | cons (cons nil nil) r, _ => canonWalk r true
  | cons _ _, _ => false

theorem canonWalk_iff (d : Data) (b : Bool) :
    canonWalk d b = true ↔
      ∃ l : BitStr, d = encode l ∧ (l = [] → b = true) ∧ (l ≠ [] → l.getLast? = some true) := by
  induction d generalizing b with
  | nil =>
    simp only [canonWalk]
    constructor
    · intro hb; exact ⟨[], rfl, fun _ => hb, fun h => absurd rfl h⟩
    · rintro ⟨l, hl, h1, -⟩
      cases l with
      | nil => exact h1 rfl
      | cons c l => simp [encode_bitStr_cons] at hl
  | cons h r _ ihr =>
    have key : ∀ (b' : Bool), canonWalk r b' = true ↔ ∃ l : BitStr, cons (ofBool b') r = encode (b' :: l) ∧
        ((b' :: l) = [] → b = true) ∧ ((b' :: l) ≠ [] → (b' :: l).getLast? = some true) := by
      intro b'
      rw [ihr]
      constructor
      · rintro ⟨l, rfl, h1, h2⟩
        refine ⟨l, rfl, fun h => absurd h (List.cons_ne_nil _ _), fun _ => ?_⟩
        cases l with
        | nil => simpa using h1 rfl
        | cons c l => rw [List.getLast?_cons_cons]; exact h2 (List.cons_ne_nil _ _)
      · rintro ⟨l, hl, -, h2⟩
        refine ⟨l, ?_, fun hnil => ?_, fun hne => ?_⟩
        · rw [encode_bitStr_cons] at hl; exact (cons.inj hl).2
        · subst hnil; simpa using h2 (List.cons_ne_nil _ _)
        · have := h2 (List.cons_ne_nil _ _)
          cases l with
          | nil => exact absurd rfl hne
          | cons c l => rw [List.getLast?_cons_cons] at this; exact this
    rcases h with _ | ⟨_ | ⟨a1, a2⟩, _ | ⟨b1, b2⟩⟩
    · -- `h = nil`
      simp only [canonWalk]
      rw [key false]
      constructor
      · rintro ⟨l, hl, h1, h2⟩; exact ⟨false :: l, hl, h1, h2⟩
      · rintro ⟨l, hl, h1, h2⟩
        cases l with
        | nil => simp [encode_bitStr_nil] at hl
        | cons c l =>
          rw [encode_bitStr_cons] at hl
          have hc : ofBool c = nil := ((cons.inj hl).1).symm
          cases c
          · exact ⟨l, by rw [encode_bitStr_cons]; exact hl, h1, h2⟩
          · simp [ofBool] at hc
    · -- `h = cons nil nil`
      simp only [canonWalk]
      rw [key true]
      constructor
      · rintro ⟨l, hl, h1, h2⟩; exact ⟨true :: l, hl, h1, h2⟩
      · rintro ⟨l, hl, h1, h2⟩
        cases l with
        | nil => simp [encode_bitStr_nil] at hl
        | cons c l =>
          rw [encode_bitStr_cons] at hl
          have hc : ofBool c = cons nil nil := ((cons.inj hl).1).symm
          cases c
          · simp [ofBool] at hc
          · exact ⟨l, by rw [encode_bitStr_cons]; exact hl, h1, h2⟩
    all_goals
      simp only [canonWalk, Bool.false_eq_true, false_iff, not_exists, not_and]
      rintro l hl
      cases l with
      | nil => simp [encode_bitStr_nil] at hl
      | cons c l =>
        rw [encode_bitStr_cons] at hl
        have hc := (cons.inj hl).1
        cases c <;> simp [ofBool] at hc

/-- The walk computes the normalization test. -/
theorem canonWalk_eq_isCanonBin (d : Data) : canonWalk d true = isCanonBin d := by
  rcases hc : isCanonBin d
  · rw [← Bool.not_eq_true, canonWalk_iff]
    rintro ⟨l, rfl, h1, h2⟩
    have : isCanonBin (encode l) = true := by
      simp only [isCanonBin]
      show (match (decode (encode l) : Option BitStr) with
        | some l => decide (l = [] ∨ l.getLast? = some true)
        | none => false) = true
      rw [SizedEncoding.decode_encode]
      by_cases hl : l = []
      · simp [hl]
      · simp [h2 hl]
    rw [hc] at this; exact absurd this Bool.false_ne_true
  · rw [canonWalk_iff]
    unfold isCanonBin at hc
    rcases hdec : (decode d : Option BitStr) with _ | l
    · rw [hdec] at hc; simp at hc
    · rw [hdec] at hc
      refine ⟨l, (encode_of_decode_bitStr hdec).symm, fun _ => rfl, fun hne => ?_⟩
      simp only [decide_eq_true_eq] at hc
      rcases hc with hc | hc
      · exact absurd hc hne
      · exact hc

end Data

namespace Prog

open Data

/-! ## The bounded bit walk -/

/-- Body of `bitWalkProg`, on the state `cons l u`: stop with `cons nil u` if `l` is empty,
with `cons l nil` if the budget is exhausted, with `nil` if the head of `l` is not a bit, and
otherwise continue with the two tails. -/
def bitWalkBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.cons .nil (.var 1)))
      (.elim 3 (.cons .nil (.cons (.var 2) .nil))
        (.elim 2 (.cons (.cons .nil .nil) (.cons (.var 3) (.var 1)))
          (.elim 0 (.elim 1 (.cons (.cons .nil .nil) (.cons (.var 5) (.var 3)))
              (.cons .nil .nil))
            (.cons .nil .nil)))))

/-- The bounded bit walk: on `cons l u`, compute `bitWalk l u`. -/
def bitWalkProg : Prog := .loop bitWalkBody

theorem bitWalkBody_wellScoped : bitWalkBody.WellScoped 1 := by
  simp [bitWalkBody, WellScoped]

theorem bitWalkProg_wellScoped : bitWalkProg.WellScoped 1 :=
  ⟨Nat.zero_lt_one, bitWalkBody_wellScoped⟩

theorem bitWalkBody_lnil (u : Data) :
    ∃ t ≤ u.size + 20, Eval [Data.cons Data.nil u] bitWalkBody (Data.cons Data.nil (Data.cons Data.nil u)) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.nil) (b := u) (by simp)
    (Eval.elim_nil (i := 0) (by simp)
    (Eval.cons (Eval.nil _) (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := u) (by simp)))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem bitWalkBody_unil (h l' : Data) :
    ∃ t ≤ (Data.cons h l').size + 20, Eval [Data.cons (Data.cons h l') Data.nil] bitWalkBody (Data.cons Data.nil (Data.cons (Data.cons h l') Data.nil)) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons h l') (b := Data.nil) (by simp)
    (Eval.elim_cons (i := 0) (a := h) (b := l') (by simp)
    (Eval.elim_nil (i := 3) (by simp)
    (Eval.cons (Eval.nil _) (Eval.cons (Eval.var_of_get (i := 2) (v := Data.cons h l') (by simp)) (Eval.nil _)))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem bitWalkBody_step (h l' c u' : Data) (hb : isBit h = true) :
    ∃ t ≤ l'.size + u'.size + 20,
      Eval [Data.cons (Data.cons h l') (Data.cons c u')] bitWalkBody
        (Data.cons (Data.cons Data.nil Data.nil) (Data.cons l' u')) t := by
  obtain ⟨b, rfl⟩ := (isBit_iff h).1 hb
  cases b
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (ofBool false) l') (b := Data.cons c u') (by simp)
      (Eval.elim_cons (i := 0) (a := ofBool false) (b := l') (by simp)
      (Eval.elim_cons (i := 3) (a := c) (b := u') (by simp)
      (Eval.elim_nil (i := 2) (by simp [ofBool])
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 3) (v := l') (by simp)) (Eval.var_of_get (i := 1) (v := u') (by simp)))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (ofBool true) l') (b := Data.cons c u') (by simp)
      (Eval.elim_cons (i := 0) (a := ofBool true) (b := l') (by simp)
      (Eval.elim_cons (i := 3) (a := c) (b := u') (by simp)
      (Eval.elim_cons (i := 2) (a := Data.nil) (b := Data.nil) (by simp [ofBool])
      (Eval.elim_nil (i := 0) (by simp)
      (Eval.elim_nil (i := 1) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 5) (v := l') (by simp)) (Eval.var_of_get (i := 3) (v := u') (by simp)))))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem bitWalkBody_fail (h l' c u' : Data) (hb : isBit h = false) :
    ∃ t ≤ 20, Eval [Data.cons (Data.cons h l') (Data.cons c u')] bitWalkBody
      (Data.cons Data.nil Data.nil) t := by
  rcases h with _ | ⟨_ | ⟨a1, a2⟩, _ | ⟨b1, b2⟩⟩
  · simp [isBit] at hb
  · simp [isBit] at hb
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons Data.nil (Data.cons b1 b2)) l') (b := Data.cons c u') (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons Data.nil (Data.cons b1 b2)) (b := l') (by simp)
      (Eval.elim_cons (i := 3) (a := c) (b := u') (by simp)
      (Eval.elim_cons (i := 2) (a := Data.nil) (b := Data.cons b1 b2) (by simp)
      (Eval.elim_nil (i := 0) (by simp)
      (Eval.elim_cons (i := 1) (a := b1) (b := b2) (by simp)
      ((Eval.cons (Eval.nil _) (Eval.nil _))))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons (Data.cons a1 a2) Data.nil) l') (b := Data.cons c u') (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons (Data.cons a1 a2) Data.nil) (b := l') (by simp)
      (Eval.elim_cons (i := 3) (a := c) (b := u') (by simp)
      (Eval.elim_cons (i := 2) (a := Data.cons a1 a2) (b := Data.nil) (by simp)
      (Eval.elim_cons (i := 0) (a := a1) (b := a2) (by simp)
      ((Eval.cons (Eval.nil _) (Eval.nil _)))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons (Data.cons a1 a2) (Data.cons b1 b2)) l') (b := Data.cons c u') (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons (Data.cons a1 a2) (Data.cons b1 b2)) (b := l') (by simp)
      (Eval.elim_cons (i := 3) (a := c) (b := u') (by simp)
      (Eval.elim_cons (i := 2) (a := Data.cons a1 a2) (b := Data.cons b1 b2) (by simp)
      (Eval.elim_cons (i := 0) (a := a1) (b := a2) (by simp)
      ((Eval.cons (Eval.nil _) (Eval.nil _)))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

/-- The bounded bit walk computes `bitWalk l u`, in time `(|u| + 1) · (S + 21)` for `S`
dominating the sizes of `l` and `u`: linear in the input, times the budget. -/
theorem bitWalkProg_runs (l u : Data) (env : Env) (S : ℕ) (hS : l.size + u.size ≤ S) :
    ∃ t ≤ (u.spine + 1) * (S + 21),
      Eval (Data.cons l u :: env) bitWalkProg (bitWalk l u) t := by
  induction l generalizing u with
  | nil =>
    obtain ⟨t, ht, hrun⟩ := bitWalkBody_lnil u
    have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun bitWalkBody_wellScoped env)
    refine ⟨t + 1, ?_, by simpa [bitWalk, bitWalkProg] using hstop⟩
    have : S + 21 ≤ (u.spine + 1) * (S + 21) := Nat.le_mul_of_pos_left _ (by omega)
    omega
  | cons h l' _ ih =>
    cases u with
    | nil =>
      obtain ⟨t, ht, hrun⟩ := bitWalkBody_unil h l'
      have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun bitWalkBody_wellScoped env)
      refine ⟨t + 1, ?_, by simpa [bitWalk, bitWalkProg] using hstop⟩
      simp only [spine_nil, size_cons] at hS ht ⊢
      omega
    | cons c u' =>
      rcases hb : isBit h
      · obtain ⟨t, ht, hrun⟩ := bitWalkBody_fail h l' c u' hb
        have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun bitWalkBody_wellScoped env)
        refine ⟨t + 1, ?_, by simpa [bitWalk, hb, bitWalkProg] using hstop⟩
        have : S + 21 ≤ (spine (Data.cons c u') + 1) * (S + 21) :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · obtain ⟨t, ht, hrun⟩ := bitWalkBody_step h l' c u' hb
        have hS' : l'.size + u'.size ≤ S := by
          simp only [size_cons] at hS; have := size_pos h; have := size_pos c; omega
        obtain ⟨t', ht', hrun'⟩ := ih u' hS'
        refine ⟨t + t' + 1, ?_, ?_⟩
        · have h2 : (spine (Data.cons c u') + 1) * (S + 21) =
              (u'.spine + 1) * (S + 21) + (S + 21) := by
            simp only [spine_cons]; ring
          simp only [size_cons] at hS
          omega
        · have := Eval.loop_step (Eval.append_of_wellScoped hrun bitWalkBody_wellScoped env) hrun'
          simpa [bitWalk, hb, bitWalkProg] using this

/-! ## Equality of bit lists -/

/-- Body of `eqBitsProg`, on the state `cons l₁ l₂`. -/
def eqBitsBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.elim 1 (.cons .nil (.cons .nil .nil)) (.cons .nil .nil))
      (.elim 3 (.cons .nil .nil)
        (.elim 2 (.elim 0 (.cons (.cons .nil .nil) (.cons (.var 3) (.var 1))) (.cons .nil .nil))
          (.elim 2 (.cons .nil .nil) (.cons (.cons .nil .nil) (.cons (.var 7) (.var 5)))))))

/-- Equality of two bit lists: on `cons l₁ l₂`, compute `encode (eqBits l₁ l₂)`. -/
def eqBitsProg : Prog := .loop eqBitsBody

theorem eqBitsBody_wellScoped : eqBitsBody.WellScoped 1 := by
  simp [eqBitsBody, WellScoped]

theorem eqBitsProg_wellScoped : eqBitsProg.WellScoped 1 :=
  ⟨Nat.zero_lt_one, eqBitsBody_wellScoped⟩

theorem eqBitsBody_nil_nil  :
    ∃ t ≤ 20, Eval [Data.cons Data.nil Data.nil] eqBitsBody (Data.cons Data.nil (encode true)) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.nil) (by simp)
    (Eval.elim_nil (i := 0) (by simp)
    (Eval.elim_nil (i := 1) (by simp)
    (Eval.cons (Eval.nil _) (Eval.cons (Eval.nil _) (Eval.nil _)))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem eqBitsBody_nil_cons (h₂ l₂ : Data) :
    ∃ t ≤ 20, Eval [Data.cons Data.nil (Data.cons h₂ l₂)] eqBitsBody (Data.cons Data.nil (encode false)) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.cons h₂ l₂) (by simp)
    (Eval.elim_nil (i := 0) (by simp)
    (Eval.elim_cons (i := 1) (a := h₂) (b := l₂) (by simp)
    (Eval.cons (Eval.nil _) (Eval.nil _))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem eqBitsBody_cons_nil (h₁ l₁ : Data) :
    ∃ t ≤ 20, Eval [Data.cons (Data.cons h₁ l₁) Data.nil] eqBitsBody (Data.cons Data.nil (encode false)) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons h₁ l₁) (b := Data.nil) (by simp)
    (Eval.elim_cons (i := 0) (a := h₁) (b := l₁) (by simp)
    (Eval.elim_nil (i := 3) (by simp)
    (Eval.cons (Eval.nil _) (Eval.nil _))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem eqBitsBody_cons_cons (h₁ l₁ h₂ l₂ : Data) :
    ∃ t ≤ l₁.size + l₂.size + 20,
      Eval [Data.cons (Data.cons h₁ l₁) (Data.cons h₂ l₂)] eqBitsBody
        (if bitOf h₁ = bitOf h₂ then Data.cons (Data.cons Data.nil Data.nil) (Data.cons l₁ l₂)
          else Data.cons Data.nil (encode false)) t := by
  rcases h₁ with _ | ⟨a1, a2⟩ <;> rcases h₂ with _ | ⟨b1, b2⟩
  · simp only [bitOf, if_true]
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons Data.nil l₁) (b := Data.cons Data.nil l₂) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := l₁) (by simp)
      (Eval.elim_cons (i := 3) (a := Data.nil) (b := l₂) (by simp)
      (Eval.elim_nil (i := 2) (by simp)
      (Eval.elim_nil (i := 0) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 3) (v := l₁) (by simp)) (Eval.var_of_get (i := 1) (v := l₂) (by simp))))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · simp only [bitOf, Bool.false_eq_true, if_false]
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons Data.nil l₁) (b := Data.cons (Data.cons b1 b2) l₂) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := l₁) (by simp)
      (Eval.elim_cons (i := 3) (a := Data.cons b1 b2) (b := l₂) (by simp)
      (Eval.elim_nil (i := 2) (by simp)
      (Eval.elim_cons (i := 0) (a := b1) (b := b2) (by simp)
      (Eval.cons (Eval.nil _) (Eval.nil _))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · simp only [bitOf, Bool.true_eq_false, if_false]
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons a1 a2) l₁) (b := Data.cons Data.nil l₂) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons a1 a2) (b := l₁) (by simp)
      (Eval.elim_cons (i := 3) (a := Data.nil) (b := l₂) (by simp)
      (Eval.elim_cons (i := 2) (a := a1) (b := a2) (by simp)
      (Eval.elim_nil (i := 2) (by simp)
      (Eval.cons (Eval.nil _) (Eval.nil _))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · simp only [bitOf, if_true]
    refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons a1 a2) l₁) (b := Data.cons (Data.cons b1 b2) l₂) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons a1 a2) (b := l₁) (by simp)
      (Eval.elim_cons (i := 3) (a := Data.cons b1 b2) (b := l₂) (by simp)
      (Eval.elim_cons (i := 2) (a := a1) (b := a2) (by simp)
      (Eval.elim_cons (i := 2) (a := b1) (b := b2) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 7) (v := l₁) (by simp)) (Eval.var_of_get (i := 5) (v := l₂) (by simp))))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

/-- `eqBitsProg` computes `eqBits l₁ l₂`, in time `(|l₁| + 1) · (S + 21)` for `S` dominating
the sizes. -/
theorem eqBitsProg_runs (l₁ l₂ : Data) (env : Env) (S : ℕ) (hS : l₁.size + l₂.size ≤ S) :
    ∃ t ≤ (l₁.spine + 1) * (S + 21),
      Eval (Data.cons l₁ l₂ :: env) eqBitsProg (encode (eqBits l₁ l₂)) t := by
  induction l₁ generalizing l₂ with
  | nil =>
    cases l₂ with
    | nil =>
      obtain ⟨t, ht, hrun⟩ := eqBitsBody_nil_nil
      have := Eval.loop_stop (Eval.append_of_wellScoped hrun eqBitsBody_wellScoped env)
      exact ⟨t + 1, by simp only [spine_nil]; omega, by simpa [eqBits, eqBitsProg] using this⟩
    | cons h₂ l₂ =>
      obtain ⟨t, ht, hrun⟩ := eqBitsBody_nil_cons h₂ l₂
      have := Eval.loop_stop (Eval.append_of_wellScoped hrun eqBitsBody_wellScoped env)
      exact ⟨t + 1, by simp only [spine_nil]; omega, by simpa [eqBits, eqBitsProg] using this⟩
  | cons h₁ l₁ _ ih =>
    cases l₂ with
    | nil =>
      obtain ⟨t, ht, hrun⟩ := eqBitsBody_cons_nil h₁ l₁
      have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun eqBitsBody_wellScoped env)
      refine ⟨t + 1, ?_, by simpa [eqBits, eqBitsProg] using hstop⟩
      have : S + 21 ≤ (spine (Data.cons h₁ l₁) + 1) * (S + 21) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    | cons h₂ l₂ =>
      obtain ⟨t, ht, hrun⟩ := eqBitsBody_cons_cons h₁ l₁ h₂ l₂
      by_cases hb : bitOf h₁ = bitOf h₂
      · rw [if_pos hb] at hrun
        have hS' : l₁.size + l₂.size ≤ S := by
          simp only [size_cons] at hS; have := size_pos h₁; have := size_pos h₂; omega
        obtain ⟨t', ht', hrun'⟩ := ih l₂ hS'
        refine ⟨t + t' + 1, ?_, ?_⟩
        · have h2 : (spine (Data.cons h₁ l₁) + 1) * (S + 21) =
              (l₁.spine + 1) * (S + 21) + (S + 21) := by
            simp only [spine_cons]; ring
          simp only [size_cons] at hS
          omega
        · have := Eval.loop_step (Eval.append_of_wellScoped hrun eqBitsBody_wellScoped env) hrun'
          simpa [eqBits, hb, eqBitsProg] using this
      · rw [if_neg hb] at hrun
        have hbeq : (bitOf h₁ == bitOf h₂) = false := beq_eq_false_iff_ne.2 hb
        have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun eqBitsBody_wellScoped env)
        refine ⟨t + 1, ?_, by simpa [eqBits, hbeq, eqBitsProg] using hstop⟩
        have : S + 21 ≤ (spine (Data.cons h₁ l₁) + 1) * (S + 21) :=
          Nat.le_mul_of_pos_left _ (by omega)
        simp only [size_cons] at hS
        omega

/-! ## Normalization of the parameter -/

/-- Body of the canonicity walk, on the state `cons rest last`. -/
def canonBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.var 1))
      (.elim 0 (.cons (.cons .nil .nil) (.cons (.var 1) .nil))
        (.elim 0 (.elim 1 (.cons (.cons .nil .nil) (.cons (.var 3) (.cons .nil .nil)))
            (.cons .nil .nil))
          (.cons .nil .nil))))

/-- `normBinProg` on `d` computes `normBin d`: the input itself if it is a canonical binary
numeral, `nil` otherwise. -/
def normBinProg : Prog :=
  .let_ (.let_ (.cons (.var 0) (.cons .nil .nil)) (.loop canonBody)) (.elim 0 .nil (.var 3))

theorem canonBody_wellScoped : canonBody.WellScoped 1 := by
  simp [canonBody, WellScoped]

theorem normBinProg_wellScoped : normBinProg.WellScoped 1 := by
  simp [normBinProg, WellScoped, canonBody]

theorem canonBody_nil (last : Data) :
    ∃ t ≤ last.size + 20, Eval [Data.cons Data.nil last] canonBody (Data.cons Data.nil last) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.nil) (b := last) (by simp)
    (Eval.elim_nil (i := 0) (by simp)
    (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := last) (by simp))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

theorem canonBody_step (h r last : Data) :
    ∃ t ≤ r.size + 20,
      Eval [Data.cons (Data.cons h r) last] canonBody
        (match h with
          | Data.nil => Data.cons (Data.cons Data.nil Data.nil) (Data.cons r Data.nil)
          | Data.cons Data.nil Data.nil =>
              Data.cons (Data.cons Data.nil Data.nil) (Data.cons r (Data.cons Data.nil Data.nil))
          | _ => Data.cons Data.nil Data.nil) t := by
  rcases h with _ | ⟨_ | ⟨a1, a2⟩, _ | ⟨b1, b2⟩⟩
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons Data.nil r) (b := last) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := r) (by simp)
      (Eval.elim_nil (i := 0) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 1) (v := r) (by simp)) (Eval.nil _)))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons Data.nil Data.nil) r) (b := last) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons Data.nil Data.nil) (b := r) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.nil) (by simp)
      (Eval.elim_nil (i := 0) (by simp)
      (Eval.elim_nil (i := 1) (by simp)
      (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _)) (Eval.cons (Eval.var_of_get (i := 3) (v := r) (by simp)) (Eval.cons (Eval.nil _) (Eval.nil _))))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons Data.nil (Data.cons b1 b2)) r) (b := last) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons Data.nil (Data.cons b1 b2)) (b := r) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.cons b1 b2) (by simp)
      (Eval.elim_nil (i := 0) (by simp)
      (Eval.elim_cons (i := 1) (a := b1) (b := b2) (by simp)
      (Eval.cons (Eval.nil _) (Eval.nil _))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons (Data.cons a1 a2) Data.nil) r) (b := last) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons (Data.cons a1 a2) Data.nil) (b := r) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons a1 a2) (b := Data.nil) (by simp)
      (Eval.elim_cons (i := 0) (a := a1) (b := a2) (by simp)
      (Eval.cons (Eval.nil _) (Eval.nil _)))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := Data.cons (Data.cons (Data.cons a1 a2) (Data.cons b1 b2)) r) (b := last) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons (Data.cons a1 a2) (Data.cons b1 b2)) (b := r) (by simp)
      (Eval.elim_cons (i := 0) (a := Data.cons a1 a2) (b := Data.cons b1 b2) (by simp)
      (Eval.elim_cons (i := 0) (a := a1) (b := a2) (by simp)
      (Eval.cons (Eval.nil _) (Eval.nil _)))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, encode_bool, Data.ofBool]) <;> omega)

/-- The canonicity loop computes `canonWalk d last`, in time `(|d| + 1) · (S + 21)`. -/
theorem canonLoop_runs (d : Data) (last : Bool) (env : Env) (S : ℕ) (hS : d.size + 3 ≤ S) :
    ∃ t ≤ (d.spine + 1) * (S + 21),
      Eval (Data.cons d (encode last) :: env) (.loop canonBody) (encode (canonWalk d last)) t := by
  induction d generalizing last with
  | nil =>
    obtain ⟨t, ht, hrun⟩ := canonBody_nil (encode last)
    have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun canonBody_wellScoped env)
    refine ⟨t + 1, ?_, by simpa [canonWalk] using hstop⟩
    have : (encode last : Data).size ≤ 3 := by cases last <;> simp [encode_bool, ofBool]
    simp only [spine_nil, size_nil] at hS ⊢
    omega
  | cons h r _ ih =>
    obtain ⟨t, ht, hrun⟩ := canonBody_step h r (encode last)
    have hS' : r.size + 3 ≤ S := by simp only [size_cons] at hS; have := size_pos h; omega
    have hle : S + 21 ≤ (spine (Data.cons h r) + 1) * (S + 21) :=
      Nat.le_mul_of_pos_left _ (by omega)
    have h2 : (spine (Data.cons h r) + 1) * (S + 21) = (r.spine + 1) * (S + 21) + (S + 21) := by
      simp only [spine_cons]; ring
    rcases h with _ | ⟨_ | ⟨a1, a2⟩, _ | ⟨b1, b2⟩⟩
    · obtain ⟨t', ht', hrun'⟩ := ih false hS'
      refine ⟨t + t' + 1, by simp only [size_cons] at hS; omega, ?_⟩
      have := Eval.loop_step (Eval.append_of_wellScoped hrun canonBody_wellScoped env)
        (by simpa [encode_bool] using hrun')
      simpa [canonWalk, encode_bool] using this
    · obtain ⟨t', ht', hrun'⟩ := ih true hS'
      refine ⟨t + t' + 1, by simp only [size_cons] at hS; omega, ?_⟩
      have := Eval.loop_step (Eval.append_of_wellScoped hrun canonBody_wellScoped env)
        (by simpa [encode_bool] using hrun')
      simpa [canonWalk, encode_bool] using this
    all_goals
      refine ⟨t + 1, by simp only [size_cons] at hS; omega, ?_⟩
      have := Eval.loop_stop (Eval.append_of_wellScoped hrun canonBody_wellScoped env)
      simpa [canonWalk, encode_bool, ofBool] using this

/-- `normBinProg` computes the normalization, in time `(|d| + 2) · (|d| + 25) + 3 |d| + 10`. -/
theorem normBinProg_runs (d : Data) :
    ∃ t ≤ (d.spine + 2) * (d.size + 25) + 3 * d.size + 10,
      normBinProg.Runs d (normBin d) t := by
  obtain ⟨t, ht, hrun⟩ := canonLoop_runs d true [d] (d.size + 3) le_rfl
  have hpre := Eval.cons (Eval.var_of_get (env := [d]) (i := 0) (v := d) (by simp))
    (Eval.cons (Eval.nil [d]) (Eval.nil [d]))
  have hloop := Eval.let_ hpre hrun
  rw [canonWalk_eq_isCanonBin] at hloop
  have hmul : (d.spine + 1) * (d.size + 3 + 21) ≤ (d.spine + 2) * (d.size + 25) :=
    Nat.mul_le_mul (by omega) (by omega)
  unfold normBin
  rcases hc : isCanonBin d
  · rw [hc] at hloop
    have hget : Env.get [encode false, d] 0 = Data.nil := by simp [encode_bool, ofBool]
    refine ⟨_, ?_, Eval.let_ hloop (Eval.elim_nil (i := 0) hget (Eval.nil _))⟩
    omega
  · rw [hc] at hloop
    have hget : Env.get [encode true, d] 0 = Data.cons Data.nil Data.nil := by
      simp [encode_bool, ofBool]
    refine ⟨_, ?_, Eval.let_ hloop (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.nil) hget
      (Eval.var_of_get (env := [Data.nil, Data.nil, encode true, d]) (i := 3) (v := d) (by simp)))⟩
    omega

end Prog

end MIPRE.Cost

end

/- MIPRE.Foundations.Cost.Growth -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# Polynomial versus exponential growth

The arithmetic behind the threshold of the recursive compression argument
(`planning/compression-track.md`, K3 step 4): for every polynomial `Q` over `ℕ` there is a
constant `K` such that `n ≥ 2 ^ (K + 1 + x)` forces `Q (x + log n) ≤ n + 1`
(`exists_threshold`). The proof is elementary: a polynomial is bounded by its coefficient
sum times the top power (`polynomial_eval_le_sum_coeff_mul_pow`), and `A · σ ^ D ≤ 2 ^ σ`
as soon as `σ ≥ A (D + 1) ^ (D + 1)` (`mul_pow_le_two_pow`).
-/

namespace MIPRE.Cost

open Polynomial

/-- `2 ^ size n ≤ 2n + 1`. -/
theorem two_pow_size_le (n : ℕ) : 2 ^ Nat.size n ≤ 2 * n + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have h : Nat.size n - 1 < Nat.size n := by
      have := Nat.size_pos.2 hn; omega
    have h2 : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.1 h
    have h3 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
      rw [← pow_succ']; congr 1; have := Nat.size_pos.2 hn; omega
    omega

/-- A polynomial over `ℕ` is bounded by its coefficient sum times the top power. -/
theorem polynomial_eval_le_sum_coeff_mul_pow (Q : Polynomial ℕ) {y : ℕ} (hy : 1 ≤ y) :
    Q.eval y ≤ (∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i) * y ^ Q.natDegree := by
  rw [Polynomial.eval_eq_sum_range, Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  exact Nat.mul_le_mul_left _
    (Nat.pow_le_pow_right hy (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- `A · σ ^ D ≤ 2 ^ σ` for `σ ≥ A (D + 1) ^ (D + 1)`: with `μ = σ / (D + 1)`,
`A σ ^ D ≤ A (D + 1) ^ D (μ + 1) ^ D ≤ μ (μ + 1) ^ D ≤ (μ + 1) ^ (D + 1) ≤ 2 ^ (μ (D + 1)) ≤
2 ^ σ`. -/
theorem mul_pow_le_two_pow (A D σ : ℕ) (h : A * (D + 1) ^ (D + 1) ≤ σ) :
    A * σ ^ D ≤ 2 ^ σ := by
  have hD : 0 < D + 1 := Nat.succ_pos D
  have h1 : A * (D + 1) ^ D ≤ σ / (D + 1) := by
    rw [Nat.le_div_iff_mul_le hD, mul_assoc, ← pow_succ]
    exact h
  have h2 : σ ≤ (D + 1) * (σ / (D + 1) + 1) := (Nat.lt_mul_div_succ σ hD).le
  have h3 : σ / (D + 1) * (D + 1) ≤ σ := Nat.div_mul_le_self σ (D + 1)
  have h4 : σ / (D + 1) + 1 ≤ 2 ^ (σ / (D + 1)) := Nat.lt_two_pow_self
  calc A * σ ^ D ≤ A * ((D + 1) * (σ / (D + 1) + 1)) ^ D :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left h2 D)
    _ = A * (D + 1) ^ D * (σ / (D + 1) + 1) ^ D := by rw [mul_pow, mul_assoc]
    _ ≤ σ / (D + 1) * (σ / (D + 1) + 1) ^ D := Nat.mul_le_mul_right _ h1
    _ ≤ (σ / (D + 1) + 1) ^ (D + 1) := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right _ (Nat.le_succ _) |>.trans
          (le_of_eq (Nat.mul_comm _ _))
    _ ≤ (2 ^ (σ / (D + 1))) ^ (D + 1) := Nat.pow_le_pow_left h4 _
    _ = 2 ^ (σ / (D + 1) * (D + 1)) := by rw [← pow_mul]
    _ ≤ 2 ^ σ := Nat.pow_le_pow_right (by norm_num) h3

/-- **The threshold lemma.** For a polynomial `Q`, there is a constant `K` such that
`n ≥ 2 ^ (K + 1 + x)` implies `Q (x + log n) ≤ n + 1` (with `log n = Nat.size n`). This is
what makes the threshold `r e = 2 ^ (K + 1 + esize e)` of the compression argument work:
above it, every polynomial overhead in `esize e + log n` is at most `n + 1`. -/
theorem exists_threshold (Q : Polynomial ℕ) :
    ∃ K : ℕ, ∀ x n : ℕ, 2 ^ (K + 1 + x) ≤ n → Q.eval (x + Nat.size n) ≤ n + 1 := by
  obtain ⟨D, hD⟩ : ∃ D, D = Q.natDegree := ⟨_, rfl⟩
  obtain ⟨A, hA⟩ : ∃ A, A = ∑ i ∈ Finset.range (Q.natDegree + 1), Q.coeff i := ⟨_, rfl⟩
  have hQ : ∀ y, 1 ≤ y → Q.eval y ≤ A * y ^ D := fun y hy => by
    rw [hA, hD]; exact polynomial_eval_le_sum_coeff_mul_pow Q hy
  refine ⟨2 * A * 2 ^ D * (D + 1) ^ (D + 1), fun x n hn => ?_⟩
  have hlt : 2 * A * 2 ^ D * (D + 1) ^ (D + 1) + 1 + x < Nat.size n := Nat.lt_size.mpr hn
  have hn' : 2 ^ (Nat.size n - 1) ≤ n := Nat.lt_size.mp (by omega)
  have h1 : Q.eval (x + Nat.size n) ≤ Q.eval (2 * Nat.size n) :=
    polynomial_eval_mono Q (by omega)
  have h2 : Q.eval (2 * Nat.size n) ≤ A * (2 * Nat.size n) ^ D := hQ _ (by omega)
  have h3 : 2 * (A * 2 ^ D * Nat.size n ^ D) ≤ 2 ^ Nat.size n := by
    have := mul_pow_le_two_pow (2 * A * 2 ^ D) D (Nat.size n) (by omega)
    calc 2 * (A * 2 ^ D * Nat.size n ^ D) = 2 * A * 2 ^ D * Nat.size n ^ D := by ring
      _ ≤ 2 ^ Nat.size n := this
  have h4 : 2 ^ Nat.size n = 2 * 2 ^ (Nat.size n - 1) := by
    rw [← pow_succ']
    congr 1
    omega
  rw [h4] at h3
  calc Q.eval (x + Nat.size n) ≤ Q.eval (2 * Nat.size n) := h1
    _ ≤ A * (2 * Nat.size n) ^ D := h2
    _ = A * 2 ^ D * Nat.size n ^ D := by rw [mul_pow, mul_assoc]
    _ ≤ 2 ^ (Nat.size n - 1) := by omega
    _ ≤ n := hn'
    _ ≤ n + 1 := Nat.le_succ n

end MIPRE.Cost

end

/- MIPRE.Foundations.Halting.Arith -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# Arithmetic in the ambient model: increment, unary conversion, multiplication, polynomials

The arithmetic the wrapper decider (`Halting/Wrapper.lean`) and the compressor's decider
(`Halting/Compressor.lean`) need, each with its cost:

* `Prog.incProg`: the successor of a canonical binary numeral (`Data.inc`, with
  `Data.inc_bits : inc n.bits = (n + 1).bits`), used to enumerate the bit queries;
* `Prog.toUnaryProg`: a binary numeral to unary (`encode n ↦ ofNat n`), by the fold
  `k ↦ 2k + b` over the bits from the most significant one, doubling the unary accumulator with
  `revOntoProg`;
* `Prog.mulProg`: multiplication of unary numerals, by repeated `addProg`;
* `Prog.polyProg cs`: the Horner evaluation `c₀ + m (c₁ + m (…))` of a polynomial given by its
  coefficient list, on a unary input; `hornerCoeffs` and `Data.polyEval_hornerCoeffs` connect it
  to `Polynomial.eval`, so that the wrapper can compute the paper's `poly(n, λ)` bounds.

Costs are polynomial in the *values* (the unary numerals are as long as the values); the
polynomial evaluation is bounded by an explicit `Polynomial ℕ` in the argument
(`Prog.polyProg_runs`), which is what the time accounting downstream composes.
-/

namespace MIPRE.Cost

open Polynomial

namespace Data

/-! ## The successor of a binary numeral -/

/-- The successor of a binary numeral, least significant bit first. -/
def inc : BitStr → BitStr
  | [] => [true]
  | false :: l => true :: l
  | true :: l => false :: inc l

theorem bitsVal_inc (l : BitStr) : bitsVal (inc l) = bitsVal l + 1 := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    cases b
    · simp [inc, bitsVal_cons, Nat.bit]
    · simp only [inc, bitsVal_cons, ih, Nat.bit]
      simp only [Bool.cond_false, Bool.cond_true]
      omega

theorem inc_ne_nil (l : BitStr) : inc l ≠ [] := by
  cases l with
  | nil => simp [inc]
  | cons b l => cases b <;> simp [inc]

theorem inc_canon (l : BitStr) (hl : l = [] ∨ l.getLast? = some true) :
    (inc l).getLast? = some true := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have hl' : l = [] ∨ l.getLast? = some true := by
      rcases hl with h | h
      · cases h
      · rcases l with _ | ⟨c, l⟩
        · exact Or.inl rfl
        · right; rw [List.getLast?_cons_cons] at h; exact h
    cases b
    · simp only [inc]
      rcases l with _ | ⟨c, l⟩
      · rfl
      · rw [List.getLast?_cons_cons]
        rcases hl' with h | h
        · cases h
        · exact h
    · simp only [inc]
      rcases hinc : inc l with _ | ⟨c, l'⟩
      · exact absurd hinc (inc_ne_nil l)
      · rw [List.getLast?_cons_cons, ← hinc]
        exact ih hl'

/-- The successor on canonical binary numerals is the successor. -/
theorem inc_bits (n : ℕ) : inc n.bits = (n + 1).bits := by
  have hcanon : inc n.bits = [] ∨ (inc n.bits).getLast? = some true :=
    Or.inr (inc_canon n.bits (bits_getLast n))
  have := bits_foldr_of_canon (inc n.bits) hcanon
  rw [← this]
  congr 1
  show bitsVal (inc n.bits) = n + 1
  rw [bitsVal_inc, bitsVal_bits]

/-- The first phase of the increment: `(rest, acc) ↦ (acc', rest')` with
`acc'.reverse ++ rest' = acc.reverse ++ inc rest`. -/
def incAcc : BitStr → BitStr → BitStr × BitStr
  | [], acc => (true :: acc, [])
  | false :: r, acc => (true :: acc, r)
  | true :: r, acc => incAcc r (false :: acc)

theorem incAcc_spec (l acc : BitStr) :
    (incAcc l acc).1.reverse ++ (incAcc l acc).2 = acc.reverse ++ inc l := by
  induction l generalizing acc with
  | nil => simp [incAcc, inc]
  | cons b l ih =>
    cases b
    · simp [incAcc, inc]
    · simp only [incAcc, inc, ih (false :: acc), List.reverse_cons, List.append_assoc,
        List.singleton_append]

theorem incAcc_length (l acc : BitStr) :
    (incAcc l acc).1.length + (incAcc l acc).2.length ≤ l.length + acc.length + 1 := by
  induction l generalizing acc with
  | nil => simp [incAcc]
  | cons b l ih =>
    cases b
    · simp only [incAcc, List.length_cons]; omega
    · have := ih (false :: acc)
      simp only [incAcc, List.length_cons] at this ⊢; omega

theorem size_encode_append (l₁ l₂ : BitStr) :
    (encode (l₁ ++ l₂) : Data).size + 1 = (encode l₁ : Data).size + (encode l₂ : Data).size := by
  induction l₁ with
  | nil => simp only [List.nil_append, encode_bitStr_nil, Data.size_nil]; omega
  | cons b l ih =>
    simp only [List.cons_append, encode_bitStr_cons, Data.size_cons] at ih ⊢
    omega

theorem size_encode_reverse (l : BitStr) : (encode l.reverse : Data).size = (encode l : Data).size := by
  induction l with
  | nil => rfl
  | cons b l ih =>
    have := size_encode_append l.reverse [b]
    simp only [List.reverse_cons, encode_bitStr_cons, encode_bitStr_nil, Data.size_cons,
      Data.size_nil] at this ⊢
    omega

/-! ## Binary to unary -/

/-- The fold `k ↦ 2k + b` over bits, most significant first. -/
def msbFold : List Bool → ℕ → ℕ
  | [], k => k
  | b :: r, k => msbFold r (2 * k + b.toNat)

theorem msbFold_append_singleton (l : List Bool) (b : Bool) (k : ℕ) :
    msbFold (l ++ [b]) k = 2 * msbFold l k + b.toNat := by
  induction l generalizing k with
  | nil => rfl
  | cons c l ih => simp [msbFold, ih]

theorem msbFold_reverse (l : BitStr) (k : ℕ) :
    msbFold l.reverse k = k * 2 ^ l.length + bitsVal l := by
  induction l generalizing k with
  | nil => simp [msbFold]
  | cons b l ih =>
    rw [List.reverse_cons, msbFold_append_singleton, ih, bitsVal_cons, List.length_cons,
      pow_succ, Nat.bit]
    cases b <;> simp <;> ring

theorem msbFold_le (l : List Bool) (k : ℕ) : k ≤ msbFold l k := by
  induction l generalizing k with
  | nil => exact le_rfl
  | cons b l ih => exact le_trans (by omega) (ih (2 * k + b.toNat))

/-! ## Polynomials by their coefficients -/

/-- Horner evaluation of a coefficient list: `polyEval [c₀, c₁, …] m = c₀ + m (c₁ + m (…))`. -/
def polyEval : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: cs, m => c + m * polyEval cs m

theorem polyEval_range_map (f : ℕ → ℕ) (k m : ℕ) :
    polyEval ((List.range k).map f) m = ∑ i ∈ Finset.range k, f i * m ^ i := by
  induction k generalizing f with
  | zero => simp [polyEval]
  | succ k ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, polyEval, ih, Finset.sum_range_succ',
      Finset.mul_sum]
    simp only [Function.comp_def, pow_zero, mul_one, pow_succ]
    rw [add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    ring

end Data

/-- The coefficient list of a polynomial over `ℕ`, least significant first and padded to
`natDegree + 1` entries: the form Horner evaluation consumes (`Data.polyEval`). Mathlib's
`Polynomial.coeffList` is the big-endian list without the padding. -/
noncomputable def hornerCoeffs (p : Polynomial ℕ) : List ℕ :=
  (List.range (p.natDegree + 1)).map p.coeff

theorem Data.polyEval_hornerCoeffs (p : Polynomial ℕ) (m : ℕ) :
    Data.polyEval (hornerCoeffs p) m = p.eval m := by
  rw [hornerCoeffs, Data.polyEval_range_map, Polynomial.eval_eq_sum_range]

namespace Prog

open Data

/-! ## The increment program -/

/-- Body of the first phase of `incProg`, on the state `cons rest acc`: at the end or at a
`false` bit, stop with `(true :: acc, rest)`; at a `true` bit, move a `false` onto `acc`. -/
def incBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.cons (.cons (.cons .nil .nil) (.var 1)) .nil))
      (.elim 0 (.cons .nil (.cons (.cons (.cons .nil .nil) (.var 3)) (.var 1)))
        (.cons (.cons .nil .nil) (.cons (.var 3) (.cons .nil (.var 5))))))

/-- `incProg` on the bits of `n` computes the bits of `n + 1`. -/
def incProg : Prog := .let_ (.cons (.var 0) .nil) (.let_ (.loop incBody) revOntoProg)

theorem incBody_wellScoped : incBody.WellScoped 1 := by simp [incBody, WellScoped]

theorem incProg_wellScoped : incProg.WellScoped 1 := by
  simp [incProg, WellScoped, incBody, revOntoProg, revOntoBody]

theorem incBody_nil (acc : BitStr) :
    ∃ t ≤ (encode acc : Data).size + 20,
      Eval [Data.cons (encode ([] : BitStr)) (encode acc)] incBody
        (Data.cons Data.nil (Data.cons (encode (true :: acc)) (encode ([] : BitStr)))) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode ([] : BitStr)) (b := encode acc) (by simp)
    (Eval.elim_nil (i := 0) (by simp [encode_bitStr_nil])
      (Eval.cons (Eval.nil _) (Eval.cons (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
        (Eval.var_of_get (i := 1) (v := encode acc) (by simp))) (Eval.nil _))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, Data.size_ofNat, encode_bool, Data.ofBool, encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)

theorem incBody_false (r acc : BitStr) :
    ∃ t ≤ (encode r : Data).size + (encode acc : Data).size + 20,
      Eval [Data.cons (encode (false :: r)) (encode acc)] incBody
        (Data.cons Data.nil (Data.cons (encode (true :: acc)) (encode r))) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode (false :: r)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.nil) (b := encode r) (by simp [encode_bitStr_cons, ofBool])
      (Eval.elim_nil (i := 0) (by simp)
        (Eval.cons (Eval.nil _) (Eval.cons (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
          (Eval.var_of_get (i := 3) (v := encode acc) (by simp)))
          (Eval.var_of_get (i := 1) (v := encode r) (by simp))))))⟩
  omega

theorem incBody_true (r acc : BitStr) :
    ∃ t ≤ (encode r : Data).size + (encode acc : Data).size + 20,
      Eval [Data.cons (encode (true :: r)) (encode acc)] incBody
        (Data.cons (Data.cons Data.nil Data.nil) (Data.cons (encode r) (encode (false :: acc)))) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode (true :: r)) (b := encode acc) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.cons Data.nil Data.nil) (b := encode r)
      (by simp [encode_bitStr_cons, ofBool])
      (Eval.elim_cons (i := 0) (a := Data.nil) (b := Data.nil) (by simp)
        (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
          (Eval.cons (Eval.var_of_get (i := 3) (v := encode r) (by simp))
            (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 5) (v := encode acc) (by simp)))))))⟩
  omega

/-- The first phase of the increment, on `(rest, acc)`. -/
theorem incLoop_runs (l acc : BitStr) (env : Env) (S : ℕ)
    (hS : (encode l : Data).size + (encode acc : Data).size + 3 * l.length ≤ S) :
    ∃ t ≤ (l.length + 1) * (S + 21),
      Eval (Data.cons (encode l) (encode acc) :: env) (.loop incBody)
        (Data.cons (encode (incAcc l acc).1) (encode (incAcc l acc).2)) t := by
  induction l generalizing acc with
  | nil =>
    obtain ⟨t, ht, hrun⟩ := incBody_nil acc
    have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun incBody_wellScoped env)
    refine ⟨t + 1, ?_, by simpa [incAcc] using hstop⟩
    simp only [List.length_nil, encode_bitStr_nil, Data.size_nil] at hS ⊢
    omega
  | cons b l ih =>
    cases b
    · obtain ⟨t, ht, hrun⟩ := incBody_false l acc
      have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun incBody_wellScoped env)
      refine ⟨t + 1, ?_, by simpa [incAcc] using hstop⟩
      have : S + 21 ≤ (l.length + 1 + 1) * (S + 21) := Nat.le_mul_of_pos_left _ (by omega)
      simp only [encode_bitStr_cons, Data.size_cons, List.length_cons] at hS ⊢
      omega
    · obtain ⟨t, ht, hrun⟩ := incBody_true l acc
      have hS' : (encode l : Data).size + (encode (false :: acc) : Data).size + 3 * l.length ≤ S := by
        simp only [encode_bitStr_cons, Data.size_cons, List.length_cons, ofBool, Data.size_nil]
          at hS ⊢
        omega
      obtain ⟨t', ht', hrun'⟩ := ih (false :: acc) hS'
      refine ⟨t + t' + 1, ?_, ?_⟩
      · have h2 : (l.length + 1 + 1) * (S + 21) = (l.length + 1) * (S + 21) + (S + 21) :=
          Nat.succ_mul _ _
        simp only [encode_bitStr_cons, Data.size_cons, List.length_cons] at hS ⊢
        omega
      · have := Eval.loop_step (Eval.append_of_wellScoped hrun incBody_wellScoped env) hrun'
        simpa [incAcc] using this

/-- `incProg` computes the successor of a binary numeral. -/
theorem incProg_runs (l : BitStr) :
    ∃ t ≤ (l.length + 2) * (8 * (encode l : Data).size + 8 * l.length + 60),
      incProg.Runs (encode l) (encode (inc l)) t := by
  have hsz : (encode l : Data).size ≤ 4 * l.length + 1 := esize_bitStr_le l
  obtain ⟨t₁, ht₁, h₁⟩ := incLoop_runs l [] [encode l] ((encode l : Data).size + 3 * l.length + 1)
    (by simp only [encode_bitStr_nil, Data.size_nil]; omega)
  -- phase 2
  set a := (incAcc l []).1 with ha
  set r := (incAcc l []).2 with hr
  have hlen : a.length + r.length ≤ l.length + 1 := by
    have := incAcc_length l []; simp only [List.length_nil] at this; omega
  have hspec : a.reverse ++ r = inc l := by
    have := incAcc_spec l []; simpa using this
  obtain ⟨t₂, ht₂, h₂⟩ := revOntoProg_runs (a.map Data.ofBool) (r.map Data.ofBool)
    [Data.cons (encode l) .nil, encode l] (4 * (l.length + 1) + 2)
    (by
      rw [← encode_bitStr_eq_list, ← encode_bitStr_eq_list]
      have := esize_bitStr_le a
      have := esize_bitStr_le r
      simp only [esize] at *
      omega)
  have hpre := Eval.cons (Eval.var_of_get (env := [encode l]) (i := 0) (v := encode l) (by simp))
    (Eval.nil [encode l])
  have h₁' : Eval [Data.cons (encode l) .nil, encode l] (.loop incBody)
      (Data.cons (encode a) (encode r)) t₁ := by
    have : Data.cons (encode l) (encode ([] : BitStr)) = Data.cons (encode l) .nil := by
      simp [encode_bitStr_nil]
    rw [this] at h₁
    exact h₁
  have h₂' : Eval [Data.cons (encode a) (encode r), Data.cons (encode l) .nil, encode l]
      revOntoProg (encode (inc l)) t₂ := by
    rw [← hspec]
    simp only [encode_bitStr_eq_list, List.map_append, List.map_reverse] at h₂ ⊢
    exact h₂
  refine ⟨_, ?_, Eval.let_ hpre (Eval.let_ h₁' h₂')⟩
  · have hA : t₁ ≤ (l.length + 1) * ((encode l : Data).size + 3 * l.length + 22) := ht₁
    have hB : t₂ ≤ (l.length + 2) * (4 * l.length + 18) := by
      refine ht₂.trans ?_
      simp only [List.length_map]
      exact Nat.mul_le_mul (by omega) (by omega)
    have h3 : (l.length + 1) * ((encode l : Data).size + 3 * l.length + 22) ≤
        (l.length + 2) * ((encode l : Data).size + 3 * l.length + 22) :=
      Nat.mul_le_mul_right _ (by omega)
    have h4 : (l.length + 2) * ((encode l : Data).size + 3 * l.length + 22) +
        (l.length + 2) * (4 * l.length + 18) + (encode l : Data).size + 5 ≤
        (l.length + 2) * (8 * (encode l : Data).size + 8 * l.length + 60) := by
      nlinarith
    ((try simp only [Data.size_cons, Data.size_nil, Data.size_ofNat, encode_bool, Data.ofBool, encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)

/-- The successor on canonical numerals, as a run on `encode n`. -/
theorem incProg_runs_nat (n : ℕ) :
    ∃ t ≤ (Nat.size n + 2) * (8 * esize n + 8 * Nat.size n + 60),
      incProg.Runs (encode n) (encode (n + 1)) t := by
  obtain ⟨t, ht, h⟩ := incProg_runs n.bits
  refine ⟨t, ?_, ?_⟩
  · rw [← Nat.size_eq_bits_len]; exact ht
  · show incProg.Runs (encode n.bits) (encode (n + 1).bits) t
    rw [← inc_bits]; exact h

/-! ## Binary to unary -/

/-- Body of `toUnaryProg`, on the state `cons rest acc` (`rest` the remaining bits, most
significant first; `acc` a unary numeral): double `acc` and add the next bit. -/
def toUnaryBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.var 1))
      (.let_ (.let_ (.cons (.var 3) (.var 3)) revOntoProg)
        (.elim 1 (.cons (.cons .nil .nil) (.cons (.var 2) (.var 0)))
          (.cons (.cons .nil .nil) (.cons (.var 4) (.cons .nil (.var 2)))))))

/-- `toUnaryProg` on `encode n` computes `ofNat n`. -/
def toUnaryProg : Prog :=
  .let_ (callVar 0 revProg) (.let_ (.cons (.var 0) .nil) (.loop toUnaryBody))

theorem toUnaryBody_wellScoped : toUnaryBody.WellScoped 1 := by
  simp [toUnaryBody, WellScoped, revOntoProg, revOntoBody]

theorem toUnaryProg_wellScoped : toUnaryProg.WellScoped 1 := by
  simp [toUnaryProg, WellScoped, callVar, revProg, revOntoProg, revOntoBody, toUnaryBody]

theorem toUnaryBody_nil (k : ℕ) :
    ∃ t ≤ 2 * k + 20, Eval [Data.cons (encode ([] : BitStr)) (ofNat k)] toUnaryBody
      (Data.cons Data.nil (ofNat k)) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode ([] : BitStr)) (b := ofNat k) (by simp)
    (Eval.elim_nil (i := 0) (by simp [encode_bitStr_nil])
      (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := ofNat k) (by simp))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, Data.size_ofNat, encode_bool, Data.ofBool, encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)

/-- The doubling of a unary numeral by `revOntoProg`. -/
theorem double_runs (k : ℕ) (env : Env) :
    ∃ t ≤ (k + 1) * (4 * k + 14),
      Eval (Data.cons (ofNat k) (ofNat k) :: env) revOntoProg (ofNat (2 * k)) t := by
  obtain ⟨t, ht, h⟩ := revOntoProg_runs (List.replicate k Data.nil) (List.replicate k Data.nil) env
    (4 * k + 2) (by simp only [← ofNat_eq_list_replicate, Data.size_ofNat]; omega)
  refine ⟨t, ?_, ?_⟩
  · simpa [List.length_replicate] using ht
  · simp only [← ofNat_eq_list_replicate] at h
    rw [List.reverse_replicate, List.replicate_append_replicate, ← ofNat_eq_list_replicate] at h
    rw [show 2 * k = k + k by ring]
    exact h

theorem toUnaryBody_step (b : Bool) (r : BitStr) (k : ℕ) :
    ∃ t ≤ (k + 1) * (4 * k + 14) + (encode r : Data).size + 8 * k + 64,
      Eval [Data.cons (encode (b :: r)) (ofNat k)] toUnaryBody
        (Data.cons (Data.cons Data.nil Data.nil) (Data.cons (encode r) (ofNat (2 * k + b.toNat)))) t := by
  obtain ⟨t₀, ht₀, hd⟩ := double_runs k
    [ofBool b, encode r, encode (b :: r), ofNat k, Data.cons (encode (b :: r)) (ofNat k)]
  have hpair : Eval [ofBool b, encode r, encode (b :: r), ofNat k, Data.cons (encode (b :: r)) (ofNat k)]
      (.cons (.var 3) (.var 3)) (Data.cons (ofNat k) (ofNat k)) ((ofNat k).size + 1 + ((ofNat k).size + 1) + 1) :=
    Eval.cons (Eval.var_of_get (i := 3) (v := ofNat k) (by simp))
      (Eval.var_of_get (i := 3) (v := ofNat k) (by simp))
  have hdbl := Eval.let_ hpair hd
  cases b
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode (false :: r)) (b := ofNat k) (by simp)
      (Eval.elim_cons (i := 0) (a := ofBool false) (b := encode r) (by simp [encode_bitStr_cons])
        (Eval.let_ hdbl (Eval.elim_nil (i := 1) (by simp [ofBool])
          (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
            (Eval.cons (Eval.var_of_get (i := 2) (v := encode r) (by simp))
              (Eval.var_of_get (i := 0) (v := ofNat (2 * k)) (by simp)))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, Data.size_ofNat, encode_bool, Data.ofBool, encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)
  · refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := encode (true :: r)) (b := ofNat k) (by simp)
      (Eval.elim_cons (i := 0) (a := ofBool true) (b := encode r) (by simp [encode_bitStr_cons])
        (Eval.let_ hdbl (Eval.elim_cons (i := 1) (a := Data.nil) (b := Data.nil) (by simp [ofBool])
          (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
            (Eval.cons (Eval.var_of_get (i := 4) (v := encode r) (by simp))
              (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 2) (v := ofNat (2 * k)) (by simp))))))))⟩
    ((try simp only [Data.size_cons, Data.size_nil, Data.size_ofNat, encode_bool, Data.ofBool, encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)

/-- The unary fold over the bits, most significant first: from `(rest, ofNat k)` to
`ofNat (msbFold rest k)`, in time `(|rest| + 1) · B` for `B` a bound depending on the final
value `N = msbFold rest k`. -/
theorem toUnaryLoop_runs (l : List Bool) (k : ℕ) (env : Env) (N : ℕ) (hN : msbFold l k = N)
    (S : ℕ) (hS : (encode l : Data).size ≤ S) :
    ∃ t ≤ (l.length + 1) * ((N + 1) * (4 * N + 14) + S + 8 * N + 65),
      Eval (Data.cons (encode l) (ofNat k) :: env) (.loop toUnaryBody) (ofNat N) t := by
  induction l generalizing k with
  | nil =>
    simp only [msbFold] at hN; subst hN
    obtain ⟨t, ht, hrun⟩ := toUnaryBody_nil k
    have hstop := Eval.loop_stop (Eval.append_of_wellScoped hrun toUnaryBody_wellScoped env)
    refine ⟨t + 1, ?_, hstop⟩
    simp only [List.length_nil, Nat.zero_add, Nat.one_mul]
    nlinarith
  | cons b l ih =>
    simp only [msbFold] at hN
    have hk : k ≤ N := hN ▸ (msbFold_le l (2 * k + b.toNat)).trans' (by omega)
    obtain ⟨t, ht, hrun⟩ := toUnaryBody_step b l k
    have hS' : (encode l : Data).size ≤ S := by
      simp only [encode_bitStr_cons, Data.size_cons] at hS; omega
    obtain ⟨t', ht', hrun'⟩ := ih (2 * k + b.toNat) hN hS'
    refine ⟨t + t' + 1, ?_, ?_⟩
    · have hB : (k + 1) * (4 * k + 14) ≤ (N + 1) * (4 * N + 14) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h2 : (l.length + 1 + 1) * ((N + 1) * (4 * N + 14) + S + 8 * N + 65) =
          (l.length + 1) * ((N + 1) * (4 * N + 14) + S + 8 * N + 65) +
            ((N + 1) * (4 * N + 14) + S + 8 * N + 65) := Nat.succ_mul _ _
      simp only [List.length_cons]
      omega
    · exact Eval.loop_step (Eval.append_of_wellScoped hrun toUnaryBody_wellScoped env) hrun'

/-- `toUnaryProg` converts a binary numeral to unary. -/
theorem toUnaryProg_runs (n : ℕ) :
    ∃ t ≤ (Nat.size n + 2) * ((n + 1) * (4 * n + 14) + 7 * esize n + 8 * n + 90),
      toUnaryProg.Runs (encode n) (ofNat n) t := by
  have hL : n.bits.length = Nat.size n := Nat.size_eq_bits_len n
  have hesz : (encode n.bits : Data).size = esize n := rfl
  have hrev : (encode n.bits.reverse : Data).size = esize n := by
    rw [size_encode_reverse]; exact hesz
  -- reversal
  obtain ⟨t₁, ht₁, h₁⟩ := revProg_runs (n.bits.map Data.ofBool)
  have h₁'' : revProg.Runs (encode n.bits) (encode n.bits.reverse) t₁ := by
    rw [encode_bitStr_eq_list, encode_bitStr_eq_list, List.map_reverse]
    exact h₁
  have h₁' : Eval [encode n] (callVar 0 revProg) (encode n.bits.reverse)
      ((encode n : Data).size + 1 + t₁ + 1) :=
    callVar_eval (env := [encode n]) (i := 0) revProg_wellScoped (v := encode n) (by simp) h₁''
  -- the fold
  obtain ⟨t₂, ht₂, h₂⟩ := toUnaryLoop_runs n.bits.reverse 0 [encode n.bits.reverse, encode n] n
    (by rw [msbFold_reverse, bitsVal_bits]; simp) (esize n) (le_of_eq hrev)
  have hpre := Eval.cons (Eval.var_of_get (env := [encode n.bits.reverse, encode n]) (i := 0)
    (v := encode n.bits.reverse) (by simp)) (Eval.nil [encode n.bits.reverse, encode n])
  have h₂' : Eval [Data.cons (encode n.bits.reverse) .nil, encode n.bits.reverse, encode n]
      (.loop toUnaryBody) (ofNat n) t₂ := by
    simpa [ofNat] using h₂
  refine ⟨_, ?_, Eval.let_ h₁' (Eval.let_ hpre h₂')⟩
  have hlen : n.bits.reverse.length = Nat.size n := by rw [List.length_reverse, hL]
  rw [hlen] at ht₂
  have hA : t₁ ≤ (Nat.size n + 2) * (esize n + 13) := by
    refine ht₁.trans ?_
    simp only [List.length_map, hL]
    rw [← encode_bitStr_eq_list, hesz]
  have key : (Nat.size n + 2) * (esize n + 13) +
      (Nat.size n + 1) * ((n + 1) * (4 * n + 14) + esize n + 8 * n + 65) + 2 * esize n + 10 ≤
      (Nat.size n + 2) * ((n + 1) * (4 * n + 14) + 7 * esize n + 8 * n + 90) := by
    nlinarith
  have hesz' : (encode n : Data).size = esize n := rfl
  rw [hrev, hesz']
  omega

/-! ## Multiplication of unary numerals -/

/-- Body of the multiplication loop, on the state `cons bRest acc`, with the first factor `a`
one variable further out: at the end stop with `acc`, otherwise add `a` to `acc`. -/
def mulBody : Prog :=
  .elim 0 .nil
    (.elim 0 (.cons .nil (.var 1))
      (.let_ (.let_ (.cons (.var 5) (.var 3)) addProg)
        (.cons (.cons .nil .nil) (.cons (.var 2) (.var 0)))))

/-- `mulProg` on `cons (ofNat a) (ofNat b)` computes `ofNat (a * b)`. -/
def mulProg : Prog := .elim 0 .nil (.let_ (.cons (.var 1) .nil) (.loop mulBody))

theorem mulProg_wellScoped : mulProg.WellScoped 1 := by
  simp [mulProg, WellScoped, mulBody, addProg, lenBody]

theorem mulBody_nil (a acc : ℕ) (rest : Env) :
    ∃ t ≤ 2 * acc + 20,
      Eval (Data.cons (ofNat 0) (ofNat acc) :: ofNat a :: rest) mulBody
        (Data.cons Data.nil (ofNat acc)) t := by
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := ofNat 0) (b := ofNat acc) (by simp)
    (Eval.elim_nil (i := 0) (by simp [ofNat])
      (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 1) (v := ofNat acc) (by simp))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, Data.size_ofNat, encode_bool, Data.ofBool, encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)

theorem mulBody_step (a b' acc : ℕ) (rest : Env) :
    ∃ t ≤ (a + 1) * (4 * a + 2 * acc + 15) + 4 * a + 4 * acc + 2 * b' + 40,
      Eval (Data.cons (ofNat (b' + 1)) (ofNat acc) :: ofNat a :: rest) mulBody
        (Data.cons (Data.cons Data.nil Data.nil) (Data.cons (ofNat b') (ofNat (a + acc)))) t := by
  obtain ⟨t₀, ht₀, hadd⟩ := addProg_runs a acc
    (Data.nil :: ofNat b' :: ofNat (b' + 1) :: ofNat acc ::
      Data.cons (ofNat (b' + 1)) (ofNat acc) :: ofNat a :: rest)
  have hpair := Eval.cons
    (Eval.var_of_get (env := Data.nil :: ofNat b' :: ofNat (b' + 1) :: ofNat acc ::
      Data.cons (ofNat (b' + 1)) (ofNat acc) :: ofNat a :: rest) (i := 5) (v := ofNat a) (by simp))
    (Eval.var_of_get (env := Data.nil :: ofNat b' :: ofNat (b' + 1) :: ofNat acc ::
      Data.cons (ofNat (b' + 1)) (ofNat acc) :: ofNat a :: rest) (i := 3) (v := ofNat acc) (by simp))
  have hsum := Eval.let_ hpair hadd
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := ofNat (b' + 1)) (b := ofNat acc) (by simp)
    (Eval.elim_cons (i := 0) (a := Data.nil) (b := ofNat b') (by simp [ofNat])
      (Eval.let_ (by simpa using hsum)
        (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
          (Eval.cons (Eval.var_of_get (i := 2) (v := ofNat b') (by simp))
            (Eval.var_of_get (i := 0) (v := ofNat (a + acc)) (by simp))))))⟩
  ((try simp only [Data.size_cons, Data.size_nil, Data.size_ofNat, encode_bool, Data.ofBool, encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)

/-- The multiplication loop: from `(ofNat b, ofNat acc)` with `a` one variable out, to
`ofNat (acc + a b)`. -/
theorem mulLoop_runs (a b acc : ℕ) (rest : Env) (P : ℕ) (hP : acc + a * b ≤ P) :
    ∃ t ≤ (b + 1) * ((a + 1) * (4 * a + 2 * P + 15) + 4 * a + 4 * P + 2 * b + 41),
      Eval (Data.cons (ofNat b) (ofNat acc) :: ofNat a :: rest) (.loop mulBody)
        (ofNat (acc + a * b)) t := by
  induction b generalizing acc with
  | zero =>
    obtain ⟨t, ht, hrun⟩ := mulBody_nil a acc rest
    refine ⟨t + 1, ?_, by simpa using Eval.loop_stop hrun⟩
    simp only [Nat.mul_zero, Nat.add_zero] at hP
    nlinarith
  | succ b ih =>
    obtain ⟨t, ht, hrun⟩ := mulBody_step a b acc rest
    have hP' : a + acc + a * b ≤ P := by rw [Nat.mul_succ] at hP; omega
    obtain ⟨t', ht', hrun'⟩ := ih (a + acc) hP'
    refine ⟨t + t' + 1, ?_, ?_⟩
    · have hacc : acc ≤ P := by nlinarith
      have h2 : (b + 1 + 1) * ((a + 1) * (4 * a + 2 * P + 15) + 4 * a + 4 * P + 2 * (b + 1) + 41) =
          (b + 1) * ((a + 1) * (4 * a + 2 * P + 15) + 4 * a + 4 * P + 2 * (b + 1) + 41) +
            ((a + 1) * (4 * a + 2 * P + 15) + 4 * a + 4 * P + 2 * (b + 1) + 41) := Nat.succ_mul _ _
      have h3 : (b + 1) * ((a + 1) * (4 * a + 2 * P + 15) + 4 * a + 4 * P + 2 * b + 41) ≤
          (b + 1) * ((a + 1) * (4 * a + 2 * P + 15) + 4 * a + 4 * P + 2 * (b + 1) + 41) :=
        Nat.mul_le_mul_left _ (by omega)
      have h4 : (a + 1) * (4 * a + 2 * acc + 15) ≤ (a + 1) * (4 * a + 2 * P + 15) :=
        Nat.mul_le_mul_left _ (by omega)
      omega
    · have := Eval.loop_step hrun hrun'
      rw [Nat.mul_succ]
      rw [show acc + (a * b + a) = a + acc + a * b by ring]
      exact this

/-- `mulProg` multiplies unary numerals. -/
theorem mulProg_runs (a b : ℕ) :
    ∃ t ≤ (b + 1) * ((a + 1) * (4 * a + 2 * (a * b) + 15) + 4 * a + 4 * (a * b) + 2 * b + 41) +
        2 * b + 10,
      mulProg.Runs (Data.cons (ofNat a) (ofNat b)) (ofNat (a * b)) t := by
  obtain ⟨t, ht, hrun⟩ := mulLoop_runs a b 0 [ofNat b, Data.cons (ofNat a) (ofNat b)] (a * b)
    (by omega)
  have hpre := Eval.cons (Eval.var_of_get (env := [ofNat a, ofNat b, Data.cons (ofNat a) (ofNat b)])
    (i := 1) (v := ofNat b) (by simp)) (Eval.nil [ofNat a, ofNat b, Data.cons (ofNat a) (ofNat b)])
  have hrun' : Eval (Data.cons (ofNat b) Data.nil :: [ofNat a, ofNat b, Data.cons (ofNat a) (ofNat b)])
      (.loop mulBody) (ofNat (a * b)) t := by simpa [ofNat] using hrun
  refine ⟨_, ?_, Eval.elim_cons (i := 0) (a := ofNat a) (b := ofNat b) (by simp)
    (Eval.let_ hpre hrun')⟩
  ((try simp only [Data.size_cons, Data.size_nil, Data.size_ofNat, encode_bool, Data.ofBool, encode_bitStr_nil, Bool.toNat_false, Bool.toNat_true]) <;> omega)

/-! ## Polynomials, by Horner's rule -/

/-- Horner evaluation of the coefficient list `cs` on a unary input `m`:
`polyProg (c :: cs)` computes `c + m · polyProg cs`. -/
def polyProg : List ℕ → Prog
  | [] => .nil
  | c :: cs =>
    .let_ (polyProg cs)
      (.let_ (.let_ (.cons (.var 1) (.var 0)) mulProg)
        (.let_ (.cons (.const (ofNat c)) (.var 0)) addProg))

theorem polyProg_wellScoped : ∀ cs : List ℕ, (polyProg cs).WellScoped 1
  | [] => trivial
  | c :: cs =>
    ⟨polyProg_wellScoped cs,
      ⟨⟨⟨by simp [WellScoped], by simp [WellScoped]⟩, mulProg_wellScoped.mono (by omega) _⟩,
        ⟨⟨trivial, by simp [WellScoped]⟩, addProg_wellScoped.mono (by omega) _⟩⟩⟩

/-- `polyProg cs` evaluates the polynomial, within a cost polynomial in the argument. -/
theorem polyProg_runs (cs : List ℕ) :
    ∃ Q : Polynomial ℕ, ∀ (m : ℕ) (env : Env),
      ∃ t ≤ Q.eval m, Eval (ofNat m :: env) (polyProg cs) (ofNat (polyEval cs m)) t := by
  induction cs with
  | nil => exact ⟨C 1, fun m env => ⟨1, by simp, Eval.nil _⟩⟩
  | cons c cs ih =>
    obtain ⟨Q, hQ⟩ := ih
    refine ⟨Q + (Q + 1) * ((X + 1) * (4 * X + 2 * X * Q + 15) + 4 * X + 4 * X * Q + 2 * Q + 41) +
      (C c + 1) * (4 * C c + 2 * X * Q + 15) + 4 * X * Q + 4 * X + 4 * Q + C (4 * c) + 40,
      fun m env => ?_⟩
    obtain ⟨t₁, ht₁, h₁⟩ := hQ m env
    set p := polyEval cs m with hp
    have hpQ : p ≤ Q.eval m := by
      have := h₁.size_le
      simp only [Data.size_ofNat] at this
      omega
    obtain ⟨t₂, ht₂, h₂⟩ := mulProg_runs m p
    obtain ⟨t₃, ht₃, h₃⟩ := addProg_runs c (m * p) [ofNat (m * p), ofNat p, ofNat m]
    -- the pair `(m, p)` and the product
    have hpair : Eval [ofNat p, ofNat m] (.cons (.var 1) (.var 0)) (Data.cons (ofNat m) (ofNat p))
        ((ofNat m).size + 1 + ((ofNat p).size + 1) + 1) :=
      Eval.cons (Eval.var_of_get (i := 1) (v := ofNat m) (by simp))
        (Eval.var_of_get (i := 0) (v := ofNat p) (by simp))
    have hmul := Eval.let_ hpair (Eval.append_of_wellScoped h₂ mulProg_wellScoped [ofNat p, ofNat m])
    -- the pair `(c, m p)` and the sum
    have hpair' : Eval [ofNat (m * p), ofNat p, ofNat m] (.cons (.const (ofNat c)) (.var 0))
        (Data.cons (ofNat c) (ofNat (m * p))) ((ofNat c).size + ((ofNat (m * p)).size + 1) + 1) :=
      Eval.cons (Eval.const _ _) (Eval.var_of_get (i := 0) (v := ofNat (m * p)) (by simp))
    have hadd := Eval.let_ hpair' h₃
    have hbody : Eval [ofNat p, ofNat m] (.let_ (.let_ (.cons (.var 1) (.var 0)) mulProg)
        (.let_ (.cons (.const (ofNat c)) (.var 0)) addProg)) (ofNat (c + m * p)) _ :=
      Eval.let_ hmul hadd
    have hbody' := Eval.append_of_wellScoped hbody
      (by simp [WellScoped, mulProg, mulBody, addProg, lenBody]) env
    refine ⟨_, ?_, Eval.let_ h₁ (by simpa [polyEval, hp] using hbody')⟩
    simp only [eval_add, eval_mul, eval_X, eval_C, eval_one, eval_ofNat]
    have hprod : m * p ≤ m * Q.eval m := Nat.mul_le_mul_left _ hpQ
    have hmulle : (p + 1) * ((m + 1) * (4 * m + 2 * (m * p) + 15) + 4 * m + 4 * (m * p) + 2 * p + 41) ≤
        (Q.eval m + 1) * ((m + 1) * (4 * m + 2 * (m * Q.eval m) + 15) + 4 * m + 4 * (m * Q.eval m) +
          2 * Q.eval m + 41) :=
      Nat.mul_le_mul (by omega) (by nlinarith)
    have haddle : (c + 1) * (4 * c + 2 * (m * p) + 15) ≤ (c + 1) * (4 * c + 2 * (m * Q.eval m) + 15) :=
      Nat.mul_le_mul_left _ (by omega)
    simp only [Data.size_ofNat] at *
    nlinarith

end Prog

/-! ## Evaluating a fixed polynomial, primitively recursively

The answer-length budget of the tabulation is `bound.eval (n + λ)` for the fixed polynomial
`bound` of `MIPRE.GapCompression`, so `MIPRE.Halting.tab_computable` needs a polynomial's
evaluation to be primitive recursive in its argument. It goes through this file's own
`Data.polyEval` and `hornerCoeffs` rather than Mathlib's `Polynomial` API: the coefficient
list is fixed data, and Horner's rule on a fixed list is a fixed composition of `+` and `*`.
-/

theorem primrec_polyEval : ∀ L : List ℕ, Primrec (Data.polyEval L)
  | [] => (Primrec.const 0).of_eq fun _ => rfl
  | c :: cs =>
      (Primrec.nat_add.comp (Primrec.const c)
        (Primrec.nat_mul.comp Primrec.id (primrec_polyEval cs))).of_eq fun _ => rfl

theorem primrec_poly_eval (p : Polynomial ℕ) : Primrec fun m : ℕ => p.eval m :=
  (primrec_polyEval (hornerCoeffs p)).of_eq fun m => Data.polyEval_hornerCoeffs p m

end MIPRE.Cost

end


