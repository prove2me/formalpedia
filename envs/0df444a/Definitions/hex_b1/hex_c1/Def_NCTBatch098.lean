-- Prove2me | Definitions.hex_b1.hex_c1.Def_NCTBatch098
-- name    : NCTBatch098
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:22:23.933926+00:00
-- url     : https://prove2.me/theorems/b1c198bf-9a80-546b-9a8c-09b005a6e6bd
-- title:
--   Stage programs and prefix counts
-- statement:
--   The sampler and checking programs consist of finitely many stages. Counting extensions of a fixed prefix gives the probability of the branch selected by each stage.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Halting/Paper/Count.lean
--   Companion modules in the same revision include MIPRE.Foundations.Halting.Paper.Stages.

import Definitions.hex_0b.hex_39.Def_NCTSof11
import Definitions.hex_9b.hex_64.Def_NCTBatch078
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_74.hex_8f.Def_NCTSof16
import Definitions.hex_d5.hex_51.Def_NCTSof14
import Definitions.hex_b9.hex_2c.Def_NCTSof15

/- MIPRE.Foundations.Halting.Paper.Stages -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/









section

/-!
# Stages of the class verifier's programs

The sampler and the decider of the class verifier of the polynomial-time halting reduction
(`Halting/Paper/ClassVerifier.lean`) are chains of stages: polynomial-time functions
(`PolyTimeFun`, run by their `code`), calls of the universal machine on a program and an input
the previous stage produced, and one binary-to-unary conversion of the sampler's dimension.
The universal calls and the conversion are not `PolyTimeFun`s — the first is polynomial in the
simulated program's own time, the second in the number it converts — so the chain is assembled
at the level of programs and `Eval`, with forward run lemmas: each stage is a closed program,
`seq p q` runs `p` then `q` on its output, and the cost of the chain is the sum of the stages'
costs plus the sizes of the intermediate values.

* `runUK univ` on `encode ((c, v), s)` runs `univ` on `(c, v)` and returns `encode (s, r)`,
  keeping the state `s`; `runU univ` returns `r` alone.
* `unaryStage` on `encode (s, n)` returns `encode (s, unary n)` (`toUnaryProg`).
* The polynomial-time pieces: `expBits` (`u ↦ 2 ^ |u|`), `addConstU K` (`u ↦ unary (K + |u|)`),
  `unaryMul D` (`u ↦ unary (D · |u|)`), `lenBin` (the length of a string, in binary).
-/

namespace MIPRE.Cost

open Polynomial

namespace Prog

/-! ## Sequencing, and the universal calls -/

/-- Run `p`, then the closed program `q` on its output. -/
def seq (p q : Prog) : Prog := .let_ p (callVar 0 q)

theorem seq_wellScoped {p q : Prog} (hp : p.WellScoped 1) (hq : q.WellScoped 1) :
    (seq p q).WellScoped 1 :=
  ⟨hp, callVar_wellScoped (by decide) hq⟩

theorem seq_runs {p q : Prog} (hq : q.WellScoped 1) {x y r : Data} {t₁ t₂ : ℕ}
    (hp : p.Runs x y t₁) (hq' : q.Runs y r t₂) :
    (seq p q).Runs x r (t₁ + (y.size + 1 + t₂ + 1) + 1) :=
  Eval.let_ hp (callVar_eval (env := [y, x]) (i := 0) hq (v := y) (by simp) hq')

/-- Run the universal program on the pair in the input's first component, keeping the second:
`encode ((c, v), s) ↦ encode (s, r)` where `c` on `v` returns `r`. -/
def runUK (univ : Prog) : Prog :=
  .elim 0 .nil (.let_ (callVar 0 univ) (.cons (.var 2) (.var 0)))

theorem runUK_wellScoped {univ : Prog} (hU : univ.WellScoped 1) : (runUK univ).WellScoped 1 :=
  ⟨Nat.zero_lt_one, trivial, ⟨Nat.zero_lt_succ _, hU.mono (by omega) _⟩,
    show (2 : ℕ) < 1 + 2 + 1 by omega, show (0 : ℕ) < 1 + 2 + 1 by omega⟩

theorem runUK_runs {univ : Prog} (hU : univ.WellScoped 1) {A B r : Data} {t : ℕ}
    (h : univ.Runs A r t) :
    ∃ t' ≤ A.size + B.size + r.size + t + 8, (runUK univ).Runs (.cons A B) (.cons B r) t' := by
  refine ⟨_, ?_, Eval.elim_cons (env := [Data.cons A B]) (i := 0) (n := .nil) (by simp)
    (Eval.let_ (callVar_eval (env := [A, B, .cons A B]) (i := 0) hU (v := A) (by simp) h)
      (Eval.cons (Eval.var_of_get (env := [r, A, B, .cons A B]) (i := 2) (v := B) (by simp))
        (Eval.var_of_get (env := [r, A, B, .cons A B]) (i := 0) (v := r) (by simp))))⟩
  omega

/-- Convert the second component from binary to unary: `encode (s, n) ↦ encode (s, unary n)`. -/
def unaryStage : Prog := .elim 0 .nil (.cons (.var 0) (callVar 1 toUnaryProg))

theorem unaryStage_wellScoped : unaryStage.WellScoped 1 :=
  ⟨Nat.zero_lt_one, trivial, Nat.zero_lt_succ _, show (1 : ℕ) < 1 + 2 by omega,
    toUnaryProg_wellScoped.mono (by omega) _⟩

theorem unaryStage_runs (S : Data) (n : ℕ) :
    ∃ t ≤ S.size + esize n +
        (Nat.size n + 2) * ((n + 1) * (4 * n + 14) + 7 * esize n + 8 * n + 90) + 5,
      unaryStage.Runs (.cons S (encode n)) (.cons S (Data.ofNat n)) t := by
  obtain ⟨t, ht, h⟩ := toUnaryProg_runs n
  refine ⟨_, ?_, Eval.elim_cons (env := [Data.cons S (encode n)]) (i := 0) (n := .nil) (by simp)
    (Eval.cons (Eval.var_of_get (env := [S, encode n, .cons S (encode n)]) (i := 0) (v := S)
        (by simp))
      (callVar_eval (env := [S, encode n, .cons S (encode n)]) (i := 1)
        toUnaryProg_wellScoped (v := encode n) (by simp) h))⟩
  have : (encode n : Data).size = esize n := rfl
  omega

end Prog

/-! ## Polynomial-time pieces -/

namespace PolyTimeFun

/-- `u ↦ 2 ^ |u|` on unary numerals, by `expBitsProg`. -/
noncomputable def expBits : PolyTimeFun Unary ℕ where
  toFun u := 2 ^ u.length
  code := Prog.expBitsProg
  closed := Prog.expBitsProg_wellScoped
  timeBound := (X + 2) * (C 4 * X + 20)
  computes u := by
    obtain ⟨n, rfl⟩ : ∃ n, u = unary n := ⟨u.length, (unary_length u).symm⟩
    obtain ⟨t, ht, h⟩ := Prog.expBitsProg_runs n
    simp only [length_unary]
    refine ⟨t, ?_, ?_⟩
    · have e : esize (unary n) = 2 * n + 1 := by
        show (encode (unary n) : Data).size = _
        rw [encode_unary, Data.size_ofNat]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        Polynomial.eval_ofNat, e]
      nlinarith
    · show Prog.expBitsProg.Runs (encode (unary n)) _ t
      rw [encode_unary]
      exact h

@[simp] theorem expBits_apply (u : Unary) : expBits u = 2 ^ u.length := rfl

/-- `u ↦ unary (K + |u|)`, by `addConstProg`. -/
noncomputable def addConstU (K : ℕ) : PolyTimeFun Unary Unary where
  toFun u := unary (K + u.length)
  code := Prog.addConstProg K
  closed := Prog.addConstProg_wellScoped K
  timeBound := C ((K + 1) * (4 * K + 15) + 2 * K + 5) + C (K + 2) * X
  computes u := by
    obtain ⟨n, rfl⟩ : ∃ n, u = unary n := ⟨u.length, (unary_length u).symm⟩
    obtain ⟨t, ht, h⟩ := Prog.addConstProg_runs K n
    simp only [length_unary]
    refine ⟨t, ?_, ?_⟩
    · have e : esize (unary n) = 2 * n + 1 := by
        show (encode (unary n) : Data).size = _
        rw [encode_unary, Data.size_ofNat]
      simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C,
        e]
      nlinarith
    · show (Prog.addConstProg K).Runs (encode (unary n)) (encode (unary (K + n))) t
      rw [encode_unary, encode_unary]
      exact h

@[simp] theorem addConstU_apply (K : ℕ) (u : Unary) : addConstU K u = unary (K + u.length) :=
  rfl

/-- `u ↦ unary (D · |u|)`: `D` copies of `u`, appended. -/
noncomputable def unaryMul : ℕ → PolyTimeFun Unary Unary
  | 0 => const []
  | D + 1 => append.comp (pair (id Unary) (unaryMul D))

theorem unaryMul_apply (D : ℕ) (u : Unary) : unaryMul D u = unary (D * u.length) := by
  obtain ⟨n, rfl⟩ : ∃ n, u = unary n := ⟨u.length, (unary_length u).symm⟩
  rw [length_unary]
  induction D with
  | zero => simp [unaryMul, unary]
  | succ D ih =>
    show (id Unary (unary n) ++ unaryMul D (unary n)) = _
    rw [ih, id_apply, Nat.succ_mul, Nat.add_comm]
    simp only [unary, List.replicate_add]

/-- The length of a string, in binary. -/
noncomputable def lenBin {α : Type*} [SizedEncoding α] : PolyTimeFun (List α) ℕ :=
  unaryToBin.comp length

@[simp] theorem lenBin_apply {α : Type*} [SizedEncoding α] (l : List α) :
    lenBin l = l.length := by
  show (length l).length = _
  rw [length_apply, length_unary]

end PolyTimeFun

end MIPRE.Cost

end

/- MIPRE.Foundations.Halting.Paper.Count -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Counting seeds by their prefix

The class verifier of the polynomial-time halting reduction reads only the first `d` bits of
its seed of length `d + e`, so the number of seeds whose prefix satisfies a predicate is the
number of prefixes that do, times `2 ^ e` (`length_filter_take`). Together with
`length_filter_bitStrsOfLen` this turns the verifier's seed count into the numerator of the
compressed sampler's distribution `CL.clDist`.
-/

namespace MIPRE.Cost.Data

theorem bitStrsOfLen_succ (k : ℕ) :
    bitStrsOfLen (k + 1) = (bitStrsOfLen k).flatMap fun l => [false :: l, true :: l] := rfl

/-- Filtering the strings obtained by prepending a bit to each string of a list. -/
theorem length_filter_flatMap_bits (L : List BitStr) (p : BitStr → Bool) :
    ((L.flatMap fun l => [false :: l, true :: l]).filter p).length =
      (L.filter fun l => p (false :: l)).length + (L.filter fun l => p (true :: l)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.flatMap_cons, List.filter_append, List.length_append, ih]
    have h : ([false :: a, true :: a].filter p).length =
        (if p (false :: a) then 1 else 0) + (if p (true :: a) then 1 else 0) := by
      simp only [List.filter, List.length_nil]
      cases p (false :: a) <;> cases p (true :: a) <;> simp
    rw [h]
    simp only [List.filter_cons]
    cases p (false :: a) <;> cases p (true :: a) <;> simp <;> omega

/-- **Counting by prefix**: the strings of length `d + e` whose first `d` bits satisfy `Q`
number the strings of length `d` satisfying `Q`, times `2 ^ e`. -/
theorem length_filter_take (Q : BitStr → Bool) (d e : ℕ) :
    ((bitStrsOfLen (d + e)).filter fun r => Q (r.take d)).length =
      ((bitStrsOfLen d).filter Q).length * 2 ^ e := by
  induction d generalizing Q with
  | zero =>
    simp only [Nat.zero_add, List.take_zero, bitStrsOfLen]
    cases hq : Q [] <;> simp [hq, length_bitStrsOfLen]
  | succ d ih =>
    rw [show d + 1 + e = d + e + 1 by omega, bitStrsOfLen_succ, bitStrsOfLen_succ,
      length_filter_flatMap_bits, length_filter_flatMap_bits]
    simp only [List.take_succ_cons]
    rw [ih (fun s => Q (false :: s)), ih (fun s => Q (true :: s)), Nat.add_mul]

end MIPRE.Cost.Data

end


