-- Prove2me | Definitions.hex_eb.hex_d3.Def_NCTSof19
-- name    : NCTSof19
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:23:46.25518+00:00
-- url     : https://prove2.me/theorems/ebd3e310-f69a-5e7d-88d3-8390dcaaa705
-- title:
--   The compressor and its size estimates
-- statement:
--   The compression procedure reduces a verifier to the next scale. A sufficiently large starting parameter absorbs the overhead of the description, and the resulting estimates give the required cost bound.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Halting/CompressorCost.lean
--   Companion modules in the same revision include MIPRE.Foundations.Halting.Compressor, MIPRE.Foundations.Halting.LambdaBound, MIPRE.Foundations.Halting.Absorb.

import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Definitions.hex_22.hex_b3.Def_NCTSof18
import Definitions.hex_06.hex_4e.Def_NCTSof17
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.Halting.Compressor -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# The compressor's decider: the program

Obligation O4 of blueprint `rem:compression-abstract`, the program half. The compressor of the
halting reduction takes a succinct description `(c, n)` of a string `x` and returns a string
denoting the compressed verifier of *the verifier of `x` frozen at index `2n + 1`*: its
parameter is `λ(n)`, and its decider — the datum a string carries — is the program `haltProg`
below with `(c, n, λ(n))` hardcoded. This module is that program and its acceptance
agreement, `CompressorSpec.accepts_compr`; the accounting is separate.

The decider is the paper's machine `𝓕` (`recursive.tex`, `fig:halt_f`) with the recursion
removed: the paper's `𝓕` hardcodes its own description and compresses the verifier it is the
decider of, while here the string to compress is *read* from the description `c` by bit
queries — the reading is what the compressibility criterion's succinct descriptions make
possible — and the verifier compressed is the string's own, frozen. The paper's Step 2, running
`𝓜` for `n` steps, is the criterion's business and does not appear.

The program `prepProg G U` does everything but the last step, and always halts on a succinct
description:

1. `readProg U.univ`: read `x` from `c` by bit queries `0, 1, 2, …` through the universal
   machine, stopping at the out-of-range marker of `bitQueryAnswer`;
2. `parseProg`, then the two projections and `normBinProg`: the parameter `encode (descLam x)`
   and the decider datum `descDecD x`;
3. `G.samplerProg.code`: the encoded sampler program `sampData G x`;
4. `wrapBuildProg U.univ`: the encoded wrapped decider `decProgData G U x`, which is
   `encode (Vof G U x).decider.prog`;
5. `freezeBuildProg` twice at index `2n + 1`: the encoded programs of the frozen verifier;
6. `G.compress.code` on `((frozen sampler, frozen decider), λ(n))`: the encoded compressed
   decider.

Then `haltProg G U` runs it through the universal machine on the decider's own input, and
returns what the universal machine does. Forward runs of each stage compose to a forward run
of `haltProg`; the inversion (`haltProg_runs_inv`) is three `cases` and determinism, the
preparation being a single closed program with an unconditional run, and gives the acceptance
agreement `haltProg_accepts_iff`.

Every stage carries an explicit cost, in the sizes of what it is handed, so that the accounting
can be done from these lemmas alone.
-/

namespace MIPRE

open Cost

namespace Cost.Prog

open Data

/-! ## Reading a string from its succinct description

`readProg univ` on `encode c`: loop over `i = 0, 1, 2, …`, running `univ` on
`cons (encode c) (encode i)`, until the answer is the out-of-range marker `ofNat 2`; the bits
answered are accumulated in reverse and reversed at the end. On a succinct description of `x`
the answers are `bitQueryAnswer x i`, so the result is `encode x`.

The loop state is `cons cD (cons iD acc)`: the description, the index in binary, and the bits
read so far, most recent first. -/

/-- The body of the reading loop. After taking the state apart (`cD` at `2`, `iD` at `0`,
`acc` at `1`), it runs `univ` on `cons cD iD`. The answer `nil` is the bit `false`,
`cons nil nil` the bit `true`, and anything else — the marker `ofNat 2 = cons nil (cons nil nil)`
— stops the loop with the accumulator. On a bit, the index is incremented with `incProg` and the
bit pushed onto the accumulator. -/
def readTail : Prog :=
  .elim 0
    -- answer `nil`: the bit `false`
    (.let_ (callVar 2 incProg)
      (.cons (.cons .nil .nil) (.cons (.var 5) (.cons (.var 0) (.cons .nil (.var 4))))))
    (.elim 1
      -- answer `cons a nil`: the bit `true`
      (.let_ (callVar 4 incProg)
        (.cons (.cons .nil .nil)
          (.cons (.var 7) (.cons (.var 0) (.cons (.cons .nil .nil) (.var 6))))))
      -- anything else: the marker, stop with the accumulator
      (.cons .nil (.var 7)))

def readBody (univ : Prog) : Prog :=
  .elim 0 .nil (.elim 1 .nil
    (.let_ (.cons (.var 2) (.var 0))
      (.let_ (callVar 0 univ) readTail)))

/-- `readProg univ` on `encode c`: the loop from the state `cons (encode c) (cons nil nil)`
— index `0`, nothing read — followed by the reversal of the accumulator. -/
def readProg (univ : Prog) : Prog :=
  .let_ (.cons (.var 0) (.cons .nil .nil)) (.let_ (.loop (readBody univ)) revProg)

theorem readBody_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (readBody univ).WellScoped 1 := by
  refine ⟨by decide, trivial, by decide, trivial, ⟨by simp [WellScoped], by simp [WellScoped]⟩, ?_⟩
  refine ⟨callVar_wellScoped (by decide) hU, ?_⟩
  refine ⟨by decide, ⟨callVar_wellScoped (by decide) incProg_wellScoped, by simp [WellScoped]⟩, ?_⟩
  refine ⟨by decide, ⟨callVar_wellScoped (by decide) incProg_wellScoped, by simp [WellScoped]⟩,
    by simp [WellScoped]⟩

theorem readProg_wellScoped {univ : Prog} (hU : univ.WellScoped 1) :
    (readProg univ).WellScoped 1 :=
  ⟨⟨Nat.zero_lt_one, trivial, trivial⟩,
    ⟨⟨by decide, (readBody_wellScoped hU).mono (by omega) _⟩, revProg_wellScoped.mono (by omega) _⟩⟩

section Read

variable {univ : Prog} (cD : Data)

/-- The state of the reading loop after `i` bits of `x` have been read. -/
def readState (x : BitStr) (i : ℕ) : Data :=
  .cons cD (.cons (encode i) (encode (x.take i).reverse))

/-- The environment after the body has taken the state apart and queried the description. -/
def readEnv (iD acc ans : Data) : Env :=
  [ans, .cons cD iD, iD, acc, cD, .cons iD acc, .cons cD (.cons iD acc)]

theorem readBody_pre (hU : univ.WellScoped 1) {iD acc ans : Data} {t : ℕ}
    (h : univ.Runs (.cons cD iD) ans t) {r : Data} {t' : ℕ}
    (hc : Eval (readEnv cD iD acc ans) readTail r t') :
    Eval [.cons cD (.cons iD acc)] (readBody univ) r
      (t' + t + 2 * cD.size + 2 * iD.size + 10) := by
  have e := Eval.elim_cons (env := [Data.cons cD (.cons iD acc)]) (i := 0) (n := .nil)
    (a := cD) (b := .cons iD acc) (by simp)
    (Eval.elim_cons (i := 1) (n := .nil) (a := iD) (b := acc) (by simp)
      (Eval.let_ (Eval.cons (Eval.var_of_get (i := 2) (v := cD) (by simp))
          (Eval.var_of_get (i := 0) (v := iD) (by simp)))
        (Eval.let_ (callVar_eval hU (i := 0) (v := .cons cD iD) (by simp) h) hc)))
  refine e.cast_cost ?_
  simp only [Data.size_cons]
  omega

/-- The body on a bit answer: continue with the next index and the bit pushed. -/
theorem readBody_bit (hU : univ.WellScoped 1) {iD acc : Data} {i : ℕ} (hi : iD = encode i) (b : Bool) {t : ℕ}
    (h : univ.Runs (.cons cD iD) (encode b) t) :
    ∃ t' ≤ t + 3 * cD.size + 4 * iD.size + acc.size +
        2 * ((Nat.size i + 2) * (8 * esize i + 8 * Nat.size i + 60)) + 30,
      Eval [.cons cD (.cons iD acc)] (readBody univ)
        (.cons (.cons .nil .nil) (.cons cD (.cons (encode (i + 1)) (.cons (encode b) acc)))) t' := by
  obtain ⟨ti, hti, hinc⟩ := incProg_runs_nat i
  subst hi
  cases b with
  | false =>
    refine ⟨_, ?_, readBody_pre cD hU h (Eval.elim_nil (i := 0) (by simp [readEnv])
      (Eval.let_ (callVar_eval incProg_wellScoped (i := 2) (v := encode i) (by simp [readEnv]) hinc)
        (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
          (Eval.cons (Eval.var_of_get (i := 5) (v := cD) (by simp [readEnv]))
            (Eval.cons (Eval.var_of_get (i := 0) (v := encode (i + 1)) (by simp))
              (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 4) (v := acc) (by simp [readEnv]))))))))⟩
    have hei : esize i = (encode i : Data).size := rfl
    have : (encode (i + 1) : Data).size ≤ ti := hinc.size_le
    omega
  | true =>
    refine ⟨_, ?_, readBody_pre cD hU h (Eval.elim_cons (i := 0) (a := .nil) (b := .nil)
        (by simp [readEnv])
      (Eval.elim_nil (i := 1) (by simp [readEnv])
        (Eval.let_ (callVar_eval incProg_wellScoped (i := 4) (v := encode i) (by simp [readEnv]) hinc)
          (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
            (Eval.cons (Eval.var_of_get (i := 7) (v := cD) (by simp [readEnv]))
              (Eval.cons (Eval.var_of_get (i := 0) (v := encode (i + 1)) (by simp))
                (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
                  (Eval.var_of_get (i := 6) (v := acc) (by simp [readEnv])))))))))⟩
    have hei : esize i = (encode i : Data).size := rfl
    have : (encode (i + 1) : Data).size ≤ ti := hinc.size_le
    omega

/-- The body on the marker: stop with the accumulator. -/
theorem readBody_stop (hU : univ.WellScoped 1) {iD acc : Data} {t : ℕ} (h : univ.Runs (.cons cD iD) (Data.ofNat 2) t) :
    Eval [.cons cD (.cons iD acc)] (readBody univ) (.cons .nil acc)
      (t + 2 * cD.size + 2 * iD.size + acc.size + 15) :=
  (readBody_pre cD hU h (Eval.elim_cons (i := 0) (a := .nil) (b := Data.ofNat 1)
      (by simp [readEnv, Data.ofNat])
    (Eval.elim_cons (i := 1) (a := .nil) (b := .nil) (by simp [readEnv, Data.ofNat])
      (Eval.cons (Eval.nil _) (Eval.var_of_get (i := 7) (v := acc) (by simp [readEnv])))))).cast_cost
    (by omega)

end Read

/-- The cost of one iteration of the reading loop on a succinct description at parameter `n`
of a string of length at most `L`, with the description of size `s`: the universal machine's
overhead on a bit query, plus the bookkeeping. -/
noncomputable def readIter (U : UniversalMachine) (s n L : ℕ) : ℕ :=
  U.bound.eval (s + (4 * Nat.size L + 1) + (n + 1) * (Nat.size L + 1) ^ 2) +
    3 * s + 4 * (4 * Nat.size L + 1) + (4 * L + 1) +
    2 * ((Nat.size L + 2) * (8 * (4 * Nat.size L + 1) + 8 * Nat.size L + 60)) + 30

/-- **The reading loop reads the string.** On a succinct description `(c, n)` of `x`, from the
initial state, the loop of `readBody U.univ` stops with `encode x.reverse`. -/
theorem readLoop_runs (U : UniversalMachine) {c : Prog} {n : ℕ} {x : BitStr}
    (hsd : IsSuccinctDesc c n x) (env : Env) :
    ∃ t ≤ (x.length + 1) * (readIter U (esize c) n x.length + 1),
      Eval (readState (encode c) x 0 :: env) (.loop (readBody U.univ)) (encode x.reverse) t := by
  -- the bit queries, through the universal machine, within the iteration budget
  have hquery : ∀ i, i ≤ x.length → ∃ t ≤ U.bound.eval (esize c + (4 * Nat.size x.length + 1) +
      (n + 1) * (Nat.size x.length + 1) ^ 2),
      U.univ.Runs (.cons (encode c) (encode i)) (bitQueryAnswer x i) t := by
    intro i hi
    obtain ⟨t, ht, hrun⟩ := hsd.2.2 i
    obtain ⟨t', ht', hrun'⟩ := U.time_le c _ _ t hrun
    refine ⟨t', ht'.trans (polynomial_eval_mono U.bound ?_), hrun'⟩
    have h1 : (encode i : Data).size ≤ 4 * Nat.size i + 1 := esize_nat_le i
    have h2 : Nat.size i ≤ Nat.size x.length := Nat.size_le_size hi
    have h3 : (n + 1) * (Nat.size i + 1) ^ 2 ≤ (n + 1) * (Nat.size x.length + 1) ^ 2 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
    omega
  have hacc : ∀ i, (encode (x.take i).reverse : Data).size ≤ 4 * x.length + 1 := fun i =>
    (esize_bitStr_le _).trans (by simp only [List.length_reverse, List.length_take]; omega)
  suffices key : ∀ s, (∃ i, i ≤ x.length ∧ s = readState (encode c) x i) →
      ∃ r t, t ≤ (x.length - Data.natOf s.right.left + 1) * (readIter U (esize c) n x.length + 1) ∧
        r = encode x.reverse ∧ Eval (s :: env) (.loop (readBody U.univ)) r t by
    obtain ⟨r, t, ht, rfl, hrun⟩ := key (readState (encode c) x 0) ⟨0, by omega, rfl⟩
    refine ⟨t, ?_, hrun⟩
    simpa [readState, Data.right, Data.left] using ht
  refine Eval.loop_of_invariant (readBody_wellScoped U.closed) env
    (fun s => ∃ i, i ≤ x.length ∧ s = readState (encode c) x i)
    (fun s => x.length - Data.natOf s.right.left)
    (fun r => r = encode x.reverse) (readIter U (esize c) n x.length) ?_
  rintro s ⟨i, hi, rfl⟩
  obtain ⟨t, ht, hrun⟩ := hquery i hi
  have hiD : (encode i : Data).size ≤ 4 * Nat.size x.length + 1 :=
    (esize_nat_le i).trans (by have := Nat.size_le_size hi; omega)
  rcases Nat.lt_or_ge i x.length with hlt | hge
  · -- a bit: continue
    right
    have hans : bitQueryAnswer x i = encode (x.get ⟨i, hlt⟩) := by simp [bitQueryAnswer, hlt]
    rw [hans] at hrun
    obtain ⟨t', ht', hrun'⟩ := readBody_bit (encode c) U.closed (acc := encode (x.take i).reverse)
      rfl (x.get ⟨i, hlt⟩) hrun
    have hst : (encode (x.take (i + 1)).reverse : Data) =
        .cons (encode (x.get ⟨i, hlt⟩)) (encode (x.take i).reverse) := by
      rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.reverse_append,
        List.reverse_singleton, List.singleton_append, encode_bitStr_cons]
      rfl
    refine ⟨.nil, .nil, readState (encode c) x (i + 1), t', ?_, ?_, ⟨i + 1, hlt, rfl⟩, ?_⟩
    · refine ht'.trans ?_
      unfold readIter
      have h1 : esize i ≤ 4 * Nat.size i + 1 := esize_nat_le i
      have h2 : Nat.size i ≤ Nat.size x.length := Nat.size_le_size hi
      have h3 : (Nat.size i + 2) * (8 * esize i + 8 * Nat.size i + 60) ≤
          (Nat.size x.length + 2) * (8 * (4 * Nat.size x.length + 1) + 8 * Nat.size x.length + 60) :=
        Nat.mul_le_mul (by omega) (by omega)
      have h4 := hacc i
      have h5 : (encode c : Data).size = esize c := rfl
      omega
    · unfold readState; rw [hst]; exact hrun'
    · simp only [readState, Data.right, Data.left, Data.natOf_encode]
      omega
  · -- the marker: stop
    left
    have hans : bitQueryAnswer x i = Data.ofNat 2 := by simp [bitQueryAnswer, not_lt.2 hge]
    rw [hans] at hrun
    refine ⟨_, _, ?_, readBody_stop (encode c) U.closed hrun, ?_⟩
    · unfold readIter
      have h4 := hacc i
      have h5 : (encode c : Data).size = esize c := rfl
      have h6 : 0 ≤ (Nat.size x.length + 2) *
        (8 * (4 * Nat.size x.length + 1) + 8 * Nat.size x.length + 60) := Nat.zero_le _
      omega
    · have : i = x.length := le_antisymm hi hge
      subst this
      simp

/-- **`readProg` reads the string.** On a succinct description `(c, n)` of `x`, `readProg U.univ`
on `encode c` computes `encode x`. -/
theorem readProg_runs (U : UniversalMachine) {c : Prog} {n : ℕ} {x : BitStr}
    (hsd : IsSuccinctDesc c n x) :
    ∃ t ≤ (x.length + 1) * (readIter U (esize c) n x.length + 1) +
        (x.length + 2) * (4 * x.length + 14) + esize c + 7,
      (readProg U.univ).Runs (encode c) (encode x) t := by
  obtain ⟨t₁, ht₁, h₁⟩ := readLoop_runs U hsd [encode c]
  obtain ⟨t₂, ht₂, h₂⟩ := revProg_runs (x.reverse.map Data.ofBool)
  have hpre : Eval [encode c] (.cons (.var 0) (.cons .nil .nil))
      (readState (encode c) x 0) (esize c + 5) := by
    have := Eval.cons (Eval.var_of_get (env := [encode c]) (i := 0) (v := encode c) (by simp))
      (Eval.cons (Eval.nil [encode c]) (Eval.nil [encode c]))
    exact this.cast_cost (by simp [esize])
  have h₂' : Eval (encode x.reverse :: readState (encode c) x 0 :: [encode c]) revProg
      (encode x) t₂ := by
    have := Eval.append_of_wellScoped h₂ revProg_wellScoped [readState (encode c) x 0, encode c]
    rw [encode_bitStr_eq_list, encode_bitStr_eq_list]
    simpa [List.map_reverse] using this
  refine ⟨_, ?_, Eval.let_ hpre (Eval.let_ h₁ h₂')⟩
  have hlen : (x.reverse.map Data.ofBool).length = x.length := by simp
  have hsz : (Data.list (x.reverse.map Data.ofBool)).size ≤ 4 * x.length + 1 := by
    rw [← encode_bitStr_eq_list]
    exact (esize_bitStr_le _).trans (by simp)
  have hB : t₂ ≤ (x.length + 2) * (4 * x.length + 14) := by
    refine ht₂.trans ?_
    rw [hlen]
    exact Nat.mul_le_mul_left _ (by omega)
  omega

/-! ## Building descriptions of programs

The compressor's decider has to assemble the *descriptions* of the wrapped decider and of the
two frozen programs: `Prog.ProgD.dWrapCore` and `dFreeze` below, at the level of data, with the
sampler program and the string's decider as holes. The programs that build them are the same
trees with `cons`/`const` in place of the constructors — `pK`, `pC`, `pL`, `pE` mirror
`ProgD.dK`, `dC`, `dL`, `dE` — and their cost is the size of what they build plus one per hole
read. -/

namespace ProgD

/-- The description of the frozen program `freezeProg k p`, at the level of data. -/
def dFreeze (kD p : Data) : Data := dL (dE 0 dNil (dC (dK kD) (dV 1))) p

theorem dFreeze_eq (k : ℕ) (p : Prog) :
    dFreeze (encode k) (encode p) = encode (Prog.freezeProg k p) := rfl

/-! The sizes of the constructors' descriptions. -/

theorem size_dV (i : ℕ) : (dV i).size = 2 * i + 3 := by simp [dV]; omega
theorem size_dNil : dNil.size = 5 := by simp [dNil]
theorem size_dK (d : Data) : (dK d).size = d.size + 14 := by simp [dK]; omega
theorem size_dC (a b : Data) : (dC a b).size = a.size + b.size + 7 := by simp [dC]; omega
theorem size_dL (a b : Data) : (dL a b).size = a.size + b.size + 11 := by simp [dL]; omega
theorem size_dE (i : ℕ) (a b : Data) : (dE i a b).size = a.size + b.size + 2 * i + 11 := by
  simp [dE]; omega

theorem size_dFreeze (kD p : Data) : (dFreeze kD p).size = p.size + kD.size + 53 := by
  simp only [dFreeze, size_dL, size_dE, size_dC, size_dK, size_dV, size_dNil]
  omega

/-- The size of the wrapper's description: the two holes, the universal machine twice, and a
fixed number of nodes. -/
def wrapNodes : ℕ :=
  2 * (encode Prog.lenProg : Data).size + 2 * (encode Prog.eqBitsProg : Data).size +
    (encode Prog.toUnaryProg : Data).size + (encode CL.Sampler.Query.dimension : Data).size + 475

theorem size_dWrapCore (univD sampD decD : Data) :
    (dWrapCore univD sampD decD).size = sampD.size + decD.size + 2 * univD.size + wrapNodes := by
  unfold dWrapCore dWrapHead dWrapCheck dWrapTail
  simp only [size_dE, size_dL, size_dC, size_dK, size_dV, size_dNil]
  unfold wrapNodes
  omega

end ProgD

open ProgD

/-- `cons (const 6) e`: builds `dK`. -/
def pK (e : Prog) : Prog := .cons (.const (.ofNat 6)) e
/-- Builds `dC`. -/
def pC (h t : Prog) : Prog := .cons (.const (.ofNat 2)) (.cons h t)
/-- Builds `dL`. -/
def pL (e b : Prog) : Prog := .cons (.const (.ofNat 4)) (.cons e b)
/-- Builds `dE i`. -/
def pE (i : ℕ) (n c : Prog) : Prog :=
  .cons (.const (.ofNat 3)) (.cons (.const (.ofNat i)) (.cons n c))

section Build

variable {env : Env}

theorem pK_eval {e : Prog} {v : Data} {s : ℕ} (h : Eval env e v s) :
    Eval env (pK e) (dK v) (s + 14) :=
  (Eval.cons (Eval.const _ _) h).cast_cost (by simp [Data.size_ofNat]; omega)

theorem pC_eval {h t : Prog} {a b : Data} {s u : ℕ} (h₁ : Eval env h a s) (h₂ : Eval env t b u) :
    Eval env (pC h t) (dC a b) (s + u + 7) :=
  (Eval.cons (Eval.const _ _) (Eval.cons h₁ h₂)).cast_cost (by simp [Data.size_ofNat]; omega)

theorem pL_eval {e b : Prog} {a c : Data} {s u : ℕ} (h₁ : Eval env e a s) (h₂ : Eval env b c u) :
    Eval env (pL e b) (dL a c) (s + u + 11) :=
  (Eval.cons (Eval.const _ _) (Eval.cons h₁ h₂)).cast_cost (by simp [Data.size_ofNat]; omega)

theorem pE_eval (i : ℕ) {n c : Prog} {a b : Data} {s u : ℕ} (h₁ : Eval env n a s)
    (h₂ : Eval env c b u) : Eval env (pE i n c) (dE i a b) (s + u + 2 * i + 11) :=
  (Eval.cons (Eval.const _ _) (Eval.cons (Eval.const _ _) (Eval.cons h₁ h₂))).cast_cost
    (by simp [Data.size_ofNat]; omega)

end Build

theorem pK_wellScoped {n : ℕ} {e : Prog} (h : e.WellScoped n) : (pK e).WellScoped n := ⟨trivial, h⟩
theorem pC_wellScoped {n : ℕ} {h t : Prog} (h₁ : h.WellScoped n) (h₂ : t.WellScoped n) :
    (pC h t).WellScoped n := ⟨trivial, h₁, h₂⟩
theorem pL_wellScoped {n : ℕ} {e b : Prog} (h₁ : e.WellScoped n) (h₂ : b.WellScoped n) :
    (pL e b).WellScoped n := ⟨trivial, h₁, h₂⟩
theorem pE_wellScoped {n i : ℕ} {e b : Prog} (h₁ : e.WellScoped n) (h₂ : b.WellScoped n) :
    (pE i e b).WellScoped n := ⟨trivial, trivial, h₁, h₂⟩

/-- One length check of the wrapper, as a builder with the continuation as a hole. -/
def pCheck (i j : ℕ) (c : Prog) : Prog :=
  pL (.const (dL (dV i) (encode Prog.lenProg)))
    (pL (.const (dC (dV 0) (dV (j + 1))))
      (pL (.const (dL (dV 0) (encode Prog.eqBitsProg))) (pE 0 (.const dNil) c)))

theorem pCheck_eval {env : Env} (i j : ℕ) {c : Prog} {v : Data} {s : ℕ} (h : Eval env c v s) :
    Eval env (pCheck i j c) (dWrapCheck i j v)
      (s + (dL (dV i) (encode Prog.lenProg)).size + (dC (dV 0) (dV (j + 1))).size +
        (dL (dV 0) (encode Prog.eqBitsProg)).size + dNil.size + 44) :=
  (pL_eval (Eval.const _ (dL (dV i) (encode Prog.lenProg)))
    (pL_eval (Eval.const _ (dC (dV 0) (dV (j + 1))))
      (pL_eval (Eval.const _ (dL (dV 0) (encode Prog.eqBitsProg)))
        (pE_eval 0 (Eval.const _ dNil) h)))).cast_cost (by omega)

theorem pCheck_wellScoped {n i j : ℕ} {c : Prog} (h : c.WellScoped n) :
    (pCheck i j c).WellScoped n :=
  pL_wellScoped trivial (pL_wellScoped trivial (pL_wellScoped trivial
    (pE_wellScoped trivial h)))

/-- **The wrapper's description, built.** On `cons sampD decD`, the description
`dWrapCore univD sampD decD` of the wrapped decider. -/
def wrapBuildProg (univD : Data) : Prog :=
  .elim 0 .nil
    (pE 0 (.const dNil)
      (pL (pC (pK (.var 0)) (.const (dC (dV 0) (dK (encode CL.Sampler.Query.dimension)))))
        (pL (.const (dL (dV 0) univD))
          (pL (.const (dL (dV 0) (encode Prog.toUnaryProg)))
            (pE 4 (.const dNil) (pE 1 (.const dNil)
              (pCheck 2 4 (pCheck 5 9
                (pL (pC (pK (.var 1)) (.const (dV 19))) (.const (dL (dV 0) univD)))))))))))

theorem wrapBuildProg_wellScoped (univD : Data) : (wrapBuildProg univD).WellScoped 1 :=
  ⟨Nat.zero_lt_one, trivial, pE_wellScoped trivial (pL_wellScoped
    (pC_wellScoped (pK_wellScoped (by simp [WellScoped])) trivial)
    (pL_wellScoped trivial (pL_wellScoped trivial (pE_wellScoped trivial (pE_wellScoped trivial
      (pCheck_wellScoped (pCheck_wellScoped (pL_wellScoped
        (pC_wellScoped (pK_wellScoped (by simp [WellScoped])) trivial) trivial))))))))⟩

/-- The builder builds the wrapper's description, at a cost linear in the sizes involved. -/
theorem wrapBuildProg_runs (univD sampD decD : Data) :
    ∃ t ≤ sampD.size + decD.size + 2 * univD.size + wrapNodes + 3,
      (wrapBuildProg univD).Runs (.cons sampD decD) (dWrapCore univD sampD decD) t := by
  have run := Eval.elim_cons (env := [Data.cons sampD decD]) (i := 0) (n := .nil)
    (a := sampD) (b := decD) (by simp)
    (pE_eval 0 (Eval.const _ dNil)
      (pL_eval (pC_eval (pK_eval (Eval.var_of_get (i := 0) (v := sampD) (by simp)))
          (Eval.const _ (dC (dV 0) (dK (encode CL.Sampler.Query.dimension)))))
        (pL_eval (Eval.const _ (dL (dV 0) univD))
          (pL_eval (Eval.const _ (dL (dV 0) (encode Prog.toUnaryProg)))
            (pE_eval 4 (Eval.const _ dNil) (pE_eval 1 (Eval.const _ dNil)
              (pCheck_eval 2 4 (pCheck_eval 5 9
                (pL_eval (pC_eval (pK_eval (Eval.var_of_get (i := 1) (v := decD) (by simp)))
                  (Eval.const _ (dV 19))) (Eval.const _ (dL (dV 0) univD)))))))))))
  refine ⟨_, ?_, run⟩
  simp only [size_dL, size_dC, size_dK, size_dV, size_dNil]
  unfold wrapNodes
  omega

/-- **The frozen program's description, built.** On `cons kD p`, the description
`dFreeze kD p`. -/
def freezeBuildProg : Prog :=
  .elim 0 .nil (pL (pE 0 (.const dNil) (pC (pK (.var 0)) (.const (dV 1)))) (.var 1))

theorem freezeBuildProg_wellScoped : freezeBuildProg.WellScoped 1 :=
  ⟨Nat.zero_lt_one, trivial, pL_wellScoped (pE_wellScoped trivial
    (pC_wellScoped (pK_wellScoped (by simp [WellScoped])) trivial)) (by simp [WellScoped])⟩

theorem freezeBuildProg_runs (kD p : Data) :
    ∃ t ≤ p.size + kD.size + 56, freezeBuildProg.Runs (.cons kD p) (dFreeze kD p) t := by
  have run := Eval.elim_cons (env := [Data.cons kD p]) (i := 0) (n := .nil) (a := kD) (b := p)
    (by simp)
    (pL_eval (pE_eval 0 (Eval.const _ dNil)
      (pC_eval (pK_eval (Eval.var_of_get (i := 0) (v := kD) (by simp))) (Eval.const _ (dV 1))))
      (Eval.var_of_get (i := 1) (v := p) (by simp)))
  refine ⟨_, ?_, run⟩
  simp only [size_dV, size_dNil]
  omega

/-! ## Small pieces -/

/-- The left projection on any datum (`nil` on `nil`). -/
theorem fstProg_runs' (d : Data) : ∃ t ≤ d.left.size + 2, fstProg.Runs d d.left t := by
  cases d with
  | nil => exact ⟨2, by simp [Data.left], Eval.elim_nil (i := 0) (by simp) (Eval.nil _)⟩
  | cons a b => exact ⟨_, le_rfl, fstProg_runs a b⟩

/-- The right projection on any datum (`nil` on `nil`). -/
theorem sndProg_runs' (d : Data) : ∃ t ≤ d.right.size + 2, sndProg.Runs d d.right t := by
  cases d with
  | nil => exact ⟨2, by simp [Data.right], Eval.elim_nil (i := 0) (by simp) (Eval.nil _)⟩
  | cons a b => exact ⟨_, le_rfl, sndProg_runs a b⟩

/-- A pair of two variables, then a closed program on it. -/
def call2 (i j : ℕ) (q : Prog) : Prog := .let_ (.cons (.var i) (.var j)) q

theorem call2_wellScoped {n i j : ℕ} (hi : i < n) (hj : j < n) {q : Prog} (hq : q.WellScoped 1) :
    (call2 i j q).WellScoped n :=
  ⟨⟨hi, hj⟩, hq.mono (by omega) _⟩

theorem call2_eval {env : Env} {i j : ℕ} {q : Prog} (hq : q.WellScoped 1) {a b r : Data}
    {t : ℕ} (ha : env.get i = a) (hb : env.get j = b) (h : Eval [.cons a b] q r t) :
    Eval env (call2 i j q) r (a.size + b.size + t + 4) :=
  (Eval.let_ (Eval.cons (Eval.var_of_get ha) (Eval.var_of_get hb))
    (Eval.append_of_wellScoped h hq env)).cast_cost (by omega)

end Cost.Prog

namespace Halting

open Cost Cost.Prog Cost.Prog.ProgD

variable (G : GapCompression) (U : UniversalMachine)

/-! ## The preparation: from `(c, n, λ)` to the compressed decider's description -/

/-- Everything the compressor's decider does before running the compressed decider: on
`encode (c, n, λ)`, the description of `Compress` applied to the verifier of the string `c`
describes, frozen at `2n + 1`, and to `λ`. The stages are those of the module docstring; the
comments give the environment after each. -/
def prepProg : Prog :=
  .elim 0 .nil (.elim 1 .nil                      -- [nD, lamD, cD, cons nD lamD, input]
    (.let_ (callVar 2 (readProg U.univ))          -- [xD, nD, lamD, cD, …]
      (.let_ (callVar 0 parseProg)                -- [pD, xD, nD, lamD, cD, …]
        (.let_ (callVar 0 sndProg)                -- [decD, pD, xD, nD, lamD, cD, …]
          (.let_ (callVar 1 fstProg)              -- [lamDx, decD, pD, xD, nD, lamD, cD, …]
            (.let_ (callVar 0 normBinProg)        -- [nlam, lamDx, decD, pD, xD, nD, lamD, cD, …]
              (.let_ (callVar 0 G.samplerProg.code)
                                                  -- [sampD, nlam, lamDx, decD, pD, xD, nD, lamD, cD, …]
                (.let_ (call2 0 3 (wrapBuildProg (encode U.univ)))
                                                  -- [wD, sampD, nlam, lamDx, decD, pD, xD, nD, lamD, cD, …]
                  (.let_ (.cons (.cons .nil .nil) (.var 7))
                                                  -- [kD, wD, sampD, nlam, lamDx, decD, pD, xD, nD, lamD, cD, …]
                    (.let_ (call2 0 2 freezeBuildProg)
                                                  -- [fsD, kD, wD, sampD, …]
                      (.let_ (call2 1 2 freezeBuildProg)
                                                  -- [fdD, fsD, kD, wD, sampD, nlam, lamDx, decD, pD, xD, nD, lamD, cD, …]
                        (.let_ (.cons (.cons (.var 1) (.var 0)) (.var 11))
                          (callVar 0 G.compress.code)))))))))))))

theorem prepProg_wellScoped : (prepProg G U).WellScoped 1 := by
  refine ⟨by decide, trivial, by decide, trivial, ?_⟩
  refine ⟨callVar_wellScoped (by decide) (readProg_wellScoped U.closed), ?_⟩
  refine ⟨callVar_wellScoped (by decide) parseProg_wellScoped, ?_⟩
  refine ⟨callVar_wellScoped (by decide) sndProg_wellScoped, ?_⟩
  refine ⟨callVar_wellScoped (by decide) fstProg_wellScoped, ?_⟩
  refine ⟨callVar_wellScoped (by decide) normBinProg_wellScoped, ?_⟩
  refine ⟨callVar_wellScoped (by decide) G.samplerProg.closed, ?_⟩
  refine ⟨call2_wellScoped (by decide) (by decide) (wrapBuildProg_wellScoped _), ?_⟩
  refine ⟨⟨⟨trivial, trivial⟩, by simp [WellScoped]⟩, ?_⟩
  refine ⟨call2_wellScoped (by decide) (by decide) freezeBuildProg_wellScoped, ?_⟩
  refine ⟨call2_wellScoped (by decide) (by decide) freezeBuildProg_wellScoped, ?_⟩
  refine ⟨by simp [WellScoped], ?_⟩
  exact callVar_wellScoped (by decide) G.compress.closed

/-- The frozen verifier of the string `x`, at index `2n + 1`. -/
abbrev frozen (x : BitStr) (n : ℕ) : Verifier 7 := (Vof G U x).freeze (2 * n + 1)

/-- The description of the compressed decider the preparation produces. -/
def compressedD (x : BitStr) (n lam : ℕ) : Data :=
  encode (G.compress (((frozen G U x n).sampler.prog, (frozen G U x n).decider.prog), lam))

/-- The values of the stages, named. `sampD` is `sampData G x`, `wD` is `decProgData G U x`
and `kD n` is `encode (2n + 1)` (`Cost.encode_two_mul_add_one`); they are `abbrev`s so that
the environment bookkeeping below sees through them. -/
abbrev sampD (x : BitStr) : Data := encode (G.samplerProg (descLam x))
abbrev wD (x : BitStr) : Data := dWrapCore (encode U.univ) (sampD G x) (Data.parse x).right
abbrev kD (n : ℕ) : Data := .cons (.cons .nil .nil) (encode n)

theorem encode_frozen_sampler (x : BitStr) (n : ℕ) :
    (encode (frozen G U x n).sampler.prog : Data) = dFreeze (kD n) (sampD G x) := by
  show encode (Prog.freezeProg (2 * n + 1) (G.sampler (descLam x)).prog) = _
  rw [← dFreeze_eq, Cost.encode_two_mul_add_one, ← G.samplerProg_eq]

theorem encode_frozen_decider (x : BitStr) (n : ℕ) :
    (encode (frozen G U x n).decider.prog : Data) = dFreeze (kD n) (wD G U x) := by
  show encode (Prog.freezeProg (2 * n + 1) (Vof G U x).decider.prog) = _
  rw [← dFreeze_eq, Cost.encode_two_mul_add_one, ← decProgData_eq]
  rfl

/-! The sizes of the stages' values, bounded in the length `L` of the described string and the
level `n`: the sampler program (`sampBound`, by its own time bound at a parameter of size at
most `L + 1`), the wrapped decider (`wBound`), the frozen index (`kBound`) and the two frozen
programs together (`fBound`). -/

/-- The size of the sampler program at a parameter of size at most `L + 1`. -/
noncomputable def sampBound (L : ℕ) : ℕ := G.samplerProg.timeBound.eval (L + 1)
/-- The size of the wrapped decider's description. -/
noncomputable def wBound (L : ℕ) : ℕ := sampBound G L + (L + 1) + 2 * esize U.univ + wrapNodes
/-- The size of `encode (2n + 1)`. -/
def kBound (n : ℕ) : ℕ := 4 * Nat.size n + 5
/-- The sizes of the two frozen programs, summed. -/
noncomputable def fBound (L n : ℕ) : ℕ :=
  sampBound G L + kBound n + 53 + (wBound G U L + kBound n + 53)

/-- The parameter a string of length `L` denotes has an encoding of size at most `L + 1`. -/
theorem esize_descLam_le (x : BitStr) : esize (descLam x) ≤ x.length + 1 := by
  have hdl : esize (descLam x) = (Data.parse x).left.normBin.size := by
    show (encode (Data.natOf (Data.parse x).left) : Data).size = _
    rw [Data.encode_natOf]
  have hp : (Data.parse x).size ≤ x.length + 1 := (Data.size_parse_le x).trans (by omega)
  have hpl : (Data.parse x).left.size ≤ (Data.parse x).size := Machine.size_left_le _
  have hnb : (Data.parse x).left.normBin.size ≤ (Data.parse x).left.size := Data.size_normBin_le _
  omega

/-- The sizes of the stages' values, against their bounds. -/
theorem size_sampD_le (x : BitStr) : (sampD G x).size ≤ sampBound G x.length :=
  (G.samplerProg.esize_apply_le (descLam x)).trans
    (polynomial_eval_mono _ (esize_descLam_le x))

theorem size_wD_le (x : BitStr) : (wD G U x).size ≤ wBound G U x.length := by
  have hp : (Data.parse x).size ≤ x.length + 1 := (Data.size_parse_le x).trans (by omega)
  have hpr : (Data.parse x).right.size ≤ (Data.parse x).size := Machine.size_right_le _
  have hsamp := size_sampD_le G x
  have hu : (encode U.univ : Data).size = esize U.univ := rfl
  rw [wD, size_dWrapCore, hu, wBound]; omega

theorem size_kD_le (n : ℕ) : (kD n).size ≤ kBound n := by
  have hn : (encode n : Data).size ≤ 4 * Nat.size n + 1 := esize_nat_le n
  show (Data.cons (Data.cons .nil .nil) (encode n)).size ≤ _
  simp only [Data.size_cons, Data.size_nil, kBound]; omega

/-- **The two frozen programs fit under `fBound`.** -/
theorem esize_frozen_le (x : BitStr) (n : ℕ) :
    esize (frozen G U x n).sampler.prog + esize (frozen G U x n).decider.prog ≤
      fBound G U x.length n := by
  have e1 : esize (frozen G U x n).sampler.prog = (dFreeze (kD n) (sampD G x)).size := by
    show (encode _ : Data).size = _
    rw [encode_frozen_sampler]
  have e2 : esize (frozen G U x n).decider.prog = (dFreeze (kD n) (wD G U x)).size := by
    show (encode _ : Data).size = _
    rw [encode_frozen_decider]
  rw [e1, e2, size_dFreeze, size_dFreeze, fBound]
  have := size_sampD_le G x
  have := size_wD_le G U x
  have := size_kD_le n
  omega

/-- The cost of the preparation, in the description's size `s`, the level `n`, a bound `L` on
the described string's length, and the size `l` of the parameter. -/
noncomputable def prepBound (s n L l : ℕ) : ℕ :=
  (L + 1) * (readIter U s n L + 1) + (L + 2) * (4 * L + 14) + s + 7 +      -- reading
    (L + 2) * (4 * L + 1 + 2 * L + 25) + (4 * L + 1) +                     -- parsing
    (L + 3) * (L + 26) + 3 * (L + 1) + 10 +                                -- normalization
    sampBound G L + wBound G U L + fBound G U L n +
      G.compress.timeBound.eval (fBound G U L n + l + 2) +                  -- the three programs
    2 * s + 4 * (4 * L + 1) + 12 * (L + 1) + 2 * sampBound G L + 3 * wBound G U L +
      6 * kBound n + 2 * fBound G U L n + 2 * l + 200

/-- **The preparation computes the compressed decider's description**, on a succinct
description `(c, n)` of `x`. -/
theorem prepProg_runs {c : Prog} {x : BitStr} {n : ℕ} (hsd : IsSuccinctDesc c n x) (lam : ℕ) :
    ∃ t ≤ prepBound G U (esize c) n x.length (esize lam),
      (prepProg G U).Runs (encode (c, n, lam)) (compressedD G U x n lam) t := by
  -- the runs of the stages
  obtain ⟨t₁, ht₁, h₁⟩ := readProg_runs U hsd
  obtain ⟨t₂, ht₂, h₂⟩ := parseProg_runs x
  obtain ⟨t₃, ht₃, h₃⟩ := sndProg_runs' (Data.parse x)
  obtain ⟨t₄, ht₄, h₄⟩ := fstProg_runs' (Data.parse x)
  obtain ⟨t₅, ht₅, h₅⟩ := normBinProg_runs (Data.parse x).left
  obtain ⟨t₆, ht₆, h₆⟩ := G.samplerProg.computes (descLam x)
  obtain ⟨t₇, ht₇, h₇⟩ := wrapBuildProg_runs (encode U.univ) (sampD G x) (Data.parse x).right
  obtain ⟨t₈, ht₈, h₈⟩ := freezeBuildProg_runs (kD n) (sampD G x)
  obtain ⟨t₉, ht₉, h₉⟩ := freezeBuildProg_runs (kD n) (wD G U x)
  obtain ⟨t₁₀, ht₁₀, h₁₀⟩ := G.compress.computes
    (((frozen G U x n).sampler.prog, (frozen G U x n).decider.prog), lam)
  -- the inputs of the sampler program and of `Compress`, as the stages before them produce them
  have h₆' : G.samplerProg.code.Runs (Data.normBin (Data.parse x).left) (sampD G x) t₆ := by
    rw [← Data.encode_natOf]; exact h₆
  have h₁₀' : G.compress.code.Runs
      (.cons (.cons (dFreeze (kD n) (sampD G x)) (dFreeze (kD n) (wD G U x))) (encode lam))
      (compressedD G U x n lam) t₁₀ := by
    rw [← encode_frozen_sampler, ← encode_frozen_decider]; exact h₁₀
  -- the run
  have run : Eval [encode (c, n, lam)] (prepProg G U) (compressedD G U x n lam) _ :=
    Eval.elim_cons (env := [encode (c, n, lam)]) (i := 0) (a := encode c)
      (b := .cons (encode n) (encode lam)) (by simp; rfl)
      (Eval.elim_cons (i := 1) (a := encode n) (b := encode lam) (by simp)
        (Eval.let_ (callVar_eval (readProg_wellScoped U.closed) (i := 2) (v := encode c) (by simp) h₁)
          (Eval.let_ (callVar_eval parseProg_wellScoped (i := 0) (v := encode x) (by simp) h₂)
            (Eval.let_ (callVar_eval sndProg_wellScoped (i := 0) (v := Data.parse x) (by simp) h₃)
              (Eval.let_ (callVar_eval fstProg_wellScoped (i := 1) (v := Data.parse x) (by simp) h₄)
                (Eval.let_ (callVar_eval normBinProg_wellScoped (i := 0) (v := (Data.parse x).left)
                    (by simp) h₅)
                  (Eval.let_ (callVar_eval G.samplerProg.closed (i := 0)
                      (v := Data.normBin (Data.parse x).left) (by simp) h₆')
                    (Eval.let_ (call2_eval (wrapBuildProg_wellScoped _) (i := 0) (j := 3)
                        (a := sampD G x) (b := (Data.parse x).right) (by simp) (by simp) h₇)
                      (Eval.let_ (Eval.cons (Eval.cons (Eval.nil _) (Eval.nil _))
                          (Eval.var_of_get (i := 7) (v := encode n) (by simp)))
                        (Eval.let_ (call2_eval freezeBuildProg_wellScoped (i := 0) (j := 2)
                            (a := kD n) (b := sampD G x) (by simp) (by simp) h₈)
                          (Eval.let_ (call2_eval freezeBuildProg_wellScoped (i := 1) (j := 2)
                              (a := kD n) (b := wD G U x) (by simp) (by simp) h₉)
                            (Eval.let_ (Eval.cons (Eval.cons
                                (Eval.var_of_get (i := 1) (v := dFreeze (kD n) (sampD G x)) (by simp))
                                (Eval.var_of_get (i := 0) (v := dFreeze (kD n) (wD G U x)) (by simp)))
                                (Eval.var_of_get (i := 11) (v := encode lam) (by simp)))
                              (callVar_eval G.compress.closed (i := 0)
                                (v := .cons (.cons (dFreeze (kD n) (sampD G x))
                                  (dFreeze (kD n) (wD G U x))) (encode lam))
                                (by simp) h₁₀')))))))))))))
  refine ⟨_, ?_, run⟩
  -- the sizes of the intermediate values
  have hs : (encode c : Data).size = esize c := rfl
  have hx : (encode x : Data).size ≤ 4 * x.length + 1 := esize_bitStr_le x
  have hp : (Data.parse x).size ≤ x.length + 1 :=
    (Data.size_parse_le x).trans (by omega)
  have hpl : (Data.parse x).left.size ≤ (Data.parse x).size := Machine.size_left_le _
  have hpr : (Data.parse x).right.size ≤ (Data.parse x).size := Machine.size_right_le _
  have hspine : (Data.parse x).left.spine ≤ (Data.parse x).left.size := Data.spine_le_size _
  have hnb : (Data.parse x).left.normBin.size ≤ (Data.parse x).left.size := Data.size_normBin_le _
  have hdl : esize (descLam x) = (Data.parse x).left.normBin.size := by
    show (encode (Data.natOf (Data.parse x).left) : Data).size = _
    rw [Data.encode_natOf]
  have ht₆' : t₆ ≤ sampBound G x.length :=
    ht₆.trans (polynomial_eval_mono _ (by rw [hdl]; omega))
  have hsamp : (sampD G x).size ≤ sampBound G x.length :=
    (G.samplerProg.esize_apply_le (descLam x)).trans (polynomial_eval_mono _ (by rw [hdl]; omega))
  have hu : (encode U.univ : Data).size = esize U.univ := rfl
  have hw : (wD G U x).size ≤ wBound G U x.length := by
    rw [wD, size_dWrapCore, hu, wBound]; omega
  have hn : (encode n : Data).size ≤ 4 * Nat.size n + 1 := esize_nat_le n
  have hk : (kD n).size = (encode n : Data).size + 4 := by
    show (Data.cons (Data.cons .nil .nil) (encode n)).size = _
    simp only [Data.size_cons, Data.size_nil]; omega
  have hkB : (kD n).size ≤ kBound n := by rw [hk, kBound]; omega
  have hfs := size_dFreeze (kD n) (sampD G x)
  have hfd := size_dFreeze (kD n) (wD G U x)
  have hF : (dFreeze (kD n) (sampD G x)).size + (dFreeze (kD n) (wD G U x)).size ≤
      fBound G U x.length n := by
    rw [hfs, hfd, fBound]; omega
  have harg : (Data.cons (Data.cons (dFreeze (kD n) (sampD G x)) (dFreeze (kD n) (wD G U x)))
      (encode lam)).size = (dFreeze (kD n) (sampD G x)).size + (dFreeze (kD n) (wD G U x)).size +
        (encode lam : Data).size + 2 := by
    simp only [Data.size_cons]; omega
  have hl : (encode lam : Data).size = esize lam := rfl
  have e1 : esize (frozen G U x n).sampler.prog = (dFreeze (kD n) (sampD G x)).size := by
    show (encode _ : Data).size = _
    rw [encode_frozen_sampler]
  have e2 : esize (frozen G U x n).decider.prog = (dFreeze (kD n) (wD G U x)).size := by
    show (encode _ : Data).size = _
    rw [encode_frozen_decider]
  have ht₁₀' : t₁₀ ≤ G.compress.timeBound.eval (fBound G U x.length n + esize lam + 2) := by
    refine ht₁₀.trans (polynomial_eval_mono _ ?_)
    rw [esize_prod, esize_prod, e1, e2]; omega
  -- the stages' costs, in the bounds
  have ht₂' : t₂ ≤ (x.length + 2) * (4 * x.length + 1 + 2 * x.length + 25) :=
    ht₂.trans (Nat.mul_le_mul_left _ (by omega))
  have ht₅' : t₅ ≤ (x.length + 3) * (x.length + 26) + 3 * (x.length + 1) + 10 :=
    ht₅.trans (by
      have : ((Data.parse x).left.spine + 2) * ((Data.parse x).left.size + 25) ≤
          (x.length + 3) * (x.length + 26) := Nat.mul_le_mul (by omega) (by omega)
      omega)
  have hwB : wBound G U x.length =
      sampBound G x.length + (x.length + 1) + 2 * esize U.univ + wrapNodes := rfl
  unfold prepBound
  omega


/-! ## The decider -/

/-- **The compressor's decider**, before hardcoding. On `cons P d` with `P = encode (c, n, λ)`
and `d` the decider's own input `encode (m, x', y', a, b)`: prepare the description of the
compressed decider, and run it on `d` through the universal machine; the result is the
universal machine's. -/
def haltProg : Prog :=
  .elim 0 .nil                                   -- [P, d, input]
    (.let_ (callVar 0 (prepProg G U))            -- [cmpD, P, d, input]
      (.let_ (.cons (.var 0) (.var 2))           -- [cons cmpD d, cmpD, P, d, input]
        (callVar 0 U.univ)))

theorem haltProg_wellScoped : (haltProg G U).WellScoped 1 :=
  ⟨Nat.zero_lt_one, trivial, callVar_wellScoped (by decide) (prepProg_wellScoped G U),
    ⟨⟨by simp [WellScoped], by simp [WellScoped]⟩, callVar_wellScoped (by decide) U.closed⟩⟩

/-- The run of the preparation, as the decider calls it, with the size of what it produces. -/
theorem prep_call {c : Prog} {x : BitStr} {n : ℕ} (hsd : IsSuccinctDesc c n x) (lam : ℕ)
    (d : Data) : ∃ t ≤ prepBound G U (esize c) n x.length (esize lam),
      (compressedD G U x n lam).size ≤ t ∧
      Eval [encode (c, n, lam), d, .cons (encode (c, n, lam)) d] (callVar 0 (prepProg G U))
        (compressedD G U x n lam) ((encode (c, n, lam) : Data).size + 1 + t + 1) := by
  obtain ⟨t, ht, h⟩ := prepProg_runs G U hsd lam
  exact ⟨t, ht, h.size_le, callVar_eval (prepProg_wellScoped G U) (i := 0)
    (v := encode (c, n, lam)) (by simp) h⟩

/-- The pairing step of the decider. -/
theorem pair_step (P d cmpD : Data) :
    Eval [cmpD, P, d, .cons P d] (.cons (.var 0) (.var 2)) (.cons cmpD d)
      (cmpD.size + 1 + (d.size + 1) + 1) :=
  Eval.cons (Eval.var_of_get (i := 0) (v := cmpD) (by simp))
    (Eval.var_of_get (i := 2) (v := d) (by simp))

/-- **Forward run.** A run of the universal machine on the compressed decider's description and
the input is a run of the decider, at the cost of the preparation and the copies. -/
theorem haltProg_runs {c : Prog} {x : BitStr} {n : ℕ} (hsd : IsSuccinctDesc c n x) (lam : ℕ)
    {d r : Data} {t : ℕ} (h : U.univ.Runs (.cons (compressedD G U x n lam) d) r t) :
    ∃ t' ≤ 3 * prepBound G U (esize c) n x.length (esize lam) + esize (c, n, lam) +
        2 * d.size + t + 12,
      (haltProg G U).Runs (.cons (encode (c, n, lam)) d) r t' := by
  obtain ⟨tp, htp, hsz, hp⟩ := prep_call G U hsd lam d
  refine ⟨_, ?_, Eval.elim_cons (env := [Data.cons (encode (c, n, lam)) d]) (i := 0)
    (a := encode (c, n, lam)) (b := d) (by simp)
    (Eval.let_ hp (Eval.let_ (pair_step (encode (c, n, lam)) d (compressedD G U x n lam))
      (callVar_eval U.closed (i := 0) (v := .cons (compressedD G U x n lam) d) (by simp) h)))⟩
  have he : (encode (c, n, lam) : Data).size = esize (c, n, lam) := rfl
  simp only [Data.size_cons]
  omega

/-- **Inversion.** The decider halts only if the universal machine does on the compressed
decider's description and the input, with the same result. -/
theorem haltProg_runs_inv {c : Prog} {x : BitStr} {n : ℕ} (hsd : IsSuccinctDesc c n x) (lam : ℕ)
    {d r : Data} {t : ℕ} (h : (haltProg G U).Runs (.cons (encode (c, n, lam)) d) r t) :
    ∃ t', U.univ.Runs (.cons (compressedD G U x n lam) d) r t' := by
  obtain ⟨tp, -, -, hp⟩ := prep_call G U hsd lam d
  change Eval [Data.cons (encode (c, n, lam)) d] (.elim 0 .nil _) r t at h
  cases h with
  | elim_nil hn _ => simp at hn
  | @elim_cons _ _ _ _ A B _ _ hcx hA =>
    rw [Env.get_cons_zero] at hcx
    obtain ⟨rfl, rfl⟩ := Data.cons.inj hcx.symm
    cases hA with
    | let_ hB hC =>
      obtain ⟨rfl, -⟩ := hB.deterministic hp
      cases hC with
      | let_ hD hE =>
        obtain ⟨rfl, -⟩ := hD.deterministic (pair_step (encode (c, n, lam)) _ _)
        obtain ⟨t', -, h'⟩ := callVar_runs_rev U.closed hE
        simp only [Env.get_cons_zero] at h'
        exact ⟨t', h'⟩

/-- **Acceptance agreement of the decider.** On a succinct description `(c, n)` of `x`, the
decider with `(c, n, λ)` in front accepts `(m, x', y', a, b)` exactly when the compressed
decider of the verifier of `x` frozen at `2n + 1`, at parameter `λ`, accepts it. -/
theorem haltProg_accepts_iff {c : Prog} {x : BitStr} {n : ℕ} (hsd : IsSuccinctDesc c n x)
    (lam m : ℕ) (x' y' a b : BitStr) :
    (∃ t, (haltProg G U).Runs (.cons (encode (c, n, lam)) (encode (m, x', y', a, b)))
        (encode true) t) ↔
      (G.output ((frozen G U x n).sampler.prog, (frozen G U x n).decider.prog) lam).decider.Accepts
        m x' y' a b := by
  rw [Decider.Accepts, G.output_decider]
  constructor
  · rintro ⟨t, h⟩
    obtain ⟨t', h'⟩ := haltProg_runs_inv G U hsd lam h
    exact U.halts_of _ _ _ _ h'
  · rintro ⟨t, h⟩
    obtain ⟨t', -, h'⟩ := U.time_le _ _ _ t h
    obtain ⟨t'', -, h''⟩ := haltProg_runs G U hsd lam h'
    exact ⟨t'', h''⟩

/-! ## The compressor's output, as a string -/

/-- **The string the compressor outputs** on `(c, n)` at parameter `λ`: it denotes `λ` and the
decider `haltProg` with `(c, n, λ)` hardcoded. -/
def comprStr (c : Prog) (n lam : ℕ) : BitStr :=
  descOf lam (hardcode (haltProg G U) (encode (c, n, lam)))

@[simp] theorem descLam_comprStr (c : Prog) (n lam : ℕ) : descLam (comprStr G U c n lam) = lam :=
  descLam_descOf _ _

/-- The verifier the output denotes: the compressed sampler at `λ`, and the hardcoded decider
as a program. -/
theorem Vof_comprStr (c : Prog) (n lam : ℕ) :
    Vof G U (comprStr G U c n lam) =
      Verifier.ofSamplerDecider U (G.sampler lam) (hardcode (haltProg G U) (encode (c, n, lam))) := by
  rw [Vof, comprStr, descLam_descOf, descDecD_descOf]
  rfl

/-- **The acceptance agreement of the output** (the field `CompressorSpec.accepts_compr`): on a
succinct description `(c, n)` of `x`, the decider of the verifier the output denotes accepts, at
every index, exactly what the compressed decider of the verifier of `x` frozen at `2n + 1`
accepts. -/
theorem comprStr_accepts {c : Prog} {x : BitStr} {n : ℕ} (hsd : IsSuccinctDesc c n x)
    (lam m : ℕ) (x' y' a b : BitStr) :
    (Vof G U (comprStr G U c n lam)).decider.Accepts m x' y' a b ↔
      (G.output (((Vof G U x).freeze (2 * n + 1)).sampler.prog,
        ((Vof G U x).freeze (2 * n + 1)).decider.prog) lam).decider.Accepts m x' y' a b := by
  rw [Vof_comprStr, Verifier.ofSamplerDecider_accepts]
  constructor
  · rintro ⟨-, -, t, h⟩
    obtain ⟨t', -, h'⟩ := hardcode_time_rev (haltProg_wellScoped G U) h
    exact (haltProg_accepts_iff G U hsd lam m x' y' a b).1 ⟨t', h'⟩
  · intro h
    have hlen := (G.output _ lam).accepts_length m x' y' a b h
    rw [G.output_sampler] at hlen
    obtain ⟨t, ht⟩ := (haltProg_accepts_iff G U hsd lam m x' y' a b).2 h
    exact ⟨hlen.1, hlen.2, _, hardcode_time (haltProg_wellScoped G U) ht⟩

end Halting

end MIPRE

end

/- MIPRE.Foundations.Halting.LambdaBound -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The parameter inequality of the halting verifier

Blueprint `lem:lambda-bound` (ledger node `1.6.4`): for all `C, C' ≥ 1`, all
`λ ≥ 4 · max ((4C) ^ (8C)) (C · log₂ C')` and all `n ≥ 2`,

  `C · (C' · λ · n) ^ C ≤ n ^ λ`.

This is the arithmetic that makes a `λ`-boundedness accounting go through. Every verifier the
pipeline produces has running times *polynomial in the level and in `λ`* — `poly(n, λ)`, the
shape `MIPRE.GapCompression.decider_time` and `sampler_time` state — while
`MIPRE.Verifier.IsBounded λ` asks for `n ^ λ`. The inequality says that once `λ` is large
enough in terms of the polynomial's degree alone, the second dominates the first at every
level `n ≥ 2`; and `λ` large enough is what blueprint `lem:lambda` chooses. `C` is the degree
and `C'` the coefficient, so the threshold is exponential in the degree and only logarithmic in
the coefficient — which is what keeps `λ` polynomial in the description length rather than
exponential in it.

`log` is `Nat.log 2` throughout, so the hypothesis is the integer reading of the blueprint's;
nothing below needs it to be the real logarithm, and reading it as `Nat.log 2` makes the
threshold no larger.

The proof is the obvious one made finite. Bound each factor of the left-hand side by a power of
`n` — `C' ≤ 2 ^ (log₂ C' + 1)` and `λ ≤ 2 ^ (log₂ λ + 1)` and `C ≤ 2 ^ C`, with `2 ≤ n` — so
that the claim reduces to the *linear* statement `4C + C · log₂ C' + C · log₂ λ ≤ λ`. Two of
those three terms are a quarter of `λ` by hypothesis outright. The third,
`C · log₂ λ ≤ λ / 4`, is the only one with content: it is `λ < 2 ^ (λ / (4C))`, which holds
once `λ / (4C)` exceeds `8C + 4`, because `2 ^ q` overtakes `q ^ 2` at `q = 4`
(`Nat.sq_le_two_pow_of_four_le`) and `q ^ 2 ≥ q · (8C + 4) > 4C · (q + 1)` there.
-/

namespace MIPRE.Halting

/-! ## Two facts about powers of two -/

/-- `q ^ 2 ≤ 2 ^ q` from `q = 4` on. The induction step is `(q + 1) ^ 2 ≤ 2 q ^ 2`, which is
`q ^ 2 ≥ 2 q + 1`, true from `q = 3`. -/
theorem sq_le_two_pow_of_four_le : ∀ {q : ℕ}, 4 ≤ q → q ^ 2 ≤ 2 ^ q := by
  intro q hq
  induction q with
  | zero => omega
  | succ q ih =>
    rcases Nat.lt_or_ge q 4 with hlt | hge
    · have hq3 : q = 3 := by omega
      subst hq3
      norm_num
    · have h := ih hge
      have hq3 : 2 * q + 1 ≤ q * q := by nlinarith
      have e1 : (q + 1) ^ 2 = q * q + 2 * q + 1 := by ring
      have e2 : 2 * 2 ^ q = 2 ^ (q + 1) := by rw [pow_succ]; ring
      have e3 : q ^ 2 = q * q := by ring
      omega

/-- The crossover the parameter inequality runs on: for `C ≥ 1` and `q ≥ 8C + 4`, the linear
function `4C(q + 1)` is already below `2 ^ q`. -/
theorem four_mul_succ_lt_two_pow {C q : ℕ} (hC : 1 ≤ C) (hq : 8 * C + 4 ≤ q) :
    4 * C * (q + 1) < 2 ^ q := by
  have h4 : 4 ≤ q := by omega
  have hsq : q ^ 2 ≤ 2 ^ q := sq_le_two_pow_of_four_le h4
  have h1 : q * (8 * C + 4) ≤ q * q := Nat.mul_le_mul_left q hq
  have h2 : 4 * C * (q + 1) < q * (8 * C + 4) := by nlinarith
  have e : q ^ 2 = q * q := by ring
  omega

/-- **`C · log₂ λ` is below `λ / (4C)`**, once `λ` is past the crossover. This is the only clause
of the parameter inequality with content. -/
theorem log_lt_div {C lam : ℕ} (hC : 1 ≤ C) (hlam : 4 * C * (8 * C + 4) ≤ lam) :
    Nat.log 2 lam < lam / (4 * C) := by
  have hCpos : 0 < 4 * C := by omega
  have hq : 8 * C + 4 ≤ lam / (4 * C) :=
    (Nat.le_div_iff_mul_le hCpos).2 (by linarith [hlam])
  have hmod : 4 * C * (lam / (4 * C)) + lam % (4 * C) = lam := Nat.div_add_mod lam (4 * C)
  have hmlt : lam % (4 * C) < 4 * C := Nat.mod_lt lam hCpos
  have hlampos : 1 ≤ lam := by nlinarith
  have hlt : lam < 4 * C * (lam / (4 * C) + 1) := by
    rw [Nat.mul_add, Nat.mul_one]
    omega
  exact Nat.log_lt_of_lt_pow (by omega) (lt_trans hlt (four_mul_succ_lt_two_pow hC hq))

/-! ## The parameter inequality -/

/-- **Blueprint `lem:lambda-bound`.** For `C, C' ≥ 1`, every
`λ ≥ 4 · max ((4C) ^ (8C)) (C · log₂ C')` and every `n ≥ 2`,

  `C · (C' · λ · n) ^ C ≤ n ^ λ`.

The threshold is exponential in the degree `C` and logarithmic in the coefficient `C'`.

The blueprint also asks `C' ≥ 1`; the proof does not need it (`C' < 2 ^ (log₂ C' + 1)` holds at
`C' = 0` too), so it is not a hypothesis here. Dropping it only strengthens the statement. -/
theorem lambda_bound {C C' lam n : ℕ} (hC : 1 ≤ C) (hn : 2 ≤ n)
    (hlam : 4 * max ((4 * C) ^ (8 * C)) (C * Nat.log 2 C') ≤ lam) :
    C * (C' * lam * n) ^ C ≤ n ^ lam := by
  -- the two halves of the hypothesis
  have hbig : 4 * (4 * C) ^ (8 * C) ≤ lam :=
    le_trans (Nat.mul_le_mul_left 4 (le_max_left _ _)) hlam
  have hlog : 4 * (C * Nat.log 2 C') ≤ lam :=
    le_trans (Nat.mul_le_mul_left 4 (le_max_right _ _)) hlam
  -- the threshold dominates the crossover and `16 C`
  have hpow8 : (4 * C) ^ 8 ≤ (4 * C) ^ (8 * C) :=
    Nat.pow_le_pow_right (by omega) (by omega)
  have hC28 : C ^ 2 ≤ C ^ 8 := Nat.pow_le_pow_right hC (by omega)
  have hexpand : (4 * C) ^ 8 = 65536 * C ^ 8 := by ring
  have hcr1 : 4 * C * (8 * C + 4) ≤ 48 * C ^ 2 := by nlinarith
  have hcr2 : 48 * C ^ 2 ≤ 65536 * C ^ 8 := by nlinarith
  have hcross : 4 * C * (8 * C + 4) ≤ lam := by omega
  have h16 : 16 * C ≤ lam := by nlinarith
  have hlampos : 1 ≤ lam := by omega
  -- the linear inequality the claim reduces to
  have hkey : 4 * C + C * Nat.log 2 C' + C * Nat.log 2 lam ≤ lam := by
    have hlt := log_lt_div hC hcross
    have hmod : 4 * C * (lam / (4 * C)) + lam % (4 * C) = lam := Nat.div_add_mod lam (4 * C)
    have hmul : 4 * (C * (lam / (4 * C))) ≤ lam := by
      have e : 4 * (C * (lam / (4 * C))) = 4 * C * (lam / (4 * C)) := by ring
      omega
    have h1 : 4 * (C * Nat.log 2 lam) ≤ lam := by
      have hstep : C * Nat.log 2 lam ≤ C * (lam / (4 * C)) :=
        Nat.mul_le_mul_left C (by omega)
      omega
    omega
  -- bound each factor of the left-hand side by a power of `n`
  have hC'le : C' ≤ 2 ^ (Nat.log 2 C' + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by omega) C')
  have hlamle : lam ≤ 2 ^ (Nat.log 2 lam + 1) := le_of_lt (Nat.lt_pow_succ_log_self (by omega) lam)
  have hCle : C ≤ 2 ^ C := Nat.lt_two_pow_self.le
  have hL1 : (2:ℕ) ^ (Nat.log 2 C' + 1) ≤ n ^ (Nat.log 2 C' + 1) := Nat.pow_le_pow_left hn _
  have hL2 : (2:ℕ) ^ (Nat.log 2 lam + 1) ≤ n ^ (Nat.log 2 lam + 1) := Nat.pow_le_pow_left hn _
  have hCn : (2:ℕ) ^ C ≤ n ^ C := Nat.pow_le_pow_left hn _
  set L1 := Nat.log 2 C' + 1 with hL1def
  set L2 := Nat.log 2 lam + 1 with hL2def
  -- the inner factor, as one power of `n`
  have hinner : C' * lam * n ≤ n ^ (L1 + L2 + 1) := by
    have h : C' * lam * n ≤ n ^ L1 * n ^ L2 * n :=
      Nat.mul_le_mul (Nat.mul_le_mul (hC'le.trans hL1) (hlamle.trans hL2)) (le_refl n)
    have e : n ^ L1 * n ^ L2 * n = n ^ (L1 + L2 + 1) := by
      rw [← pow_add, ← pow_succ]
    omega
  -- raise it to the `C`, multiply by the leading `C`, and collect
  have hraise : (C' * lam * n) ^ C ≤ n ^ ((L1 + L2 + 1) * C) := by
    have := Nat.pow_le_pow_left hinner C
    rwa [← pow_mul] at this
  have hprod : C * (C' * lam * n) ^ C ≤ n ^ C * n ^ ((L1 + L2 + 1) * C) :=
    Nat.mul_le_mul (hCle.trans hCn) hraise
  have hcollect : n ^ C * n ^ ((L1 + L2 + 1) * C) = n ^ (C + (L1 + L2 + 1) * C) := by
    rw [← pow_add]
  rw [hcollect] at hprod
  refine hprod.trans (Nat.pow_le_pow_right (by omega) ?_)
  -- the exponent is the linear inequality `hkey`
  have hexp : C + (L1 + L2 + 1) * C = 4 * C + C * Nat.log 2 C' + C * Nat.log 2 lam := by
    rw [hL1def, hL2def]; ring
  omega

end MIPRE.Halting

end

/- MIPRE.Foundations.Halting.Absorb -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/



section

/-!
# Absorbing polynomial costs into `n ^ λ`

The two arithmetic facts the accounting of the compressor's output rests on. Its verifier at
level `n` has to be `n`-bounded (`Verifier.IsBounded n`): running times at every index `m ≥ 2`
at most `m ^ n · (|d| + 1) ^ n`, and a description of size at most `n`. What the construction
supplies is a running time polynomial in the index, the level and the input size, and a
description of size polynomial in `log n` plus the half of `n` the criterion's slack leaves.
Both are absorbed once `n` is past a threshold depending only on the polynomials:

* `PolyBounded.absorb`: for `F` polynomially bounded, `F ((m + n + 1) · y) ≤ m ^ n · y ^ n` for
  all `m ≥ 2`, `y ≥ 1` and `n` past a threshold. The argument `(m + n + 1) · y` is what every
  cost is bounded by once each of its atoms — the index, the level, the input size — is replaced
  by the largest.
* `PolyBounded.absorb_log`: for `g` polynomially bounded, `2 · g (a + b · size n) ≤ n` for `n`
  past a threshold: a polynomial in the length of `n` is eventually half of `n`.

Both are the parameter inequality of `lem:lambda-bound` in a coarser form; `log_lt_div` from its
proof is the step with content.
-/

namespace MIPRE.Cost

open Polynomial


/-- `size n ≤ log₂ n + 1`. -/
theorem size_le_log_add_one (n : ℕ) : Nat.size n ≤ Nat.log 2 n + 1 :=
  Nat.size_le.2 (Nat.lt_pow_succ_log_self one_lt_two n)

/-- `2 ^ (K + D · size n)` is polynomially bounded in `n`. -/
theorem PolyBounded.two_pow_size (K D : ℕ) : PolyBounded fun n => 2 ^ (K + D * Nat.size n) := by
  refine ((PolyBounded.const (2 ^ K)).mul
    (((PolyBounded.id.const_mul 2).add_const 1).pow D)).mono fun n => ?_
  rw [pow_add, pow_mul']
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (two_pow_size_le n) D)

/-- **Absorption into `m ^ n`.** A polynomially bounded function of `(m + n + 1) · y` is below
`m ^ n · y ^ n` for every index `m ≥ 2` and every `y ≥ 1`, once the level `n` is past a threshold
depending on the polynomial alone. -/
theorem PolyBounded.absorb {F : ℕ → ℕ} (hF : PolyBounded F) :
    ∃ n₀, ∀ n, n₀ ≤ n → ∀ m, 2 ≤ m → ∀ y, 1 ≤ y → F ((m + n + 1) * y) ≤ m ^ n * y ^ n := by
  obtain ⟨P, hP⟩ := hF
  set A := ∑ i ∈ Finset.range (P.natDegree + 1), P.coeff i with hA
  set k := P.natDegree with hk
  -- the threshold: past it, `A + k + k · size n ≤ n`
  set C := k + 1 with hC
  refine ⟨max (4 * C * (8 * C + 4)) (2 * (A + 2 * k)), fun n hn m hm y hy => ?_⟩
  have hn1 : 4 * C * (8 * C + 4) ≤ n := le_trans (le_max_left _ _) hn
  have hn2 : 2 * (A + 2 * k) ≤ n := le_trans (le_max_right _ _) hn
  have hexp : A + k + k * Nat.size n ≤ n := by
    have hlog := Halting.log_lt_div (C := C) (by omega) hn1
    have hsz := size_le_log_add_one n
    have hdiv : 4 * (C * (n / (4 * C))) ≤ n := by
      have := Nat.mul_div_le n (4 * C); rw [Nat.mul_assoc] at this; exact this
    have h1 : k * Nat.size n ≤ k * (n / (4 * C)) + k :=
      by nlinarith [Nat.mul_le_mul_left k hsz]
    have h2 : k * (n / (4 * C)) ≤ C * (n / (4 * C)) := Nat.mul_le_mul_right _ (by omega)
    omega
  -- the bound
  have hz : 1 ≤ (m + n + 1) * y := Nat.one_le_iff_ne_zero.2 (by positivity)
  have h1 : F ((m + n + 1) * y) ≤ A * ((m + n + 1) * y) ^ k :=
    (hP _).trans (polynomial_eval_le_sum_coeff_mul_pow P hz)
  have h2 : m + n + 1 ≤ m * (n + 1) := by nlinarith
  have h3 : n + 1 ≤ 2 ^ Nat.size n := Nat.lt_size_self n
  have h4 : (m + n + 1) ^ k ≤ m ^ k * (2 ^ Nat.size n) ^ k := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (h2.trans (Nat.mul_le_mul_left _ h3)) k
  have h5 : A ≤ 2 ^ A := Nat.lt_two_pow_self.le
  have h6 : (2 : ℕ) ^ A ≤ m ^ A := Nat.pow_le_pow_left hm A
  have h7 : (2 ^ Nat.size n) ^ k ≤ m ^ (Nat.size n * k) := by
    rw [← pow_mul]; exact Nat.pow_le_pow_left hm _
  have h8 : y ^ k ≤ y ^ n := Nat.pow_le_pow_right hy (by omega)
  calc F ((m + n + 1) * y) ≤ A * ((m + n + 1) * y) ^ k := h1
    _ = A * (m + n + 1) ^ k * y ^ k := by rw [mul_pow, mul_assoc]
    _ ≤ m ^ A * (m ^ k * m ^ (Nat.size n * k)) * y ^ n := by
        gcongr
        · exact h5.trans h6
        · exact h4.trans (Nat.mul_le_mul_left _ h7)
    _ = m ^ (A + k + Nat.size n * k) * y ^ n := by rw [← pow_add, ← pow_add, Nat.add_assoc]
    _ ≤ m ^ n * y ^ n := by
        gcongr
        all_goals first
          | omega
          | (rw [Nat.mul_comm] at hexp; exact hexp)

/-- **A polynomial in the length of `n` is eventually half of `n`.** -/
theorem PolyBounded.absorb_log {g : ℕ → ℕ} (hg : PolyBounded g) (a b : ℕ) :
    ∃ n₀, ∀ n, n₀ ≤ n → 2 * g (a + b * Nat.size n) ≤ n := by
  have hf : PolyBounded fun s => 4 * g (a + b * s) :=
    (hg.comp (((PolyBounded.id.const_mul b).add_const a).mono fun s => by omega)).const_mul 4
  obtain ⟨s₀, hs₀⟩ := hf.exists_le_two_pow
  refine ⟨2 ^ s₀, fun n hn => ?_⟩
  have h1 : s₀ ≤ Nat.size n := (Nat.lt_size.2 hn).le.trans (by omega)
  have h2 := hs₀ (Nat.size n) h1
  have h3 := two_pow_size_le n
  omega

end MIPRE.Cost

end

/- MIPRE.Foundations.Halting.CompressorCost -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/




section

/-!
# The compressor's output is bounded: the accounting

Obligation O4, the accounting half: the verifier the compressor's output denotes is
`n`-bounded at every level `n` past a threshold depending on `G` and `U` alone — the field
`CompressorSpec.isBounded_compr` — and the parameter `λ(n)` it carries satisfies the growth
conditions `lam_ge` and `ansBound_le`.

The parameter is `λ(n) = 2 ^ (2 · size n)`, a `1` followed by zeros, so that the compressor can
write it in binary in time polynomial in `log n`; it is at least `(n + 1) ^ 2`, which is what
freezing the described verifier at index `2n + 1` needs (`Verifier.freeze_isBounded` through
`CompressorSpec.lam_ge`).

`Verifier.IsBounded n` has three clauses at every index `m ≥ 2` and a size clause, and each is
absorbed by `PolyBounded.absorb` or `PolyBounded.absorb_log` (`Halting/Absorb.lean`) once the
cost is written as a polynomially bounded function of the largest of the index, the level and
the input size:

* the sampler is `G.sampler (λ(n))`, whose dimension and running time at index `m` are
  `G.bound (m + λ(n))` (`GapCompression.sampler_dim`, `sampler_time`);
* the decider is the wrapper around `haltProg` with `(c, n, λ(n))` hardcoded, whose cost on an
  input `d` is `Prog.wrapCoreCost` (`Halting/WrapperCost.lean`) with the inner cost
  `innerBound`: the preparation (`prepBound`), the universal machine on the compressed decider,
  and the compressed decider's own time `G.bound (m + λ(n)) · (|d| + 1) ^ G.deg`
  (`GapCompression.decider_time`);
* the size is that of the compressed sampler's program, polynomial in `log n`, and of the
  wrapper's description, which carries `c` — the slack `2|c| ≤ n` of the criterion is what
  leaves room for it.
-/

namespace MIPRE.Halting

open Cost Cost.Prog Cost.Prog.ProgD

variable (G : GapCompression) (U : UniversalMachine)

/-! ## The parameter -/

/-- **The parameter the output carries at level `n`**: `2 ^ (2 · size n)`. -/
def lamOf (n : ℕ) : ℕ := 2 ^ (2 * Nat.size n)

theorem polyBounded_lamOf : PolyBounded lamOf :=
  (PolyBounded.two_pow_size 0 2).mono fun n => by simp [lamOf]

theorem size_lamOf (n : ℕ) : Nat.size (lamOf n) = 2 * Nat.size n + 1 := by
  rw [lamOf, Nat.size_pow]

theorem esize_lamOf_le (n : ℕ) : esize (lamOf n) ≤ 8 * Nat.size n + 5 := by
  have := esize_nat_le (lamOf n)
  rw [size_lamOf] at this
  omega

/-- `λ(n) ≥ (n + 1) ^ 2`. -/
theorem sq_le_lamOf (n : ℕ) : (n + 1) ^ 2 ≤ lamOf n := by
  rw [lamOf, Nat.mul_comm, pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_size_self n) 2

/-- `λ(n)` is monotone. -/
theorem lamOf_mono {n n' : ℕ} (h : n ≤ n') : lamOf n ≤ lamOf n' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_left _ (Nat.size_le_size h))

/-! ## The output's verifier -/

/-- The decider program the output carries: `haltProg` with `(c, n, λ)` hardcoded. -/
def outDec (c : Prog) (n lam : ℕ) : Prog := hardcode (haltProg G U) (encode (c, n, lam))

theorem esize_outDec (c : Prog) (n lam : ℕ) :
    esize (outDec G U c n lam) = esize (haltProg G U) + esize c + esize n + esize lam + 37 := by
  rw [outDec, hardcode_size]
  have : (encode (c, n, lam) : Data).size = esize c + (esize n + esize lam + 1) + 1 := rfl
  omega

theorem Vof_comprStr' (c : Prog) (n lam : ℕ) :
    Vof G U (comprStr G U c n lam) = Verifier.ofSamplerDecider U (G.sampler lam) (outDec G U c n lam) :=
  Vof_comprStr G U c n lam

/-! ## The sampler clauses -/

/-- The dimension and running-time bound of the compressed sampler at `λ(n)`, index `m`, as
a polynomially bounded function of the largest of `m` and `n`. -/
noncomputable def sampZ (z : ℕ) : ℕ := G.bound.eval (z + lamOf z)

theorem polyBounded_sampZ : PolyBounded (sampZ G) :=
  PolyBounded.eval _ (PolyBounded.id.add polyBounded_lamOf)

theorem bound_le_sampZ {m n z : ℕ} (hm : m ≤ z) (hn : n ≤ z) :
    G.bound.eval (m + lamOf n) ≤ sampZ G z :=
  polynomial_eval_mono _ (Nat.add_le_add hm (lamOf_mono hn))

/-- **The sampler clauses**: past a threshold, at every index `m ≥ 2` the compressed sampler at
`λ(n)` has dimension at most `m ^ n` and runs within `m ^ n · (|d| + 1) ^ n`. -/
theorem sampler_clauses : ∃ n₀, ∀ n, n₀ ≤ n → ∀ m, 2 ≤ m →
    (G.sampler (lamOf n)).dim m ≤ m ^ n ∧ (G.sampler (lamOf n)).TimeBoundAt m (m ^ n) n := by
  obtain ⟨n₀, hn₀⟩ := (polyBounded_sampZ G).absorb
  refine ⟨max n₀ G.deg, fun n hn m hm => ?_⟩
  have h1 : G.bound.eval (m + lamOf n) ≤ m ^ n := by
    have := hn₀ n (le_trans (le_max_left _ _) hn) m hm 1 le_rfl
    rw [one_pow, mul_one, mul_one] at this
    exact (bound_le_sampZ G (by omega) (by omega)).trans this
  exact ⟨(G.sampler_dim _ m).trans h1,
    (G.sampler_time (lamOf n) m).mono h1 (le_trans (le_max_right _ _) hn)⟩

/-! ## The size clause -/

/-- The size of the output's verifier, beyond the description `c` it carries, as a function of
`size n`. -/
noncomputable def sizeZ (s : ℕ) : ℕ :=
  G.samplerProg.timeBound.eval (8 * s + 5) + 12 * s +
    (esize (haltProg G U) + 2 * esize U.univ + wrapNodes + 43)

theorem polyBounded_sizeZ : PolyBounded (sizeZ G U) :=
  ((PolyBounded.eval _ ((PolyBounded.id.const_mul 8).add_const 5)).add
    (PolyBounded.id.const_mul 12)).add_const _

/-- The compressed sampler's program at `λ(n)` has size polynomial in `size n`. -/
theorem esize_sampler_le (n : ℕ) :
    esize (G.sampler (lamOf n)).prog ≤ G.samplerProg.timeBound.eval (8 * Nat.size n + 5) := by
  rw [← G.samplerProg_eq]
  exact (G.samplerProg.esize_apply_le (lamOf n)).trans
    (polynomial_eval_mono _ (esize_lamOf_le n))

/-- The output's decider — the wrapper around `outDec` — has size at most
`|c| + sizeZ (size n)`. -/
theorem esize_wrapCore_le (c : Prog) (n : ℕ) :
    esize (wrapCore U.univ (G.sampler (lamOf n)).prog (encode (outDec G U c n (lamOf n)))) ≤
      esize c + sizeZ G U (Nat.size n) := by
  show (encode (wrapCore U.univ (G.sampler (lamOf n)).prog (encode (outDec G U c n (lamOf n)))) :
    Data).size ≤ _
  rw [← dWrapCore_eq, size_dWrapCore]
  have h1 : (encode (G.sampler (lamOf n)).prog : Data).size = esize (G.sampler (lamOf n)).prog := rfl
  have h2 : (encode (outDec G U c n (lamOf n)) : Data).size = esize (outDec G U c n (lamOf n)) := rfl
  have h3 : (encode U.univ : Data).size = esize U.univ := rfl
  have h4 := esize_sampler_le G n
  have h5 := esize_outDec G U c n (lamOf n)
  have h6 := esize_lamOf_le n
  have h7 : esize n ≤ 4 * Nat.size n + 1 := esize_nat_le n
  rw [h1, h2, h3, h5]
  simp only [sizeZ]
  omega

/-- **The size clause**: past a threshold, a description of size at most `n / 2` yields an
output whose verifier has size at most `n`. -/
theorem size_clause : ∃ n₀, ∀ n, n₀ ≤ n → ∀ c : Prog, 2 * esize c ≤ n →
    (Vof G U (comprStr G U c n (lamOf n))).size ≤ n := by
  obtain ⟨n₀, hn₀⟩ := (polyBounded_sizeZ G U).absorb_log 0 1
  refine ⟨n₀, fun n hn c hc => ?_⟩
  have h := hn₀ n hn
  simp only [Nat.zero_add, Nat.one_mul] at h
  rw [Vof_comprStr', Verifier.size]
  refine max_le ?_ ?_
  · exact (esize_sampler_le G n).trans (by simp only [sizeZ] at h ⊢; omega)
  · exact (esize_wrapCore_le G U c n).trans (by omega)


/-! ## The decider clause

The output's decider is the wrapper around `outDec`; its cost on an input `d` at index `m` is
`Prog.wrapCoreCost` with the inner cost `innerBound` below. Both are then bounded by a
polynomially bounded function `decZ` of the largest of the index `m`, the level `n` and the
input size `|d|`, and absorbed. -/

/-- The inner decider's cost at index `m` on an input of size `t`: for a description of size
`s` of a string of length `L`, at level `n` and parameter `lam` of size `l`. The sizes of the
binary numerals `m` and `n` appear as `4 · size + 1`, so that the bound is monotone. -/
noncomputable def innerBound (s n L lam l m t : ℕ) : ℕ :=
  3 * prepBound G U s n L l + 2 * (s + (4 * Nat.size n + 1) + l + 2) +
    3 * ((4 * Nat.size m + 1) + t + 1) +
    U.bound.eval (G.compress.timeBound.eval (fBound G U L n + l + 2) +
      ((4 * Nat.size m + 1) + t + 1) + G.bound.eval (m + lam) * (t + 1) ^ G.deg) + 15

/-- **The inner decider's cost.** On a succinct description `(c, n)` of `x`, `outDec` with
`(c, n, λ)` runs within `innerBound` on every input at every index: the compressed decider's
own time (`GapCompression.decider_time`), simulated by the universal machine, after the
preparation. -/
theorem outDec_cost {c : Prog} {x : BitStr} {n : ℕ} (hsd : IsSuccinctDesc c n x) (lam m : ℕ)
    (d : Data) :
    ∃ r t, t ≤ innerBound G U (esize c) n x.length lam (esize lam) m d.size ∧
      (outDec G U c n lam).Runs (.cons (encode m) d) r t := by
  obtain ⟨r, t₁, ht₁, h₁⟩ := G.decider_time
    ((frozen G U x n).sampler.prog, (frozen G U x n).decider.prog) lam m d
  rw [G.output_decider] at h₁
  obtain ⟨t₂, ht₂, h₂⟩ := U.time_le _ _ _ _ h₁
  obtain ⟨t₃, ht₃, h₃⟩ := haltProg_runs G U hsd lam (d := .cons (encode m) d) h₂
  refine ⟨r, _, ?_, hardcode_time (haltProg_wellScoped G U) h₃⟩
  -- the sizes
  have hcmp : esize (G.compress (((frozen G U x n).sampler.prog, (frozen G U x n).decider.prog),
      lam)) ≤ G.compress.timeBound.eval (fBound G U x.length n + esize lam + 2) := by
    refine (G.compress.esize_apply_le _).trans (polynomial_eval_mono _ ?_)
    have := esize_frozen_le G U x n
    simp only [esize_prod]; omega
  have hP : (encode (c, n, lam) : Data).size = esize c + (esize n + esize lam + 1) + 1 := rfl
  have hP' : esize (c, n, lam) = esize c + (esize n + esize lam + 1) + 1 := rfl
  have hin : (Data.cons (encode m) d).size = esize m + d.size + 1 := rfl
  have hm : esize m ≤ 4 * Nat.size m + 1 := esize_nat_le m
  have hn : esize n ≤ 4 * Nat.size n + 1 := esize_nat_le n
  have ht₂' : t₂ ≤ U.bound.eval (G.compress.timeBound.eval (fBound G U x.length n + esize lam + 2) +
      ((4 * Nat.size m + 1) + d.size + 1) + G.bound.eval (m + lam) * (d.size + 1) ^ G.deg) :=
    ht₂.trans (polynomial_eval_mono _ (by rw [hin]; omega))
  simp only [innerBound]
  omega

/-- **The output's decider, on every input.** -/
theorem outDec_wrap_cost {c : Prog} {x : BitStr} {n : ℕ} (hsd : IsSuccinctDesc c n x) (m : ℕ)
    (d : Data) :
    ∃ r t, t ≤ wrapCoreCost U (G.sampler (lamOf n)) (outDec G U c n (lamOf n))
        (fun m => G.bound.eval (m + lamOf n)) G.deg m
        (innerBound G U (esize c) n x.length (lamOf n) (esize (lamOf n)) m d.size) d.size ∧
      (wrapCore U.univ (G.sampler (lamOf n)).prog (encode (outDec G U c n (lamOf n)))).Runs
        (.cons (encode m) d) r t :=
  wrapCore_cost' U (G.sampler (lamOf n)) (outDec G U c n (lamOf n)) _ G.deg
    (fun m d => G.sampler_time (lamOf n) m d) m _
    (fun d => outDec_cost G U hsd (lamOf n) m d) d

/-! ### Monotonicity and polynomial boundedness of the bounds -/

section Bounds

attribute [local gcongr] polynomial_eval_mono Nat.size_le_size

theorem readIter_mono {s s' n n' L L' : ℕ} (hs : s ≤ s') (hn : n ≤ n') (hL : L ≤ L') :
    readIter U s n L ≤ readIter U s' n' L' := by
  unfold readIter; gcongr

theorem sampBound_mono {L L' : ℕ} (hL : L ≤ L') : sampBound G L ≤ sampBound G L' :=
  polynomial_eval_mono _ (by omega)

theorem wBound_mono {L L' : ℕ} (hL : L ≤ L') : wBound G U L ≤ wBound G U L' := by
  unfold wBound; have := sampBound_mono G hL; omega

theorem kBound_mono {n n' : ℕ} (hn : n ≤ n') : kBound n ≤ kBound n' := by
  unfold kBound; have := Nat.size_le_size hn; omega

theorem fBound_mono {L L' n n' : ℕ} (hL : L ≤ L') (hn : n ≤ n') :
    fBound G U L n ≤ fBound G U L' n' := by
  unfold fBound
  have := sampBound_mono G hL; have := wBound_mono G U hL; have := kBound_mono hn; omega

attribute [local gcongr] readIter_mono sampBound_mono wBound_mono kBound_mono fBound_mono

theorem prepBound_mono {s s' n n' L L' l l' : ℕ} (hs : s ≤ s') (hn : n ≤ n') (hL : L ≤ L')
    (hl : l ≤ l') : prepBound G U s n L l ≤ prepBound G U s' n' L' l' := by
  unfold prepBound; gcongr

attribute [local gcongr] prepBound_mono

theorem innerBound_mono {s s' n n' L L' lam lam' l l' m m' t t' : ℕ} (hs : s ≤ s') (hn : n ≤ n')
    (hL : L ≤ L') (hlam : lam ≤ lam') (hl : l ≤ l') (hm : m ≤ m') (ht : t ≤ t') :
    innerBound G U s n L lam l m t ≤ innerBound G U s' n' L' lam' l' m' t' := by
  unfold innerBound; gcongr

end Bounds

/-! `PolyBounded` for each bound, with every argument the same `z`. -/

section Poly

theorem polyBounded_readIter : PolyBounded fun z => readIter U z z (z + 1) := by
  have hz := PolyBounded.id
  have hL : PolyBounded fun z : ℕ => z + 1 := hz.add_const 1
  have hsz : PolyBounded fun z : ℕ => Nat.size (z + 1) := PolyBounded.size.comp hL
  unfold readIter
  exact (((((PolyBounded.eval _ ((hz.add ((hsz.const_mul 4).add_const 1)).add
    ((hz.add_const 1).mul ((hsz.add_const 1).pow 2)))).add (hz.const_mul 3)).add
    (((hsz.const_mul 4).add_const 1).const_mul 4)).add ((hL.const_mul 4).add_const 1)).add
    ((((hsz.add_const 2).mul (((((hsz.const_mul 4).add_const 1).const_mul 8).add
      (hsz.const_mul 8)).add_const 60))).const_mul 2)).add_const 30

theorem polyBounded_sampBound : PolyBounded fun z => sampBound G (z + 1) :=
  PolyBounded.eval _ (PolyBounded.id.add_const 1 |>.add_const 1)

theorem polyBounded_wBound : PolyBounded fun z => wBound G U (z + 1) := by
  unfold wBound
  exact (((polyBounded_sampBound G).add (PolyBounded.id.add_const 1 |>.add_const 1)).add_const
    (2 * esize U.univ)).add_const wrapNodes

theorem polyBounded_kBound : PolyBounded kBound :=
  (PolyBounded.size.const_mul 4).add_const 5

theorem polyBounded_fBound : PolyBounded fun z => fBound G U (z + 1) z := by
  unfold fBound
  exact ((((polyBounded_sampBound G).add polyBounded_kBound).add_const 53).add
    ((((polyBounded_wBound G U).add polyBounded_kBound).add_const 53)))

/-- The size of `λ(z)`'s encoding, as the bound `8 · size z + 5`. -/
theorem polyBounded_lsize : PolyBounded fun z => 8 * Nat.size z + 5 :=
  (PolyBounded.size.const_mul 8).add_const 5

theorem polyBounded_prepBound :
    PolyBounded fun z => prepBound G U z z (z + 1) (8 * Nat.size z + 5) := by
  have hz := PolyBounded.id
  have hL : PolyBounded fun z : ℕ => z + 1 := hz.add_const 1
  unfold prepBound
  refine ((((((((((hL.mul ((polyBounded_readIter U).add_const 1)).add
    ((hz.add_const 2).mul ((hz.const_mul 4).add_const 14))).add hz).add_const 7).add
    ((hz.add_const 2).mul ((((hz.const_mul 4).add_const 1).add (hz.const_mul 2)).add_const 25))).add
    ((hz.const_mul 4).add_const 1)).add
    (((hz.add_const 3).mul (hz.add_const 26)).add ((hL.const_mul 3).add_const 10))).add
    ((((polyBounded_sampBound G).add (polyBounded_wBound G U)).add (polyBounded_fBound G U)).add
      (PolyBounded.eval _ (((polyBounded_fBound G U).add polyBounded_lsize).add_const 2)))).add
    ((((((hz.const_mul 2).add (((hz.const_mul 4).add_const 1).const_mul 4)).add
      (hL.const_mul 12)).add ((polyBounded_sampBound G).const_mul 2)).add
      ((polyBounded_wBound G U).const_mul 3)).add (polyBounded_kBound.const_mul 6))).add
    ((((polyBounded_fBound G U).const_mul 2).add (polyBounded_lsize.const_mul 2)).add_const 200)).add
    ((hz.const_mul 22).add ((polyBounded_readIter U).add_const 136)) |>.mono
    fun z => by ring_nf; omega

theorem polyBounded_innerBound :
    PolyBounded fun z => innerBound G U z z (z + 1) (lamOf z) (8 * Nat.size z + 5) z z := by
  have hz := PolyBounded.id
  have hsz := PolyBounded.size
  have hm : PolyBounded fun z : ℕ => 4 * Nat.size z + 1 + z + 1 :=
    (((hsz.const_mul 4).add_const 1).add hz).add_const 1
  unfold innerBound
  exact (((((polyBounded_prepBound G U).const_mul 3).add
    ((((hz.add ((hsz.const_mul 4).add_const 1)).add polyBounded_lsize).add_const 2).const_mul 2)).add
    (hm.const_mul 3)).add
    (PolyBounded.eval _ (((PolyBounded.eval _ (((polyBounded_fBound G U).add
      polyBounded_lsize).add_const 2)).add hm).add
      ((PolyBounded.eval _ (hz.add polyBounded_lamOf)).mul ((hz.add_const 1).pow G.deg))))).add_const 15

end Poly


/-! ### The master bound, and the clause -/

section Master

/-- The size of the compressed sampler's program, in `z`. -/
noncomputable def sigZ (z : ℕ) : ℕ := G.samplerProg.timeBound.eval (8 * Nat.size z + 5)
/-- The size of the output's inner decider `outDec`, in `z`. -/
def deltaZ (z : ℕ) : ℕ :=
  esize (haltProg G U) + z + (4 * Nat.size z + 1) + (8 * Nat.size z + 5) + 37
/-- The inner cost, in `z`. -/
noncomputable def iotaZ (z : ℕ) : ℕ :=
  innerBound G U z z (z + 1) (lamOf z) (8 * Nat.size z + 5) z z
/-- `wrapHeadZ`, in `z`. -/
noncomputable def headZ (z : ℕ) : ℕ :=
  sigZ G z + (4 * Nat.size z + 1) + (encode CL.Sampler.Query.dimension : Data).size +
    (4 * sampZ G z + 1) + sampZ G z * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ G.deg +
    U.bound.eval (sigZ G z + ((4 * Nat.size z + 1) + (encode CL.Sampler.Query.dimension : Data).size + 1) +
      sampZ G z * ((encode CL.Sampler.Query.dimension : Data).size + 1) ^ G.deg) +
    (sampZ G z + 2) * ((sampZ G z + 1) * (4 * sampZ G z + 14) + 7 * (4 * sampZ G z + 1) +
      8 * sampZ G z + 90) + 10
/-- **The master bound**: `wrapCoreCost` with every atom replaced by its bound in `z`. -/
noncomputable def decZ (z : ℕ) : ℕ :=
  (60 * headZ G U z ^ 2 + 4) + 2 * (60 * (z + sampZ G z + 30) ^ 2) +
    (2 * (deltaZ G U z + (4 * Nat.size z + 1) + z + 2) +
      U.bound.eval (deltaZ G U z + ((4 * Nat.size z + 1) + z + 1) + iotaZ G U z)) + 20

theorem polyBounded_sigZ : PolyBounded (sigZ G) :=
  PolyBounded.eval _ ((PolyBounded.size.const_mul 8).add_const 5)

theorem polyBounded_deltaZ : PolyBounded (deltaZ G U) :=
  ((((PolyBounded.const _).add PolyBounded.id).add ((PolyBounded.size.const_mul 4).add_const 1)).add
    ((PolyBounded.size.const_mul 8).add_const 5)).add_const 37

theorem polyBounded_iotaZ : PolyBounded (iotaZ G U) := polyBounded_innerBound G U

theorem polyBounded_headZ : PolyBounded (headZ G U) := by
  have hσ := polyBounded_sigZ G
  have hβ := polyBounded_sampZ G
  have hs : PolyBounded fun z : ℕ => 4 * Nat.size z + 1 := (PolyBounded.size.const_mul 4).add_const 1
  unfold headZ
  exact (((((((hσ.add hs).add (PolyBounded.const _)).add ((hβ.const_mul 4).add_const 1)).add
    (hβ.mul (PolyBounded.const _))).add
    (PolyBounded.eval _ ((hσ.add ((hs.add_const _).add_const 1)).add (hβ.mul (PolyBounded.const _))))).add
    ((hβ.add_const 2).mul ((((hβ.add_const 1).mul ((hβ.const_mul 4).add_const 14)).add
      (((hβ.const_mul 4).add_const 1).const_mul 7)).add ((hβ.const_mul 8).add_const 90)))).add_const 10)

theorem polyBounded_decZ : PolyBounded (decZ G U) := by
  have hz := PolyBounded.id
  have hs : PolyBounded fun z : ℕ => 4 * Nat.size z + 1 := (PolyBounded.size.const_mul 4).add_const 1
  have hδ := polyBounded_deltaZ G U
  unfold decZ
  exact (((((polyBounded_headZ G U).pow 2).const_mul 60 |>.add_const 4).add
    (((((hz.add (polyBounded_sampZ G)).add_const 30).pow 2).const_mul 60).const_mul 2)).add
    (((((hδ.add hs).add hz).add_const 2).const_mul 2).add
      (PolyBounded.eval _ ((hδ.add ((hs.add hz).add_const 1)).add (polyBounded_iotaZ G U))))).add_const 20

attribute [local gcongr] polynomial_eval_mono Nat.size_le_size innerBound_mono

/-- **The output's decider cost is below the master bound** at the largest `z` of the index,
the level and the input size. -/
theorem wrapCoreCost_le_decZ {c : Prog} {x : BitStr} {n m t z : ℕ} (hc : esize c ≤ n)
    (hx : x.length ≤ n + 1) (hm : m ≤ z) (hn : n ≤ z) (ht : t ≤ z) :
    wrapCoreCost U (G.sampler (lamOf n)) (outDec G U c n (lamOf n))
        (fun m => G.bound.eval (m + lamOf n)) G.deg m
        (innerBound G U (esize c) n x.length (lamOf n) (esize (lamOf n)) m t) t ≤ decZ G U z := by
  -- the atoms
  have hσ : esize (G.sampler (lamOf n)).prog ≤ sigZ G z :=
    (esize_sampler_le G n).trans (polynomial_eval_mono _ (by have := Nat.size_le_size hn; omega))
  have hem : esize m ≤ 4 * Nat.size z + 1 :=
    (esize_nat_le m).trans (by have := Nat.size_le_size hm; omega)
  have hen : esize n ≤ 4 * Nat.size z + 1 :=
    (esize_nat_le n).trans (by have := Nat.size_le_size hn; omega)
  have hel : esize (lamOf n) ≤ 8 * Nat.size z + 5 :=
    (esize_lamOf_le n).trans (by have := Nat.size_le_size hn; omega)
  have hβ : G.bound.eval (m + lamOf n) ≤ sampZ G z := bound_le_sampZ G hm hn
  have hdim : (G.sampler (lamOf n)).dim m ≤ sampZ G z := (G.sampler_dim _ m).trans hβ
  have hedim : esize ((G.sampler (lamOf n)).dim m) ≤ 4 * sampZ G z + 1 :=
    (esize_nat_le _).trans (by
      have := Nat.size_le.2 (Nat.lt_two_pow_self (n := (G.sampler (lamOf n)).dim m)); omega)
  have hsdim : Nat.size ((G.sampler (lamOf n)).dim m) ≤ sampZ G z :=
    (Nat.size_le.2 (Nat.lt_two_pow_self)).trans hdim
  have hδ : esize (outDec G U c n (lamOf n)) ≤ deltaZ G U z := by
    rw [esize_outDec, deltaZ]; omega
  have hι : innerBound G U (esize c) n x.length (lamOf n) (esize (lamOf n)) m t ≤ iotaZ G U z :=
    innerBound_mono G U (by omega) hn (by omega) (lamOf_mono hn) hel hm ht
  have hcheck : checkCost t ((G.sampler (lamOf n)).dim m) ≤ 60 * (z + sampZ G z + 30) ^ 2 := by
    unfold checkCost; gcongr
  have hhead : wrapHeadZ U (G.sampler (lamOf n)) (fun m => G.bound.eval (m + lamOf n)) G.deg m ≤
      headZ G U z := by
    unfold wrapHeadZ headZ; gcongr
  unfold wrapCoreCost decZ
  gcongr

/-- **The decider clause**: past a threshold, on a succinct description `(c, n)` of a string
of length at most `n + 1` with `2|c| ≤ n`, the output's decider runs within
`m ^ n · (|d| + 1) ^ n` at every index `m ≥ 2`. -/
theorem decider_clause : ∃ n₀, ∀ n, n₀ ≤ n → ∀ (c : Prog) (x : BitStr), 2 * esize c ≤ n →
    IsSuccinctDesc c n x → x.length ≤ n + 1 → ∀ m, 2 ≤ m →
    (Vof G U (comprStr G U c n (lamOf n))).decider.TimeBoundAt m (m ^ n) n := by
  obtain ⟨n₀, hn₀⟩ := (polyBounded_decZ G U).absorb
  refine ⟨n₀, fun n hn c x hc hsd hx m hm d => ?_⟩
  rw [Vof_comprStr']
  show HaltsWithin (wrapCore U.univ (G.sampler (lamOf n)).prog (encode (outDec G U c n (lamOf n))))
    (.cons (encode m) d) _
  obtain ⟨r, t, ht, hrun⟩ := outDec_wrap_cost G U hsd m d
  refine ⟨r, t, ht.trans ?_, hrun⟩
  have hz := hn₀ n hn m hm (d.size + 1) (by omega)
  refine le_trans (wrapCoreCost_le_decZ G U (by omega) hx ?_ ?_ ?_) hz
  · nlinarith
  · nlinarith
  · nlinarith

end Master

/-! ## The output is bounded -/

/-- **The field `isBounded_compr`.** -/
theorem isBounded_comprStr : ∃ n₀, ∀ n, n₀ ≤ n → ∀ (c : Prog) (x : BitStr), 2 * esize c ≤ n →
    IsSuccinctDesc c n x → x.length ≤ n + 1 →
    (Vof G U (comprStr G U c n (lamOf n))).IsBounded n := by
  obtain ⟨nS, hS⟩ := sampler_clauses G
  obtain ⟨nZ, hZ⟩ := size_clause G U
  obtain ⟨nD, hD⟩ := decider_clause G U
  refine ⟨max nS (max nZ nD), fun n hn c x hc hsd hx => ⟨fun m hm => ?_, ?_⟩⟩
  · have h1 := hS n (by omega) m hm
    have h2 := hD n (by omega) c x hc hsd hx m hm
    refine ⟨?_, ?_, h2⟩
    · rw [Vof_comprStr']; exact h1.1
    · rw [Vof_comprStr']; exact h1.2
  · exact hZ n (by omega) c hc

/-! ## The growth of the parameter -/

/-- `size (2n + 1) ≤ size n + 1`. -/
theorem size_two_mul_add_one_le (n : ℕ) : Nat.size (2 * n + 1) ≤ Nat.size n + 1 :=
  Nat.size_le.2 (by have := Nat.lt_size_self n; rw [pow_succ]; omega)

/-- **The field `lam_ge`**: the growth `Verifier.freeze_isBounded` needs of `λ(n)`. -/
theorem lamOf_ge : ∃ n₀, ∀ n, n₀ ≤ n →
    (2 * n + 1) ^ (2 * n + 1) + esize (2 * n + 1) + 4 ≤ 2 ^ lamOf n ∧
    2 * n + 1 + esize (2 * n + 1) + 53 ≤ lamOf n := by
  obtain ⟨n₀, hn₀⟩ := (PolyBounded.id.add_const 60).absorb_log 0 1
  refine ⟨max n₀ 2, fun n hn => ?_⟩
  have h := hn₀ n (le_trans (le_max_left _ _) hn)
  have hn2 : 2 ≤ n := le_trans (le_max_right _ _) hn
  simp only [Nat.zero_add, Nat.one_mul] at h
  have hsq := sq_le_lamOf n
  have hes : esize (2 * n + 1) ≤ 4 * Nat.size n + 5 := by
    have := esize_nat_le (2 * n + 1); have := size_two_mul_add_one_le n; omega
  have hsz : Nat.size n ≤ n := Nat.size_le.2 Nat.lt_two_pow_self
  refine ⟨?_, by nlinarith⟩
  -- `(2n+1)^(2n+1) ≤ 2^((size n + 1)(2n+1))`, and the exponent is below `(n+1)^2 ≤ λ(n)`
  have h1 : (2 * n + 1) ^ (2 * n + 1) ≤ 2 ^ ((Nat.size n + 1) * (2 * n + 1)) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (Nat.size_le.1 (size_two_mul_add_one_le n)).le _
  have h2 : (Nat.size n + 1) * (2 * n + 1) + 1 ≤ (n + 1) ^ 2 := by nlinarith
  have h3 : esize (2 * n + 1) + 4 ≤ (2 * n + 1) ^ (2 * n + 1) := by
    have : (2 * n + 1) ^ 2 ≤ (2 * n + 1) ^ (2 * n + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    nlinarith
  calc (2 * n + 1) ^ (2 * n + 1) + esize (2 * n + 1) + 4
      ≤ 2 * 2 ^ ((Nat.size n + 1) * (2 * n + 1)) := by omega
    _ = 2 ^ ((Nat.size n + 1) * (2 * n + 1) + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ lamOf n := Nat.pow_le_pow_right (by norm_num) (h2.trans hsq)

/-- **The field `ansBound_le`**, from `exists_ansBound_le` at `λ(n) ≥ n + 1`. -/
theorem ansBound_le_lamOf : ∃ n₀, ∀ (x : BitStr) (n : ℕ), n₀ ≤ n → x.length ≤ n + 1 →
    ansBound G x (2 * n + 1) ≤ (2 ^ n) ^ lamOf n := by
  obtain ⟨lam₀, n₀, h⟩ := exists_ansBound_le G
  refine ⟨max lam₀ n₀, fun x n hn hx => h x (lamOf n) n ?_ (le_trans (le_max_right _ _) hn) hx⟩
  have := sq_le_lamOf n
  have := le_trans (le_max_left _ _) hn
  nlinarith

/-! ## The specification, given the compressor's program -/

/-- **The compressor meets its specification**, given a polynomial-time program computing
`comprStr c n (λ(n))` from `(c, n)`. Everything the specification asks is proved here or in
`Halting/Compressor.lean`; the program itself is the last piece of obligation O4. -/
theorem exists_compressorSpec (compr : PolyTimeFun (Prog × ℕ) BitStr)
    (hcompr : ∀ (c : Prog) (n : ℕ), compr (c, n) = comprStr G U c n (lamOf n)) :
    ∃ S : CompressorSpec G U, S.compr = compr ∧ S.lam = lamOf := by
  obtain ⟨nB, hB⟩ := isBounded_comprStr G U
  obtain ⟨nL, hL⟩ := lamOf_ge
  obtain ⟨nA, hA⟩ := ansBound_le_lamOf G
  refine ⟨{
    n₀ := max G.C₀ (max nB (max nL nA))
    C₀_le := le_max_left _ _
    compr := compr
    lam := lamOf
    descLam_compr := fun c n => by rw [hcompr]; exact descLam_comprStr G U c n _
    accepts_compr := fun c x n _ _ hsd _ m x' y' a b => by
      rw [hcompr]; exact comprStr_accepts G U hsd (lamOf n) m x' y' a b
    isBounded_compr := fun c x n hn hc hsd hx _ => by
      rw [hcompr]
      exact hB n (by omega) c x hc hsd hx
    lam_ge := fun n hn => hL n (by omega)
    ansBound_le := fun x n hn hx => hA x n (by omega) hx },
    rfl, rfl⟩

end MIPRE.Halting

end


