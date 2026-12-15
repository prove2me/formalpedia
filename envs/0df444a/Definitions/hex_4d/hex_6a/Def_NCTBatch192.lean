-- Prove2me | Definitions.hex_4d.hex_6a.Def_NCTBatch192
-- name    : NCTBatch192
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:42:08.953764+00:00
-- url     : https://prove2.me/theorems/4d6aa847-b3b1-5b45-89bb-e4f50167f87a
-- title:
--   Parameters and programs for compiling source questions
-- statement:
--   The clock and the source parameters bound the simulation. The field and coordinate programs compute the data needed to read the answers of an auxiliary question.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/SourceCompilerParamsCost.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.SourceCompilerParams, MIPRE.Foundations.Introspection.ClockCompiler, MIPRE.Foundations.Introspection.FieldPolynomialProg, MIPRE.Foundations.Introspection.FieldIndicatorProg, MIPRE.Foundations.Introspection.ReadChainMaps.

import Definitions.hex_5e.hex_bd.Def_NCTBatch159
import Definitions.hex_02.hex_4b.Def_NCTBatch182
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_1f.hex_92.Def_NCTBatch161
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_37.hex_6d.Def_NCTBatch090

/- MIPRE.Foundations.Introspection.SourceCompilerParams -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Executable canonical register and answer bounds

For `R = 2^(lambda*n)`, the paper uses `t = max 2 (lambda*n)`,
`m = 2^(size(c*t+1)-1)`, and `log q = c*size(t-1)+1`.
Here `size(t-1)` is the integer ceiling of `log₂ t`. The universal even
constant `c` is fixed; `lambda` and `n` are binary program inputs.
The output is the binary pair `(Q,R)` with `Q = 2^m * log q`.
-/

noncomputable section

namespace MIPRE.Introspection.SourceCompiler

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program Polynomial

def canonicalLog (lam n : ℕ) : ℕ := max 2 (lam * n)
def registerPower (c lam n : ℕ) : ℕ := 2 ^ ((c * canonicalLog lam n + 1).size - 1)
def fieldBits (c lam n : ℕ) : ℕ := c * (canonicalLog lam n - 1).size + 1
def registerBits (c lam n : ℕ) : ℕ := 2 ^ registerPower c lam n * fieldBits c lam n
def originalBound (lam n : ℕ) : ℕ := 2 ^ (lam * n)

theorem originalBound_eq (lam n : ℕ) : originalBound lam n = (2 ^ n) ^ lam := by
  simp [originalBound, ← pow_mul, Nat.mul_comm]

def affineUnary (c : ℕ) : PolyTimeFun Unary Unary where
  toFun u := unary (c * u.length + 1)
  code := polyProg [1, c]
  closed := polyProg_wellScoped _
  timeBound := (polyProg_runs [1, c]).choose
  computes u := by
    obtain ⟨t, ht, hr⟩ := (polyProg_runs [1, c]).choose_spec u.length []
    refine ⟨t, ht.trans (polynomial_eval_mono _ (length_le_esize_list u)), ?_⟩
    have he : encode u = Data.ofNat u.length := by rw [← unary_length u, encode_unary, length_unary]
    rw [he, encode_unary]
    simpa only [Prog.Runs, Data.polyEval, Nat.mul_zero, Nat.add_zero, Nat.mul_comm, Nat.add_comm] using hr

@[simp] theorem affineUnary_apply (c : ℕ) (u : Unary) :
    affineUnary c u = unary (c * u.length + 1) := rfl

def clampLog : PolyTimeFun Unary Unary :=
  ite (ap₂ leNat (const 2) unaryToBin) (PolyTimeFun.id Unary) (const (unary 2))

theorem clampLog_apply (u : Unary) : clampLog u = unary (max 2 u.length) := by
  by_cases h : 2 ≤ u.length
  · simp [clampLog, PolyTimeFun.ite_apply, h, unary_length]
  · simp [clampLog, PolyTimeFun.ite_apply, h, Nat.max_eq_left (by omega : u.length ≤ 2)]

def unarySize : PolyTimeFun Unary Unary := length.comp (natBits.comp unaryToBin)

theorem unarySize_apply (u : Unary) : unarySize u = unary u.length.size := by
  simp [unarySize, Nat.size_eq_bits_len]

/-- Prepare the binary-power exponent, the original logarithm, and the field bit length. -/
def parameterSeed (c : ℕ) : PolyTimeFun Unary (Unary × Unary × Unary) :=
  (tail.comp (unarySize.comp ((affineUnary c).comp clampLog))).pair
    ((PolyTimeFun.id Unary).pair ((affineUnary c).comp (unarySize.comp (tail.comp clampLog))))

theorem parameterSeed_apply (c : ℕ) (u : Unary) :
    parameterSeed c u = (unary ((c * max 2 u.length + 1).size - 1), u,
      unary (c * (max 2 u.length - 1).size + 1)) := by
  simp [parameterSeed, unarySize_apply, clampLog_apply, unary, List.tail_replicate]

def powerUnaryProg : Prog := .let_ expBitsProg toUnaryProg

theorem powerUnaryProg_closed : powerUnaryProg.WellScoped 1 :=
  ⟨expBitsProg_wellScoped, toUnaryProg_wellScoped.mono (by omega) _⟩

theorem powerUnaryProg_runs (j : ℕ) :
    ∃ t, powerUnaryProg.Runs (.ofNat j) (.ofNat (2 ^ j)) t := by
  obtain ⟨t, _, ht⟩ := expBitsProg_runs j
  obtain ⟨s, _, hs⟩ := toUnaryProg_runs (2 ^ j)
  exact ⟨_, Eval.let_ ht (Eval.append_of_wellScoped hs toUnaryProg_wellScoped _)⟩

/-- Read a raw unary chain by its length; total on arbitrary data. -/
def readUnary : PolyTimeFun Data Unary := length.comp (ofEncodeEq rawList encode_rawList)

theorem readUnary_ofNat (n : ℕ) : readUnary (.ofNat n) = unary n := by
  change unary (rawList (.ofNat n)).length = unary n
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simpa only [Data.ofNat, rawList, List.length_cons] using congrArg (· + 1) ih

def parameterPost : PolyTimeFun (Data × Data) Data :=
  ap₂ treePair (treeHead.comp fst) (ap₂ treePair snd (treeTail.comp fst))

/-- Shift the binary field bit length by the computed unary register power. -/
def registerSizeProg : PolyTimeFun Data ℕ :=
  bitsValue.comp (ap₂ append ((map (const false : PolyTimeFun Unit Bool)).comp
      (readUnary.comp treeHead))
    (natBits.comp (unaryToBin.comp (readUnary.comp treeTail))))

theorem bitsVal_zeros (j : ℕ) (bs : BitStr) :
    bitsVal (List.replicate j false ++ bs) = 2 ^ j * bitsVal bs := by
  induction j with
  | zero => simp
  | succ j ih => simp [List.replicate_succ, bitsVal_cons, ih, Nat.bit_val, pow_succ]; ring

theorem registerSizeProg_apply (m k : ℕ) :
    registerSizeProg (.cons (.ofNat m) (.ofNat k)) = 2 ^ m * k := by
  simp [registerSizeProg, readUnary_ofNat, unary, bitsVal_zeros, bitsVal_bits]

def boundsPost : PolyTimeFun (Data × Data) Data :=
  ap₂ treePair (encoded.comp (registerSizeProg.comp fst)) snd

/-- A fixed program computes the paper's binary `(Q,R)` from binary `(lambda,n)`. -/
def boundsProg (c : ℕ) : Prog :=
  .let_ ClockArithmetic.bothUnary (.let_ mulProg (.let_ (parameterSeed c).code
    (.let_ (callWithContext powerUnaryProg parameterPost)
      (callWithContext expBitsProg boundsPost))))

theorem boundsProg_closed (c : ℕ) : (boundsProg c).WellScoped 1 :=
  ⟨ClockArithmetic.bothUnary_closed, mulProg_wellScoped.mono (by omega) _,
    (parameterSeed c).closed.mono (by omega) _,
    (callWithContext_closed powerUnaryProg_closed parameterPost).mono (by omega) _,
    (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩

theorem boundsProg_runs (c lam n : ℕ) : ∃ time,
    (boundsProg c).Runs (encode (lam, n)) (encode (registerBits c lam n, originalBound lam n)) time := by
  let j := (c * canonicalLog lam n + 1).size - 1
  let k := fieldBits c lam n
  let m := registerPower c lam n
  obtain ⟨t₁, _, h₁⟩ := ClockArithmetic.bothUnary_runs lam n
  obtain ⟨t₂, _, h₂⟩ := mulProg_runs lam n
  obtain ⟨t₃, _, h₃⟩ := (parameterSeed c).computes (unary (lam * n))
  have hs : parameterSeed c (unary (lam * n)) = (unary j, unary (lam * n), unary k) := by
    simp only [parameterSeed_apply, length_unary, canonicalLog, fieldBits, j, k]
  rw [hs] at h₃
  simp only [encode_prod, encode_unary] at h₃
  obtain ⟨t₄, h₄⟩ := powerUnaryProg_runs j
  obtain ⟨t₅, h₅⟩ := callWithContext_runs powerUnaryProg_closed parameterPost _
    (.cons (.ofNat (lam * n)) (.ofNat k)) _ t₄ h₄
  have h₅' : (callWithContext powerUnaryProg parameterPost).Runs
      (.cons (.ofNat j) (.cons (.ofNat (lam * n)) (.ofNat k)))
      (.cons (.ofNat (lam * n)) (.cons (.ofNat m) (.ofNat k))) t₅ := by
    simpa only [parameterPost, ap₂_apply, comp_apply, fst_apply, snd_apply, treeHead_cons,
      treeTail_cons, treePair_apply, m, registerPower, j] using h₅
  obtain ⟨t₆, _, h₆⟩ := expBitsProg_runs (lam * n)
  obtain ⟨t₇, h₇⟩ := callWithContext_runs expBitsProg_wellScoped boundsPost _
    (.cons (.ofNat m) (.ofNat k)) _ t₆ h₆
  have h₇' : (callWithContext expBitsProg boundsPost).Runs
      (.cons (.ofNat (lam * n)) (.cons (.ofNat m) (.ofNat k)))
      (encode (registerBits c lam n, originalBound lam n)) t₇ := by
    simpa only [boundsPost, ap₂_apply, comp_apply, fst_apply, snd_apply, encoded_apply,
      treePair_apply, registerSizeProg_apply, registerBits, originalBound, encode_prod, m, k] using h₇
  exact ⟨_, Eval.let_ h₁ (Eval.append_of_wellScoped (Eval.let_ h₂
    (Eval.append_of_wellScoped (Eval.let_ h₃ (Eval.append_of_wellScoped
      (Eval.let_ h₅' (Eval.append_of_wellScoped h₇'
        (callWithContext_closed expBitsProg_wellScoped boundsPost) _))
      ⟨callWithContext_closed powerUnaryProg_closed parameterPost,
        (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _))
      ⟨(parameterSeed c).closed,
        (callWithContext_closed powerUnaryProg_closed parameterPost).mono (by omega) _,
        (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _))
    ⟨mulProg_wellScoped, (parameterSeed c).closed.mono (by omega) _,
      (callWithContext_closed powerUnaryProg_closed parameterPost).mono (by omega) _,
      (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _)⟩

end MIPRE.Introspection.SourceCompiler

end

end

/- MIPRE.Foundations.Introspection.ClockCompiler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # A binary compiler for the complete clocked source decider

The compiler constructs the actual program syntax from the source description
and binary parameter. Both compilation time and output description size are
polynomial in their encoded lengths, for fixed exponent and universal machine.
-/

noncomputable section

namespace MIPRE.Introspection.ClockSimulation

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping CL.Detyping.Program

def codeConst : PolyTimeFun Data Prog :=
  cast (ap₂ treePair (const (Data.ofNat 6)) (PolyTimeFun.id Data)) Prog.const (by intro d; rfl)

def codeCons : PolyTimeFun (Prog × Prog) Prog :=
  cast (ap₂ treePair (const (Data.ofNat 2))
    (ap₂ treePair (encoded.comp fst) (encoded.comp snd)))
    (fun p => .cons p.1 p.2) (by intro p; rfl)

def codeLet : PolyTimeFun (Prog × Prog) Prog :=
  cast (ap₂ treePair (const (Data.ofNat 4))
    (ap₂ treePair (encoded.comp fst) (encoded.comp snd)))
    (fun p => .let_ p.1 p.2) (by intro p; rfl)

def codeElim : PolyTimeFun (Prog × Prog) Prog :=
  cast (ap₂ treePair (const (Data.ofNat 3)) (ap₂ treePair (const Data.nil)
    (ap₂ treePair (encoded.comp fst) (encoded.comp snd))))
    (fun p => .elim 0 p.1 p.2) (by intro p; rfl)

def codeCall (i : ℕ) : PolyTimeFun Prog Prog :=
  ap₂ codeLet (const (.var i)) (PolyTimeFun.id Prog)

def codeContext : PolyTimeFun (Prog × Prog) Prog :=
  ap₂ codeLet (const fstProg)
    (ap₂ codeLet fst (ap₂ codeLet (const (.cons (callVar 2 sndProg) (.var 0))) snd))

def codeRoute (route : PolyTimeFun Data (Bool × Data)) (post : PolyTimeFun (Data × Data) Data) :
    PolyTimeFun Prog Prog :=
  ap₂ codeLet (const route.code)
    (ap₂ codeElim (const .nil) (ap₂ codeElim (const (.var 1))
      ((codeCall 3).comp (codeContext.comp ((PolyTimeFun.id Prog).pair (const post.code))))))

def clockStageCompiler (k : ℕ) : PolyTimeFun ℕ Prog :=
  (codeRoute ClockProgram.clockRoute treePair).comp (growingClockCompiler k)

def simulationInputCompiler : PolyTimeFun Prog Prog :=
  ap₂ codeElim (const .nil)
    (ap₂ codeCons (const (.var 0))
      (ap₂ codeCons (codeConst.comp encoded) (const (.var 1))))

def reindexStageCompiler : PolyTimeFun Prog Prog :=
  codeContext.comp ((const reindexProg).pair simulationInputCompiler)

/-- An actual ambient compiler for the existing clocked decider program. -/
def compiler (k : ℕ) (U : ClockedUniversalMachine) : PolyTimeFun (Prog × ℕ) Prog :=
  ap₂ codeLet
    (ap₂ codeLet ((clockStageCompiler k).comp snd)
      (ap₂ codeLet (reindexStageCompiler.comp fst) (const U.univT)))
    (const ClockProgram.checkResult.code)

theorem compiler_apply (k : ℕ) (U : ClockedUniversalMachine) (source : Prog) (lam : ℕ) :
    compiler k U (source, lam) = (decider k lam U source).prog := rfl

theorem compiler_runs (k : ℕ) (U : ClockedUniversalMachine) (source : Prog) (lam : ℕ) :
    ∃ time ≤ (compiler k U).timeBound.eval (esize source + esize lam + 1),
      (compiler k U).code.Runs (encode (source, lam)) (encode (decider k lam U source).prog) time :=
  (compiler k U).computes (source, lam)

theorem decider_size_le (k : ℕ) (U : ClockedUniversalMachine) (source : Prog) (lam : ℕ) :
    esize (decider k lam U source).prog ≤
      (compiler k U).timeBound.eval (esize source + esize lam + 1) :=
  (compiler k U).esize_apply_le (source, lam)

/-- The parameter enters both compiler cost and description length through its bits. -/
theorem compiler_binary_bounds (k : ℕ) (U : ClockedUniversalMachine) (source : Prog) (lam : ℕ) :
    esize (decider k lam U source).prog ≤
        (compiler k U).timeBound.eval (esize source + 4 * Nat.size lam + 2) ∧
    ∃ time ≤ (compiler k U).timeBound.eval (esize source + 4 * Nat.size lam + 2),
      (compiler k U).code.Runs (encode (source, lam)) (encode (decider k lam U source).prog) time := by
  have h := polynomial_eval_mono (compiler k U).timeBound
    (show esize source + esize lam + 1 ≤ esize source + 4 * Nat.size lam + 2 by
      have := esize_nat_le lam; omega)
  obtain ⟨time, ht, hr⟩ := compiler_runs k U source lam
  exact ⟨(decider_size_le k U source lam).trans h, time, ht.trans h, hr⟩

end MIPRE.Introspection.ClockSimulation

end
end

/- MIPRE.Foundations.Introspection.FieldPolynomialProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform evaluation of field coefficient vectors

Coefficients are listed in increasing degree order. The program constructs the
field modulus once, then uses Horner's rule. Its ambient polynomial bound also
holds on malformed inputs: every step preserves the modulus and evaluation
point, and the accumulator's bit length can only decrease.

This file does not parse answers or claim correctness of the Pauli decider.
It supplies the arithmetic operation needed by its two line tests.
-/

noncomputable section
namespace MIPRE.Introspection.FieldPolynomialProgram
open Cost Cost.PolyTimeFun Polynomial LowDegree.BinaryPolynomial SAT

/-- Evaluation of a coefficient list in increasing degree order. -/
def evalCoeffs {R : Type*} [Semiring R] (x : R) (coeffs : List R) : R :=
  coeffs.foldr (fun c a => a * x + c) 0

@[simp] theorem evalCoeffs_nil {R : Type*} [Semiring R] (x : R) :
    evalCoeffs x [] = 0 := rfl

@[simp] theorem evalCoeffs_cons {R : Type*} [Semiring R] (x c : R) (coeffs : List R) :
    evalCoeffs x (c :: coeffs) = evalCoeffs x coeffs * x + c := rfl

/-- This is the coefficient-vector evaluation used by the line-test semantics. -/
theorem evalCoeffs_ofFn {R : Type*} [CommSemiring R] (x : R) {n : ℕ}
    (f : Fin n → R) : evalCoeffs x (List.ofFn f) = ∑ i, f i * x ^ (i : ℕ) := by
  induction n with
  | zero => simp [evalCoeffs]
  | succ n ih =>
    rw [List.ofFn_succ, evalCoeffs_cons, ih, Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, Fin.val_succ, pow_succ,
      Finset.sum_mul, mul_assoc]
    exact add_comm _ _

def hornerStep (s : BitStr × BitStr × BitStr) (c : BitStr) :
    BitStr × BitStr × BitStr :=
  (s.1, s.2.1, xorBits (mulReduce s.1 s.2.2 s.2.1) c)

theorem hornerStep_width (s : BitStr × BitStr × BitStr) (c : BitStr) :
    (hornerStep s c).2.2.length ≤ s.2.2.length := by
  change (xorBits (mulReduce s.1 s.2.2 s.2.1) c).length ≤ _
  rw [length_xorBits]
  exact (min_le_left _ _).trans (length_mulReduce_le _ _ _)

theorem fold_hornerStep (l : List BitStr) (s : BitStr × BitStr × BitStr) :
    (l.foldl hornerStep s).1 = s.1 ∧
    (l.foldl hornerStep s).2.1 = s.2.1 ∧
    (l.foldl hornerStep s).2.2.length ≤ s.2.2.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, le_rfl⟩
  | cons c l ih =>
    obtain ⟨hp, hx, ha⟩ := ih (hornerStep s c)
    exact ⟨hp, hx, ha.trans (hornerStep_width s c)⟩

theorem fold_hornerStep_acc (l : List BitStr) (p x a : BitStr) :
    (l.foldl hornerStep (p, x, a)).2.2 =
      l.foldl (fun a c => xorBits (mulReduce p a x) c) a := by
  induction l generalizing a with
  | nil => rfl
  | cons c l ih => exact ih _

def hornerStepProg :
    PolyTimeFun ((BitStr × BitStr × BitStr) × BitStr) (BitStr × BitStr × BitStr) :=
  let p := fst.comp fst
  let x := fst.comp (snd.comp fst)
  let a := snd.comp (snd.comp fst)
  p.pair (x.pair (xorBitsProg.comp
    ((mulReduceProg.comp (p.pair (a.pair x))).pair snd)))

theorem hornerStep_bounded : FoldBounded hornerStepProg (5 * X + 5) := by
  intro l s pre post _
  change esize (pre.foldl hornerStep s) ≤ _
  obtain ⟨hp, hx, ha⟩ := fold_hornerStep pre s
  have hi := length_le_esize_list s.2.2
  have ho := esize_bitStr_le (pre.foldl hornerStep s).2.2
  have hs : esize s = esize s.1 + (esize s.2.1 + esize s.2.2 + 1) + 1 := rfl
  change esize (pre.foldl hornerStep s).1 +
    (esize (pre.foldl hornerStep s).2.1 + esize (pre.foldl hornerStep s).2.2 + 1) + 1 ≤ _
  rw [hp, hx]
  simp only [esize_prod, hs, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

/-- Horner evaluation with an explicit modulus, point and initial accumulator.
The initial accumulator is useful for the correctness induction; ordinary
polynomial evaluation initializes it to the field's zero vector. -/
def hornerFoldProg :
    PolyTimeFun (List BitStr × (BitStr × BitStr × BitStr)) BitStr :=
  congr (((snd.comp snd).comp
      (foldl hornerStepProg (5 * X + 5) hornerStep_bounded)).comp
      ((PolyTimeFun.reverse.comp fst).pair snd))
    (fun z => z.1.foldr (fun c a => xorBits (mulReduce z.2.1 a z.2.2.1) c) z.2.2.2)
    (by
      rintro ⟨l, p, x, a⟩
      change (l.reverse.foldl hornerStep (p, x, a)).2.2 = _
      rw [fold_hornerStep_acc]
      exact List.foldr_eq_foldl_reverse.symm)

/-- One ambient program, uniform in both field width and coefficient count. -/
def shoupHornerProg : PolyTimeFun (Unary × BitStr × List BitStr) BitStr :=
  hornerFoldProg.comp ((snd.comp snd).pair
    ((shoupLowerCoeffs.comp fst).pair
      ((fst.comp snd).pair (shoupZeroProg.comp fst))))

theorem shoupHornerProg_correct (k : ℕ) (hk : 1 ≤ k)
    (x : (shoupBinField k hk).carrier) (coeffs : List (shoupBinField k hk).carrier) :
    shoupHornerProg (unary k, (shoupBinField k hk).toBits x,
      coeffs.map (shoupBinField k hk).toBits) =
      (shoupBinField k hk).toBits (evalCoeffs x coeffs) := by
  change (coeffs.map (shoupBinField k hk).toBits).foldr
    (fun c a => xorBits (mulReduce (shoupLowerCoeffs (unary k)) a
      ((shoupBinField k hk).toBits x)) c) (shoupZeroProg (unary k)) = _
  rw [shoupZeroProg_correct k hk]
  induction coeffs with
  | nil => rfl
  | cons c coeffs ih =>
    rw [List.map_cons, List.foldr_cons, ih]
    change xorBits (shoupMulProg (unary k,
      (shoupBinField k hk).toBits (evalCoeffs x coeffs),
      (shoupBinField k hk).toBits x)) ((shoupBinField k hk).toBits c) = _
    rw [shoupMulProg_encoding, shoupXorBits_correct]
    rfl

/-- Canonical fixed-length vectors evaluate to the expected power sum. -/
theorem shoupHornerProg_ofFn (k : ℕ) (hk : 1 ≤ k) {n : ℕ}
    (x : (shoupBinField k hk).carrier) (f : Fin n → (shoupBinField k hk).carrier) :
    shoupHornerProg (unary k, (shoupBinField k hk).toBits x,
      (shoupBinField k hk).vecBits f) =
      (shoupBinField k hk).toBits (∑ i, f i * x ^ (i : ℕ)) := by
  rw [← evalCoeffs_ofFn]
  simpa only [BinField.vecBits, List.map_ofFn] using shoupHornerProg_correct k hk x (List.ofFn f)

end MIPRE.Introspection.FieldPolynomialProgram
end

end

/- MIPRE.Foundations.Introspection.FieldIndicatorProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Executable multilinear indicator weights

A full Pauli outcome is evaluated by weighting each field entry by its Boolean
cube indicator. This module supplies the uniform weight program, including its
exact connection to `LowDegree.indVec`. No field values or cube points are
tabulated by the program: it scans the supplied coordinate/bit pairs.
-/

noncomputable section
namespace MIPRE.Introspection.FieldIndicatorProgram
open Cost Cost.PolyTimeFun LowDegree LowDegree.BinaryPolynomial SAT

/-- Modular multiplication of canonical field rows computes their product. -/
theorem shoupArithmeticFold_mul_correct (k : ℕ) (hk : 1 ≤ k)
    (values : List (shoupBinField k hk).carrier) (a : (shoupBinField k hk).carrier) :
    arithmeticFold true (shoupLowerCoeffs (unary k)) ((shoupBinField k hk).toBits a)
      (values.map (shoupBinField k hk).toBits) =
      (shoupBinField k hk).toBits (a * values.prod) := by
  induction values generalizing a with
  | nil => simp [arithmeticFold]
  | cons b values ih =>
    rw [List.map_cons, arithmeticFold_cons]
    change arithmeticFold true (shoupLowerCoeffs (unary k))
      (shoupMulProg (unary k, (shoupBinField k hk).toBits a, (shoupBinField k hk).toBits b))
      (values.map (shoupBinField k hk).toBits) = _
    rw [shoupMulProg_encoding, ih, List.prod_cons, mul_assoc]

/-- `x` for a true cube coordinate, and `1-x` for a false coordinate. -/
def factorProg : PolyTimeFun (BitStr × Bool) BitStr :=
  ite snd fst (xorBitsProg.comp ((oneBitsProg.comp fst).pair fst))

theorem factorProg_correct (k : ℕ) (hk : 1 ≤ k)
    (x : (shoupBinField k hk).carrier) (b : Bool) :
    factorProg ((shoupBinField k hk).toBits x, b) =
      (shoupBinField k hk).toBits (if b then x else 1 - x) := by
  cases b with
  | true => rfl
  | false =>
    change xorBits (oneBits ((shoupBinField k hk).toBits x))
      ((shoupBinField k hk).toBits x) = _
    rw [shoupBinField_oneBits k hk _ ((shoupBinField k hk).length_toBits x),
      shoupXorBits_correct, CharTwo.sub_eq_add]
    rfl

/-- The field modulus is computed once for the entire coordinate product. -/
def indicatorProg : PolyTimeFun (Unary × List (BitStr × Bool)) BitStr :=
  (arithmeticFoldProg true).comp
    ((shoupLowerCoeffs.comp fst).pair
      ((oneBitsProg.comp (shoupZeroProg.comp fst)).pair ((map factorProg).comp snd)))

theorem indicatorProg_correct (k : ℕ) (hk : 1 ≤ k)
    (coords : List ((shoupBinField k hk).carrier × Bool)) :
    indicatorProg (unary k, coords.map (fun p => ((shoupBinField k hk).toBits p.1, p.2))) =
      (shoupBinField k hk).toBits ((coords.map (fun p => if p.2 then p.1 else 1 - p.1)).prod) := by
  have hmap :
      (coords.map (fun p => ((shoupBinField k hk).toBits p.1, p.2))).map factorProg =
      (coords.map (fun p => if p.2 then p.1 else 1 - p.1)).map (shoupBinField k hk).toBits := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro p _
    exact factorProg_correct k hk p.1 p.2
  change arithmeticFold true (shoupLowerCoeffs (unary k))
    (oneBits (shoupZeroProg (unary k)))
    ((coords.map (fun p => ((shoupBinField k hk).toBits p.1, p.2))).map factorProg) = _
  rw [hmap, shoupZeroProg_correct k hk,
    shoupBinField_oneBits k hk _ ((shoupBinField k hk).length_toBits 0),
    shoupArithmeticFold_mul_correct, one_mul]

/-- Exact indicator semantics at an arbitrary field point, not only on the cube. -/
theorem indicatorProg_indVec (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (x : Fin m → (shoupBinField k hk).carrier) (y : Fin m → Bool) :
    indicatorProg (unary k, List.ofFn (fun i => ((shoupBinField k hk).toBits (x i), y i))) =
      (shoupBinField k hk).toBits (indVec x y) := by
  have h := indicatorProg_correct k hk (List.ofFn fun i => (x i, y i))
  simpa only [List.map_ofFn, List.prod_ofFn, indVec_apply, Function.comp_def] using h

end MIPRE.Introspection.FieldIndicatorProgram
end

end

/- MIPRE.Foundations.Introspection.ReadChainMaps -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # The dual readout retained along the actual hiding-to-Read chain

The stage and its preceding claimed prefix are fixed before coarse-graining.
Every later hiding edge preserves this same pair, including off-image answers.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Classical
set_option linter.unusedSectionVars false

namespace CLChecks

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem factorOfPrefix_outputPrefix {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) :
    P.factorOfPrefix k (P.outputPrefix k y) = P.factorOfPrefix k y := by
  induction P generalizing T k y with
  | zero => simp
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k =>
      obtain ⟨ha, hb⟩ := proj_outputPrefix_cons hP k y
      simp only [CL.CLFun.factorOfPrefix_cons_succ]
      rw [ha, hb, ih _ (hP.2 _) k _]

theorem factorOfPrefix_subset_prefixRegister (P : CL.CLFun F ι ℓ)
    (k : ℕ) (y : ι → F) :
    P.factorOfPrefix k y ⊆ prefixRegister P (k + 1) y := by
  induction P generalizing k y with
  | zero => simp
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      exact (ih _ k _).trans (subset_union_right (s₁ := S))

end CLChecks

namespace TypedEstimates

variable {PauliType PauliAnswer F ι A : Type*}
  [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The prefix and the dual answer on one fixed stage's selected register. -/
def reportedDual (P : CL.CLFun F ι ℓ) (m : ℕ) :
    AuxType ℓ → ParsedAnswer (ι → F) A PauliAnswer → Option ((ι → F) × (ι → F))
  | .hide _, .hide y yp _ =>
      some (P.outputPrefix m y, CL.proj (P.factorOfPrefix m (P.outputPrefix m y)) yp)
  | .read, .read y yp _ =>
      some (P.outputPrefix m y, CL.proj (P.factorOfPrefix m (P.outputPrefix m y)) yp)
  | _, _ => none

/-- Forgetting only the unused tail of a fine hiding outcome. -/
def hidingForgetTail : Option ((ι → F) × (ι → F) × (ι → F)) →
    Option ((ι → F) × (ι → F)) := Option.map fun p => (p.1, p.2.1)

theorem hidingForgetTail_coarse (P : CL.CLFun F ι ℓ) (j : Fin ℓ)
    (a : ParsedAnswer (ι → F) A PauliAnswer) :
    hidingForgetTail (hidingCoarse P j.val a) = reportedDual P j.val (.hide j) a := by
  cases a <;> rfl

variable [DecidableEq PauliType]
  (L : Bool → CL.CLFun F ι ℓ) (X Z : PauliType)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)

theorem check_hiding_next_dual (w : Bool) (hL : (L w).SupportedOn univ)
    (k j : Fin ℓ) (hk : k.val + 1 = j.val) (m : ℕ) (hm : m ≤ k.val)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.hide w k) (QuestionType.hide w j) a b = true) :
    reportedDual (L w) m (.hide k) a = reportedDual (L w) m (.hide j) b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i y yp x z zp t
  have hc := TypedPredicate.check_hiding_next L X Z projectPauli D DP w k j hk h
  have hp := congrArg ((L w).outputPrefix m) hc.1
  simp only [CLChecks.outputPrefix_outputPrefix hL _ hm] at hp
  have hs : (L w).factorOfPrefix m ((L w).outputPrefix m z) ⊆
      CLChecks.prefixRegister (L w) (k.val + 1) z := by
    rw [CLChecks.factorOfPrefix_outputPrefix hL]
    exact (CLChecks.factorOfPrefix_subset_prefixRegister (L w) m z).trans
      (CLChecks.prefixRegister_mono (L w) z (by omega))
  have hd := congrArg (CL.proj ((L w).factorOfPrefix m ((L w).outputPrefix m z))) hc.2.1
  simp only [CL.proj_proj_of_subset hs] at hd
  simp only [reportedDual, hp, hd]

theorem check_hiding_read_dual (w : Bool) (hL : (L w).SupportedOn univ)
    (k : Fin ℓ) (hk : k.val + 1 = ℓ) (m : ℕ) (hm : m ≤ k.val)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (QuestionType.hide w k) (QuestionType.read w) a b = true) :
    reportedDual (L w) m (.hide k) a = reportedDual (L w) m .read b := by
  have hf := TypedPredicate.check_formats L X Z projectPauli D DP h
  cases a <;> cases b <;> simp [TypedPredicate.fits] at hf
  rename_i y yp x z zp b
  have hc := TypedPredicate.check_hiding_read L X Z projectPauli D DP w k hk h
  have hp := congrArg ((L w).outputPrefix m) hc.1
  have hm' : m ≤ ℓ - 1 := by omega
  simp only [CLChecks.outputPrefix_outputPrefix hL _ hm'] at hp
  have hd : yp = zp := hc.2
  simp only [reportedDual, hp, hd]

@[simp] theorem prefixChainType_read (j : Fin ℓ) :
    prefixChainType j (ℓ - j.val) = .read := by
  have he : j.val + (ℓ - j.val) = ℓ := by omega
  simp [prefixChainType, he]

/-- Every edge up to Read preserves one fixed earlier dual readout. -/
theorem prefixChainType_check_dual (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ) (m : ℕ) (hm : m ≤ j.val) (i : ℕ) (hi : i < ℓ - j.val)
    {a b : ParsedAnswer (ι → F) A PauliAnswer}
    (h : TypedPredicate.check L X Z projectPauli D DP
      (.inr (prefixChainType j i, w)) (.inr (prefixChainType j (i + 1), w)) a b = true) :
    reportedDual (L w) m (prefixChainType j i) a =
      reportedDual (L w) m (prefixChainType j (i + 1)) b := by
  have hp : j.val + i < ℓ := by omega
  by_cases hs : j.val + (i + 1) < ℓ
  · simp only [prefixChainType, dif_pos hp, dif_pos hs] at h ⊢
    exact check_hiding_next_dual L X Z projectPauli D DP w hL _ _
      (by simp; omega) m (by simp; omega) h
  · have he : j.val + (i + 1) = ℓ := by omega
    simp only [prefixChainType, dif_pos hp, dif_neg hs, if_pos he] at h ⊢
    exact check_hiding_read_dual L X Z projectPauli D DP w hL _
      (by simp; omega) m (by simp; omega) h

end TypedEstimates
end MIPRE.Introspection

end

end

/- MIPRE.Foundations.Introspection.TypedPrefixChainEstimate -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The quantitative hiding-prefix chain in the actual typed game

Every earlier reported question prefix propagates from Hide to Introspect.
The error depends quadratically on the number of remaining chain edges and
linearly on the actual ordered-edge count, with no answer-cardinality loss.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the state is a model `Ψ`,
the measurements `MA` are in the first player's algebra and `MB` in the second's, and the
estimates are the first player's state distances `Ψ.stateSqNorm`. The model enters only through
`aux_agreement_estimate`, `same_side_via_common_other` and `hiding_chain_uniform`, each of which
takes it explicitly, so the second player's chain (`TypedPrefixChainBob.lean`) is the same argument
in the swapped model `Ψ.swap`, whose state distance `Ψ.swap.stateSqNorm` is the second player's.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Classical
set_option linter.unusedSectionVars false

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}
variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]
variable
  (E : PauliType → PauliType → Bool) (X Z : PauliType)
  (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
  (projectPauli : PauliAnswer → ι → F)
  (D : (ι → F) → (ι → F) → A → A → Bool)
  (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
    PauliAnswer → PauliAnswer → Bool)
  (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
  (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
  (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
    POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
  {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)

include hΨ hfail

/-- The actual next path edge and the loop at its later endpoint compare
the two Alice prefix measurements with loss `8 |E| ε`. -/
theorem prefix_chain_step_estimate (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ) (m : ℕ) (hm : m ≤ j.val) (i : ℕ) (hi : i < ℓ - j.val + 1) :
    (∑ z, Ψ.stateSqNorm
      (((MA (.inr (prefixChainType j i, w), 0)).map
        (reportedPrefix (L w) m (prefixChainType j i))).op z -
      ((MA (.inr (prefixChainType j (i + 1), w), 0)).map
        (reportedPrefix (L w) m (prefixChainType j (i + 1)))).op z)) ≤
      8 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have h₁ := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail (prefixChainType j i) (prefixChainType j (i + 1)) w w
    (prefixChainType_adj X Z E w j i hi)
    (reportedPrefix (L w) m (prefixChainType j i))
    (reportedPrefix (L w) m (prefixChainType j (i + 1)))
    (fun a b hab => prefixChainType_check L X Z projectPauli D
      (fun p s => DP p s 0 0) w hL j m hm i hi hab)
  have h₂ := aux_agreement_estimate E X Z P (questionCheck L X Z projectPauli D DP)
    Ψ hΨ MA MB hfail (prefixChainType j (i + 1)) (prefixChainType j (i + 1)) w w
    (TypeGraph.adj_self E X Z (.inr (prefixChainType j (i + 1), w)))
    (reportedPrefix (L w) m (prefixChainType j (i + 1)))
    (reportedPrefix (L w) m (prefixChainType j (i + 1)))
    (fun a b hab => congrArg (reportedPrefix (L w) m (prefixChainType j (i + 1)))
      (TypedPredicate.check_consistency L X Z projectPauli D (fun p s => DP p s 0 0) hab))
  have htriangle := same_side_via_common_other Ψ
    (fun z => ((MA (.inr (prefixChainType j i, w), 0)).map
      (reportedPrefix (L w) m (prefixChainType j i))).op z)
    (fun z => ((MA (.inr (prefixChainType j (i + 1), w), 0)).map
      (reportedPrefix (L w) m (prefixChainType j (i + 1)))).op z)
    (fun z => ((MB (.inr (prefixChainType j (i + 1), w), 0)).map
      (reportedPrefix (L w) m (prefixChainType j (i + 1)))).op z)
  linarith only [htriangle, h₁, h₂]

/-- Every prefix present at Hide `j` is close to the same Introspect prefix
on Alice's side, through the actual hiding chain and its consistency loops.
Malformed answers are included as the `none` outcome throughout. -/
theorem hiding_introspect_prefix_estimate (w : Bool) (hL : (L w).SupportedOn univ)
    (j : Fin ℓ) (m : ℕ) (hm : m ≤ j.val) :
    (∑ z, Ψ.stateSqNorm
      (((MA (QuestionType.hide w j, 0)).map
        (reportedPrefix (L w) m (.hide j))).op z -
      ((MA (QuestionType.introspect w, 0)).map
        (reportedPrefix (L w) m .introspect)).op z)) ≤
      ((ℓ - j.val + 1 : ℕ) : ℝ) ^ 2 * (8 * (TypeGraph.edges E X Z ℓ).card * ε) := by
  let Q : ℕ → Option (ι → F) → 𝒜 := fun i z =>
    ((MA (.inr (prefixChainType j i, w), 0)).map
      (reportedPrefix (L w) m (prefixChainType j i))).op z
  have hstep (i : ℕ) (hi : i < ℓ - j.val + 1) :
      (∑ _u : Unit, (1 : ℝ) * ∑ z, Ψ.stateSqNorm (Q i z - Q (i + 1) z)) ≤
        8 * (TypeGraph.edges E X Z ℓ).card * ε := by
    simpa only [Fintype.sum_unique, one_mul, Q] using
      prefix_chain_step_estimate E X Z P L projectPauli D DP Ψ hΨ MA MB hfail w hL j m hm i hi
  have hchain := hiding_chain_uniform Ψ (fun _ : Unit => (1 : ℝ)) (by intro; norm_num)
    (fun i _ z => Q i z) (ℓ - j.val + 1) hstep
  simpa only [Fintype.sum_unique, one_mul, Q, prefixChainType_zero, prefixChainType_end]
    using hchain

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.HidingNormalizer -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Normalizer replacement on the parsed adjacent hiding edge

The test error and conditional relation below are consequences of the actual
parsed game's failure. The remaining inputs are the preceding fine rigidity
estimate and the later prefix marginal estimate used in the induction.

Stated in a bipartite model (Phase 4 of `planning/mipco-track.md`): the strategy is a pair of
POVM families in the two players' algebras, the ideal fine and prefix measurements are families
in the second player's algebra, and the coarse fine operators are `fibSumIn` of the first
player's measurement.
-/

noncomputable section

namespace MIPRE.Introspection.TypedEstimates

open Finset Classical

set_option linter.unusedSectionVars false

variable {𝒞 𝒜 ℬ : Type*} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] [Ring 𝒜] [StarRing 𝒜]
  [Algebra ℂ 𝒜] [Ring ℬ] [StarRing ℬ] [Algebra ℂ ℬ] [PartialOrder 𝒜] [StarOrderedRing 𝒜]
  [PartialOrder ℬ] [StarOrderedRing ℬ]

/-- Relabelling twice is relabelling once (`POVMIn.map_map`, which lives in a module this one
does not import). -/
private theorem povmIn_map_map {R X Y W : Type*} [Ring R] [StarRing R] [PartialOrder R]
    [StarOrderedRing R] [Fintype X] [Fintype Y] [DecidableEq Y] [Fintype W] [DecidableEq W]
    (M : POVMIn X R) (f : X → Y) (g : Y → W) : (M.map f).map g = M.map fun a => g (f a) := by
  refine POVMIn.ext' fun c => ?_
  simp only [POVMIn.map_op, Finset.sum_filter]
  have h : ∀ y, (if g y = c then ∑ x, (if f x = y then M.op x else 0) else 0)
      = ∑ x, if f x = y then (if g y = c then M.op x else 0) else 0 := fun y => by
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_ite_eq univ (f x) (fun y => if g y = c then M.op x else 0),
    if_pos (Finset.mem_univ _)]

/-- Express conditional distance in terms of the fine operators, leaving the
later measurement's map intact. -/
theorem conditionalCoarseDistance_fibSum
    {I O Y Z : Type*}
    [Fintype I] [Fintype O] [DecidableEq O]
    [Fintype Y] [DecidableEq Y] [Fintype Z] [DecidableEq Z]
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (M : POVMIn I 𝒜) (N : POVMIn O ℬ)
    (f : Y → I → Z) (g : O → Y × Z) :
    conditionalCoarseDistance Ψ M N f g =
      ∑ p : Y × Z, Ψ.snorm (Ψ.πB ((N.map g).op p) -
        Ψ.πA (fibSumIn M.op (f p.1) p.2) * Ψ.πB (∑ z, (N.map g).op (p.1, z))) ^ 2 := by
  unfold conditionalCoarseDistance
  apply Finset.sum_congr rfl
  intro p _
  rw [POVMIn.map_op (f p.1) M p.2, fibSumIn]

variable {PauliType PauliAnswer F ι κ A : Type*}
  [Fintype PauliType] [DecidableEq PauliType] [Fintype PauliAnswer]
  [Field F] [Fintype F] [DecidableEq F] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Fintype A] {ℓ : ℕ}

/-- Extract the success probability of an actual adjacent hiding edge from
the game's uniform ordered-edge distribution. -/
theorem hiding_next_condWin_lower
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val) :
    1 - (TypeGraph.edges E X Z ℓ).card * ε ≤
      Ψ.condWin (parsedGame E X Z P L projectPauli D DP) MA MB
        (QuestionType.hide w k, 0) (QuestionType.hide w j, 0) := by
  let G := parsedGame E X Z P L projectPauli D DP
  let q : CL.Detyping.Question (QuestionType PauliType ℓ) κ := (QuestionType.hide w k, 0)
  let r : CL.Detyping.Question (QuestionType PauliType ℓ) κ := (QuestionType.hide w j, 0)
  have hterm := Ψ.sum_mul_condFail_le (G := G) (MA := MA) (MB := MB) hΨ hfail {(q, r)}
  simp only [sum_singleton] at hterm
  change (TypedPresentation.game E X Z ℓ P (questionCheck L X Z projectPauli D DP)).μ
    (.inr (.hide k, w), 0) (.inr (.hide j, w), 0) * Ψ.condFail G MA MB q r ≤ ε at hterm
  rw [TypedPresentation.mu_aux E X Z P (questionCheck L X Z projectPauli D DP)
    (.hide k) (.hide j) w w (TypeGraph.adj_hide_next E X Z w k j hk), inv_mul_eq_div] at hterm
  have hc : (0 : ℝ) < (TypeGraph.edges E X Z ℓ).card := by
    exact_mod_cast (TypeGraph.edges_nonempty E X Z ℓ).card_pos
  have hcond := (div_le_iff₀ hc).mp hterm
  unfold BipartiteModel.condFail at hcond
  change 1 - _ ≤ Ψ.condWin G MA MB q r
  nlinarith

/-- The parsed hiding test supplies conditional consistency after Alice's
answer has already been reduced to the preceding hiding label. -/
theorem hiding_next_guarded_estimate
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε : ℝ} (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (hL : (L w).SupportedOn univ)
    (hMB : IsPVMIn (MB (QuestionType.hide w j, 0)).op) :
    conditionalCoarseDistance Ψ
      ((MA (QuestionType.hide w k, 0)).map (hidingCoarse (L w) k.val))
      (MB (QuestionType.hide w j, 0))
      (hidingNextGuarded (L w) k.val) (hidingNextLater (L w) k.val) ≤
        2 * (TypeGraph.edges E X Z ℓ).card * ε := by
  have hwin := hiding_next_condWin_lower E X Z P L projectPauli D DP Ψ hΨ
    MA MB hfail w k j hk
  have h := conditional_coarse_consistency Ψ hΨ
    (MA (QuestionType.hide w k, 0)) (MB (QuestionType.hide w j, 0)) hMB
    (fun y a => hidingNextGuarded (L w) k.val y (hidingCoarse (L w) k.val a))
    (hidingNextLater (L w) k.val)
    (TypedPredicate.check L X Z projectPauli D (fun p s => DP p s 0 0)
      (QuestionType.hide w k) (QuestionType.hide w j))
    (δ := (TypeGraph.edges E X Z ℓ).card * ε) hwin
    (fun a b hab => hiding_next_accepts_guarded L X Z projectPauli D
      (fun p s => DP p s 0 0) w k j hk hL hab)
  simpa only [conditionalCoarseDistance, povmIn_map_map, mul_assoc] using h

/-- **Actual hiding normalizer step.** Replace the later conditional marginal
by a commuting ideal prefix at error `6 |E| ε + 3 η + 3 εfine`. The keyed map
acts on the preceding fine hiding label, and every parsed answer is included. -/
theorem hiding_next_normalizer_estimate
    (E : PauliType → PauliType → Bool) (X Z : PauliType)
    (P : PauliType → CL.CLFun (ZMod 2) κ 3) (L : Bool → CL.CLFun F ι ℓ)
    (projectPauli : PauliAnswer → ι → F)
    (D : (ι → F) → (ι → F) → A → A → Bool)
    (DP : PauliType → PauliType → (κ → ZMod 2) → (κ → ZMod 2) →
      PauliAnswer → PauliAnswer → Bool)
    (Ψ : BipartiteModel 𝒞 𝒜 ℬ) (hΨ : ‖Ψ.ψ‖ = 1)
    (MA : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) 𝒜)
    (MB : CL.Detyping.Question (QuestionType PauliType ℓ) κ →
      POVMIn (ParsedAnswer (ι → F) A PauliAnswer) ℬ)
    {ε η εfine : ℝ}
    (hfail : 1 - Ψ.povmValue (parsedGame E X Z P L projectPauli D DP) MA MB ≤ ε)
    (w : Bool) (k j : Fin ℓ) (hk : k.val + 1 = j.val)
    (hL : (L w).SupportedOn univ)
    (hMA : IsPVMIn (MA (QuestionType.hide w k, 0)).op)
    (hMB : IsPVMIn (MB (QuestionType.hide w j, 0)).op)
    (ideal : Option ((ι → F) × (ι → F) × (ι → F)) → ℬ)
    (Q : Option (ι → F) → ℬ)
    (hideal : IsPVMIn ideal) (hprefix : IsPVMIn Q)
    (hcomm : ∀ y i, Commute (Q y) (ideal i))
    (hfine : ∑ i, Ψ.xSqNorm
      (((MA (QuestionType.hide w k, 0)).map (hidingCoarse (L w) k.val)).op i)
      (ideal i) ≤ εfine)
    (hnorm : ∑ y, Ψ.snorm (Ψ.πB
      ((∑ z, ((MB (QuestionType.hide w j, 0)).map
        (hidingNextLater (L w) k.val)).op (y, z)) - Q y)) ^ 2 ≤ η) :
    (∑ p, Ψ.snorm
      (Ψ.πB (((MB (QuestionType.hide w j, 0)).map
        (hidingNextLater (L w) k.val)).op p) -
        Ψ.πB (conditionalIdeal ideal Q (hidingNextGuarded (L w) k.val) p)) ^ 2) ≤
      6 * (TypeGraph.edges E X Z ℓ).card * ε + 3 * η + 3 * εfine := by
  let M : POVMIn (Option ((ι → F) × (ι → F) × (ι → F))) 𝒜 :=
    (MA (QuestionType.hide w k, 0)).map (hidingCoarse (L w) k.val)
  let N : POVMIn (Option (ι → F) × Option ((ι → F) × (ι → F) × (ι → F))) ℬ :=
    (MB (QuestionType.hide w j, 0)).map (hidingNextLater (L w) k.val)
  have hm : IsPVMIn M.op := by
    rw [show M.op = _ from funext (POVMIn.map_op (hidingCoarse (L w) k.val)
      (MA (QuestionType.hide w k, 0)))]
    exact hMA.coarse _
  have hc := hiding_next_guarded_estimate E X Z P L projectPauli D DP Ψ hΨ
    MA MB hfail w k j hk hL hMB
  change conditionalCoarseDistance Ψ M (MB (QuestionType.hide w j, 0))
    (hidingNextGuarded (L w) k.val) (hidingNextLater (L w) k.val) ≤ _ at hc
  rw [conditionalCoarseDistance_fibSum] at hc
  have hN (dec : DecidableEq
      (Option (ι → F) × Option ((ι → F) × (ι → F) × (ι → F))))
      (p : Option (ι → F) × Option ((ι → F) × (ι → F) × (ι → F))) :
      (@POVMIn.map ℬ (ParsedAnswer (ι → F) A PauliAnswer) _ _ _ _ _
        (Option (ι → F) × Option ((ι → F) × (ι → F) × (ι → F))) _ dec
        (hidingNextLater (L w) k.val) (MB (QuestionType.hide w j, 0))).op p = N.op p := by
    simp only [N, POVMIn.map_op, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro a _
    by_cases ha : hidingNextLater (L w) k.val a = p
    · simp only [if_pos ha]
    · simp only [if_neg ha]
  simp only [hN] at hc
  have h := conditional_coarse_ideal_replacement Ψ hΨ
    M.op ideal Q N.op (hidingNextGuarded (L w) k.val)
    (α := 2 * (TypeGraph.edges E X Z ℓ).card * ε) (η := η) (ε := εfine)
    hm hideal hprefix hcomm hfine hnorm hc
  exact h.trans_eq (by ring)

end MIPRE.Introspection.TypedEstimates

end

end

/- MIPRE.Foundations.Introspection.AuxiliaryAnswerCoding -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Canonical auxiliary answer coding

Pauli payloads are left as bytes for the separate field-aware parser. The
other three answer shapes use full-register binary vectors and the existing
canonical tuple syntax. Valid raw tuples re-encode exactly, so same-type byte
consistency is exactly consistency of parsed answers.
-/

namespace MIPRE.Introspection.AuxiliaryAnswer
open Cost
variable {P : Type*} {Q ℓ : ℕ}

/-- Encode full register coordinates and preserve the original answer bytes. -/
def bits : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr → BitStr
  | .pauli a => a
  | .pair y a => AnswerParser.pairBits (CL.toBits y) a
  | .read y yp a => AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) a
  | .hide y yp x => AnswerParser.tripleBits (CL.toBits y) (CL.toBits yp) (CL.toBits x)

/-- Total type-directed decoding; the caller checks canonical format first. -/
def decode (Q : ℕ) : QuestionType P ℓ → BitStr →
    ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr
  | .inl _, bs => .pauli bs
  | .inr (.introspect, _), bs | .inr (.sample, _), bs =>
      .pair (CL.ofBits Q (AnswerParser.pairParts Q bs).1) (AnswerParser.pairParts Q bs).2
  | .inr (.read, _), bs =>
      .read (CL.ofBits Q (AnswerParser.tripleParts Q bs).1)
        (CL.ofBits Q (AnswerParser.tripleParts Q bs).2.1) (AnswerParser.tripleParts Q bs).2.2
  | .inr (.hide _, _), bs =>
      .hide (CL.ofBits Q (AnswerParser.tripleParts Q bs).1)
        (CL.ofBits Q (AnswerParser.tripleParts Q bs).2.1)
        (CL.ofBits Q (AnswerParser.tripleParts Q bs).2.2)

/-- Decoding chooses exactly the constructor required by the question. -/
theorem decode_fits (t : QuestionType P ℓ) (bs : BitStr) :
    TypedPredicate.fits t (decode Q t bs) = true := by
  rcases t with p | ⟨t,w⟩
  · rfl
  · cases t <;> rfl

/-- Every correctly tagged parsed answer survives the byte round trip. -/
theorem decode_bits (t : QuestionType P ℓ)
    (a : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (h : TypedPredicate.fits t a = true) : decode Q t (bits a) = a := by
  rcases t with p | ⟨t,w⟩
  · cases a <;> simp_all [TypedPredicate.fits, decode, bits]
  · cases t <;> cases a <;>
      simp_all [TypedPredicate.fits, decode, bits,
        AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _),
        AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _),
        CL.ofBits_toBits]

/-- Canonical syntax and register lengths, with the separate original-answer cutoff. -/
def Valid (Q R : ℕ) : QuestionType P ℓ → BitStr → Prop
  | .inl _, _ => True
  | .inr (.introspect, _), bs | .inr (.sample, _), bs => AnswerParser.pairValid Q R bs
  | .inr (.read, _), bs => AnswerParser.tripleValid Q R false bs
  | .inr (.hide _, _), bs => AnswerParser.tripleValid Q Q true bs

/-- A parser-accepted auxiliary payload is the exact canonical encoding of
its decoded answer, including the full third register of a Hide answer. -/
theorem bits_decode (R : ℕ) (t : QuestionType P ℓ) (bs : BitStr)
    (h : Valid Q R t bs) : bits (decode Q t bs) = bs := by
  rcases t with p | ⟨t,w⟩
  · rfl
  · cases t with
    | introspect | sample =>
      change AnswerParser.pairValid Q R bs at h
      simp only [decode, bits, CL.toBits_ofBits h.2.1]
      exact h.1.symm
    | read =>
      change AnswerParser.tripleValid Q R false bs at h
      simp only [decode, bits, CL.toBits_ofBits h.2.1, CL.toBits_ofBits h.2.2.1]
      exact h.1.symm
    | hide k =>
      change AnswerParser.tripleValid Q Q true bs at h
      have hl : (AnswerParser.tripleParts Q bs).2.2.length = Q := h.2.2.2
      simp only [decode, bits, CL.toBits_ofBits h.2.1, CL.toBits_ofBits h.2.2.1,
        CL.toBits_ofBits hl]
      exact h.1.symm

/-- For a fixed type, byte equality and parsed equality coincide. -/
theorem bits_eq_iff (t : QuestionType P ℓ)
    (a b : ParsedAnswer (Fin Q → CL.𝔽₂) BitStr BitStr)
    (ha : TypedPredicate.fits t a = true) (hb : TypedPredicate.fits t b = true) :
    bits a = bits b ↔ a = b := by
  constructor
  · intro h
    have he := congrArg (decode Q t) h
    simpa only [decode_bits t a ha, decode_bits t b hb] using he
  · rintro rfl
    rfl

end MIPRE.Introspection.AuxiliaryAnswer

end

/- MIPRE.Foundations.Introspection.ClockSimulationCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Runtime of the complete clocked exponential-index simulation -/

noncomputable section

namespace MIPRE.Introspection.ClockSimulation

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping CL.Detyping.Program ClockArithmetic Polynomial

def reindexCost (x : Data) : ℕ :=
  let n := indexReader x
  indexReader.timeBound.eval x.size + unaryCost n + (n + 2) * (4 * n + 20) +
    esize (2 ^ n) + x.size + treeTail.timeBound.eval x.size + 10

theorem reindexProg_runs_cost (x : Data) :
    ∃ time ≤ reindexCost x, reindexProg.Runs x (reindexed x) time := by
  obtain ⟨ti, hti, hi⟩ := indexReader.computes x
  obtain ⟨tu, htu, hu⟩ := toUnaryProg_runs (indexReader x)
  obtain ⟨te, hte, he⟩ := expBitsProg_runs (indexReader x)
  obtain ⟨td, htd, hd⟩ := treeTail.computes x
  refine ⟨_, ?_, Eval.let_ hi (Eval.let_ (Eval.append_of_wellScoped hu toUnaryProg_wellScoped _)
    (Eval.let_ (Eval.append_of_wellScoped he expBitsProg_wellScoped _)
      (Eval.cons (Eval.var_of_get (i := 0) (by simp))
        (callVar_eval (i := 3) treeTail.closed (by simp) hd))))⟩
  change tu ≤ unaryCost (indexReader x) at htu
  change te ≤ (indexReader x + 2) * (4 * indexReader x + 20) at hte
  simp only [esize_data, encode_data] at *
  change ti + (tu + (te + ((esize (2 ^ indexReader x) + 1) + (x.size + 1 + td + 1) + 1) + 1) + 1) + 1 ≤ _
  dsimp only [reindexCost]
  omega

def clockStageCost (k lam : ℕ) (x : Data) : ℕ :=
  let n := indexReader x
  let B := ansBound k lam n
  ClockProgram.clockRoute.timeBound.eval x.size + 3 * esize n + 3 * x.size + (2 * B + 1) +
    (uniformCost k lam n + esize lam + esize n + 3) +
    treePair.timeBound.eval (x.size + (2 * B + 1) + 1) + 18

theorem clockStage_runs_cost (k lam : ℕ) (x : Data) :
    ∃ time ≤ clockStageCost k lam x,
      (clockStage k lam).Runs x (.cons x (.ofNat (ansBound k lam (indexReader x)))) time := by
  obtain ⟨tc, htc, hc⟩ := growingClock_runs k lam (indexReader x)
  obtain ⟨t, ht, hr⟩ := routeOneCall_indirect_cost ClockProgram.clockRoute
    (growingClock k lam).closed treePair x (encode (indexReader x)) x
      (.ofNat (ansBound k lam (indexReader x))) tc rfl hc
  refine ⟨t, ht.trans ?_, hr⟩
  simp only [Data.size_ofNat]
  dsimp only [clockStageCost]
  change _ + tc + _ + _ ≤ _
  have he : (encode (indexReader x)).size = esize (indexReader x) := rfl
  omega

def reindexStageCost (source : Prog) (x : Data) (B : ℕ) : ℕ :=
  2 * x.size + 2 * (2 * B + 1) + (reindexed x).size + reindexCost x +
    ((2 * B + 1) + (reindexed x).size + 1 + (esize source + 4)) + 12

theorem reindexStage_runs_cost (source : Prog) (x : Data) (B : ℕ) :
    ∃ time ≤ reindexStageCost source x B, (reindexStage source).Runs (.cons x (.ofNat B))
      (.cons (.ofNat B) (.cons (encode source) (reindexed x))) time := by
  obtain ⟨tr, htr, hr⟩ := reindexProg_runs_cost x
  obtain ⟨t, ht, hout⟩ := callWithContext_cost reindexProg_closed (simulationInput source)
    x (.ofNat B) (reindexed x) tr hr
  refine ⟨t, ht.trans ?_, hout⟩
  simp only [Data.size_ofNat, simulationInput, eval_add, eval_X, eval_C]
  dsimp only [reindexStageCost]
  omega

def simulationCost (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) (x : Data) : ℕ :=
  let B := ansBound k lam (indexReader x)
  let G := U.bound.eval (B + esize source + (reindexed x).size)
  clockStageCost k lam x + reindexStageCost source x B + G +
    ClockProgram.checkResult.timeBound.eval G + 3

/-- An explicit bound for every input, including malformed indices and queries. -/
theorem decider_haltsWithin (k lam : ℕ) (U : ClockedUniversalMachine) (source : Prog) (x : Data) :
    HaltsWithin (decider k lam U source).prog x (simulationCost k lam U source x) := by
  let B := ansBound k lam (indexReader x)
  let G := U.bound.eval (B + esize source + (reindexed x).size)
  obtain ⟨tc, htc, hc⟩ := clockStage_runs_cost k lam x
  obtain ⟨tr, htr, hr⟩ := reindexStage_runs_cost source x B
  obtain ⟨tu, htu, hu⟩ := U.run source (reindexed x) B
  obtain ⟨tp, htp, hp⟩ := ClockProgram.checkResult.computes (clockedResult source (reindexed x) B)
  have hres : (clockedResult source (reindexed x) B).size ≤ G := hu.size_le.trans htu
  have htpG : tp ≤ ClockProgram.checkResult.timeBound.eval G :=
    htp.trans (polynomial_eval_mono _ hres)
  refine ⟨_, _, ?_, Eval.let_ (Eval.let_ hc (Eval.append_of_wellScoped
    (Eval.let_ hr (Eval.append_of_wellScoped hu U.closed _))
      ⟨reindexStage_closed source, U.closed.mono (by omega) _⟩ _))
    (Eval.append_of_wellScoped hp ClockProgram.checkResult.closed _)⟩
  change tu ≤ G at htu
  change _ ≤ clockStageCost k lam x + reindexStageCost source x B + G +
    ClockProgram.checkResult.timeBound.eval G + 3
  omega

def reindexCostPoly : Polynomial ℕ :=
  let L := 64 * X
  indexReader.timeBound.comp L + unaryCostPoly + (X + 2) * (4 * X + 20) +
    L + L + treeTail.timeBound.comp L + 10

def clockStageCostPoly (k : ℕ) : Polynomial ℕ :=
  let L := 64 * X
  ClockProgram.clockRoute.timeBound.comp L + 3 * (4 * X + 1) + 3 * L + (2 * X + 1) +
    clockCostPoly k + treePair.timeBound.comp (L + (2 * X + 1) + 1) + 18

def reindexStageCostPoly : Polynomial ℕ :=
  let L := 64 * X
  2 * L + 2 * (2 * X + 1) + L + reindexCostPoly +
    ((2 * X + 1) + L + 1 + (X + 4)) + 12

def simulationCostPoly (k : ℕ) (U : ClockedUniversalMachine) : Polynomial ℕ :=
  let G := U.bound.comp (X + X + 64 * X)
  clockStageCostPoly k + reindexStageCostPoly + G +
    ClockProgram.checkResult.timeBound.comp G + 3

theorem reindexCost_le {x : Data} {B : ℕ} (hn : indexReader x ≤ B)
    (hx : x.size ≤ 64 * B) (hout : (reindexed x).size ≤ 64 * B) :
    reindexCost x ≤ reindexCostPoly.eval B := by
  have hi := polynomial_eval_mono indexReader.timeBound hx
  have ht := polynomial_eval_mono treeTail.timeBound hx
  have hu := unaryCost_le hn
  have he := Nat.mul_le_mul (Nat.add_le_add_right hn 2)
    (Nat.add_le_add_right (Nat.mul_le_mul_left 4 hn) 20)
  have hp : esize (2 ^ indexReader x) ≤ 64 * B := by
    change esize (2 ^ indexReader x) + (treeTail x).size + 1 ≤ 64 * B at hout
    omega
  simp only [reindexCostPoly, eval_add, eval_mul, eval_X, eval_ofNat, eval_comp]
  dsimp only [reindexCost]
  omega

theorem clockStageCost_le {k lam : ℕ} {x : Data}
    (hk : 1 ≤ k) (hl : 1 ≤ lam) (hn : 1 ≤ indexReader x)
    (hx : x.size ≤ 64 * ansBound k lam (indexReader x)) :
    clockStageCost k lam x ≤ (clockStageCostPoly k).eval (ansBound k lam (indexReader x)) := by
  obtain ⟨_, hnB, _, _⟩ := clock_arguments_le hk hl hn
  have hi := polynomial_eval_mono ClockProgram.clockRoute.timeBound hx
  have he := esize_le_value hnB
  have hc := growingClock_cost_le hk hl hn
  have hp := polynomial_eval_mono treePair.timeBound
    (Nat.add_le_add_right (Nat.add_le_add_right hx (2 * ansBound k lam (indexReader x) + 1)) 1)
  simp only [clockStageCostPoly, eval_add, eval_mul, eval_X, eval_ofNat, eval_one, eval_comp]
  dsimp only [clockStageCost]
  omega

/-- Uniform polynomial overhead in the budget, once it dominates the source and inputs. -/
theorem simulationCost_le {k lam : ℕ} (U : ClockedUniversalMachine) (source : Prog) (x : Data)
    (hk : 1 ≤ k) (hl : 1 ≤ lam) (hn : 1 ≤ indexReader x)
    (hcode : esize source ≤ ansBound k lam (indexReader x))
    (hx : x.size ≤ 64 * ansBound k lam (indexReader x))
    (hout : (reindexed x).size ≤ 64 * ansBound k lam (indexReader x)) :
    simulationCost k lam U source x ≤ (simulationCostPoly k U).eval (ansBound k lam (indexReader x)) := by
  let B := ansBound k lam (indexReader x)
  obtain ⟨_, hnB, _, _⟩ := clock_arguments_le hk hl hn
  have hri := reindexCost_le hnB hx hout
  have hclock := clockStageCost_le hk hl hn hx
  have hstage : reindexStageCost source x B ≤ reindexStageCostPoly.eval B := by
    simp only [reindexStageCostPoly, eval_add, eval_mul, eval_X, eval_ofNat, eval_one]
    dsimp only [reindexStageCost]
    change (reindexed x).size ≤ 64 * B at hout
    change x.size ≤ 64 * B at hx
    change esize source ≤ B at hcode
    change reindexCost x ≤ reindexCostPoly.eval B at hri
    omega
  have hU : U.bound.eval (B + esize source + (reindexed x).size) ≤
      U.bound.eval (B + B + 64 * B) := polynomial_eval_mono _ (by omega)
  have hcheck := polynomial_eval_mono ClockProgram.checkResult.timeBound hU
  simp only [simulationCostPoly, eval_add, eval_mul, eval_X, eval_ofNat, eval_comp]
  dsimp only [simulationCost]
  change clockStageCost k lam x ≤ (clockStageCostPoly k).eval B at hclock
  change _ ≤ (clockStageCostPoly k).eval B + reindexStageCostPoly.eval B +
    U.bound.eval (B + B + 64 * B) + ClockProgram.checkResult.timeBound.eval
      (U.bound.eval (B + B + 64 * B)) + 3
  dsimp only [B] at *
  omega

theorem legal_input_sizes {k lam n : ℕ} (hk : 1 ≤ k) (hl : 1 ≤ lam) (hn : 1 ≤ n)
    (x y a b : BitStr)
    (hx : x.length ≤ (2 ^ n) ^ lam) (hy : y.length ≤ (2 ^ n) ^ lam)
    (ha : a.length ≤ (2 ^ n) ^ lam) (hb : b.length ≤ (2 ^ n) ^ lam) :
    esize (n, x, y, a, b) ≤ 64 * ansBound k lam n ∧
      esize (2 ^ n, x, y, a, b) ≤ 64 * ansBound k lam n := by
  obtain ⟨_, hnB, _, _⟩ := clock_arguments_le hk hl hn
  have hR : (2 ^ n) ^ lam ≤ ansBound k lam n := by
    rw [← pow_mul]
    apply Nat.pow_le_pow_right (by decide)
    have hm : lam * n + 1 ≤ (lam * n + 1) ^ k := by
      simpa only [pow_one] using Nat.pow_le_pow_right (by omega : 1 ≤ lam * n + 1) hk
    nlinarith
  have hs := legal_query_size_le _ x y a b hx hy ha hb
  have hi := esize_le_value hnB
  have he := esize_nat_le (2 ^ n)
  rw [Nat.size_pow] at he
  have hB : 1 ≤ ansBound k lam n := Nat.one_le_pow _ _ (by decide)
  simp only [esize_prod] at hs ⊢
  omega

/-- A uniform absolute runtime for the entire compiled clocked decider, including
clock generation, index conversion, simulation and the final result check. -/
theorem decider_ansBound_time (k : ℕ) (hk : 1 ≤ k) (U : ClockedUniversalMachine) :
    ∃ C, ∀ (lam n : ℕ) (source : Prog), 1 ≤ lam → 1 ≤ n → esize source ≤ lam →
      ∀ x y a b : BitStr,
      x.length ≤ (2 ^ n) ^ lam → y.length ≤ (2 ^ n) ^ lam →
      a.length ≤ (2 ^ n) ^ lam → b.length ≤ (2 ^ n) ^ lam →
      HaltsWithin (decider k lam U source).prog (encode (n, x, y, a, b)) (ansBound C lam n) := by
  obtain ⟨C, hC⟩ := polynomial_ansBound (simulationCostPoly k U) k
  refine ⟨C, fun lam n source hl hn hsource x y a b hx hy ha hb => ?_⟩
  have hi : indexReader (encode (n, x, y, a, b)) = n := readNat_encode n
  have he : reindexed (encode (n, x, y, a, b)) = encode (2 ^ n, x, y, a, b) :=
    reindexed_cons n (encode (x, y, a, b))
  obtain ⟨hs, hr⟩ := legal_input_sizes hk hl hn x y a b hx hy ha hb
  have hlB := (clock_arguments_le hk hl hn).1
  have hbnd := simulationCost_le U source (encode (n, x, y, a, b)) hk hl
    (by simpa only [hi] using hn) (by simpa only [hi] using hsource.trans hlB)
    (by simpa only [hi, esize] using hs) (by simpa only [hi, he, esize] using hr)
  rw [hi] at hbnd
  obtain ⟨r, time, ht, hrun⟩ := decider_haltsWithin k lam U source (encode (n, x, y, a, b))
  exact ⟨r, time, ht.trans (hbnd.trans (hC lam n hl hn)), hrun⟩

theorem original_decider_ansBound_time (U : ClockedUniversalMachine) :
    ∃ C, ∀ {ℓ lam n : ℕ} (V : Verifier ℓ), V.IsBounded lam → 1 ≤ n →
      ∀ x y a b : BitStr,
      x.length ≤ (2 ^ n) ^ lam → y.length ≤ (2 ^ n) ^ lam →
      a.length ≤ (2 ^ n) ^ lam → b.length ≤ (2 ^ n) ^ lam →
      HaltsWithin (decider 5 lam U V.decider.prog).prog (encode (n, x, y, a, b))
        (ansBound C lam n) := by
  obtain ⟨C, hC⟩ := decider_ansBound_time 5 (by decide) U
  refine ⟨C, fun V hV hn => hC _ _ _ (by have := hV.two_le; omega) hn ?_⟩
  exact (le_max_right V.sampler.size V.decider.size).trans hV.2

end MIPRE.Introspection.ClockSimulation

end
end

/- MIPRE.Foundations.Introspection.FieldTableProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Evaluating a faithfully ordered full Pauli answer

The answer table is ordered by the little-endian binary rank of its Boolean
cube argument. The evaluator scans only the supplied rows, so even a malformed
short answer is processed in polynomial time. On a full canonical table it
computes the low-degree encoding at an arbitrary field point.
-/

noncomputable section
namespace MIPRE.Introspection.FieldTableProgram
open Cost Cost.PolyTimeFun SAT LowDegree FieldIndicatorProgram

/-- The standard little-endian rank of a Boolean cube point. -/
def cubeIndex {m : ℕ} (y : Fin m → Bool) : Fin (2 ^ m) :=
  ⟨bitsVal (List.ofFn y), by simpa using bitsVal_lt (List.ofFn y)⟩

theorem cubeIndex_injective (m : ℕ) : Function.Injective (@cubeIndex m) := by
  intro y z h
  apply List.ofFn_injective
  exact bitsVal_injective (by simp) (congrArg Fin.val h)

/-- A faithful cube enumeration; finite choice is used only for its inverse. -/
def cubeEnumeration (m : ℕ) : (Fin m → Bool) ≃ Fin (2 ^ m) :=
  Equiv.ofBijective cubeIndex
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨cubeIndex_injective m, by simp⟩)

theorem cubeEnumeration_bits {m : ℕ} (y : Fin m → Bool) :
    padBits m (cubeEnumeration m y).val.bits = List.ofFn y := by
  apply bitsVal_injective
  · rw [length_padBits, List.length_ofFn]
    rw [Nat.size_eq_bits_len]
    exact Nat.size_le.mpr (cubeEnumeration m y).isLt
  · rw [bitsVal_padBits, bitsVal_bits]
    rfl

theorem cubeEnumeration_symm_bits {m : ℕ} (i : Fin (2 ^ m)) :
    padBits m i.val.bits = List.ofFn (cubeEnumeration m |>.symm i) := by
  simpa using cubeEnumeration_bits ((cubeEnumeration m).symm i)

/-- One supplied answer row, weighted by the indicator at its binary index. -/
def termProg : PolyTimeFun ((BitStr × ℕ) × (Unary × List BitStr)) BitStr :=
  let row := fst.comp fst
  let index := snd.comp fst
  let width := fst.comp snd
  let point := snd.comp snd
  let cube := padP.comp ((length.comp point).pair (natBits.comp index))
  let weight := indicatorProg.comp (width.pair (zip.comp (point.pair cube)))
  shoupMulProg.comp (width.pair (row.pair weight))

theorem termProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (x : Fin m → (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) (i : Fin (2 ^ m)) :
    termProg (((shoupBinField k hk).toBits a, i.val),
      (unary k, List.ofFn fun j => (shoupBinField k hk).toBits (x j))) =
      (shoupBinField k hk).toBits (a * indVec x ((cubeEnumeration m).symm i)) := by
  have hzip :
      (List.ofFn fun j => (shoupBinField k hk).toBits (x j)).zip
        (List.ofFn ((cubeEnumeration m).symm i)) =
      List.ofFn (fun j => ((shoupBinField k hk).toBits (x j),
        (cubeEnumeration m).symm i j)) := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp
  simp only [termProg, comp_apply, pair_apply, fst_apply, snd_apply,
    length_apply, natBits_apply, padP_apply, zip_apply, length_unary, List.length_ofFn]
  rw [cubeEnumeration_symm_bits, hzip, indicatorProg_indVec, shoupMulProg_encoding]

/-- Width, evaluation point, and supplied answer rows. The range is bounded by
the actual answer length, not by a binary size claimed in the answer. -/
def tableProg : PolyTimeFun (Unary × List BitStr × List BitStr) BitStr :=
  let rows := snd.comp snd
  let indices := range'P.comp ((const 0).pair (length.comp rows))
  let entries := zip.comp (rows.pair indices)
  let terms := (mapWith termProg).comp
    (entries.pair (fst.pair (fst.comp snd)))
  shoupSumProg.comp (fst.pair terms)

theorem tableProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (x : Fin m → (shoupBinField k hk).carrier)
    (h : (Fin m → Bool) → (shoupBinField k hk).carrier) :
    tableProg (unary k, List.ofFn (fun j => (shoupBinField k hk).toBits (x j)),
      List.ofFn (fun i : Fin (2 ^ m) =>
        (shoupBinField k hk).toBits (h ((cubeEnumeration m).symm i)))) =
      (shoupBinField k hk).toBits (MvPolynomial.eval x (ldEnc h)) := by
  classical
  have hzip :
      (List.ofFn fun i : Fin (2 ^ m) =>
        (shoupBinField k hk).toBits (h ((cubeEnumeration m).symm i))).zip
        (List.range' 0 (2 ^ m)) =
      List.ofFn (fun i : Fin (2 ^ m) =>
        ((shoupBinField k hk).toBits (h ((cubeEnumeration m).symm i)), i.val)) := by
    apply List.ext_getElem
    · simp
    · intro j h₁ h₂
      simp
  simp only [tableProg, comp_apply, pair_apply, fst_apply, snd_apply,
    range'P_apply, length_apply, length_unary, List.length_ofFn, zip_apply,
    mapWith_apply, const_apply, hzip, List.map_ofFn, Function.comp_def]
  simp only [termProg_correct]
  have hsum := shoupSumProg_correct k hk
    (List.ofFn fun i : Fin (2 ^ m) =>
      h ((cubeEnumeration m).symm i) * indVec x ((cubeEnumeration m).symm i))
  simp only [List.map_ofFn, Function.comp_def, List.sum_ofFn] at hsum
  rw [hsum]
  congr 1
  rw [ldEnc, map_sum]
  simp only [map_mul, MvPolynomial.eval_C]
  exact (Equiv.sum_comp (cubeEnumeration m).symm
    (fun y => h y * indVec x y))

end MIPRE.Introspection.FieldTableProgram
end

end

/- MIPRE.Foundations.Introspection.FieldGammaProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Computing the Pauli commutation bit

The dot product of the two exponentially long indicator vectors factors as a
product over the supplied coordinates. The program uses this product, followed
by the field trace, and never constructs either indicator vector.
-/

noncomputable section
namespace MIPRE.Introspection.FieldGammaProgram
open Cost Cost.PolyTimeFun SAT LowDegree LowDegree.BinaryPolynomial
  LowDegree.BinaryLinear FieldIndicatorProgram

theorem indPair_eq_prod {K : Type*} [CommRing K] {m : ℕ} (x z : Fin m → K) :
    indPair x z = ∏ i, ((1 - x i) * (1 - z i) + x i * z i) := by
  classical
  have h := Finset.prod_univ_sum (fun _ : Fin m => (Finset.univ : Finset Bool))
    (fun i b => (if b then x i else 1 - x i) * (if b then z i else 1 - z i))
  rw [Fintype.piFinset_univ] at h
  have hsum : ∀ i : Fin m,
      (∑ b : Bool, (if b then x i else 1 - x i) * (if b then z i else 1 - z i)) =
      (1 - x i) * (1 - z i) + x i * z i := by
    intro i
    simp [add_comm]
  rw [Finset.prod_congr rfl fun i _ => hsum i] at h
  rw [indPair]
  rw [Finset.sum_congr rfl fun y _ => by
    rw [indVec_apply, indVec_apply, ← Finset.prod_mul_distrib]]
  exact h.symm

theorem indPair_eq_prod_charTwo {K : Type*} [CommRing K] [CharP K 2]
    {m : ℕ} (x z : Fin m → K) : indPair x z = ∏ i, (1 + x i + z i) := by
  rw [indPair_eq_prod]
  apply Finset.prod_congr rfl
  intro i _
  simp only [CharTwo.sub_eq_add]
  calc
    (1 + x i) * (1 + z i) + x i * z i =
        1 + x i + z i + (x i * z i + x i * z i) := by ring
    _ = _ := by rw [CharTwo.add_self_eq_zero, add_zero]

def pairFactorProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  xorBitsProg.comp
    ((xorBitsProg.comp ((oneBitsProg.comp fst).pair fst)).pair snd)

theorem pairFactorProg_correct (k : ℕ) (hk : 1 ≤ k)
    (x z : (shoupBinField k hk).carrier) :
    pairFactorProg ((shoupBinField k hk).toBits x, (shoupBinField k hk).toBits z) =
      (shoupBinField k hk).toBits (1 + x + z) := by
  change xorBits (xorBits (oneBits ((shoupBinField k hk).toBits x))
    ((shoupBinField k hk).toBits x)) ((shoupBinField k hk).toBits z) = _
  rw [shoupBinField_oneBits k hk _ ((shoupBinField k hk).length_toBits x),
    shoupXorBits_correct, shoupXorBits_correct]

def pairingProg : PolyTimeFun (Unary × List (BitStr × BitStr)) BitStr :=
  (arithmeticFoldProg true).comp
    ((shoupLowerCoeffs.comp fst).pair
      ((oneBitsProg.comp (shoupZeroProg.comp fst)).pair ((map pairFactorProg).comp snd)))

theorem pairingProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (x z : Fin m → (shoupBinField k hk).carrier) :
    pairingProg (unary k,
      List.ofFn fun i => ((shoupBinField k hk).toBits (x i),
        (shoupBinField k hk).toBits (z i))) =
      (shoupBinField k hk).toBits (indPair x z) := by
  have hmap :
      (List.ofFn fun i => ((shoupBinField k hk).toBits (x i),
        (shoupBinField k hk).toBits (z i))).map pairFactorProg =
      (List.ofFn fun i => 1 + x i + z i).map (shoupBinField k hk).toBits := by
    simp only [List.map_ofFn, Function.comp_def, pairFactorProg_correct]
  change arithmeticFold true (shoupLowerCoeffs (unary k))
    (oneBits (shoupZeroProg (unary k)))
    ((List.ofFn fun i => ((shoupBinField k hk).toBits (x i),
      (shoupBinField k hk).toBits (z i))).map pairFactorProg) = _
  rw [hmap, shoupZeroProg_correct k hk,
    shoupBinField_oneBits k hk _ ((shoupBinField k hk).length_toBits 0),
    shoupArithmeticFold_mul_correct, one_mul, List.prod_ofFn, indPair_eq_prod_charTwo]

/-- Width, coordinate pairs, and the two scalar probe multipliers. -/
def gammaProg : PolyTimeFun (Unary × List (BitStr × BitStr) × BitStr × BitStr) Bool :=
  let width := fst
  let pairing := pairingProg.comp (width.pair (fst.comp snd))
  let scalars := shoupMulProg.comp (width.pair (snd.comp snd))
  let value := shoupMulProg.comp (width.pair (scalars.pair pairing))
  shoupTraceBitProg.comp (width.pair value)

theorem gammaProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (x z : Fin m → (shoupBinField k hk).carrier)
    (rX rZ : (shoupBinField k hk).carrier) :
    gammaProg (unary k,
      List.ofFn (fun i => ((shoupBinField k hk).toBits (x i),
        (shoupBinField k hk).toBits (z i))),
      (shoupBinField k hk).toBits rX, (shoupBinField k hk).toBits rZ) =
      bit (acGamma (ZMod 2) x z rX rZ) := by
  simp only [gammaProg, comp_apply, pair_apply, fst_apply, snd_apply]
  rw [pairingProg_correct, shoupMulProg_encoding, shoupMulProg_encoding,
    shoupTraceBitProg_correct]
  rfl

/-- The two-outcome scalar probe used by the point consistency rules. -/
def probeProg : PolyTimeFun (Unary × BitStr × BitStr) Bool :=
  shoupTraceBitProg.comp (fst.pair shoupMulProg)

theorem probeProg_correct (k : ℕ) (hk : 1 ≤ k)
    (a r : (shoupBinField k hk).carrier) :
    probeProg (unary k, (shoupBinField k hk).toBits a, (shoupBinField k hk).toBits r) =
      bit (Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (a * r)) := by
  change shoupTraceBitProg (unary k, shoupMulProg
    (unary k, (shoupBinField k hk).toBits a, (shoupBinField k hk).toBits r)) = _
  rw [shoupMulProg_encoding, shoupTraceBitProg_correct]

end MIPRE.Introspection.FieldGammaProgram
end

end

/- MIPRE.Foundations.Introspection.AdaptiveResidual -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # The actual CL continuation on the unvisited registers

The residual presentation follows a claimed output, including an off-image
one. It acts only on the complement of the registers already visited.
The next local map and register are computed from the original presentation.
-/

noncomputable section

namespace MIPRE.Introspection.CLChecks

open Finset Classical
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Recursively compute the remaining depth, retaining definitional equations. -/
def residualDepth : ℕ → ℕ → ℕ
  | 0, ℓ => ℓ
  | _ + 1, 0 => 0
  | k + 1, ℓ + 1 => residualDepth k ℓ
termination_by structural k _ => k

/-- Continue after `k` reported components; the remaining depth is `ℓ-k`. -/
def residual : {ℓ : ℕ} → CL.CLFun F ι ℓ → (k : ℕ) → (ι → F) →
    CL.CLFun F ι (residualDepth k ℓ)
  | _, P, 0, _ => P
  | _, .zero, _ + 1, _ => .zero
  | _, .cons S _ next, k + 1, y => residual (next (CL.proj S y)) k (CL.proj Sᶜ y)

@[simp] theorem residual_zero (P : CL.CLFun F ι ℓ) (y : ι → F) : residual P 0 y = P := by
  cases P <;> rfl

/-- Every continuation acts only on the coordinates that have not been read. -/
theorem residual_supported {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) :
    (residual P k y).SupportedOn (T \ prefixRegister P k y) := by
  induction P generalizing T k y with
  | zero => cases k <;> trivial
  | cons S L next ih =>
    cases k with
    | zero => simpa only [residual, residualDepth, prefixRegister, sdiff_empty] using hP
    | succ k =>
      have h := ih (CL.proj S y) (hP.2 _) k (CL.proj Sᶜ y)
      simpa only [residual, residualDepth, prefixRegister, sdiff_sdiff, Finset.sup_eq_union] using h

/-- Exact partitioning also survives passing to a continuation. -/
theorem residual_exactlyOn {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.ExactlyOn T) (k : ℕ) (hk : k ≤ ℓ) (y : ι → F) :
    (residual P k y).ExactlyOn (T \ prefixRegister P k y) := by
  induction P generalizing T k y with
  | zero =>
    have hk0 : k = 0 := by omega
    subst k
    simpa only [residual, residualDepth, prefixRegister, sdiff_empty] using hP
  | cons S L next ih =>
    cases k with
    | zero => simpa only [residual, residualDepth, prefixRegister, sdiff_empty] using hP
    | succ k =>
      have h := ih (CL.proj S y) (hP.2 _) k (by omega) (CL.proj Sᶜ y)
      simpa only [residual, residualDepth, prefixRegister, sdiff_sdiff, Finset.sup_eq_union] using h

/-- The first register of the continuation is the original next register. -/
theorem residual_firstFactor (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    (residual P k y).factorOfPrefix 0 0 = P.factorOfPrefix k y := by
  induction P generalizing k y with
  | zero => cases k <;> rfl
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih _ k _

/-- The local linear map at a claimed prefix, with its actual finite-set support. -/
def stageLinear : {ℓ : ℕ} → (P : CL.CLFun F ι ℓ) → (k : ℕ) →
    (y : ι → F) → CL.RegLinear F (P.factorOfPrefix k y)
  | _, .zero, _, _ => 0
  | _, .cons _ L _, 0, _ => L
  | _, .cons S _ next, k + 1, y => stageLinear (next (CL.proj S y)) k (CL.proj Sᶜ y)

theorem stageLinear_toLinearMap (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    (stageLinear P k y).toLinearMap = P.mapOfPrefix k y := by
  induction P generalizing k y with
  | zero => rfl
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih _ k _

theorem factorOfPrefix_subset_support {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) : P.factorOfPrefix k y ⊆ T := by
  induction P generalizing T k y with
  | zero => simp
  | cons S L next ih =>
    cases k with
    | zero => exact hP.1
    | succ k => exact (ih _ (hP.2 _) k _).trans sdiff_subset

/-- This is the minimal residual support required by the product induction. -/
theorem stageFactor_subset_residual {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y : ι → F) :
    P.factorOfPrefix k y ⊆ T \ prefixRegister P k y := by
  have h := factorOfPrefix_subset_support (residual_supported hP k y) 0 0
  rwa [residual_firstFactor] at h

/-- Passing one stage adds exactly its selected register to the prefix. -/
theorem prefixRegister_step (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    prefixRegister P (k + 1) y = prefixRegister P k y ∪ P.factorOfPrefix k y := by
  induction P generalizing k y with
  | zero => cases k <;> simp [prefixRegister]
  | cons S L next ih =>
    cases k with
    | zero => simp [prefixRegister]
    | succ k =>
      simp only [prefixRegister, CL.CLFun.factorOfPrefix_cons_succ, ih]
      exact (union_assoc _ _ _).symm

/-- Mixing removes precisely the current factor, giving the next residual register. -/
theorem residualRegister_step (P : CL.CLFun F ι ℓ) (T : Finset ι)
    (k : ℕ) (y : ι → F) :
    (T \ prefixRegister P k y) \ P.factorOfPrefix k y = T \ prefixRegister P (k + 1) y := by
  rw [prefixRegister_step, sdiff_sdiff]
  rfl

/-- Every next factor is determined by the already reported prefix. -/
theorem stageFactor_congr {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) {y z : ι → F}
    (h : P.outputPrefix k y = P.outputPrefix k z) :
    P.factorOfPrefix k y = P.factorOfPrefix k z := by
  rw [← factorOfPrefix_outputPrefix hP k y, ← factorOfPrefix_outputPrefix hP k z, h]

/-- Adding the selected next linear answer advances the actual sampler prefix. -/
theorem truncate_eval_step {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (x : ι → F) :
    (P.truncate (k + 1)).eval x = (P.truncate k).eval x +
      (stageLinear P k ((P.truncate k).eval x)) x := by
  rw [hP.eval_truncate_eq_sum (k + 1), sum_range_succ,
    ← hP.eval_truncate_eq_sum k]
  congr 1
  rw [← CL.RegLinear.toLinearMap_apply, stageLinear_toLinearMap, hP.mapOfPrefix_eval]

theorem coordinateRestrict_proj {U V : Finset ι} (hUV : U ⊆ V) (x : ι → F) :
    coordinateRestrict U (CL.proj V x) = coordinateRestrict U x := by
  ext j
  exact if_pos (hUV ((Fintype.equivFin U).symm j).property)

set_option backward.isDefEq.respectTransparency false in
/-- The recursive dual answer is exactly the selected coordinate linear
readout, transported back into the original register. -/
theorem dualReadout_stageLinear {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x : ι → F) :
    dualReadout P k y x = coordinateInsert (P.factorOfPrefix k y)
      (CL.lperp (coordinateLinear (stageLinear P k y))
        (coordinateRestrict (P.factorOfPrefix k y) x)) := by
  induction P generalizing T k y x with
  | zero =>
    ext i
    simp [dualReadout, coordinateInsert]
  | cons S L next ih =>
    cases k with
    | zero => rfl
    | succ k => exact ih _ (hP.2 _) k _ x

end MIPRE.Introspection.CLChecks

end

end

/- MIPRE.Foundations.Introspection.SourceCompilerParamsCost -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Explicit runtime of canonical parameter generation -/

noncomputable section

namespace MIPRE.Introspection.SourceCompiler

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program ClockArithmetic

def exponentBitsCost (j : ℕ) : ℕ := (j+2)*(4*j+20)
def powerUnaryCost (j : ℕ) : ℕ := exponentBitsCost j + unaryCost (2^j) + 1

theorem powerUnaryProg_runs_cost (j : ℕ) : ∃ t ≤ powerUnaryCost j,
    powerUnaryProg.Runs (.ofNat j) (.ofNat (2^j)) t := by
  obtain ⟨t,ht,hr⟩ := expBitsProg_runs j
  obtain ⟨s,hs,hsr⟩ := toUnaryProg_runs (2^j)
  refine ⟨_,?_,Eval.let_ hr (Eval.append_of_wellScoped hsr toUnaryProg_wellScoped _)⟩
  change t ≤ exponentBitsCost j at ht
  change s ≤ unaryCost (2^j) at hs
  exact Nat.add_le_add_right (Nat.add_le_add ht hs) 1

def contextCost (post : PolyTimeFun (Data × Data) Data) (a ctx r : Data) (t : ℕ) : ℕ :=
  2*a.size + 2*ctx.size + r.size + t + post.timeBound.eval (ctx.size+r.size+1) + 12

def boundsCost (c lam n : ℕ) : ℕ :=
  let u := lam*n
  let j := (c*canonicalLog lam n+1).size-1
  let m := registerPower c lam n
  let k := fieldBits c lam n
  unaryCost lam + unaryCost n + esize lam + esize n + 2*lam + 2*n + 20 +
    mulCost lam n + (parameterSeed c).timeBound.eval (2*u+1) +
    contextCost parameterPost (.ofNat j) (.cons (.ofNat u) (.ofNat k)) (.ofNat m)
      (powerUnaryCost j) +
    contextCost boundsPost (.ofNat u) (.cons (.ofNat m) (.ofNat k)) (encode (2^u))
      (exponentBitsCost u) + 4

theorem boundsProg_runs_cost (c lam n : ℕ) : ∃ time ≤ boundsCost c lam n,
    (boundsProg c).Runs (encode (lam,n)) (encode (registerBits c lam n,originalBound lam n)) time := by
  let j := (c*canonicalLog lam n+1).size-1
  let k := fieldBits c lam n
  let m := registerPower c lam n
  obtain ⟨t₁,ht₁,h₁⟩ := bothUnary_runs lam n
  obtain ⟨t₂,ht₂,h₂⟩ := mulProg_runs lam n
  obtain ⟨t₃,ht₃,h₃⟩ := (parameterSeed c).computes (unary (lam*n))
  have hs : parameterSeed c (unary (lam*n)) = (unary j,unary (lam*n),unary k) := by
    simp only [parameterSeed_apply,length_unary,canonicalLog,fieldBits,j,k]
  rw [hs] at h₃
  simp only [encode_prod,encode_unary] at h₃
  obtain ⟨t₄,ht₄,h₄⟩ := powerUnaryProg_runs_cost j
  obtain ⟨t₅,ht₅,h₅⟩ := callWithContext_cost powerUnaryProg_closed parameterPost _
    (.cons (.ofNat (lam*n)) (.ofNat k)) _ t₄ h₄
  have h₅' : (callWithContext powerUnaryProg parameterPost).Runs
      (.cons (.ofNat j) (.cons (.ofNat (lam*n)) (.ofNat k)))
      (.cons (.ofNat (lam*n)) (.cons (.ofNat m) (.ofNat k))) t₅ := by
    simpa only [parameterPost,ap₂_apply,comp_apply,fst_apply,snd_apply,treeHead_cons,
      treeTail_cons,treePair_apply,m,registerPower,j] using h₅
  obtain ⟨t₆,ht₆,h₆⟩ := expBitsProg_runs (lam*n)
  obtain ⟨t₇,ht₇,h₇⟩ := callWithContext_cost expBitsProg_wellScoped boundsPost _
    (.cons (.ofNat m) (.ofNat k)) _ t₆ h₆
  have h₇' : (callWithContext expBitsProg boundsPost).Runs
      (.cons (.ofNat (lam*n)) (.cons (.ofNat m) (.ofNat k)))
      (encode (registerBits c lam n,originalBound lam n)) t₇ := by
    simpa only [boundsPost,ap₂_apply,comp_apply,fst_apply,snd_apply,encoded_apply,
      treePair_apply,registerSizeProg_apply,registerBits,originalBound,encode_prod,m,k] using h₇
  refine ⟨_,?_,Eval.let_ h₁ (Eval.append_of_wellScoped (Eval.let_ h₂
    (Eval.append_of_wellScoped (Eval.let_ h₃ (Eval.append_of_wellScoped
      (Eval.let_ h₅' (Eval.append_of_wellScoped h₇'
        (callWithContext_closed expBitsProg_wellScoped boundsPost) _))
      ⟨callWithContext_closed powerUnaryProg_closed parameterPost,
        (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _))
      ⟨(parameterSeed c).closed,
        (callWithContext_closed powerUnaryProg_closed parameterPost).mono (by omega) _,
        (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _))
    ⟨mulProg_wellScoped,(parameterSeed c).closed.mono (by omega) _,
      (callWithContext_closed powerUnaryProg_closed parameterPost).mono (by omega) _,
      (callWithContext_closed expBitsProg_wellScoped boundsPost).mono (by omega) _⟩ _)⟩
  change t₂ ≤ mulCost lam n at ht₂
  change t₆ ≤ exponentBitsCost (lam*n) at ht₆
  simp only [esize_unary] at ht₃
  dsimp only [boundsCost,contextCost]
  change _ ≤ _ + _ + _ +
    (2*(Data.ofNat j).size + 2*(Data.cons (.ofNat (lam*n)) (.ofNat k)).size +
      (Data.ofNat m).size + powerUnaryCost j +
      parameterPost.timeBound.eval ((Data.cons (.ofNat (lam*n)) (.ofNat k)).size+(Data.ofNat m).size+1)+12) +
    (2*(Data.ofNat (lam*n)).size + 2*(Data.cons (.ofNat m) (.ofNat k)).size +
      (encode (2^(lam*n))).size + exponentBitsCost (lam*n) +
      boundsPost.timeBound.eval ((Data.cons (.ofNat m) (.ofNat k)).size+(encode (2^(lam*n))).size+1)+12) + 4
  have hm : 2^j = m := rfl
  rw [hm] at ht₅
  omega

end MIPRE.Introspection.SourceCompiler

end

end


