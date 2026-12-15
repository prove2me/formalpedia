-- Prove2me | Definitions.hex_dc.hex_30.Def_NCTBatch191
-- name    : NCTBatch191
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:42:14.649101+00:00
-- url     : https://prove2.me/theorems/dc30234a-1ee9-5269-855b-a5bdd240c5ef
-- title:
--   Computing a self-dual normal basis
-- statement:
--   The finite-field construction produces a self-dual normal basis under the prescribed degree conditions. The effective choice fixes the coordinates required by the verifier.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/PauliStageProg.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.EffectiveSelfDual, MIPRE.Foundations.Introspection.LineRepresentativeProg, MIPRE.Foundations.Introspection.HonestHidingChecks, MIPRE.Foundations.Introspection.HonestHidingProducts, MIPRE.Foundations.Introspection.SourceCompilerGuard.

import Definitions.hex_02.hex_4b.Def_NCTBatch182
import Definitions.hex_9f.hex_d9.Def_NCTBatch107
import Definitions.hex_ef.hex_74.Def_NCTBatch183
import Definitions.hex_44.hex_a4.Def_NCTBatch157
import Definitions.hex_ea.hex_fd.Def_NCTBatch168
import Definitions.hex_69.hex_43.Def_NCTBatch096
import Definitions.hex_7b.hex_65.Def_NCTBatch086
import Definitions.hex_37.hex_6d.Def_NCTBatch090

/- MIPRE.Foundations.SAT.EffectiveSelfDual -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Effective self-dualization of a supplied normal basis -/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryLinear

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Apply a binary matrix to the columns of a supplied field basis. -/
def shoupChangedVectors (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (H : Matrix (Fin k) (Fin k) (ZMod 2)) : Fin k → (shoupBinField k hk).carrier :=
  fun i => ∑ j, H j i • b j

/-- Basis changes transform the trace Gram matrix by the usual congruence. -/
theorem shoupChangedVectors_gram (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (H : Matrix (Fin k) (Fin k) (ZMod 2)) :
    shoupTraceGram k hk (shoupChangedVectors k hk b H) =
      H.transpose * shoupTraceGram k hk b * H := by
  ext i j
  simp only [shoupTraceGram, shoupChangedVectors, Finset.sum_mul, Finset.mul_sum,
    smul_mul_assoc, mul_smul_comm, map_sum, map_smul, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- An identity trace Gram matrix proves linear independence. -/
theorem shoupTraceGram_one_linearIndependent (k : ℕ) (hk : 1 ≤ k)
    (v : Fin k → (shoupBinField k hk).carrier) (hv : shoupTraceGram k hk v = 1) :
    LinearIndependent (ZMod 2) v := by
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have h := congrArg (fun a => Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (a * v j)) hc
  simp only [Finset.sum_mul, smul_mul_assoc, map_sum, map_smul, smul_eq_mul,
    zero_mul, map_zero] at h
  have hg (i : Fin k) : Algebra.trace (ZMod 2) (shoupBinField k hk).carrier (v i * v j) =
      if i = j then 1 else 0 := congrArg (fun A => A i j) hv
  simpa only [hg, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ,
    if_true] using h

/-- A circulant change of coordinates preserves the orbit form of a normal basis. -/
theorem shoupChangedVectors_normal (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) (h : Fin k → ZMod 2) :
    ∃ a, ∀ i : Fin k, shoupChangedVectors k hk b (Matrix.circulant h) i = a ^ (2 ^ i.val) := by
  obtain ⟨a, ha⟩ := hb
  have hb' (j : Fin k) : b j = shoupFrobeniusCycle k hk (Multiplicative.ofAdd j) a := by
    rw [ha, shoupFrobeniusCycle_apply]
    simp
  have hact (i j : Fin k) :
      shoupFrobeniusCycle k hk (Multiplicative.ofAdd i) (b j) = b (j + i) := by
    rw [hb', hb', ← AlgEquiv.mul_apply, ← map_mul]
    have he : Multiplicative.ofAdd i * Multiplicative.ofAdd j =
        Multiplicative.ofAdd (j + i) := congrArg Multiplicative.ofAdd (add_comm i j)
    rw [he]
  refine ⟨shoupChangedVectors k hk b (Matrix.circulant h) 0, fun i => ?_⟩
  rw [← shoupFrobeniusCycle_apply k hk i]
  simp only [shoupChangedVectors, Matrix.circulant_apply, sub_zero, map_sum,
    map_smul, hact]
  symm
  apply Fintype.sum_bijective (fun j : Fin k => j + i) (Equiv.addRight i).bijective
  intro j
  simp

/-- The self-dualizing vectors computed from a supplied normal basis. -/
def shoupSelfDualVectors (k : ℕ) (hk : 1 ≤ k) [NeZero k]
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier) :
    Fin k → (shoupBinField k hk).carrier :=
  shoupChangedVectors k hk b (inverseRootMatrix (shoupTraceGram k hk b))

theorem shoupSelfDualVectors_gram (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) : shoupTraceGram k hk (shoupSelfDualVectors k hk b) = 1 := by
  rw [shoupSelfDualVectors, shoupChangedVectors_gram]
  exact shoupNormalGram_selfDualize k hk hodd b hb

/-- Self-dualization gives an actual basis with exactly the computed vectors. -/
def shoupSelfDualBasis (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier :=
  basisOfLinearIndependentOfCardEqFinrank
    (shoupTraceGram_one_linearIndependent k hk _ (shoupSelfDualVectors_gram k hk hodd b hb))
    (by simp [shoupBinField_finrank k hk])

theorem shoupSelfDualBasis_apply (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) (i : Fin k) :
    shoupSelfDualBasis k hk hodd b hb i = shoupSelfDualVectors k hk b i := by
  rw [shoupSelfDualBasis, coe_basisOfLinearIndependentOfCardEqFinrank]

theorem shoupSelfDualBasis_selfDual (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) : IsSelfDualBasis (shoupSelfDualBasis k hk hodd b hb) := by
  intro i j
  rw [shoupSelfDualBasis_apply, shoupSelfDualBasis_apply]
  exact congrArg (fun A => A i j) (shoupSelfDualVectors_gram k hk hodd b hb)

theorem shoupSelfDualBasis_normal (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) : IsNormalBasis (shoupSelfDualBasis k hk hodd b hb) := by
  obtain ⟨a, ha⟩ := shoupChangedVectors_normal k hk b hb
    (fun i => inverseMatrix (shoupTraceGram k hk b) (i + i) 0)
  refine ⟨a, fun i => ?_⟩
  rw [shoupSelfDualBasis_apply]
  simpa only [shoupSelfDualVectors, inverseRootMatrix, Fintype.card_fin, ZMod.card] using ha i

/-- Polynomial-basis coordinates of the changed family are the matrix product columns. -/
theorem shoupChangedVectors_encoding (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (H : Matrix (Fin k) (Fin k) (ZMod 2)) (j : Fin k) :
    (shoupBinField k hk).toBits (shoupChangedVectors k hk b H j) =
      vectorBits ((shoupBasisMatrix k hk b * H).col j) := by
  rw [← shoupCoordinateEquiv_encoding]
  congr 1
  funext i
  simp only [shoupChangedVectors, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Matrix.col_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro r _
  rw [shoupBasisMatrix, LinearMap.toMatrix_apply]
  exact mul_comm _ _

/-- Construct and apply the inverse Gram square root, returning the new basis vectors. -/
def shoupSelfDualizeProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  let root := inverseRootMatrixProg.comp (PolyTimeFun.fst.pair shoupTraceGramProg)
  let product := mulBitsProg.comp (PolyTimeFun.fst.pair (transposeBitsProg.pair root))
  transposeBitsProg.comp (PolyTimeFun.fst.pair product)

/-- Every output vector is the canonical encoding of the constructed self-dual normal basis. -/
theorem shoupSelfDualizeProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (hb : IsNormalBasis b) :
    shoupSelfDualizeProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))) =
      List.ofFn (fun i => (shoupBinField k hk).toBits (shoupSelfDualBasis k hk hodd b hb i)) := by
  change transposeBits (unary k).length (mulBits (unary k).length
    (transposeBits (unary k).length (List.ofFn (fun i => (shoupBinField k hk).toBits (b i))))
    (inverseRootMatrixProg (unary k, shoupTraceGramProg
      (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)))))) = _
  rw [length_unary, shoupBasisMatrix_encoding, shoupTraceGramProg_correct,
    inverseRootMatrixProg_correct hodd, mulBits_matrixBits, transposeBits_matrixBits]
  apply congrArg List.ofFn
  funext i
  rw [shoupSelfDualBasis_apply]
  exact (shoupChangedVectors_encoding k hk b _ i).symm

/-- The complete change of basis, including its Gram inverse, has polynomial runtime. -/
theorem shoupSelfDualizeProg_time_le : ∃ R : Polynomial ℕ, ∀ k : ℕ, ∀ hk : 1 ≤ k,
    ∀ b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier,
    ∃ t ≤ R.eval k, shoupSelfDualizeProg.code.Runs
      (encode (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))))
      (encode (shoupSelfDualizeProg
        (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))))) t := by
  refine ⟨shoupSelfDualizeProg.timeBound.comp
    (4 * Polynomial.X ^ 2 + 4 * Polynomial.X + 3), fun k hk b => ?_⟩
  obtain ⟨t, ht, hr⟩ := shoupSelfDualizeProg.computes
    (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)))
  refine ⟨t, ht.trans ?_, hr⟩
  have hs : esize (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i))) ≤
      4 * k ^ 2 + 4 * k + 3 := by
    rw [esize_prod, esize_unary]
    have h := esize_shoupBasis k hk b
    nlinarith
  simpa using polynomial_eval_mono shoupSelfDualizeProg.timeBound hs

end MIPRE.SAT

end

end

/- MIPRE.Foundations.Introspection.LineRepresentativeProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Uniform executable line representatives

The program selects the first nonzero direction coordinate, divides the point
coordinate by it, and subtracts that multiple of the direction. Selection,
inversion, multiplication and the coordinate scan are actual ambient programs.
The raw program is polynomial-time and total on every input; correctness is
stated on canonical encodings in the constructed Shoup field.
-/

noncomputable section
namespace MIPRE.Introspection.LineProgram
open Cost Cost.PolyTimeFun Polynomial LowDegree LowDegree.BinaryLinear SAT

def firstPair {F : Type*} [Zero F] [DecidableEq F] (l : List (F × F)) : F × F :=
  l.foldr (fun a s => if a.2 ≠ 0 then a else s) (0, 0)

theorem firstPair_getD {F : Type*} [Zero F] [DecidableEq F]
    (l : List (F × F)) (j : ℕ)
    (hj : (l.getD j (0, 0)).2 ≠ 0)
    (hprev : ∀ i < j, (l.getD i (0, 0)).2 = 0) :
    firstPair l = l.getD j (0, 0) := by
  induction l generalizing j with
  | nil => simp at hj
  | cons a l ih =>
    cases j with
    | zero => simpa [firstPair] using (if_pos (by simpa using hj) :
        (if a.2 ≠ 0 then a else firstPair l) = a)
    | succ j =>
      have ha : a.2 = 0 := by simpa using hprev 0 (by omega)
      have hj' : (l.getD j (0, 0)).2 ≠ 0 := by simpa using hj
      have hp : ∀ i < j, (l.getD i (0, 0)).2 = 0 := by
        intro i hi
        simpa using hprev (i + 1) (by omega)
      simpa [firstPair, ha] using ih j hj' hp

theorem firstPair_ofFn {F : Type*} [Zero F] [DecidableEq F] {n : ℕ}
    (u v : Fin n → F) (hv : ∃ j, v j ≠ 0) :
    firstPair (List.ofFn fun i => (u i, v i)) =
      (u (Fin.find (fun j => v j ≠ 0) hv), v (Fin.find (fun j => v j ≠ 0) hv)) := by
  let j := Fin.find (fun j => v j ≠ 0) hv
  have he : ∀ i : Fin n,
      (List.ofFn (fun i => (u i, v i))).getD i.val (0, 0) = (u i, v i) := by
    intro i
    simp [List.getD_eq_getElem?_getD, i.isLt]
  rw [← he j]
  apply firstPair_getD
  · rw [he]
    exact Fin.find_spec hv
  · intro i hi
    have hin : i < n := hi.trans j.isLt
    rw [he ⟨i, hin⟩]
    exact not_not.mp (Fin.find_min hv hi)

def coefficient {F : Type*} [Field F] [DecidableEq F] (l : List (F × F)) : F :=
  let p := firstPair l
  if p.2 ≠ 0 then p.1 * p.2⁻¹ else 0

def representative {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (u v : Fin n → F) : Fin n → F :=
  u - coefficient (List.ofFn fun i => (u i, v i)) • v

theorem representative_nonzero {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    (u v : Fin n → F) (hv : ∃ j, v j ≠ 0) :
    representative u v = u - (u (Fin.find (fun j => v j ≠ 0) hv) /
      v (Fin.find (fun j => v j ≠ 0) hv)) • v := by
  simp only [representative, coefficient, firstPair_ofFn u v hv,
    if_pos (Fin.find_spec hv), div_eq_mul_inv]

def selectPairStep : PolyTimeFun ((BitStr × BitStr) × (BitStr × BitStr))
    (BitStr × BitStr) :=
  ite (nonzeroRowProg.comp (snd.comp snd)) snd fst

def firstPairBitsProg :
    PolyTimeFun (List (BitStr × BitStr) × (BitStr × BitStr)) (BitStr × BitStr) :=
  congr ((foldlAdd selectPairStep X (by
    intro s a
    change esize (if nonzeroRow a.2 then a else s) ≤ esize s + X.eval (esize a)
    rw [eval_X]
    split <;> omega)).comp ((PolyTimeFun.reverse.comp fst).pair snd))
    (fun p => p.1.foldr (fun a s => if nonzeroRow a.2 then a else s) p.2) (by
      intro p
      change p.1.reverse.foldl (fun s a => if nonzeroRow a.2 then a else s) p.2 = _
      exact List.foldr_eq_foldl_reverse.symm)

theorem firstPairBitsProg_correct (k : ℕ) (hk : 1 ≤ k)
    (l : List ((shoupBinField k hk).carrier × (shoupBinField k hk).carrier)) :
    firstPairBitsProg
      (l.map (fun p => ((shoupBinField k hk).toBits p.1, (shoupBinField k hk).toBits p.2)),
        ((shoupBinField k hk).toBits 0, (shoupBinField k hk).toBits 0)) =
      ((shoupBinField k hk).toBits (firstPair l).1,
        (shoupBinField k hk).toBits (firstPair l).2) := by
  change (l.map _).foldr _ _ = _
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.foldr_cons, shoupNonzeroRow_correct, ih]
    by_cases ha : a.2 = 0 <;> simp [firstPair, ha]

def coefficientOfPairProg : PolyTimeFun (Unary × BitStr × BitStr) BitStr :=
  ite (nonzeroRowProg.comp (snd.comp snd))
    (shoupMulProg.comp (fst.pair ((fst.comp snd).pair
      (shoupInvProg.comp (fst.pair (snd.comp snd))))))
    (shoupZeroProg.comp fst)

theorem coefficientOfPairProg_correct (k : ℕ) (hk : 1 ≤ k)
    (a c : (shoupBinField k hk).carrier) :
    coefficientOfPairProg (unary k, (shoupBinField k hk).toBits a,
      (shoupBinField k hk).toBits c) =
      (shoupBinField k hk).toBits (if c ≠ 0 then a * c⁻¹ else 0) := by
  change (if nonzeroRow ((shoupBinField k hk).toBits c) then
    shoupMulProg (unary k, (shoupBinField k hk).toBits a,
      shoupInvProg (unary k, (shoupBinField k hk).toBits c)) else
    shoupZeroProg (unary k)) = _
  rw [shoupNonzeroRow_correct]
  by_cases hc : c = 0
  · simp only [hc, ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, if_false]
    exact shoupZeroProg_correct k hk
  · simp only [hc, ne_eq, not_false_eq_true, decide_true, if_true]
    rw [shoupInvProg_correct k hk c hc, shoupMulProg_encoding]

/-- Select a pivot and compute its point/direction ratio; the all-zero direction
has coefficient zero. -/
def coefficientBitsProg : PolyTimeFun (Unary × List (BitStr × BitStr)) BitStr :=
  let z := shoupZeroProg.comp fst
  coefficientOfPairProg.comp (fst.pair
    (firstPairBitsProg.comp (snd.pair (z.pair z))))

theorem coefficientBitsProg_correct (k : ℕ) (hk : 1 ≤ k)
    (l : List ((shoupBinField k hk).carrier × (shoupBinField k hk).carrier)) :
    coefficientBitsProg
      (unary k, l.map (fun p => ((shoupBinField k hk).toBits p.1,
        (shoupBinField k hk).toBits p.2))) =
      (shoupBinField k hk).toBits (coefficient l) := by
  change coefficientOfPairProg (unary k, firstPairBitsProg
    (l.map _, (shoupZeroProg (unary k), shoupZeroProg (unary k)))) = _
  rw [shoupZeroProg_correct k hk, firstPairBitsProg_correct,
    coefficientOfPairProg_correct]
  rfl

def subtractStepProg :
    PolyTimeFun ((BitStr × BitStr) × (Unary × BitStr)) BitStr :=
  BinaryPolynomial.xorBitsProg.comp ((fst.comp fst).pair
    (shoupMulProg.comp ((fst.comp snd).pair ((snd.comp snd).pair (snd.comp fst)))))

/-- One uniform program for arbitrary field widths and vector lengths. -/
def lineRepresentativeProg : PolyTimeFun (Unary × List BitStr × List BitStr) (List BitStr) :=
  let ps := zip.comp snd
  (mapWith subtractStepProg).comp
    (ps.pair (fst.pair (coefficientBitsProg.comp (fst.pair ps))))

theorem lineRepresentativeProg_correct (k : ℕ) (hk : 1 ≤ k) {n : ℕ}
    (u v : Fin n → (shoupBinField k hk).carrier) :
    lineRepresentativeProg (unary k, (shoupBinField k hk).vecBits u,
      (shoupBinField k hk).vecBits v) =
      (shoupBinField k hk).vecBits (representative u v) := by
  let l := List.ofFn fun i => (u i, v i)
  have hz : ((shoupBinField k hk).vecBits u).zip ((shoupBinField k hk).vecBits v) =
      l.map (fun p => ((shoupBinField k hk).toBits p.1,
        (shoupBinField k hk).toBits p.2)) := by
    apply List.ext_getElem
    · simp [BinField.vecBits, l]
    · intro i hi hj
      simp [BinField.vecBits, l]
  change (((shoupBinField k hk).vecBits u).zip ((shoupBinField k hk).vecBits v)).map
    (fun p => BinaryPolynomial.xorBits p.1
      (shoupMulProg (unary k, coefficientBitsProg (unary k,
        ((shoupBinField k hk).vecBits u).zip ((shoupBinField k hk).vecBits v)), p.2))) = _
  rw [hz, coefficientBitsProg_correct]
  simp only [l, List.map_ofFn, BinField.vecBits]
  apply congrArg List.ofFn
  funext i
  change BinaryPolynomial.xorBits ((shoupBinField k hk).toBits (u i))
    (shoupMulProg (unary k, (shoupBinField k hk).toBits (coefficient l),
      (shoupBinField k hk).toBits (v i))) =
    (shoupBinField k hk).toBits (u i - coefficient l * v i)
  rw [shoupMulProg_encoding, shoupXorBits_correct, CharTwo.sub_eq_add]

/-- The ambient program halts within one polynomial for every raw input,
including malformed field elements and unequal vector lengths. -/
theorem lineRepresentativeProg_runs (x : Unary × List BitStr × List BitStr) :
    ∃ r ≤ lineRepresentativeProg.timeBound.eval (esize x),
      lineRepresentativeProg.code.Runs (encode x) (encode (lineRepresentativeProg x)) r :=
  lineRepresentativeProg.computes x

/-- The same program has one polynomial bound in field width plus vector
length; the polynomial is independent of both parameters. -/
theorem lineRepresentativeProg_time_le : ∃ R : Polynomial ℕ,
    ∀ (k : ℕ) (hk : 1 ≤ k) (n : ℕ)
      (u v : Fin n → (shoupBinField k hk).carrier),
      ∃ r ≤ R.eval (n + k + 1),
        lineRepresentativeProg.code.Runs
          (encode (unary k, (shoupBinField k hk).vecBits u,
            (shoupBinField k hk).vecBits v))
          (encode ((shoupBinField k hk).vecBits (representative u v))) r := by
  refine ⟨lineRepresentativeProg.timeBound.comp (20 * X ^ 2), fun k hk n u v => ?_⟩
  obtain ⟨r, hr, hrun⟩ := lineRepresentativeProg_runs
    (unary k, (shoupBinField k hk).vecBits u, (shoupBinField k hk).vecBits v)
  rw [lineRepresentativeProg_correct] at hrun
  refine ⟨r, hr.trans ?_, hrun⟩
  have hu := esize_rows_of_width ((shoupBinField k hk).vecBits u) k
    (fun _ he => le_of_eq ((shoupBinField k hk).width_vecBits u he))
  have hv := esize_rows_of_width ((shoupBinField k hk).vecBits v) k
    (fun _ he => le_of_eq ((shoupBinField k hk).width_vecBits v he))
  simp only [BinField.length_vecBits] at hu hv
  have hsize : esize (unary k, (shoupBinField k hk).vecBits u,
      (shoupBinField k hk).vecBits v) ≤ 20 * (n + k + 1) ^ 2 := by
    simp only [esize_prod, esize_unary]
    nlinarith [Nat.zero_le (n * n), Nat.zero_le (k * k), Nat.zero_le (n * k)]
  simpa only [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_pow, Polynomial.eval_X] using
    polynomial_eval_mono lineRepresentativeProg.timeBound hsize

end MIPRE.Introspection.LineProgram
end

end

/- MIPRE.Foundations.Introspection.HonestHidingChecks -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Exact recursion of the honest hiding checks

Adding one common local Z/dual outcome to two supported continuation answers
preserves the actual parsed hiding predicate. These are identities for the
source checks, including the later-answer choice of adaptive registers.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem supported_zero {V : Finset ι} {y : ι → F}
    (hy : CL.proj V y = y) {i : ι} (hi : i ∉ V) : y i = 0 := by
  have hh := congrFun hy i
  simpa only [CL.proj_apply, if_neg hi] using hh.symm

/-- The common local component and the supported tail are recovered by projection. -/
theorem proj_local_add {S V : Finset ι} (z : Fin (Fintype.card S) → F)
    (y : ι → F) (hy : CL.proj (V \ S) y = y) :
    CL.proj S (coordinateInsert S z + y) = coordinateInsert S z ∧
    CL.proj Sᶜ (coordinateInsert S z + y) = y := by
  constructor <;> funext i
  · by_cases hi : i ∈ S
    · have hz := supported_zero hy (show i ∉ V \ S by simp [hi])
      simp [CL.proj_apply, coordinateInsert, hi, hz]
    · simp [CL.proj_apply, coordinateInsert, hi]
  · by_cases hi : i ∈ S
    · have hz := supported_zero hy (show i ∉ V \ S by simp [hi])
      simp [CL.proj_apply, coordinateInsert, hi, hz]
    · simp [CL.proj_apply, coordinateInsert, hi]

theorem proj_tail_local_add {S V T : Finset ι} (hT : T ⊆ V \ S)
    (z : Fin (Fintype.card S) → F) (y : ι → F) :
    CL.proj T (coordinateInsert S z + y) = CL.proj T y := by
  funext i
  by_cases hi : i ∈ T
  · have hn := (mem_sdiff.mp (hT hi)).2
    simp [CL.proj_apply, coordinateInsert, hi, hn]
  · simp [CL.proj_apply, hi]

theorem proj_union_local_add {S V T : Finset ι} (hT : T ⊆ V \ S)
    (z : Fin (Fintype.card S) → F) (y : ι → F) (hy : CL.proj (V \ S) y = y) :
    CL.proj (S ∪ T) (coordinateInsert S z + y) = coordinateInsert S z + CL.proj T y := by
  funext i
  by_cases hi : i ∈ S
  · have hn : i ∉ T := fun hh => (mem_sdiff.mp (hT hh)).2 hi
    have hz := supported_zero hy (show i ∉ V \ S by simp [hi])
    simp [CL.proj_apply, coordinateInsert, hi, hn, hz]
  · by_cases ht : i ∈ T <;> simp [CL.proj_apply, coordinateInsert, hi, ht]

theorem proj_union_compl_tail {S V T : Finset ι}
    (y : ι → F) (hy : CL.proj (V \ S) y = y) :
    CL.proj (S ∪ T)ᶜ y = CL.proj Tᶜ y := by
  funext i
  by_cases hi : i ∈ S
  · have hz := supported_zero hy (show i ∉ V \ S by simp [hi])
    simp [CL.proj_apply, hi, hz]
  · simp [CL.proj_apply, hi]

theorem factorOfPrefix_subset {P : CL.CLFun F ι ℓ} {V : Finset ι}
    (h : P.SupportedOn V) (k : ℕ) (y : ι → F) : P.factorOfPrefix k y ⊆ V := by
  induction P generalizing V k y with
  | zero => simp
  | cons S L next ih =>
      cases k with
      | zero => exact h.1
      | succ k => exact (ih _ (h.2 _) k _).trans sdiff_subset

/-- Claimed prefixes follow the tail continuation chosen by the common local Z value. -/
theorem outputPrefix_local_add {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ) (k : ℕ)
    (z : Fin (Fintype.card S) → F) (y : ι → F) (hy : CL.proj (V \ S) y = y) :
    (CL.CLFun.cons S L next).outputPrefix (k + 1) (coordinateInsert S z + y) =
      coordinateInsert S z + (next (coordinateInsert S z)).outputPrefix k y := by
  rw [CL.CLFun.outputPrefix_cons, (proj_local_add z y hy).1, (proj_local_add z y hy).2]

theorem prefixRegister_local_add {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ) (k : ℕ)
    (z : Fin (Fintype.card S) → F) (y : ι → F) (hy : CL.proj (V \ S) y = y) :
    CLChecks.prefixRegister (.cons S L next) (k + 1) (coordinateInsert S z + y) =
      S ∪ CLChecks.prefixRegister (next (coordinateInsert S z)) k y := by
  simp only [CLChecks.prefixRegister, (proj_local_add z y hy).1, (proj_local_add z y hy).2]

/-- The adjacent-hiding check lifts through an actual common adaptive local outcome. -/
theorem hidingNext_join {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V) (k : ℕ)
    (z : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (u v : HideLabel F ι)
    (hu : CL.proj (V \ S) u.1 = u.1 ∧ CL.proj (V \ S) u.2.1 = u.2.1 ∧
      CL.proj (V \ S) u.2.2 = u.2.2)
    (hv : CL.proj (V \ S) v.1 = v.1 ∧ CL.proj (V \ S) v.2.1 = v.2.1 ∧
      CL.proj (V \ S) v.2.2 = v.2.2)
    (ht : CLChecks.hidingNext (next (coordinateInsert S z.1)) k u v) :
    CLChecks.hidingNext (.cons S L next) (k + 1) (joinHide S (z, u)) (joinHide S (z, v)) := by
  obtain ⟨hprefix, hdual, htail, hnew⟩ := ht
  dsimp only [CLChecks.hidingNext, joinHide]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [outputPrefix_local_add L next k z.1 u.1 hu.1,
      outputPrefix_local_add L next k z.1 v.1 hv.1, hprefix]
  · rw [prefixRegister_local_add L next (k + 1) z.1 v.1 hv.1,
      proj_union_local_add (CLChecks.prefixRegister_subset (h.2 _) _ _) z.2 u.2.1 hu.2.1,
      proj_union_local_add (CLChecks.prefixRegister_subset (h.2 _) _ _) z.2 v.2.1 hv.2.1,
      hdual]
  · rw [show k + 1 + 2 = (k + 2) + 1 by omega,
      prefixRegister_local_add L next (k + 2) z.1 v.1 hv.1,
      proj_union_compl_tail u.2.2 hu.2.2, proj_union_compl_tail v.2.2 hv.2.2, htail]
  · have hp := CLChecks.proj_outputPrefix_cons h (k + 1) (coordinateInsert S z.1 + v.1)
    rw [CL.CLFun.factorOfPrefix_cons_succ, hp.1, hp.2,
      (proj_local_add z.1 v.1 hv.1).1, (proj_local_add z.1 v.1 hv.1).2,
      proj_tail_local_add (factorOfPrefix_subset (h.2 _) _ _) z.2 v.2.1]
    simp only [CLChecks.dualReadout, (proj_local_add z.1 v.1 hv.1).1,
      (proj_local_add z.1 v.1 hv.1).2]
    exact hnew

/-- The terminal hiding/Read check lifts through a common local outcome.
The continuation has positive depth, as required when a terminal hiding level
is itself recursively inside the tail. -/
theorem hidingRead_join {A : Type*} {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ) (hℓ : 0 < ℓ)
    (z : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (u : HideLabel F ι) (v : ReadLabel F ι) (a : A)
    (hu : CL.proj (V \ S) u.1 = u.1) (hv : CL.proj (V \ S) v.1 = v.1)
    (ht : CLChecks.hidingRead (next (coordinateInsert S z.1)) u (v.1, v.2, a)) :
    CLChecks.hidingRead (.cons S L next) (joinHide S (z, u))
      ((joinRead S (z, v)).1, (joinRead S (z, v)).2, a) := by
  obtain ⟨hprefix, hdual⟩ := ht
  dsimp only [CLChecks.hidingRead, joinHide, joinRead]
  constructor
  · rw [show ℓ + 1 - 1 = (ℓ - 1) + 1 by omega,
      outputPrefix_local_add L next (ℓ - 1) z.1 u.1 hu,
      outputPrefix_local_add L next (ℓ - 1) z.1 v.1 hv, hprefix]
  · rw [hdual]

/-- The first adjacent hiding check holds on the exact common X-tail labels
appearing in the stopping measurement and its next adaptive refinement. -/
theorem hidingNext_stop_join {S V : Finset ι} (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (h : (CL.CLFun.cons S L next).SupportedOn V)
    (z : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (x : ↥(V \ S) → F) :
    CLChecks.hidingNext (.cons S L next) 0 (stopLabel S V (z.2, x))
      (joinHide S (z, stopHideAnswer (next (coordinateInsert S z.1)) (V \ S) x)) := by
  let Q := next (coordinateInsert S z.1)
  let t := insertRegister (V \ S) x
  let d := CLChecks.dualReadout Q 0 0 t
  let T := Q.factorOfPrefix 0 0
  have hQ : Q.SupportedOn (V \ S) := h.2 _
  have hT : T ⊆ V \ S := factorOfPrefix_subset hQ 0 0
  have hd : CL.proj (V \ S) d = d :=
    (stopHideAnswer_supported Q (V \ S) hQ x).2.1
  have hdT : CL.proj T d = d := dualReadout_first_supported Q t
  have hroot := proj_local_add (V := V) z.1 (0 : ι → F) (map_zero _)
  simp only [add_zero] at hroot
  have hp : CLChecks.prefixRegister Q 1 0 = T := by
    change CLChecks.prefixRegister Q 1 0 = Q.factorOfPrefix 0 0
    cases Q <;> simp [CLChecks.prefixRegister]
  have hcomp : (S ∪ T)ᶜ ⊆ Tᶜ := by
    intro i hi
    exact mem_compl.mpr fun ht => (mem_compl.mp hi) (mem_union_right S ht)
  change CLChecks.hidingNext (.cons S L next) 0
    (0, coordinateInsert S z.2, t)
    (coordinateInsert S z.1 + 0, coordinateInsert S z.2 + d, CL.proj Tᶜ t)
  simp only [add_zero, CLChecks.hidingNext, CL.CLFun.outputPrefix_zero]
  refine ⟨True.intro, ?_, ?_, ?_⟩
  · simp only [CLChecks.prefixRegister, hroot.1, hroot.2, union_empty]
    rw [(proj_local_add z.2 d hd).1, proj_coordinateInsert_of_subset (Subset.rfl)]
  · simp only [CLChecks.prefixRegister, hroot.1, hroot.2]
    change CL.proj (S ∪ CLChecks.prefixRegister Q 1 0)ᶜ t =
      CL.proj (S ∪ CLChecks.prefixRegister Q 1 0)ᶜ (CL.proj Tᶜ t)
    rw [hp, CL.proj_proj_of_subset hcomp]
  · simp only [CL.CLFun.factorOfPrefix_cons_succ, CL.CLFun.outputPrefix_cons,
      CLChecks.dualReadout, hroot.1, hroot.2, CL.CLFun.outputPrefix_zero, add_zero]
    change CL.proj T (coordinateInsert S z.2 + d) = d
    rw [proj_tail_local_add hT z.2 d, hdT]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.HonestHidingProducts -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact products at an honest hiding transition -/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

section Witness
variable {I J A B C U V : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem registerOp_ne_zero (e : I ≃ J) (P : Matrix J J ℂ) : registerOp e P ≠ 0 ↔ P ≠ 0 := by
  constructor
  · intro h he
    exact h (he ▸ rfl)
  · intro h he
    have hh := congrArg (registerOp e.symm) he
    rw [registerOp_inv] at hh
    exact h hh

theorem coarseOp_product_ne_zero (f : A → U) (g : B → V)
    (P : A → Matrix I I ℂ) (Q : B → Matrix I I ℂ) (u : U) (v : V)
    (h : coarseOp f P u * coarseOp g Q v ≠ 0) :
    ∃ a b, f a = u ∧ g b = v ∧ P a * Q b ≠ 0 := by
  unfold coarseOp at h
  rw [Finset.sum_mul] at h
  obtain ⟨a, ha, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finset.mul_sum] at hprod
  obtain ⟨b, hb, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hprod
  exact ⟨a, b, (Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2, hne⟩

theorem adaptiveTensor_product_ne_zero (P : A → Matrix I I ℂ) (hP : IsPVM P)
    (Q : A → B → Matrix J J ℂ) (R : A → C → Matrix J J ℂ)
    (ab : A × B) (ac : A × C)
    (h : adaptiveTensor P Q ab * adaptiveTensor P R ac ≠ 0) :
    ab.1 = ac.1 ∧ Q ab.1 ab.2 * R ac.1 ac.2 ≠ 0 := by
  change (P ab.1 ⊗ₖ Q ab.1 ab.2) * (P ac.1 ⊗ₖ R ac.1 ac.2) ≠ 0 at h
  rw [← Matrix.mul_kronecker_mul] at h
  constructor
  · by_contra hn
    exact h (by rw [hP.orthogonal hn]; simp)
  · intro hn
    exact h (by rw [hn]; simp)

end Witness

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- A complete X answer fixes the stopping Hide answer exactly. -/
theorem pauliX_mul_stopHide (P : CL.CLFun F ι ℓ) (V : Finset ι)
    (x : V → F) (a : HideLabel F ι) :
    proj wX x * stopHide P V a =
      if stopHideAnswer P V x = a then proj wX x else 0 := by
  unfold stopHide synOf
  rw [Finset.mul_sum]
  simp only [proj_mul_proj isWeylFamily_wX]
  by_cases h : stopHideAnswer P V x = a
  · rw [if_pos h, Finset.sum_eq_single_of_mem x (by simp [h])]
    · simp
    · intro y _ hy
      simp [Ne.symm hy]
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y hy
    have hxy : x ≠ y := by
      intro he
      subst y
      exact h (Finset.mem_filter.mp hy).2
    simp [hxy]

/-- The current local dual value is retained by the next joint Z/dual-X read. -/
theorem localDual_mul_read {S : Finset ι} (L : CL.RegLinear F S)
    (b : Fin (Fintype.card S) → F)
    (a : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F)) :
    synOf wX (CL.lperp (coordinateLinear L)) b * localRead L a =
      if b = a.2 then localRead L a else 0 := by
  have hz := linear_measurements_commute (coordinateLinear L) (CL.lperp (coordinateLinear L))
    (by simp only [CL.ker_lperp, CL.perp_perp]; exact le_rfl) a.1 b
  unfold localRead
  rw [← mul_assoc, hz.eq.symm, mul_assoc,
    (linear_measurement_isPVM wX isWeylFamily_wX (CL.lperp (coordinateLinear L))).mul_eq_ite]
  by_cases hb : b = a.2
  · simp [hb]
  · simp [hb]

/-- Both tested X data are retained at the first actual adaptive hiding transition. -/
theorem stop_local_product (S V : Finset ι) (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (bt : (Fin (Fintype.card S) → F) × (↥(V \ S) → F))
    (a : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F))
    (v : HideLabel F ι) :
    (synOf wX (CL.lperp (coordinateLinear L)) bt.1 ⊗ₖ proj wX bt.2) *
      (localRead L a ⊗ₖ stopHide (next (coordinateInsert S a.1)) (V \ S) v) =
      if bt.1 = a.2 ∧ stopHideAnswer (next (coordinateInsert S a.1)) (V \ S) bt.2 = v then
        localRead L a ⊗ₖ proj wX bt.2 else 0 := by
  rw [← Matrix.mul_kronecker_mul, localDual_mul_read, pauliX_mul_stopHide]
  by_cases hb : bt.1 = a.2 <;>
    by_cases ht : stopHideAnswer (next (coordinateInsert S a.1)) (V \ S) bt.2 = v <;>
    simp [hb, ht]

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.SourceCompilerGuard -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Dynamic source-question projection and internal answer cutoff

The input carries `(n,Q,R,s,answerA,answerB)` with all four numbers in binary.
The guard validates the paper's tuple encoding, the separate original-answer
cutoff, and membership of both register strings in the zero-padded source
question space. Only then does it invoke the source on the first `s` bits.
-/

noncomputable section

namespace MIPRE.Introspection.SourceCompiler

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping.Program
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)

abbrev GuardInput := ℕ × ℕ × ℕ × ℕ × BitStr × BitStr

def inputIndex : PolyTimeFun GuardInput ℕ := fst
def inputQ : PolyTimeFun GuardInput ℕ := fst.comp snd
def inputR : PolyTimeFun GuardInput ℕ := fst.comp (snd.comp snd)
def inputDim : PolyTimeFun GuardInput ℕ := fst.comp (snd.comp (snd.comp snd))
def inputLeft : PolyTimeFun GuardInput BitStr := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def inputRight : PolyTimeFun GuardInput BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))

def leftParts : PolyTimeFun GuardInput (BitStr × BitStr) :=
  DynamicParser.pairParts.comp (inputLeft.pair inputQ)
def rightParts : PolyTimeFun GuardInput (BitStr × BitStr) :=
  DynamicParser.pairParts.comp (inputRight.pair inputQ)

def InSource (s : ℕ) (y : BitStr) : Prop :=
  y.drop s = List.replicate (y.length - s) false

instance (s : ℕ) (y : BitStr) : Decidable (InSource s y) := inferInstanceAs (Decidable (_ = _))

def sourceCheck : PolyTimeFun (BitStr × ℕ) Bool :=
  let rest := DynamicParser.dropBits
  ap₂ treeEq (encoded.comp rest)
    (encoded.comp ((map (const false : PolyTimeFun Bool Bool)).comp rest))

theorem sourceCheck_iff (y : BitStr) (s : ℕ) : sourceCheck (y,s) = true ↔ InSource s y := by
  simp only [sourceCheck, ap₂_apply, comp_apply, encoded_apply, treeEq_apply,
    DynamicParser.dropBits_apply, decide_eq_true_eq, encode_injective.eq_iff]
  change y.drop s = (y.drop s).map (fun _ => false) ↔ InSource s y
  simp only [List.map_const', List.length_drop, InSource]

theorem InSource_padding {s Q : ℕ} {y : BitStr} (hy : y.length = Q) (h : InSource s y) :
    y = y.take s ++ List.replicate (Q-s) false := by
  rw [← hy, ← h]
  exact (List.take_append_drop s y).symm

def eight : PolyTimeFun ℕ ℕ :=
  (ap₂ natBit (const false) (PolyTimeFun.id ℕ)).comp
    ((ap₂ natBit (const false) (PolyTimeFun.id ℕ)).comp
      (ap₂ natBit (const false) (PolyTimeFun.id ℕ)))

@[simp] theorem eight_apply (n : ℕ) : eight n = 8*n := by simp [eight, Nat.bit_val]; omega

def guardAndCheck {α : Type*} [SizedEncoding α] (f g : PolyTimeFun α Bool) :
    PolyTimeFun α Bool := ite f g (const false)

theorem guardAndCheck_iff {α : Type*} [SizedEncoding α] (f g : PolyTimeFun α Bool) (x : α) :
    guardAndCheck f g x = true ↔ f x = true ∧ g x = true := by
  simp only [guardAndCheck, PolyTimeFun.ite_apply, const_apply]
  cases f x <;> simp

def GuardReady (x : GuardInput) : Prop :=
  inputDim x ≤ inputQ x ∧ inputDim x ≤ inputR x ∧
  AnswerParser.pairValid (inputQ x) (inputR x) (inputLeft x) ∧
  AnswerParser.pairValid (inputQ x) (inputR x) (inputRight x) ∧
  InSource (inputDim x) (leftParts x).1 ∧ InSource (inputDim x) (rightParts x).1 ∧
  (inputLeft x).length < 8*inputQ x ∧ (inputRight x).length < 8*inputQ x

instance (x : GuardInput) : Decidable (GuardReady x) := inferInstanceAs (Decidable (_ ∧ _))

def guardCheck : PolyTimeFun GuardInput Bool :=
  guardAndCheck (ap₂ leNat inputDim inputQ) <|
  guardAndCheck (ap₂ leNat inputDim inputR) <|
  guardAndCheck (DynamicParser.pairCheck.comp (inputLeft.pair (inputQ.pair inputR))) <|
  guardAndCheck (DynamicParser.pairCheck.comp (inputRight.pair (inputQ.pair inputR))) <|
  guardAndCheck (sourceCheck.comp ((fst.comp leftParts).pair inputDim)) <|
  guardAndCheck (sourceCheck.comp ((fst.comp rightParts).pair inputDim)) <|
  guardAndCheck (ap₂ leNat (inc.comp (lengthNat.comp inputLeft)) (eight.comp inputQ))
    (ap₂ leNat (inc.comp (lengthNat.comp inputRight)) (eight.comp inputQ))

theorem guardCheck_iff (x : GuardInput) : guardCheck x = true ↔ GuardReady x := by
  simp only [guardCheck, guardAndCheck_iff, ap₂_apply, comp_apply, pair_apply,
    leNat_apply, decide_eq_true_eq, DynamicParser.pairCheck_apply, fst_apply,
    sourceCheck_iff, inc_apply, lengthNat_apply, eight_apply, GuardReady, Nat.add_one_le_iff]

def projectedCall : PolyTimeFun GuardInput Data :=
  encoded.comp (inputIndex.pair
    ((DynamicParser.takeBits.comp ((fst.comp leftParts).pair inputDim)).pair
      ((DynamicParser.takeBits.comp ((fst.comp rightParts).pair inputDim)).pair
        ((snd.comp leftParts).pair (snd.comp rightParts)))))

theorem projectedCall_apply (x : GuardInput) : projectedCall x =
    encode (inputIndex x, (leftParts x).1.take (inputDim x),
      (rightParts x).1.take (inputDim x), (leftParts x).2, (rightParts x).2) := by
  simp [projectedCall, DynamicParser.takeBits_apply]

/-- All four original strings satisfy the internal original-game bound. -/
theorem GuardReady_cutoffs {x : GuardInput} (h : GuardReady x) :
    ((leftParts x).1.take (inputDim x)).length ≤ inputR x ∧
    ((rightParts x).1.take (inputDim x)).length ≤ inputR x ∧
    (leftParts x).2.length ≤ inputR x ∧ (rightParts x).2.length ≤ inputR x := by
  refine ⟨(List.length_take_le _ _).trans h.2.1, (List.length_take_le _ _).trans h.2.1, ?_, ?_⟩
  · simpa only [leftParts, comp_apply, pair_apply, DynamicParser.pairParts_apply] using h.2.2.1.2.2
  · simpa only [rightParts, comp_apply, pair_apply, DynamicParser.pairParts_apply] using h.2.2.2.1.2.2

/-- Projection produces questions of exactly the original sampler dimension. -/
theorem GuardReady_question_lengths {x : GuardInput} (h : GuardReady x) :
    ((leftParts x).1.take (inputDim x)).length = inputDim x ∧
    ((rightParts x).1.take (inputDim x)).length = inputDim x := by
  have hl : (leftParts x).1.length = inputQ x := by
    simpa only [leftParts,comp_apply,pair_apply,DynamicParser.pairParts_apply] using h.2.2.1.2.1
  have hr : (rightParts x).1.length = inputQ x := by
    simpa only [rightParts,comp_apply,pair_apply,DynamicParser.pairParts_apply] using h.2.2.2.1.2.1
  simp only [List.length_take,hl,hr,Nat.min_eq_left h.1,and_self]

/-- Both accepted register strings are the canonical zero-padded source questions. -/
theorem GuardReady_padding {x : GuardInput} (h : GuardReady x) :
    (leftParts x).1 = (leftParts x).1.take (inputDim x) ++
      List.replicate (inputQ x-inputDim x) false ∧
    (rightParts x).1 = (rightParts x).1.take (inputDim x) ++
      List.replicate (inputQ x-inputDim x) false := by
  have hl : (leftParts x).1.length = inputQ x := by
    simpa only [leftParts,comp_apply,pair_apply,DynamicParser.pairParts_apply] using h.2.2.1.2.1
  have hr : (rightParts x).1.length = inputQ x := by
    simpa only [rightParts,comp_apply,pair_apply,DynamicParser.pairParts_apply] using h.2.2.2.1.2.1
  exact ⟨InSource_padding hl h.2.2.2.2.1,InSource_padding hr h.2.2.2.2.2.1⟩

def readInput : PolyTimeFun Data GuardInput :=
  (readNat.comp treeHead).pair
    (((readNat.comp treeHead).comp treeTail).pair
      (((readNat.comp treeHead).comp (treeTail.comp treeTail)).pair
        (((readNat.comp treeHead).comp (treeTail.comp (treeTail.comp treeTail))).pair
          (((readBits.comp treeHead).comp (treeTail.comp (treeTail.comp (treeTail.comp treeTail)))).pair
            (readBits.comp (treeTail.comp (treeTail.comp (treeTail.comp (treeTail.comp treeTail)))))))))

@[simp] theorem readInput_encode (x : GuardInput) : readInput (encode x) = x := by
  rcases x with ⟨n,Q,R,s,a,b⟩
  simp [readInput, encode_prod, readNat_encode, readBits_encode]

def RawReady (x : Data) : Prop := x = encode (readInput x) ∧ GuardReady (readInput x)
instance (x : Data) : Decidable (RawReady x) := inferInstanceAs (Decidable (_ ∧ _))

def projectedRoute : PolyTimeFun Data (Bool × Data) :=
  let call := (const true).pair (ap₂ treePair (projectedCall.comp readInput) (const Data.nil))
  let reject := const (false, encode false)
  ite (ap₂ treeEq (PolyTimeFun.id Data) (encoded.comp readInput))
    (ite (guardCheck.comp readInput) call reject) reject

theorem projectedRoute_apply (x : Data) : projectedRoute x = if RawReady x then
    (true, .cons (projectedCall (readInput x)) .nil) else (false, encode false) := by
  simp only [projectedRoute, PolyTimeFun.ite_apply, ap₂_apply, comp_apply, id_apply,
    treeEq_apply, encoded_apply, pair_apply, const_apply, treePair_apply, decide_eq_true_eq]
  simp only [guardCheck_iff]
  by_cases hc : x = encode (readInput x)
  · rw [if_pos hc]
    by_cases hr : GuardReady (readInput x)
    · rw [if_pos hr, if_pos (show RawReady x from ⟨hc, hr⟩)]
    · rw [if_neg hr, if_neg (show ¬ RawReady x from fun h => hr h.2)]
  · rw [if_neg hc, if_neg (show ¬ RawReady x from fun h => hc h.1)]

def projectedProg (source : Prog) : Prog := routeOneCall projectedRoute source snd

theorem projectedProg_closed {source : Prog} (hs : source.WellScoped 1) :
    (projectedProg source).WellScoped 1 := routeOneCall_closed _ hs _

/-- Rejection evaluates no source code, even if that code diverges. -/
theorem projectedProg_reject (source : Prog) (x : Data) (h : ¬ RawReady x) :
    ∃ t, (projectedProg source).Runs x (encode false) t :=
  routeOneCall_direct _ _ _ _ _ (by rw [projectedRoute_apply, if_neg h])

theorem projectedProg_call {source : Prog} (hs : source.WellScoped 1) (x r : Data)
    (t : ℕ) (h : RawReady x) (hr : source.Runs (projectedCall (readInput x)) r t) :
    ∃ time, (projectedProg source).Runs x r time :=
  routeOneCall_indirect _ hs snd x _ .nil r t (by rw [projectedRoute_apply, if_pos h]) hr

theorem projectedProg_halts {source : Prog} (hs : source.WellScoped 1)
    (halts : ∀ x, Halts source x) (x : Data) : Halts (projectedProg source) x := by
  by_cases h : RawReady x
  · obtain ⟨r,t,hr⟩ := halts (projectedCall (readInput x))
    obtain ⟨time,ht⟩ := projectedProg_call hs x r t h hr
    exact ⟨r,time,ht⟩
  · obtain ⟨time,ht⟩ := projectedProg_reject source x h
    exact ⟨_,time,ht⟩

theorem projectedProg_accepts_iff {source : Prog} (hs : source.WellScoped 1)
    (halts : ∀ x, Halts source x) (x : Data) :
    (∃ t, (projectedProg source).Runs x (encode true) t) ↔
      RawReady x ∧ ∃ t, source.Runs (projectedCall (readInput x)) (encode true) t := by
  by_cases h : RawReady x
  · obtain ⟨r,t,hr⟩ := halts (projectedCall (readInput x))
    obtain ⟨time,ht⟩ := projectedProg_call hs x r t h hr
    constructor
    · rintro ⟨ta,ha⟩
      exact ⟨h,t,(ht.deterministic ha).1 ▸ hr⟩
    · rintro ⟨_,ta,ha⟩
      exact ⟨time,(hr.deterministic ha).1 ▸ ht⟩
  · obtain ⟨time,ht⟩ := projectedProg_reject source x h
    constructor
    · rintro ⟨ta,ha⟩
      cases encode_injective (ht.deterministic ha).1
    · rintro ⟨ha,_⟩
      exact (h ha).elim

end MIPRE.Introspection.SourceCompiler

end

end

/- MIPRE.Foundations.Introspection.HonestHidingCommute -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Commutation along the honest hiding chain

The base step uses the concrete dual-X/tail factorization of the stopping
measurement. Earlier adaptive stages lift the step using orthogonality of the
shared local Z/dual-X measurement. Different branch labels therefore vanish
before any commutation claim about different continuations is needed.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

section Composition
variable {I J A B C U V : Type*} [Fintype I] [DecidableEq I]
  [Fintype J] [DecidableEq J] [Fintype A] [DecidableEq A]
  [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
  [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

theorem pvm_commute {P : A → Matrix I I ℂ} (hP : IsPVM P) (a b : A) :
    Commute (P a) (P b) := by
  show _ * _ = _ * _
  by_cases h : a = b
  · subst b; rfl
  · rw [hP.orthogonal h, hP.orthogonal (Ne.symm h)]

theorem coarseOp_commute (f : A → U) (g : B → V)
    (P : A → Matrix I I ℂ) (Q : B → Matrix I I ℂ)
    (hc : ∀ a b, Commute (P a) (Q b)) (u : U) (v : V) :
    Commute (coarseOp f P u) (coarseOp g Q v) := by
  apply Commute.sum_left
  intro a _
  apply Commute.sum_right
  intro b _
  exact hc a b

theorem registerOp_commute (e : I ≃ J) {P Q : Matrix J J ℂ} (hc : Commute P Q) :
    Commute (registerOp e P) (registerOp e Q) := by
  show _ * _ = _ * _
  rw [← registerOp_mul, ← registerOp_mul, hc.eq]

theorem kronecker_commute {P P' : Matrix I I ℂ} {Q Q' : Matrix J J ℂ}
    (hP : Commute P P') (hQ : Commute Q Q') : Commute (P ⊗ₖ Q) (P' ⊗ₖ Q') := by
  show _ * _ = _ * _
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, hP.eq, hQ.eq]

/-- Shared earlier outcomes either agree, or orthogonality kills both products. -/
theorem adaptiveTensor_commute (P : A → Matrix I I ℂ) (hP : IsPVM P)
    (Q : A → B → Matrix J J ℂ) (R : A → C → Matrix J J ℂ)
    (hc : ∀ a b c, Commute (Q a b) (R a c)) (ab : A × B) (ac : A × C) :
    Commute (adaptiveTensor P Q ab) (adaptiveTensor P R ac) := by
  rcases ab with ⟨a, b⟩
  rcases ac with ⟨a', c⟩
  change (P a ⊗ₖ Q a b) * (P a' ⊗ₖ R a' c) = (P a' ⊗ₖ R a' c) * (P a ⊗ₖ Q a b)
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
  by_cases ha : a = a'
  · subst a'
    rw [(hc a b c).eq]
  · rw [hP.orthogonal ha, hP.orthogonal (Ne.symm ha)]
    simp

end Composition

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem pauliX_commute_stopHide (P : CL.CLFun F ι ℓ) (V : Finset ι)
    (x : V → F) (a : HideLabel F ι) : Commute (proj wX x) (stopHide P V a) := by
  apply Commute.sum_right
  intro y _
  show _ * _ = _ * _
  rw [proj_mul_proj isWeylFamily_wX, proj_mul_proj isWeylFamily_wX]
  by_cases h : x = y
  · subst y; rfl
  · simp [h, Ne.symm h]

theorem localDual_commute_read {S : Finset ι} (L : CL.RegLinear F S)
    (b : Fin (Fintype.card S) → F)
    (a : (Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F)) :
    Commute (synOf wX (CL.lperp (coordinateLinear L)) b) (localRead L a) := by
  have hz := linear_measurements_commute (coordinateLinear L) (CL.lperp (coordinateLinear L))
    (by simp only [CL.ker_lperp, CL.perp_perp]; exact le_rfl) a.1 b
  have hx := pvm_commute (linear_measurement_isPVM wX isWeylFamily_wX
    (CL.lperp (coordinateLinear L))) b a.2
  show _ * (_ * _) = (_ * _) * _
  rw [← mul_assoc, hz.eq.symm, mul_assoc, hx.eq, ← mul_assoc]

/-- A stopping node commutes with the next local joint read and any X-compatible tail. -/
theorem stopHide_commute_adaptive {B U : Type*} [Fintype B] [DecidableEq B]
    [Fintype U] [DecidableEq U]
    (S V : Finset ι) (h : S ⊆ V) (L : CL.RegLinear F S)
    (next : (ι → F) → CL.CLFun F ι ℓ)
    (Q : ((Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F)) →
      B → Matrix (↥(V \ S) → F) (↥(V \ S) → F) ℂ)
    (hc : ∀ z x b, Commute (proj wX x) (Q z b))
    (f : (((Fin (Fintype.card S) → F) × (Fin (Fintype.card S) → F)) × B) → U)
    (a : HideLabel F ι) (b : U) :
    Commute (stopHide (.cons S L next) V a)
      (registerOp (coordinateSplit S V h) (coarseOp f (adaptiveTensor (localRead L) Q) b)) := by
  rw [stopHide_split S V h L next]
  apply registerOp_commute
  apply coarseOp_commute
  intro bt zc
  exact kronecker_commute (localDual_commute_read L bt.1 zc.1) (hc zc.1 bt.2 zc.2)

set_option backward.isDefEq.respectTransparency false in
/-- Every pair of neighboring honest hiding levels commutes on every answer label. -/
theorem hideRegister_commute_next (P : CL.CLFun F ι ℓ) (k : ℕ)
    (V : Finset ι) (h : P.SupportedOn V) (a b : HideLabel F ι) :
    Commute (hideRegister P k V h a) (hideRegister P (k + 1) V h b) := by
  induction P generalizing V k a b with
  | zero =>
      cases k <;> exact pvm_commute (stopHide_isPVM _ _) a b
  | cons S L next ih =>
      cases k with
      | zero =>
          simp only [hideRegister, hideRegister_zero_fun]
          change Commute (stopHide (.cons S L next) V a)
            (registerOp (coordinateSplit S V h.1) (coarseOp (joinHide S)
              (adaptiveTensor (localRead L)
                (fun z => stopHide (next (coordinateInsert S z.1)) (V \ S))) b))
          exact stopHide_commute_adaptive S V h.1 L next
            (fun z => stopHide (next (coordinateInsert S z.1)) (V \ S))
            (fun z x c => pauliX_commute_stopHide (next (coordinateInsert S z.1)) (V \ S) x c)
            (joinHide S) a b
      | succ k =>
          simp only [hideRegister]
          change Commute
            (registerOp (coordinateSplit S V h.1) (coarseOp (joinHide S)
              (adaptiveTensor (localRead L)
                (fun z => hideRegister (next (coordinateInsert S z.1)) k (V \ S) (h.2 _))) a))
            (registerOp (coordinateSplit S V h.1) (coarseOp (joinHide S)
              (adaptiveTensor (localRead L)
                (fun z => hideRegister (next (coordinateInsert S z.1)) (k + 1) (V \ S) (h.2 _))) b))
          apply registerOp_commute
          apply coarseOp_commute (joinHide S) (joinHide S)
          exact adaptiveTensor_commute (localRead L) (localRead_isPVM L) _ _
            (fun z c d => ih (coordinateInsert S z.1) k (V \ S) (h.2 _) c d)

theorem pauliX_commute_readRegister_zero (P : CL.CLFun F ι 0) (V : Finset ι)
    (h : P.SupportedOn V) (x : V → F) (a : ReadLabel F ι) :
    Commute (proj wX x) (readRegister P V h a) := by
  cases P
  change Commute _ (if a = (0, 0) then 1 else 0)
  split
  · exact Commute.one_right _
  · exact Commute.zero_right _

set_option backward.isDefEq.respectTransparency false in
/-- The terminal honest hiding level commutes with the complete adaptive Read family. -/
theorem hideRegister_commute_read (P : CL.CLFun F ι ℓ) (k : ℕ) (hk : ℓ ≤ k + 1)
    (V : Finset ι) (h : P.SupportedOn V) (a : HideLabel F ι) (b : ReadLabel F ι) :
    Commute (hideRegister P k V h a) (readRegister P V h b) := by
  induction P generalizing V k a b with
  | zero =>
      change Commute _ (if b = (0, 0) then 1 else 0)
      split
      · exact Commute.one_right _
      · exact Commute.zero_right _
  | @cons n S L next ih =>
      cases k with
      | zero =>
          have hn : n = 0 := by omega
          subst n
          apply stopHide_commute_adaptive S V h.1 L next _ _ (joinRead S) a b
          intro z x c
          exact pauliX_commute_readRegister_zero _ _ _ x c
      | succ k =>
          apply registerOp_commute
          apply coarseOp_commute (joinHide S) (joinRead S)
          exact adaptiveTensor_commute (localRead L) (localRead_isPVM L) _ _
            (fun z c d => ih (coordinateInsert S z.1) k (by omega) (V \ S) (h.2 _) c d)

theorem hideOp_commute_next (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn Finset.univ) (a b : HideLabel F ι) :
    Commute (hideOp P k h a) (hideOp P (k + 1) h b) :=
  registerOp_commute _ (hideRegister_commute_next P k _ h a b)

theorem hideOp_commute_read (P : CL.CLFun F ι ℓ) (k : ℕ) (hk : ℓ ≤ k + 1)
    (h : P.SupportedOn Finset.univ) (a : HideLabel F ι) (b : ReadLabel F ι) :
    Commute (hideOp P k h a) (readOp P h b) :=
  registerOp_commute _ (hideRegister_commute_read P k hk _ h a b)

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.SAT.EffectiveNormalBasis -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# The effective self-dual normal basis theorem

Starting only with the unary odd degree, the program constructs Shoup's quotient
field, a normal element by fixed-space projections, its self-dualized Frobenius
orbit, and all multiplication-table bits. No abstract choice of a normal element
occurs in the program. The underlying Shoup constructor is proved by a specified
polynomial-time program, and the construction uses only the standard Lean axioms.
-/

noncomputable section

namespace MIPRE.SAT

open Cost LowDegree LowDegree.BinaryLinear

local instance : Fact (Nat.Prime 2) := ⟨by decide⟩

def shoupSelfDualNormalBasis (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier :=
  shoupSelfDualBasis k hk hodd (shoupNormalBasis k hk hodd) (shoupNormalBasis_normal k hk hodd)

theorem shoupSelfDualNormalBasis_selfDual (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    IsSelfDualBasis (shoupSelfDualNormalBasis k hk hodd) :=
  shoupSelfDualBasis_selfDual k hk hodd _ _

theorem shoupSelfDualNormalBasis_normal (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    IsNormalBasis (shoupSelfDualNormalBasis k hk hodd) :=
  shoupSelfDualBasis_normal k hk hodd _ _

/-- The uniform unary-degree basis constructor. -/
def shoupSelfDualNormalBasisProg : PolyTimeFun Unary (List BitStr) :=
  shoupSelfDualizeProg.comp ((PolyTimeFun.id _).pair shoupNormalBasisProg)

theorem shoupSelfDualNormalBasisProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    shoupSelfDualNormalBasisProg (unary k) =
      List.ofFn (fun i => (shoupBinField k hk).toBits (shoupSelfDualNormalBasis k hk hodd i)) := by
  change shoupSelfDualizeProg (unary k, shoupNormalBasisProg (unary k)) = _
  rw [shoupNormalBasisProg_correct k hk hodd,
    shoupSelfDualizeProg_correct k hk hodd _ (shoupNormalBasis_normal k hk hodd)]
  rfl

/-- Basis vectors in the polynomial representation, followed by products in the new basis. -/
def shoupSelfDualNormalDataProg : PolyTimeFun Unary (List BitStr × List (List BitStr)) :=
  shoupSelfDualNormalBasisProg.pair (shoupMultiplicationTableProg.comp
    ((PolyTimeFun.id _).pair shoupSelfDualNormalBasisProg))

theorem shoupSelfDualNormalDataProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k) :
    shoupSelfDualNormalDataProg (unary k) =
      (List.ofFn (fun i => (shoupBinField k hk).toBits (shoupSelfDualNormalBasis k hk hodd i)),
        List.ofFn (fun i => List.ofFn (fun j => vectorBits
          ((shoupSelfDualNormalBasis k hk hodd).equivFun
            (shoupSelfDualNormalBasis k hk hodd i * shoupSelfDualNormalBasis k hk hodd j))))) := by
  change (shoupSelfDualNormalBasisProg (unary k),
    shoupMultiplicationTableProg (unary k, shoupSelfDualNormalBasisProg (unary k))) = _
  rw [shoupSelfDualNormalBasisProg_correct k hk hodd, shoupMultiplicationTableProg_correct]

/-- The complete construction, including all table entries, takes polynomial time in degree. -/
theorem shoupSelfDualNormalDataProg_time_le : ∃ R : Polynomial ℕ, ∀ k : ℕ,
    ∃ t ≤ R.eval k, shoupSelfDualNormalDataProg.code.Runs (encode (unary k))
      (encode (shoupSelfDualNormalDataProg (unary k))) t := by
  refine ⟨shoupSelfDualNormalDataProg.timeBound.comp (2 * Polynomial.X + 1), fun k => ?_⟩
  obtain ⟨t, ht, hr⟩ := shoupSelfDualNormalDataProg.computes (unary k)
  exact ⟨t, by simpa [esize_unary] using ht, hr⟩

/-- The algorithmic self-dual normal basis theorem, with its exact ambient output and runtime. -/
theorem effective_selfDualNormalBasis : ∃ R : Polynomial ℕ, ∀ k : ℕ, ∀ hk : 1 ≤ k,
    Odd k → ∃ b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier,
      IsSelfDualBasis b ∧ IsNormalBasis b ∧
      ∃ t ≤ R.eval k, shoupSelfDualNormalDataProg.code.Runs (encode (unary k))
        (encode (List.ofFn (fun i => (shoupBinField k hk).toBits (b i)),
          List.ofFn (fun i => List.ofFn (fun j => vectorBits (b.equivFun (b i * b j)))))) t := by
  obtain ⟨R, hR⟩ := shoupSelfDualNormalDataProg_time_le
  refine ⟨R, fun k hk hodd => ?_⟩
  letI : NeZero k := ⟨by omega⟩
  refine ⟨shoupSelfDualNormalBasis k hk hodd, shoupSelfDualNormalBasis_selfDual k hk hodd,
    shoupSelfDualNormalBasis_normal k hk hodd, ?_⟩
  obtain ⟨t, ht, hr⟩ := hR k
  exact ⟨t, ht, by simpa only [shoupSelfDualNormalDataProg_correct k hk hodd] using hr⟩

end MIPRE.SAT

end

end

/- MIPRE.Foundations.Introspection.BasisProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Executable conversion to the introspection field basis

The sampler's field arithmetic uses canonical Shoup polynomial coordinates,
whereas downsizing uses the constructed self-dual normal basis. These are two
different encodings. The fixed programs below construct that basis from its
unary odd degree and convert in both directions, including row-wise conversion.
No basis matrix is supplied as an oracle or chosen independently of the code.
-/

noncomputable section
namespace MIPRE.Introspection.BasisProgram
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryLinear Polynomial

/-- Evaluate supplied basis coordinates in the canonical polynomial basis. -/
def fromBasisProg : PolyTimeFun (Unary × List BitStr × BitStr) BitStr :=
  applyBitsProg.comp
    ((transposeBitsProg.comp (fst.pair (fst.comp snd))).pair (snd.comp snd))

theorem fromBasisProg_correct (k : ℕ) (hk : 1 ≤ k)
    (b : Module.Basis (Fin k) (ZMod 2) (shoupBinField k hk).carrier)
    (a : (shoupBinField k hk).carrier) :
    fromBasisProg (unary k, List.ofFn (fun i => (shoupBinField k hk).toBits (b i)),
      vectorBits (b.equivFun a)) = (shoupBinField k hk).toBits a := by
  change applyBits (transposeBits (unary k).length
    (List.ofFn fun i => (shoupBinField k hk).toBits (b i))) (vectorBits (b.equivFun a)) = _
  rw [length_unary, shoupBasisMatrix_encoding, applyBits_matrixBits,
    shoupBasisMatrix_mulVec, shoupCoordinateEquiv_encoding]

/-- Canonical field bits to the effective self-dual basis coordinates. -/
def toSelfDualProg : PolyTimeFun (Unary × BitStr) BitStr :=
  shoupInBasisProg.comp (fst.pair ((shoupSelfDualNormalBasisProg.comp fst).pair snd))

/-- Effective self-dual coordinates to canonical field bits. -/
def fromSelfDualProg : PolyTimeFun (Unary × BitStr) BitStr :=
  fromBasisProg.comp (fst.pair ((shoupSelfDualNormalBasisProg.comp fst).pair snd))

theorem toSelfDualProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (a : (shoupBinField k hk).carrier) :
    toSelfDualProg (unary k, (shoupBinField k hk).toBits a) =
      vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun a) := by
  change shoupInBasisProg (unary k, shoupSelfDualNormalBasisProg (unary k),
    (shoupBinField k hk).toBits a) = _
  rw [shoupSelfDualNormalBasisProg_correct k hk hodd, shoupInBasisProg_correct]

theorem fromSelfDualProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    (a : (shoupBinField k hk).carrier) :
    fromSelfDualProg (unary k,
      vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun a)) =
      (shoupBinField k hk).toBits a := by
  change fromBasisProg (unary k, shoupSelfDualNormalBasisProg (unary k),
    vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun a)) = _
  rw [shoupSelfDualNormalBasisProg_correct k hk hodd, fromBasisProg_correct]

/-- Construct the basis once for the row list, then convert each row. -/
def toSelfDualRowsProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  (mapWith (shoupInBasisProg.comp
    ((fst.comp snd).pair ((snd.comp snd).pair fst)))).comp
      (snd.pair (fst.pair (shoupSelfDualNormalBasisProg.comp fst)))

def fromSelfDualRowsProg : PolyTimeFun (Unary × List BitStr) (List BitStr) :=
  (mapWith (fromBasisProg.comp
    ((fst.comp snd).pair ((snd.comp snd).pair fst)))).comp
      (snd.pair (fst.pair (shoupSelfDualNormalBasisProg.comp fst)))

theorem toSelfDualRowsProg_apply (k : Unary) (vs : List BitStr) :
    toSelfDualRowsProg (k, vs) = vs.map (fun v => toSelfDualProg (k, v)) := rfl

theorem fromSelfDualRowsProg_apply (k : Unary) (vs : List BitStr) :
    fromSelfDualRowsProg (k, vs) = vs.map (fun v => fromSelfDualProg (k, v)) := rfl

theorem toSelfDualRowsProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {n : ℕ} (u : Fin n → (shoupBinField k hk).carrier) :
    toSelfDualRowsProg (unary k, (shoupBinField k hk).vecBits u) =
      List.ofFn (fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i))) := by
  simp only [toSelfDualRowsProg_apply, BinField.vecBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact toSelfDualProg_correct k hk hodd (u i)

theorem fromSelfDualRowsProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {n : ℕ} (u : Fin n → (shoupBinField k hk).carrier) :
    fromSelfDualRowsProg (unary k,
      List.ofFn (fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i)))) =
      (shoupBinField k hk).vecBits u := by
  simp only [fromSelfDualRowsProg_apply, BinField.vecBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  exact fromSelfDualProg_correct k hk hodd (u i)

end MIPRE.Introspection.BasisProgram
end

end

/- MIPRE.Foundations.Introspection.SeededLineProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Uniform programs for the seeded axis and diagonal stages

The field width, selector width, seed and vector data are all inputs of fixed
programs. Indices stay binary. The bounded vector scan masks the selected
direction or axis coordinate, and the diagonal stage invokes the actual Shoup
line-representative program. Malformed inputs still halt in polynomial time.
-/

noncomputable section
namespace MIPRE.Introspection.SeededLineProgram
open Cost Cost.PolyTimeFun SAT SeedProgram LineProgram

def indexedRows : PolyTimeFun (List BitStr) (List (ℕ × BitStr)) :=
  zip.comp ((range'P.comp ((const 0).pair length)).pair (PolyTimeFun.id _))

theorem indexedRows_apply (l : List BitStr) :
    indexedRows l = (List.range' 0 l.length).zip l := by
  simp [indexedRows]

def maskBeforeStep : PolyTimeFun ((ℕ × BitStr) × (Unary × ℕ)) BitStr :=
  ite (leNat.comp ((snd.comp snd).pair (fst.comp fst)))
    (snd.comp fst) (shoupZeroProg.comp (fst.comp snd))

/-- Zero all coordinates strictly before the supplied binary index. -/
def maskBeforeProg : PolyTimeFun (Unary × ℕ × List BitStr) (List BitStr) :=
  (mapWith maskBeforeStep).comp
    ((indexedRows.comp (snd.comp snd)).pair (fst.pair (fst.comp snd)))

theorem maskBeforeProg_apply (k : Unary) (i : ℕ) (v : List BitStr) :
    maskBeforeProg (k, i, v) = ((List.range' 0 v.length).zip v).map
      (fun p => if i ≤ p.1 then p.2 else shoupZeroProg k) := by
  simp [maskBeforeProg, maskBeforeStep, indexedRows_apply]

theorem maskBeforeProg_correct (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (i : ℕ)
    (v : Fin n → (shoupBinField k hk).carrier) :
    maskBeforeProg (unary k, i, (shoupBinField k hk).vecBits v) =
      (shoupBinField k hk).vecBits (fun j => if j.val < i then 0 else v j) := by
  rw [maskBeforeProg_apply, shoupZeroProg_correct k hk]
  apply List.ext_getElem
  · simp [BinField.vecBits]
  · intro j hj hj'
    simp only [BinField.vecBits, List.length_map, List.length_ofFn,
      List.getElem_map, List.getElem_zip, List.getElem_range', zero_add,
      List.getElem_ofFn]
    by_cases h : i ≤ j
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]

def zeroCoordinateStep : PolyTimeFun ((ℕ × BitStr) × (Unary × ℕ)) BitStr :=
  ite (ArrayProg.eqNat.comp ((snd.comp snd).pair (fst.comp fst)))
    (shoupZeroProg.comp (fst.comp snd)) (snd.comp fst)

/-- Zero only the selected axis coordinate. -/
def zeroCoordinateProg : PolyTimeFun (Unary × ℕ × List BitStr) (List BitStr) :=
  (mapWith zeroCoordinateStep).comp
    ((indexedRows.comp (snd.comp snd)).pair (fst.pair (fst.comp snd)))

theorem zeroCoordinateProg_apply (k : Unary) (i : ℕ) (v : List BitStr) :
    zeroCoordinateProg (k, i, v) = ((List.range' 0 v.length).zip v).map
      (fun p => if i = p.1 then shoupZeroProg k else p.2) := by
  simp [zeroCoordinateProg, zeroCoordinateStep, indexedRows_apply]

theorem zeroCoordinateProg_correct (k : ℕ) (hk : 1 ≤ k) {n : ℕ} (i : Fin n)
    (v : Fin n → (shoupBinField k hk).carrier) :
    zeroCoordinateProg (unary k, i.val, (shoupBinField k hk).vecBits v) =
      (shoupBinField k hk).vecBits (fun j => if j = i then 0 else v j) := by
  rw [zeroCoordinateProg_apply, shoupZeroProg_correct k hk]
  apply List.ext_getElem
  · simp [BinField.vecBits]
  · intro j hj hj'
    simp only [BinField.vecBits, List.length_map, List.length_ofFn,
      List.getElem_map, List.getElem_zip, List.getElem_range', zero_add,
      List.getElem_ofFn]
    by_cases h : i.val = j
    · simp [h, Fin.ext_iff, eq_comm]
    · simp [h, Fin.ext_iff, eq_comm]

/-- Raw input contains the unary field and selector widths, followed by the
canonical seed and the point vector. -/
def axisRepresentativeProg :
    PolyTimeFun ((Unary × Unary × BitStr) × List BitStr) (List BitStr) :=
  zeroCoordinateProg.comp ((fst.comp fst).pair ((selectorProg.comp fst).pair snd))

theorem axisRepresentativeProg_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (s : (shoupBinField k hk).carrier)
    (u : Fin (2 ^ j) → (shoupBinField k hk).carrier) :
    axisRepresentativeProg ((unary k, unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits u) =
      (shoupBinField k hk).vecBits
        (fun i => if i = selector (shoupBinField k hk) j hj s then 0 else u i) := by
  change zeroCoordinateProg (unary k, selectorProg (unary k, unary j,
    (shoupBinField k hk).toBits s), (shoupBinField k hk).vecBits u) = _
  rw [selectorProg_correct _ j hj, zeroCoordinateProg_correct]

def selectedDirectionProg :
    PolyTimeFun ((Unary × Unary × BitStr) × List BitStr) (List BitStr) :=
  maskBeforeProg.comp ((fst.comp fst).pair ((selectorProg.comp fst).pair snd))

theorem selectedDirectionProg_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (s : (shoupBinField k hk).carrier)
    (v : Fin (2 ^ j) → (shoupBinField k hk).carrier) :
    selectedDirectionProg ((unary k, unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits v) =
      (shoupBinField k hk).vecBits
        (fun i => if i < selector (shoupBinField k hk) j hj s then 0 else v i) := by
  change maskBeforeProg (unary k, selectorProg (unary k, unary j,
    (shoupBinField k hk).toBits s), (shoupBinField k hk).vecBits v) = _
  rw [selectorProg_correct _ j hj, maskBeforeProg_correct]
  simp only [Fin.lt_def]

/-- The actual diagonal stage returns the canonical point and selected
direction, preserving the seed in the caller's first-stage register. -/
def diagonalRepresentativeProg :
    PolyTimeFun ((Unary × Unary × BitStr) × List BitStr × List BitStr)
      (List BitStr × List BitStr) :=
  let v := selectedDirectionProg.comp (fst.pair (snd.comp snd))
  (lineRepresentativeProg.comp ((fst.comp fst).pair ((fst.comp snd).pair v))).pair v

theorem diagonalRepresentativeProg_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (s : (shoupBinField k hk).carrier)
    (u v : Fin (2 ^ j) → (shoupBinField k hk).carrier) :
    let v' := fun i => if i < selector (shoupBinField k hk) j hj s then 0 else v i
    diagonalRepresentativeProg ((unary k, unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits u, (shoupBinField k hk).vecBits v) =
      ((shoupBinField k hk).vecBits (representative u v'), (shoupBinField k hk).vecBits v') := by
  dsimp only
  change (lineRepresentativeProg (unary k, (shoupBinField k hk).vecBits u,
    selectedDirectionProg ((unary k, unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits v)),
    selectedDirectionProg ((unary k, unary j, (shoupBinField k hk).toBits s),
      (shoupBinField k hk).vecBits v)) = _
  rw [selectedDirectionProg_correct _ hk j hj, lineRepresentativeProg_correct]

theorem axisRepresentativeProg_runs (x : (Unary × Unary × BitStr) × List BitStr) :
    ∃ r ≤ axisRepresentativeProg.timeBound.eval (esize x),
      axisRepresentativeProg.code.Runs (encode x) (encode (axisRepresentativeProg x)) r :=
  axisRepresentativeProg.computes x

theorem diagonalRepresentativeProg_runs
    (x : (Unary × Unary × BitStr) × List BitStr × List BitStr) :
    ∃ r ≤ diagonalRepresentativeProg.timeBound.eval (esize x),
      diagonalRepresentativeProg.code.Runs (encode x) (encode (diagonalRepresentativeProg x)) r :=
  diagonalRepresentativeProg.computes x

end MIPRE.Introspection.SeededLineProgram
end

end

/- MIPRE.Foundations.Introspection.BinaryBlockProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Executable binary field blocks

A bounded scan splits an explicitly supplied number of fixed-width blocks.
Short inputs produce short or empty final blocks and long suffixes are ignored;
the program is total on all inputs. Canonical-width inputs split and flatten
exactly. Combined conversion interprets the flat CL vector in the constructed
self-dual basis and returns the field arithmetic's canonical Shoup rows.
-/

noncomputable section
namespace MIPRE.Introspection.BinaryBlock
open Cost Cost.PolyTimeFun Polynomial SAT LowDegree.BinaryLinear BasisProgram

def splitBlocks : ℕ → ℕ → BitStr → List BitStr
  | 0, _, _ => []
  | n + 1, k, v => v.take k :: splitBlocks n k (v.drop k)

theorem splitBlocks_length (n k : ℕ) (v : BitStr) : (splitBlocks n k v).length = n := by
  induction n generalizing v with
  | zero => rfl
  | succ n ih => simp [splitBlocks, ih]

def splitStep : PolyTimeFun ((BitStr × List BitStr) × Unary) (BitStr × List BitStr) :=
  (drop.comp ((fst.comp fst).pair snd)).pair
    (cons (take.comp ((fst.comp fst).pair snd)) (snd.comp fst))

theorem splitStep_apply (v : BitStr) (vs : List BitStr) (k : Unary) :
    splitStep ((v, vs), k) = (v.drop k.length, v.take k.length :: vs) := rfl

theorem splitStep_fold (n : ℕ) (k : Unary) (v : BitStr) (vs : List BitStr) :
    ((List.replicate n k).foldl splitStep.step (v, vs)).2 =
      (splitBlocks n k.length v).reverse ++ vs := by
  induction n generalizing v vs with
  | zero => simp [splitBlocks]
  | succ n ih =>
    change ((List.replicate n k).foldl splitStep.step
      (v.drop k.length, v.take k.length :: vs)).2 = _
    rw [ih]
    simp [splitBlocks, List.append_assoc]

/-- Inputs are number of blocks, block width, and flat bits, in that order. -/
def splitBlocksProg : PolyTimeFun (Unary × Unary × BitStr) (List BitStr) :=
  let scan := foldlAdd splitStep 2 (by
    rintro ⟨v, vs⟩ k
    have he := esize_list_append (v.take k.length) (v.drop k.length)
    rw [List.take_append_drop] at he
    simp only [splitStep_apply, esize_prod, esize_list_cons, eval_ofNat]
    omega)
  congr ((PolyTimeFun.reverse.comp snd).comp (scan.comp
    ((replicate.comp (fst.pair (fst.comp snd))).pair ((snd.comp snd).pair (const [])))))
    (fun p => splitBlocks p.1.length p.2.1.length p.2.2) (by
      rintro ⟨n, k, v⟩
      change (((List.replicate n.length k).foldl splitStep.step (v, [])).2).reverse = _
      rw [splitStep_fold, List.append_nil, List.reverse_reverse])

theorem splitBlocksProg_apply (n k : Unary) (v : BitStr) :
    splitBlocksProg (n, k, v) = splitBlocks n.length k.length v := rfl

/-- Concatenation is an actual ambient program with a polynomial bound. -/
def flattenProg : PolyTimeFun (List BitStr) BitStr :=
  congr ((foldlAdd append X (by
    intro l r
    have h := esize_list_append l r
    simp only [append_apply, eval_X]
    omega)).comp ((PolyTimeFun.id _).pair (const []))) List.flatten (by
      intro l
      change l.foldl (fun a b => a ++ b) [] = l.flatten
      simpa using (List.foldl_append_eq_append (l := l) (l' := []) (f := fun b => b)))

theorem flattenProg_apply (vs : List BitStr) : flattenProg vs = vs.flatten := rfl

theorem splitBlocks_flatten (k : ℕ) (vs : List BitStr)
    (hv : ∀ v ∈ vs, v.length = k) : splitBlocks vs.length k vs.flatten = vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    have hlen := hv v (by simp)
    have ht : (v ++ vs.flatten).take k = v := by rw [← hlen, List.take_left]
    have hd : (v ++ vs.flatten).drop k = vs.flatten := by rw [← hlen, List.drop_left]
    simp only [List.length_cons, splitBlocks, List.flatten_cons, ht, hd]
    rw [ih (fun w hw => hv w (by simp [hw]))]

/-- Read a flat self-dual vector as canonical Shoup field rows. -/
def decodeBlocksProg : PolyTimeFun (Unary × Unary × BitStr) (List BitStr) :=
  fromSelfDualRowsProg.comp ((fst.comp snd).pair splitBlocksProg)

/-- Write canonical Shoup rows as the flat self-dual CL vector. -/
def encodeBlocksProg : PolyTimeFun (Unary × List BitStr) BitStr :=
  flattenProg.comp toSelfDualRowsProg

theorem decodeBlocksProg_apply (n k : Unary) (v : BitStr) :
    decodeBlocksProg (n, k, v) = fromSelfDualRowsProg (k, splitBlocks n.length k.length v) := rfl

theorem encodeBlocksProg_apply (k : Unary) (vs : List BitStr) :
    encodeBlocksProg (k, vs) = (toSelfDualRowsProg (k, vs)).flatten := rfl

theorem encodeBlocksProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {n : ℕ} (u : Fin n → (shoupBinField k hk).carrier) :
    encodeBlocksProg (unary k, (shoupBinField k hk).vecBits u) =
      (List.ofFn (fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i)))).flatten := by
  rw [encodeBlocksProg_apply, toSelfDualRowsProg_correct k hk hodd]

theorem decodeBlocksProg_correct (k : ℕ) (hk : 1 ≤ k) [NeZero k] (hodd : Odd k)
    {n : ℕ} (u : Fin n → (shoupBinField k hk).carrier) :
    decodeBlocksProg (unary n, unary k,
      (List.ofFn (fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i)))).flatten) =
      (shoupBinField k hk).vecBits u := by
  rw [decodeBlocksProg_apply, length_unary, length_unary]
  have he := splitBlocks_flatten k
    (List.ofFn fun i => vectorBits ((shoupSelfDualNormalBasis k hk hodd).equivFun (u i))) (by
      intro v hv
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hv
      simp [vectorBits])
  simp only [List.length_ofFn] at he
  rw [he, fromSelfDualRowsProg_correct k hk hodd]

end MIPRE.Introspection.BinaryBlock
end

end

/- MIPRE.Foundations.Introspection.PauliStageProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform programs for all three Pauli sampling stages

The field width, selector width and point dimension are inputs, as are the
type tag, prefix and vector. The five computational branches cover point,
axis line, diagonal line, Pauli and the remaining Pauli-test types. In
particular, neither a finite table of field elements nor a dimension-dependent
program is used.
-/

noncomputable section
namespace MIPRE.Introspection.PauliStageProgram
open Cost Cost.PolyTimeFun SAT SeededLineProgram LineProgram

/-- The field registers in their fixed sampler order. -/
abbrev Fields := List BitStr × List BitStr × BitStr × List BitStr × BitStr × BitStr
abbrev Parameters := Unary × Unary × Unary
/-- Kind and basis: `0` point, `1` axis, `2` diagonal, `3` Pauli, `4` full. -/
abbrev Tag := ℕ × Bool
abbrev Input := Parameters × Tag × Fields × Fields

def fieldWidth : PolyTimeFun Input Unary := fst.comp fst
def selectorWidth : PolyTimeFun Input Unary := fst.comp (snd.comp fst)
def dimension : PolyTimeFun Input Unary := snd.comp (snd.comp fst)
def kind : PolyTimeFun Input ℕ := fst.comp (fst.comp snd)
def basis : PolyTimeFun Input Bool := snd.comp (fst.comp snd)
def prefixData : PolyTimeFun Input Fields := fst.comp (snd.comp snd)
def vector : PolyTimeFun Input Fields := snd.comp (snd.comp snd)

def pointX : PolyTimeFun Fields (List BitStr) := fst
def pointZ : PolyTimeFun Fields (List BitStr) := fst.comp snd
def seed : PolyTimeFun Fields BitStr := fst.comp (snd.comp snd)
def direction : PolyTimeFun Fields (List BitStr) := fst.comp (snd.comp (snd.comp snd))
def scalarX : PolyTimeFun Fields BitStr := fst.comp (snd.comp (snd.comp (snd.comp snd)))
def scalarZ : PolyTimeFun Fields BitStr := snd.comp (snd.comp (snd.comp (snd.comp snd)))

def zeroField : PolyTimeFun Input BitStr := shoupZeroProg.comp fieldWidth
def zeroPoint : PolyTimeFun Input (List BitStr) := ap₂ replicate dimension zeroField
def pack {A : Type*} [SizedEncoding A]
    (x z : PolyTimeFun A (List BitStr)) (s : PolyTimeFun A BitStr)
    (v : PolyTimeFun A (List BitStr)) (rx rz : PolyTimeFun A BitStr) :
    PolyTimeFun A Fields := x.pair (z.pair (s.pair (v.pair (rx.pair rz))))
def zeros : PolyTimeFun Input Fields :=
  pack zeroPoint zeroPoint zeroField zeroPoint zeroField zeroField
def isKind (t : ℕ) : PolyTimeFun Input Bool := ap₂ ArrayProg.eqNat kind (const t)

def stageOne : PolyTimeFun Input Fields :=
  let s := ite (isKind 1) (seed.comp vector)
    (ite (isKind 2) (seed.comp vector) zeroField)
  pack zeroPoint zeroPoint s zeroPoint zeroField zeroField

def stageTwo : PolyTimeFun Input Fields :=
  let v := ite (isKind 2)
    (selectedDirectionProg.comp
      ((fieldWidth.pair (selectorWidth.pair (seed.comp prefixData))).pair (direction.comp vector)))
    zeroPoint
  pack zeroPoint zeroPoint zeroField v zeroField zeroField

def selectedPoint : PolyTimeFun Input (List BitStr) :=
  ite basis (pointZ.comp vector) (pointX.comp vector)

def finalPoint : PolyTimeFun Input (List BitStr) :=
  ite (isKind 1)
    (axisRepresentativeProg.comp
      ((fieldWidth.pair (selectorWidth.pair (seed.comp prefixData))).pair selectedPoint))
    (ite (isKind 2)
      (lineRepresentativeProg.comp
        (fieldWidth.pair (selectedPoint.pair (direction.comp prefixData)))) selectedPoint)

def pointFields : PolyTimeFun Input Fields :=
  pack (ite basis zeroPoint finalPoint) (ite basis finalPoint zeroPoint)
    zeroField zeroPoint zeroField zeroField

def fullFields : PolyTimeFun Input Fields :=
  pack (pointX.comp vector) (pointZ.comp vector) zeroField zeroPoint
    (scalarX.comp vector) (scalarZ.comp vector)

def stageThree : PolyTimeFun Input Fields :=
  ite (isKind 0) pointFields
    (ite (isKind 1) pointFields
      (ite (isKind 2) pointFields (ite (isKind 3) zeros fullFields)))

/-- A single program selects the requested stage; out-of-range stages return zero. -/
def linear : PolyTimeFun (ℕ × Input) Fields :=
  ite (ap₂ ArrayProg.eqNat fst (const 1)) (stageOne.comp snd)
    (ite (ap₂ ArrayProg.eqNat fst (const 2)) (stageTwo.comp snd)
      (ite (ap₂ ArrayProg.eqNat fst (const 3)) (stageThree.comp snd) (zeros.comp snd)))

@[simp] theorem linear_one (x : Input) : linear (1, x) = stageOne x := rfl
@[simp] theorem linear_two (x : Input) : linear (2, x) = stageTwo x := rfl
@[simp] theorem linear_three (x : Input) : linear (3, x) = stageThree x := rfl

/-- Assemble three disjoint output registers without performing field arithmetic. -/
def assemble : PolyTimeFun (Fields × Fields × Fields) Fields :=
  pack (pointX.comp (snd.comp snd)) (pointZ.comp (snd.comp snd)) (seed.comp fst)
    (direction.comp (fst.comp snd)) (scalarX.comp (snd.comp snd))
    (scalarZ.comp (snd.comp snd))

def withPrefix : PolyTimeFun (Input × Fields) Input :=
  (fst.comp fst).pair ((fst.comp (snd.comp fst)).pair
    (snd.pair (vector.comp fst)))

def firstTwo : PolyTimeFun Input Fields :=
  let a := stageOne
  let b := stageTwo.comp (withPrefix.comp ((PolyTimeFun.id _).pair a))
  assemble.comp (a.pair (b.pair zeros))

def allThree : PolyTimeFun Input Fields :=
  let c := stageThree.comp (withPrefix.comp ((PolyTimeFun.id _).pair firstTwo))
  assemble.comp (firstTwo.pair (firstTwo.pair c))

/-- Uniform evaluation of each legal marginal, including both prefix-dependent stages. -/
def marginal : PolyTimeFun (ℕ × Input) Fields :=
  ite (ap₂ ArrayProg.eqNat fst (const 1)) (stageOne.comp snd)
    (ite (ap₂ ArrayProg.eqNat fst (const 2)) (firstTwo.comp snd)
      (ite (ap₂ ArrayProg.eqNat fst (const 3)) (allThree.comp snd) (zeros.comp snd)))

@[simp] theorem marginal_one (x : Input) : marginal (1, x) = stageOne x := rfl
@[simp] theorem marginal_two (x : Input) : marginal (2, x) = firstTwo x := rfl
@[simp] theorem marginal_three (x : Input) : marginal (3, x) = allThree x := rfl

end MIPRE.Introspection.PauliStageProgram
end

end


