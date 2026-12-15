-- Prove2me | Definitions.hex_15.hex_2e.Def_NCTBatch080
-- name    : NCTBatch080
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:21:50.648143+00:00
-- url     : https://prove2.me/theorems/152e8473-f384-5aed-be52-b8533b620128
-- title:
--   Polynomial arithmetic for binary field coordinates
-- statement:
--   Coefficient lists implement polynomial arithmetic in characteristic two. Square roots in the cyclic group algebra and the coordinate conversions give effective operations for constructing field bases.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/LowDegree/BinaryFold.lean
--   Companion modules in the same revision include MIPRE.Foundations.LowDegree.BinaryPolynomial, MIPRE.Foundations.LowDegree.BinarySquareRoot, MIPRE.Foundations.LowDegree.BinaryQuotient, MIPRE.Foundations.LowDegree.BinaryNormalize, MIPRE.Foundations.LowDegree.BinaryConstants.

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.CharP.Algebra
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.RingTheory.Polynomial.Content
import Mathlib.FieldTheory.Finite.Trace
import Definitions.hex_3e.hex_2b.Def_NCTCompose01
import Definitions.hex_04.hex_c6.Def_NCTBatch048
import Definitions.hex_94.hex_aa.Def_NCTSof01
import Definitions.hex_47.hex_74.Def_NCTBatch025
import Definitions.hex_d5.hex_51.Def_NCTSof14

/- MIPRE.Foundations.LowDegree.BinaryPolynomial -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-!
# Binary polynomial arithmetic on coefficient lists

Coefficient lists are little-endian. XOR implements addition, and multiplication
by the indeterminate is reduced using the lower coefficients of a monic modulus.
The semantic lemmas work in every characteristic-two commutative ring containing
a root of that modulus; the programs are uniform in the coefficient lists.
-/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost

variable {R : Type*} [CommRing R]

/-- Evaluate a little-endian binary coefficient list by Horner's rule. -/
def evalBits (z : R) : BitStr → R
  | [] => 0
  | b :: l => ofBool b + z * evalBits z l

@[simp] theorem evalBits_nil (z : R) : evalBits z [] = 0 := rfl

@[simp] theorem evalBits_cons (z : R) (b : Bool) (l : BitStr) :
    evalBits z (b :: l) = ofBool b + z * evalBits z l := rfl

/-- Horner semantics agrees with evaluation of the coefficient polynomial. -/
theorem eval₂_polyOfBits (f : ZMod 2 →+* R) (z : R) (l : BitStr) :
    (polyOfBits l).eval₂ f z = evalBits z l := by
  induction l with
  | nil => simp [polyOfBits]
  | cons b l ih =>
    rw [polyOfBits_cons]
    cases b <;> simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, ih, ofBool]

theorem evalBits_append (z : R) (a b : BitStr) :
    evalBits z (a ++ b) = evalBits z a + z ^ a.length * evalBits z b := by
  induction a with
  | nil => simp
  | cons x a ih => simp only [List.cons_append, evalBits_cons, ih, List.length_cons, pow_succ]; ring

@[simp] theorem evalBits_zero (z : R) (n : ℕ) :
    evalBits z (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ofBool, ih]

/-- Fixed-width XOR, used only with equal-width operands in correctness lemmas. -/
def xorBits (a b : BitStr) : BitStr := List.zipWith Bool.xor a b

@[simp] theorem length_xorBits (a b : BitStr) :
    (xorBits a b).length = min a.length b.length := by simp [xorBits]

theorem evalBits_xor [CharP R 2] (z : R) (a b : BitStr) (hlen : a.length = b.length) :
    evalBits z (xorBits a b) = evalBits z a + evalBits z b := by
  induction a generalizing b with
  | nil => cases b <;> simp_all [xorBits]
  | cons x a ih =>
    cases b with
    | nil => simp at hlen
    | cons y b =>
      have hb : (ofBool (Bool.xor x y) : R) = ofBool x + ofBool y := by
        cases x <;> cases y <;> simp [ofBool, CharTwo.add_self_eq_zero]
      simp only [xorBits, List.zipWith_cons_cons, evalBits_cons, hb]
      have ht := ih b (by simpa using hlen)
      change evalBits z (List.zipWith Bool.xor a b) = _ at ht
      rw [ht]
      ring

/-- Shift by one coefficient and discard the new highest coefficient. -/
def shiftLow (a : BitStr) : BitStr := (false :: a).dropLast

/-- Multiply by the indeterminate modulo `X^k + p`, with `p` represented by
exactly `k` lower coefficients. -/
def shiftReduce (p a : BitStr) : BitStr :=
  if a.getLastD false then xorBits (shiftLow a) p else shiftLow a

@[simp] theorem length_shiftLow (a : BitStr) : (shiftLow a).length = a.length := by
  simp [shiftLow]

theorem length_shiftReduce_le (p a : BitStr) : (shiftReduce p a).length ≤ a.length := by
  unfold shiftReduce
  split <;> simp

theorem length_shiftReduce (p a : BitStr) (h : a.length = p.length) :
    (shiftReduce p a).length = p.length := by
  unfold shiftReduce
  split <;> simp [h]

theorem evalBits_shiftLow (z : R) (a : BitStr) :
    evalBits z (shiftLow a) + z ^ a.length * ofBool (a.getLastD false) =
      z * evalBits z a := by
  have h : shiftLow a ++ [a.getLastD false] = false :: a := by
    simpa only [shiftLow, List.getLast_eq_getLastD] using
      List.dropLast_append_getLast (List.cons_ne_nil false a)
  have he := congrArg (evalBits z) h
  simpa [evalBits_append, ofBool] using he

/-- Reduction is correct whenever the chosen element satisfies the monic modulus. -/
theorem evalBits_shiftReduce [CharP R 2] (z : R) (p a : BitStr)
    (hlen : a.length = p.length) (hroot : z ^ p.length = evalBits z p) :
    evalBits z (shiftReduce p a) = z * evalBits z a := by
  have h := evalBits_shiftLow z a
  unfold shiftReduce
  split <;> rename_i hb
  · rw [evalBits_xor z _ _ (by simp [hlen])]
    rw [hb] at h
    simpa [ofBool, hlen, hroot] using h
  · have hb' : a.getLastD false = false := Bool.eq_false_iff.mpr hb
    rw [hb'] at h
    simpa [ofBool] using h

/-- Horner multiplication, reducing after every shift. -/
def mulReduce (p a b : BitStr) : BitStr :=
  b.foldr (fun bit acc =>
    if bit then xorBits (shiftReduce p acc) a else shiftReduce p acc)
    (List.replicate a.length false)

/-- Even malformed moduli and operands cannot increase the accumulator width. -/
theorem length_mulReduce_le (p a b : BitStr) : (mulReduce p a b).length ≤ a.length := by
  induction b with
  | nil => simp [mulReduce]
  | cons bit b ih =>
    change (if bit then xorBits (shiftReduce p (mulReduce p a b)) a
      else shiftReduce p (mulReduce p a b)).length ≤ _
    split
    · rw [length_xorBits]
      exact (min_le_left _ _).trans ((length_shiftReduce_le _ _).trans ih)
    · exact (length_shiftReduce_le _ _).trans ih

theorem length_mulReduce (p a b : BitStr) (h : a.length = p.length) :
    (mulReduce p a b).length = p.length := by
  induction b with
  | nil => simp [mulReduce, h]
  | cons bit b ih =>
    change (if bit then xorBits (shiftReduce p (mulReduce p a b)) a
      else shiftReduce p (mulReduce p a b)).length = _
    split <;> simp [length_shiftReduce p _ ih, h]

/-- The reduced multiplication algorithm computes multiplication in every
characteristic-two algebra in which the specified monic modulus vanishes. -/
theorem evalBits_mulReduce [CharP R 2] (z : R) (p a b : BitStr)
    (hlen : a.length = p.length) (hroot : z ^ p.length = evalBits z p) :
    evalBits z (mulReduce p a b) = evalBits z a * evalBits z b := by
  induction b with
  | nil => simp [mulReduce]
  | cons bit b ih =>
    change evalBits z (if bit then xorBits (shiftReduce p (mulReduce p a b)) a
      else shiftReduce p (mulReduce p a b)) = _
    have hl := length_mulReduce p a b hlen
    cases bit
    · simp only [Bool.false_eq_true, if_false, evalBits_cons, ofBool, zero_add]
      rw [evalBits_shiftReduce z p _ hl hroot, ih]
      ring
    · simp only [if_true, evalBits_cons, ofBool]
      rw [evalBits_xor z _ _ (by rw [length_shiftReduce p _ hl, hlen]),
        evalBits_shiftReduce z p _ hl hroot, ih]
      ring

section Programs

open PolyTimeFun

/-- Take a unary-specified number of coefficients in polynomial time. -/
noncomputable def takeBitsProg : PolyTimeFun (Unary × BitStr) BitStr :=
  PolyTimeFun.congr ((map snd).comp zip) (fun p => p.2.take p.1.length) (by
    rintro ⟨u, l⟩
    change (u.zip l).map Prod.snd = l.take u.length
    induction u generalizing l with
    | nil => simp
    | cons x u ih => cases l <;> simp [ih])

@[simp] theorem takeBitsProg_apply (p : Unary × BitStr) :
    takeBitsProg p = p.2.take p.1.length := rfl

/-- XOR of two bits, as an ambient program. -/
noncomputable def xorBitProg : PolyTimeFun (Bool × Bool) Bool :=
  PolyTimeFun.congr (ite fst (ite snd (const false) (const true)) snd) (fun p => p.1 ^^ p.2)
    (by rintro ⟨a, b⟩; cases a <;> cases b <;> rfl)

/-- Uniform polynomial-time addition of fixed-width coefficient vectors. -/
noncomputable def xorBitsProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  PolyTimeFun.congr ((map xorBitProg).comp zip) (fun p => xorBits p.1 p.2) (by
    intro p
    change (p.1.zip p.2).map (fun q => q.1 ^^ q.2) = List.zipWith Bool.xor p.1 p.2
    exact List.map_zip_eq_zipWith)

@[simp] theorem xorBitsProg_apply (p : BitStr × BitStr) :
    xorBitsProg p = xorBits p.1 p.2 := rfl

noncomputable def headProg : PolyTimeFun BitStr Bool :=
  PolyTimeFun.congr
    ((casesList (const false) (fst.comp snd)).comp ((const ()).pair (PolyTimeFun.id _)))
    (fun a => a.headD false) (by intro a; cases a <;> rfl)

noncomputable def tailProg : PolyTimeFun BitStr BitStr :=
  PolyTimeFun.congr
    ((casesList (const []) (snd.comp snd)).comp ((const ()).pair (PolyTimeFun.id _)))
    List.tail (by intro a; cases a <;> rfl)

noncomputable def shiftLowProg : PolyTimeFun BitStr BitStr :=
  PolyTimeFun.congr
    (reverse.comp (tailProg.comp (reverse.comp (cons (const false) (PolyTimeFun.id _)))))
    shiftLow (by
      intro a
      change ((false :: a).reverse.tail).reverse = (false :: a).dropLast
      rw [List.tail_reverse, List.reverse_reverse])

/-- Uniform polynomial-time multiplication by the indeterminate modulo a binary
monic polynomial. The input is the lower-coefficient vector and the operand. -/
noncomputable def shiftReduceProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  PolyTimeFun.congr
    (ite (headProg.comp (reverse.comp snd))
      (xorBitsProg.comp ((shiftLowProg.comp snd).pair fst)) (shiftLowProg.comp snd))
    (fun p => shiftReduce p.1 p.2) (by
      intro p
      change (if p.2.reverse.headD false then xorBits (shiftLow p.2) p.1 else shiftLow p.2) = _
      simp only [List.headD_eq_head?_getD, List.head?_reverse, ← List.getLastD_eq_getLast?]
      rfl)

@[simp] theorem shiftReduceProg_apply (p : BitStr × BitStr) :
    shiftReduceProg p = shiftReduce p.1 p.2 := rfl

abbrev MulState := BitStr × BitStr × BitStr

def mulStep (s : MulState) (bit : Bool) : MulState :=
  (s.1, s.2.1, if bit then xorBits (shiftReduce s.1 s.2.2) s.2.1
    else shiftReduce s.1 s.2.2)

noncomputable def mulStepProg : PolyTimeFun (MulState × Bool) MulState :=
  let p := fst.comp fst
  let a := fst.comp (snd.comp fst)
  let acc := snd.comp (snd.comp fst)
  let shifted := shiftReduceProg.comp (p.pair acc)
  p.pair (a.pair (ite snd (xorBitsProg.comp (shifted.pair a)) shifted))

theorem mulStepProg_apply (s : MulState) (bit : Bool) :
    mulStepProg (s, bit) = mulStep s bit := rfl

theorem mulStep_length (s : MulState) (bit : Bool) :
    (mulStep s bit).2.2.length ≤ s.2.2.length := by
  unfold mulStep
  split
  · change (xorBits (shiftReduce s.1 s.2.2) s.2.1).length ≤ _
    rw [length_xorBits]
    exact (min_le_left _ _).trans (length_shiftReduce_le _ _)
  · exact length_shiftReduce_le _ _

theorem foldl_mulStep (l : BitStr) (s : MulState) :
    (l.foldl mulStep s).1 = s.1 ∧
      (l.foldl mulStep s).2.1 = s.2.1 ∧
      (l.foldl mulStep s).2.2.length ≤ s.2.2.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, rfl, le_rfl⟩
  | cons bit l ih =>
    obtain ⟨hp, ha, hacc⟩ := ih (mulStep s bit)
    exact ⟨hp, ha, hacc.trans (mulStep_length s bit)⟩

theorem mulStepProg_bounded :
    PolyTimeFun.FoldBounded mulStepProg (4 * Polynomial.X + 4) := by
  intro l s pre xs _
  change esize (pre.foldl mulStep s) ≤ _
  obtain ⟨hp, ha, hacc⟩ := foldl_mulStep pre s
  have he := esize_bitStr_le (pre.foldl mulStep s).2.2
  have hinit := length_le_esize_list s.2.2
  change esize (pre.foldl mulStep s).1 +
    (esize (pre.foldl mulStep s).2.1 + esize (pre.foldl mulStep s).2.2 + 1) + 1 ≤ _
  rw [hp, ha]
  have hs : esize s = esize s.1 + (esize s.2.1 + esize s.2.2 + 1) + 1 := rfl
  simp only [esize_prod, hs, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

theorem foldr_mulStep (l : BitStr) (p a acc : BitStr) :
    l.foldr (fun bit s => mulStep s bit) (p, a, acc) =
      (p, a, l.foldr (fun bit v =>
        if bit then xorBits (shiftReduce p v) a else shiftReduce p v) acc) := by
  induction l with
  | nil => rfl
  | cons bit l ih => rw [List.foldr_cons, ih]; rfl

/-- Uniform polynomial-time multiplication modulo a binary monic polynomial.
The input carries its lower coefficients and the two operands. -/
noncomputable def mulReduceProg : PolyTimeFun (BitStr × BitStr × BitStr) BitStr :=
  let p : PolyTimeFun MulState BitStr := fst
  let a : PolyTimeFun MulState BitStr := fst.comp snd
  let b : PolyTimeFun MulState BitStr := snd.comp snd
  let zero := replicate.comp ((length.comp a).pair (const false))
  PolyTimeFun.congr
    ((snd.comp snd).comp
      ((foldl mulStepProg (4 * Polynomial.X + 4) mulStepProg_bounded).comp
        ((reverse.comp b).pair (p.pair (a.pair zero)))))
    (fun s => mulReduce s.1 s.2.1 s.2.2) (by
      intro s
      simp only [p, a, b, zero, comp_apply, fst_apply, snd_apply, pair_apply,
        reverse_apply, foldl_apply, replicate_apply, length_apply, length_unary,
        const_apply, mulStepProg_apply]
      change (s.2.2.reverse.foldl mulStep (s.1, s.2.1,
        List.replicate s.2.1.length false)).2.2 = _
      rw [List.foldl_reverse, foldr_mulStep]
      rfl)

@[simp] theorem mulReduceProg_apply (s : BitStr × BitStr × BitStr) :
    mulReduceProg s = mulReduce s.1 s.2.1 s.2.2 := rfl

end Programs

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinarySquareRoot -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-!
# A polynomial-time square root in the binary cyclic group algebra

For an odd-length coefficient vector, reading the doubled indices means reading
the even positions followed by the odd positions. Splitting those two lists and
appending them is polynomial-time in the ambient cost model. This implements the
square-root step of self-dualization; it does not compute the inverse Gram element
or the initial normal basis.
-/

namespace MIPRE.LowDegree

open Cost

variable {α : Type*}

/-- Split a list into its even-position and odd-position subsequences. -/
def splitParity : List α → List α × List α
  | [] => ([], [])
  | a :: l => (a :: (splitParity l).2, (splitParity l).1)

theorem splitParity_eq_foldr (l : List α) :
    splitParity l = l.foldr (fun a s => (a :: s.2, s.1)) ([], []) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [splitParity, ih]

theorem length_splitParity (l : List α) :
    (splitParity l).1.length = (l.length + 1) / 2 ∧
    (splitParity l).2.length = l.length / 2 := by
  induction l with
  | nil => simp [splitParity]
  | cons a l ih =>
    change (splitParity l).2.length + 1 = (l.length + 1 + 1) / 2 ∧
      (splitParity l).1.length = (l.length + 1) / 2
    rw [ih.1, ih.2]
    constructor <;> omega

theorem getD_splitParity (l : List α) (fallback : α) (n : ℕ) :
    (splitParity l).1.getD n fallback = l.getD (2 * n) fallback ∧
    (splitParity l).2.getD n fallback = l.getD (2 * n + 1) fallback := by
  induction l generalizing n with
  | nil => simp [splitParity]
  | cons a l ih =>
    constructor
    · cases n with
      | zero => simp [splitParity]
      | succ n =>
        simpa [splitParity, Nat.mul_succ, Nat.add_assoc]
          using (ih n).2
    · simpa [splitParity] using (ih n).1

/-- The doubled-index permutation for an odd-length coefficient vector. -/
def rootBits (l : List α) : List α := (splitParity l).1 ++ (splitParity l).2

@[simp] theorem length_rootBits (l : List α) : (rootBits l).length = l.length := by
  have h := length_splitParity l
  simp only [rootBits, List.length_append, h.1, h.2]
  omega

theorem getD_rootBits (l : List α) (fallback : α) (hodd : Odd l.length)
    {i : ℕ} (hi : i < l.length) :
    (rootBits l).getD i fallback = l.getD ((i + i) % l.length) fallback := by
  obtain ⟨r, hr⟩ := hodd
  have he : (splitParity l).1.length = r + 1 := by
    have := (length_splitParity l).1
    omega
  by_cases hsmall : i < r + 1
  · rw [rootBits, List.getD_eq_getElem?_getD,
      List.getElem?_append_left (by omega)]
    change (splitParity l).1.getD i fallback = _
    rw [(getD_splitParity l fallback i).1, Nat.mod_eq_of_lt (by omega), two_mul]
  · rw [rootBits, List.getD_eq_getElem?_getD,
      List.getElem?_append_right (by omega)]
    change (splitParity l).2.getD (i - (splitParity l).1.length) fallback = _
    rw [(getD_splitParity l fallback _).2, he]
    congr 1
    rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

section Programs

variable [SizedEncoding α]

noncomputable def splitParityStep :
    PolyTimeFun ((List α × List α) × α) (List α × List α) :=
  (PolyTimeFun.cons PolyTimeFun.snd (PolyTimeFun.snd.comp PolyTimeFun.fst)).pair
    (PolyTimeFun.fst.comp PolyTimeFun.fst)

theorem splitParityStep_size (s : List α × List α) (a : α) :
    esize (splitParityStep (s, a)) ≤ esize s +
      (Polynomial.X + 1 : Polynomial ℕ).eval (esize a) := by
  rcases s with ⟨e, o⟩
  simp [splitParityStep, esize_prod, esize_list_cons]
  omega

/-- The parity split, with an ambient program and polynomial cost proof. -/
noncomputable def splitParityProg : PolyTimeFun (List α) (List α × List α) :=
  PolyTimeFun.congr
    ((PolyTimeFun.foldlAdd splitParityStep (Polynomial.X + 1) splitParityStep_size).comp
      (PolyTimeFun.reverse.pair (PolyTimeFun.const ([], []))))
    splitParity (by
      intro l
      simp only [PolyTimeFun.comp_apply, PolyTimeFun.pair_apply, PolyTimeFun.reverse_apply,
        PolyTimeFun.const_apply, PolyTimeFun.foldlAdd_apply, List.foldl_reverse]
      exact (splitParity_eq_foldr l).symm)

@[simp] theorem splitParityProg_apply (l : List α) : splitParityProg l = splitParity l := rfl

/-- The coefficient square-root permutation, in polynomial time. -/
noncomputable def rootBitsProg : PolyTimeFun (List α) (List α) :=
  PolyTimeFun.append.comp splitParityProg

@[simp] theorem rootBitsProg_apply (l : List α) : rootBitsProg l = rootBits l := rfl

end Programs

/-- On bit vectors, the ambient running time is polynomial in the vector length. -/
theorem rootBitsProg_time_le : ∃ R : Polynomial ℕ, ∀ l : BitStr,
    ∃ t ≤ R.eval l.length,
      (rootBitsProg (α := Bool)).code.Runs (encode l) (encode (rootBits l)) t := by
  refine ⟨(rootBitsProg (α := Bool)).timeBound.comp (4 * Polynomial.X + 1), fun l => ?_⟩
  obtain ⟨t, ht, hr⟩ := (rootBitsProg (α := Bool)).computes l
  refine ⟨t, ht.trans ?_, hr⟩
  simpa using polynomial_eval_mono (rootBitsProg (α := Bool)).timeBound (esize_bitStr_le l)

section GroupAlgebra

variable {k : ℕ} [NeZero k]

/-- A binary coefficient list interpreted in the cyclic group algebra. -/
noncomputable def groupOfBits (l : BitStr) : AddMonoidAlgebra (ZMod 2) (ZMod k) :=
  .ofCoeff (Finsupp.onFinset Finset.univ (fun i => ofBool (l.getD i.val false))
    (fun i _ => Finset.mem_univ i))

@[simp] theorem coeff_groupOfBits (l : BitStr) (i : ZMod k) :
    (groupOfBits l).coeff i = ofBool (l.getD i.val false) := by
  simp [groupOfBits]

/-- The implemented permutation agrees with the algebraic square-root formula. -/
theorem groupOfBits_rootBits (l : BitStr) (hlen : l.length = k) (hk : Odd k) :
    groupOfBits (k := k) (rootBits l) = binarySquareRoot (groupOfBits l) := by
  apply AddMonoidAlgebra.coeff_injective
  ext i
  simp only [coeff_groupOfBits, coeff_binarySquareRoot]
  congr 1
  have hi : i.val < l.length := by rw [hlen]; exact ZMod.val_lt i
  simpa [ZMod.val_add, hlen] using getD_rootBits l false (hlen ▸ hk) hi

/-- Correctness of the polynomial-time square-root program on odd-length vectors. -/
theorem rootBitsProg_square (l : BitStr) (hlen : l.length = k) (hk : Odd k) :
    groupOfBits (k := k) (rootBitsProg l) * groupOfBits (k := k) (rootBitsProg l) =
      groupOfBits l := by
  rw [rootBitsProg_apply, groupOfBits_rootBits l hlen hk]
  exact binarySquareRoot_mul_self (by simpa using hk) _

end GroupAlgebra

end MIPRE.LowDegree

end

/- MIPRE.Foundations.LowDegree.BinaryQuotient -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-!
# Coordinates for arbitrary monic binary polynomial quotients

The basis and coefficient representation require only monicity. In particular,
the modulus need not be irreducible or squarefree. The abstract coordinate maps
are used in proofs; the executable addition and multiplication are the existing
uniform coefficient-list programs.
-/

noncomputable section

namespace MIPRE.LowDegree.BinaryQuotient

open Cost BinaryPolynomial

def coeffBit (z : ZMod 2) : Bool := decide (z = 1)

theorem ofBool_coeffBit (z : ZMod 2) : ofBool (coeffBit z) = z := by
  revert z
  decide

theorem coeffBit_ofBool (b : Bool) : coeffBit (ofBool b) = b := by
  cases b <;> decide

variable (f : Polynomial (ZMod 2)) (hf : f.Monic)

/-- The monic quotient's specified power-basis coordinate equivalence. -/
def coordinateEquiv : AdjoinRoot f ≃ₗ[ZMod 2] (Fin f.natDegree → ZMod 2) :=
  (AdjoinRoot.powerBasisAux' hf).equivFun

/-- Canonical bits of a quotient element in the monic power basis. -/
def toBits (x : AdjoinRoot f) : BitStr :=
  List.ofFn fun i => coeffBit ((AdjoinRoot.powerBasisAux' hf).repr x i)

/-- Decode the first `natDegree f` coefficients; omitted coefficients are zero. -/
def ofBits (l : BitStr) : AdjoinRoot f :=
  ∑ i : Fin f.natDegree,
    (ofBool (l.getD i false) : ZMod 2) • (AdjoinRoot.powerBasisAux' hf) i

/-- The canonical encoding has precisely the quotient dimension. -/
@[simp] theorem length_toBits (x : AdjoinRoot f) :
    (toBits f hf x).length = f.natDegree := List.length_ofFn

/-- Decoding a quotient element's canonical bits recovers the element. -/
@[simp] theorem ofBits_toBits (x : AdjoinRoot f) :
    ofBits f hf (toBits f hf x) = x := by
  let b := AdjoinRoot.powerBasisAux' hf
  refine (Finset.sum_congr rfl fun i _ => ?_).trans (b.sum_repr x)
  congr 1
  rw [show (toBits f hf x).getD (i : ℕ) false = coeffBit (b.repr x i) from by
    simp [toBits, b], ofBool_coeffBit]

/-- Every correctly sized list is already the canonical quotient encoding. -/
theorem toBits_ofBits (l : BitStr) (hlen : l.length = f.natDegree) :
    toBits f hf (ofBits f hf l) = l := by
  let b := AdjoinRoot.powerBasisAux' hf
  change (List.ofFn fun i : Fin f.natDegree =>
    coeffBit (b.repr (∑ j : Fin f.natDegree, (ofBool (l.getD j false) : ZMod 2) • b j) i)) = l
  have hc (i : Fin f.natDegree) :
      b.repr (∑ j : Fin f.natDegree, (ofBool (l.getD j false) : ZMod 2) • b j) i =
        ofBool (l.getD i false) := by
    simp [Finsupp.single_apply]
  simp only [hc, coeffBit_ofBool]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]

/-- Correct-width decoding equals evaluation at the quotient's canonical root. -/
theorem ofBits_eq_evalBits (l : BitStr) (hlen : l.length = f.natDegree) :
    ofBits f hf l = evalBits (AdjoinRoot.root f) l := by
  change (∑ i : Fin f.natDegree,
    (ofBool (l.getD i false) : ZMod 2) • (AdjoinRoot.powerBasisAux' hf) i) = _
  have hb (i : Fin f.natDegree) : (AdjoinRoot.powerBasisAux' hf) i =
      AdjoinRoot.root f ^ (i : ℕ) :=
    (AdjoinRoot.powerBasis' hf).basis_eq_pow i
  simp_rw [hb, Algebra.smul_def]
  rw [← eval₂_polyOfBits (algebraMap (ZMod 2) (AdjoinRoot f))]
  simp only [polyOfBits, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial]
  rw [hlen, ← Fin.sum_univ_eq_sum_range]
  rfl

/-- Canonical coefficient bits evaluate to the quotient element they encode. -/
@[simp] theorem evalBits_toBits (x : AdjoinRoot f) :
    evalBits (AdjoinRoot.root f) (toBits f hf x) = x := by
  rw [← ofBits_eq_evalBits f hf _ (length_toBits f hf x), ofBits_toBits]

include hf in
/-- Equality in any monic quotient is faithful on fixed-width coefficient lists. -/
theorem evalBits_eq_iff (a b : BitStr)
    (ha : a.length = f.natDegree) (hb : b.length = f.natDegree) :
    evalBits (AdjoinRoot.root f) a = evalBits (AdjoinRoot.root f) b ↔ a = b := by
  rw [← ofBits_eq_evalBits f hf a ha, ← ofBits_eq_evalBits f hf b hb]
  constructor
  · intro h
    have he := congrArg (toBits f hf) h
    simpa only [toBits_ofBits f hf a ha, toBits_ofBits f hf b hb] using he
  · rintro rfl
    rfl

/-- The quotient root satisfies the lower-coefficient reduction equation. -/
theorem root_eq (p : BitStr) (hpoly : f = polyOfBits (p ++ [true])) :
    AdjoinRoot.root f ^ p.length = evalBits (AdjoinRoot.root f) p := by
  nontriviality (AdjoinRoot f)
  let : CharP (AdjoinRoot f) 2 :=
    charP_of_injective_ringHom (AdjoinRoot.of f).injective 2
  have h : (polyOfBits (p ++ [true])).eval₂ (AdjoinRoot.of f) (AdjoinRoot.root f) = 0 := by
    rw [← hpoly]
    exact AdjoinRoot.eval₂_root f
  rw [eval₂_polyOfBits, evalBits_append] at h
  simp only [evalBits_cons, evalBits_nil, ofBool, if_true, mul_zero, add_zero, mul_one] at h
  exact (CharTwo.add_eq_zero.mp h).symm

/-- The fixed XOR program implements addition for any monic quotient. -/
theorem ofBits_xor (a b : BitStr)
    (ha : a.length = f.natDegree) (hb : b.length = f.natDegree) :
    ofBits f hf (xorBitsProg (a, b)) = ofBits f hf a + ofBits f hf b := by
  nontriviality (AdjoinRoot f)
  let : CharP (AdjoinRoot f) 2 :=
    charP_of_injective_ringHom (AdjoinRoot.of f).injective 2
  rw [xorBitsProg_apply, ofBits_eq_evalBits f hf _ (by simp [ha, hb]),
    ofBits_eq_evalBits f hf a ha, ofBits_eq_evalBits f hf b hb]
  exact evalBits_xor (AdjoinRoot.root f) a b (ha.trans hb.symm)

/-- Uniform modular multiplication works before irreducibility is known. -/
theorem ofBits_mulReduce (p a b : BitStr)
    (hp : p.length = f.natDegree) (hpoly : f = polyOfBits (p ++ [true]))
    (ha : a.length = f.natDegree) (hb : b.length = f.natDegree) :
    ofBits f hf (mulReduceProg (p, a, b)) = ofBits f hf a * ofBits f hf b := by
  nontriviality (AdjoinRoot f)
  let : CharP (AdjoinRoot f) 2 :=
    charP_of_injective_ringHom (AdjoinRoot.of f).injective 2
  rw [mulReduceProg_apply, ofBits_eq_evalBits f hf _
      ((length_mulReduce p a b (ha.trans hp.symm)).trans hp),
    ofBits_eq_evalBits f hf a ha, ofBits_eq_evalBits f hf b hb]
  exact evalBits_mulReduce _ p a b (ha.trans hp.symm) (root_eq f p hpoly)

end MIPRE.LowDegree.BinaryQuotient

end

end

/- MIPRE.Foundations.LowDegree.BinaryNormalize -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-!
# Normalizing binary coefficient lists

Remove trailing false coefficients by a right fold. The empty list represents
zero; every nonzero result ends in true. Both semantics and the ambient bound
hold on arbitrary coefficient lists, including redundant trailing zeros.
-/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

/-- Prepend a coefficient, suppressing zero coefficients above the leading term. -/
def normalizeStep (a : BitStr) (b : Bool) : BitStr :=
  if b then true :: a else if a.isEmpty then [] else false :: a

/-- Canonical coefficient list, with no trailing false coefficients. -/
def normalizeBits (a : BitStr) : BitStr := a.foldr (fun b s => normalizeStep s b) []

@[simp] theorem normalizeBits_nil : normalizeBits [] = [] := rfl

@[simp] theorem normalizeBits_cons (b : Bool) (a : BitStr) :
    normalizeBits (b :: a) = normalizeStep (normalizeBits a) b := rfl

/-- Normalizing cannot increase the coefficient width. -/
theorem length_normalizeStep_le (a : BitStr) (b : Bool) :
    (normalizeStep a b).length ≤ a.length + 1 := by
  cases b <;> simp [normalizeStep]
  split <;> simp

/-- The normalized representation is no longer than its input. -/
theorem length_normalizeBits_le (a : BitStr) : (normalizeBits a).length ≤ a.length := by
  induction a with
  | nil => simp
  | cons b a ih =>
    rw [normalizeBits_cons]
    have hs := length_normalizeStep_le (normalizeBits a) b
    simp only [List.length_cons]
    omega

/-- Suppression of high zero coefficients preserves evaluation in every ring. -/
theorem evalBits_normalizeStep {R : Type*} [CommRing R] (z : R) (a : BitStr) (b : Bool) :
    evalBits z (normalizeStep a b) = ofBool b + z * evalBits z a := by
  cases b <;> cases a <;> simp [normalizeStep, ofBool]

/-- Normalization preserves Horner evaluation. -/
theorem evalBits_normalizeBits {R : Type*} [CommRing R] (z : R) (a : BitStr) :
    evalBits z (normalizeBits a) = evalBits z a := by
  induction a with
  | nil => rfl
  | cons b a ih => rw [normalizeBits_cons, evalBits_normalizeStep, ih, evalBits_cons]

/-- The polynomial interpretation is Horner evaluation at the indeterminate. -/
theorem polyOfBits_eq_evalBits (a : BitStr) :
    polyOfBits a = evalBits (X : Polynomial (ZMod 2)) a := by
  induction a with
  | nil => simp [polyOfBits]
  | cons b a ih =>
    rw [polyOfBits_cons, evalBits_cons, ih]
    cases b <;> simp [ofBool]

/-- Normalization preserves the polynomial itself. -/
theorem polyOfBits_normalizeBits (a : BitStr) :
    polyOfBits (normalizeBits a) = polyOfBits a := by
  simpa only [polyOfBits_eq_evalBits] using evalBits_normalizeBits (X : Polynomial (ZMod 2)) a

/-- A nonempty normalized list has a leading coefficient equal to one. -/
theorem normalizeBits_getLast (a : BitStr) :
    normalizeBits a = [] ∨ (normalizeBits a).getLastD false = true := by
  induction a with
  | nil => exact Or.inl rfl
  | cons b a ih =>
    rcases ih with h | h
    · cases b <;> simp [normalizeBits_cons, normalizeStep, h]
    · have hn : normalizeBits a ≠ [] := by intro he; simp [he] at h
      cases ha : normalizeBits a with
      | nil => exact (hn ha).elim
      | cons c a =>
        cases b <;> simpa [normalizeBits_cons, normalizeStep, ha, List.getLastD_cons] using h

noncomputable def normalizeStepProg : PolyTimeFun (BitStr × Bool) BitStr :=
  congr (ite snd (cons (const true) fst)
    ((casesList (const []) (cons (const false) fst)).comp (fst.pair fst)))
    (fun p => normalizeStep p.1 p.2) (by rintro ⟨a, b⟩; cases b <;> cases a <;> rfl)

theorem normalizeStep_esize (a : BitStr) (b : Bool) :
    esize (normalizeStep a b) ≤ esize a + esize b + 1 := by
  cases b <;> cases a <;> simp [normalizeStep, esize_list_cons] <;> omega

theorem fold_normalizeStep_esize (l : BitStr) (a : BitStr) :
    esize (l.foldl normalizeStep a) ≤ esize a + esize l := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    have hs := normalizeStep_esize a b
    have hi := ih (normalizeStep a b)
    simp only [List.foldl_cons, esize_list_cons]
    omega

theorem normalizeStep_bounded : FoldBounded normalizeStepProg X := by
  intro l s pre post h
  change esize (pre.foldl normalizeStep s) ≤ _
  have hp := fold_normalizeStep_esize pre s
  have he := esize_list_append pre post
  simp only [esize_prod, Polynomial.eval_X]
  rw [← h] at he
  omega

/-- One fixed ambient program for canonical polynomial coefficient lists. -/
noncomputable def normalizeBitsProg : PolyTimeFun BitStr BitStr :=
  congr ((foldl normalizeStepProg X normalizeStep_bounded).comp
    (reverse.pair (const []))) normalizeBits (by
      intro a
      change a.reverse.foldl normalizeStep [] = a.foldr (fun b s => normalizeStep s b) []
      rw [List.foldl_reverse])

@[simp] theorem normalizeBitsProg_apply (a : BitStr) :
    normalizeBitsProg a = normalizeBits a := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryConstants -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Fixed-width zero and one for binary polynomial quotients -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost

/-- Zero and one use the width of the supplied lower-coefficient vector. -/
def zeroBits (p : BitStr) : BitStr := List.replicate p.length false

def oneBits : BitStr → BitStr
  | [] => []
  | _ :: p => true :: List.replicate p.length false

@[simp] theorem length_zeroBits (p : BitStr) : (zeroBits p).length = p.length := by
  simp [zeroBits]

@[simp] theorem length_oneBits (p : BitStr) : (oneBits p).length = p.length := by
  cases p <;> simp [oneBits]

variable {R : Type*} [CommRing R]

@[simp] theorem evalBits_zeroBits (z : R) (p : BitStr) : evalBits z (zeroBits p) = 0 := by
  simp [zeroBits]

theorem evalBits_oneBits (z : R) (p : BitStr) (hp : p ≠ []) : evalBits z (oneBits p) = 1 := by
  cases p <;> simp_all [oneBits, ofBool]

open Cost.PolyTimeFun

noncomputable def zeroBitsProg : PolyTimeFun BitStr BitStr :=
  congr (replicate.comp (length.pair (const false))) zeroBits (by intro p; simp [zeroBits])

noncomputable def oneBitsProg : PolyTimeFun BitStr BitStr :=
  congr ((casesList (const [])
    (cons (const true) (zeroBitsProg.comp (snd.comp snd)))).comp
      ((const ()).pair (PolyTimeFun.id _))) oneBits (by intro p; cases p <;> rfl)

@[simp] theorem zeroBitsProg_apply (p : BitStr) : zeroBitsProg p = zeroBits p := rfl
@[simp] theorem oneBitsProg_apply (p : BitStr) : oneBitsProg p = oneBits p := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryDivision -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Division by binary monic polynomials

The divisor is represented by its lower coefficients `p`; the leading one is
implicit. Horner long division keeps a fixed-width remainder and records each
discarded leading coefficient in the quotient. Division by the constant one
has a separate branch. No irreducibility or field structure is assumed.
-/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

variable {R : Type*} [CommRing R] [CharP R 2]

/-- The discarded bit records exactly the multiple of the monic modulus
removed by one reduction step, without any assumption that the modulus vanishes. -/
theorem evalBits_shiftReduce_division (z : R) (p a : BitStr)
    (hlen : a.length = p.length) :
    evalBits z (shiftReduce p a) +
      (evalBits z p + z ^ p.length) * ofBool (a.getLastD false) = z * evalBits z a := by
  have h := evalBits_shiftLow z a
  unfold shiftReduce
  cases hb : a.getLastD false
  · rw [hb] at h
    simpa only [Bool.false_eq_true, if_false, ofBool, mul_zero, add_zero] using h
  · rw [hb] at h
    simp only [if_true, ofBool, mul_one]
    rw [evalBits_xor z _ _ ((length_shiftLow a).trans hlen)]
    calc
      evalBits z (shiftLow a) + evalBits z p + (evalBits z p + z ^ p.length) =
          evalBits z (shiftLow a) + z ^ p.length + (evalBits z p + evalBits z p) := by ring
      _ = z * evalBits z a := by
        rw [CharTwo.add_self_eq_zero, add_zero]
        simpa only [hlen, ofBool, if_true, mul_one] using h

/-- Modulus, quotient, and remainder for a Horner division step. -/
abbrev DivisionState := BitStr × BitStr × BitStr

/-- One input coefficient is appended to the Horner computation. -/
def divisionStep (s : DivisionState) (b : Bool) : DivisionState :=
  (s.1, s.2.2.getLastD false :: s.2.1,
    if b then xorBits (shiftReduce s.1 s.2.2) (oneBits s.1)
    else shiftReduce s.1 s.2.2)

/-- Quotient width increases once per input coefficient; remainder width cannot grow. -/
theorem divisionStep_width (s : DivisionState) (b : Bool) :
    (divisionStep s b).1 = s.1 ∧
    (divisionStep s b).2.1.length = s.2.1.length + 1 ∧
    (divisionStep s b).2.2.length ≤ s.2.2.length := by
  refine ⟨rfl, rfl, ?_⟩
  cases b
  · exact length_shiftReduce_le _ _
  · change (xorBits (shiftReduce s.1 s.2.2) (oneBits s.1)).length ≤ _
    rw [length_xorBits]
    exact (min_le_left _ _).trans (length_shiftReduce_le _ _)

/-- The width invariant holds for arbitrary initial states, including malformed ones. -/
theorem fold_divisionStep_width (l : BitStr) (s : DivisionState) :
    (l.foldl divisionStep s).1 = s.1 ∧
    (l.foldl divisionStep s).2.1.length = s.2.1.length + l.length ∧
    (l.foldl divisionStep s).2.2.length ≤ s.2.2.length := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    obtain ⟨hp, hq, hr⟩ := ih (divisionStep s b)
    obtain ⟨hp', hq', hr'⟩ := divisionStep_width s b
    refine ⟨hp.trans hp', ?_, hr.trans hr'⟩
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- On well-formed states, a division step preserves the fixed remainder width. -/
theorem divisionStep_length (p q r : BitStr) (b : Bool) (hr : r.length = p.length) :
    (divisionStep (p, q, r) b).2.2.length = p.length := by
  cases b <;> simp [divisionStep, length_shiftReduce p r hr]

/-- Unnormalized Horner division result. -/
def divisionFold (p a : BitStr) : DivisionState :=
  a.foldr (fun b s => divisionStep s b) (p, [], zeroBits p)

/-- The right-fold state retains its modulus and its prescribed remainder width. -/
theorem divisionFold_width (p a : BitStr) :
    (divisionFold p a).1 = p ∧
    (divisionFold p a).2.1.length = a.length ∧
    (divisionFold p a).2.2.length = p.length := by
  induction a with
  | nil => simp [divisionFold]
  | cons b a ih =>
    change (divisionStep (divisionFold p a) b).1 = p ∧
      (divisionStep (divisionFold p a) b).2.1.length = (b :: a).length ∧
      (divisionStep (divisionFold p a) b).2.2.length = p.length
    refine ⟨ih.1, ?_, ?_⟩
    · simpa only [divisionStep, List.length_cons] using congrArg (· + 1) ih.2.1
    · exact (divisionStep_length _ _ _ b
        (ih.2.2.trans (congrArg List.length ih.1).symm)).trans (congrArg List.length ih.1)

/-- The division-step invariant is an identity in any characteristic-two ring. -/
theorem evalBits_divisionStep (z : R) (p q r : BitStr) (b : Bool) (hp : p ≠ [])
    (hr : r.length = p.length) :
    (evalBits z p + z ^ p.length) * evalBits z (divisionStep (p, q, r) b).2.1 +
      evalBits z (divisionStep (p, q, r) b).2.2 =
    ofBool b + z * ((evalBits z p + z ^ p.length) * evalBits z q + evalBits z r) := by
  have hs := evalBits_shiftReduce_division z p r hr
  have hl : (shiftReduce p r).length = (oneBits p).length := by
    rw [length_shiftReduce p r hr, length_oneBits]
  have h0 : (ofBool false : R) = 0 := rfl
  have h1 : (ofBool true : R) = 1 := rfl
  cases b <;> simp only [divisionStep, Bool.false_eq_true, if_false, if_true, evalBits_cons,
    h0, h1, zero_add, evalBits_xor z _ _ hl, evalBits_oneBits z p hp]
  · calc
      _ = z * ((evalBits z p + z ^ p.length) * evalBits z q) +
          (evalBits z (shiftReduce p r) +
            (evalBits z p + z ^ p.length) * ofBool (r.getLastD false)) := by ring
      _ = _ := by rw [hs]; ring
  · calc
      _ = 1 + z * ((evalBits z p + z ^ p.length) * evalBits z q) +
          (evalBits z (shiftReduce p r) +
            (evalBits z p + z ^ p.length) * ofBool (r.getLastD false)) := by ring
      _ = _ := by rw [hs]; ring

/-- Horner long division reconstructs the dividend. -/
theorem evalBits_divisionFold (z : R) (p a : BitStr) (hp : p ≠ []) :
    (evalBits z p + z ^ p.length) * evalBits z (divisionFold p a).2.1 +
      evalBits z (divisionFold p a).2.2 = evalBits z a := by
  induction a with
  | nil => simp [divisionFold]
  | cons b a ih =>
    have hw := divisionFold_width p a
    change (evalBits z p + z ^ p.length) *
      evalBits z (divisionStep (divisionFold p a) b).2.1 +
      evalBits z (divisionStep (divisionFold p a) b).2.2 = _
    have hs := evalBits_divisionStep z (divisionFold p a).1 (divisionFold p a).2.1
      (divisionFold p a).2.2 b (by simpa only [hw.1] using hp)
      (hw.2.2.trans (congrArg List.length hw.1).symm)
    change (evalBits z (divisionFold p a).1 + z ^ (divisionFold p a).1.length) *
      evalBits z (divisionStep (divisionFold p a) b).2.1 +
      evalBits z (divisionStep (divisionFold p a) b).2.2 = _ at hs
    rw [hw.1, ih] at hs
    exact hs

/-- Quotient and remainder by the monic polynomial `polyOfBits (p ++ [true])`.
The degree-zero case divides by one; all outputs are normalized. -/
def divModBits (p a : BitStr) : BitStr × BitStr :=
  if p.isEmpty then (normalizeBits a, [])
  else (normalizeBits (divisionFold p a).2.1, normalizeBits (divisionFold p a).2.2)

/-- Output widths are bounded by the input and divisor widths. -/
theorem divModBits_width (p a : BitStr) :
    (divModBits p a).1.length ≤ a.length ∧ (divModBits p a).2.length ≤ p.length := by
  unfold divModBits
  split
  · exact ⟨length_normalizeBits_le a, Nat.zero_le _⟩
  · have hw := divisionFold_width p a
    exact ⟨(length_normalizeBits_le _).trans hw.2.1.le,
      (length_normalizeBits_le _).trans hw.2.2.le⟩

/-- Monic division is correct as a polynomial identity, including division by one. -/
theorem polyOfBits_divModBits (p a : BitStr) :
    polyOfBits (p ++ [true]) * polyOfBits (divModBits p a).1 +
      polyOfBits (divModBits p a).2 = polyOfBits a := by
  by_cases hp : p = []
  · subst p
    change polyOfBits [true] * polyOfBits (normalizeBits a) + polyOfBits [] = _
    rw [polyOfBits_normalizeBits]
    simp [polyOfBits]
  · simp only [divModBits, List.isEmpty_eq_false_iff.mpr hp, Bool.false_eq_true, if_false]
    rw [polyOfBits_normalizeBits, polyOfBits_normalizeBits]
    simpa only [polyOfBits_eq_evalBits, evalBits_append, evalBits_cons, evalBits_nil,
      ofBool, if_true, mul_zero, add_zero, mul_one] using
      evalBits_divisionFold (X : Polynomial (ZMod 2)) p a hp

/-- Coefficients past a representation's width vanish. -/
theorem coeff_polyOfBits_eq_zero (a : BitStr) (i : ℕ) (hi : a.length ≤ i) :
    (polyOfBits a).coeff i = 0 := by
  simp [coeff_polyOfBits, List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, ofBool]

/-- The remainder has degree strictly smaller than the monic divisor. -/
theorem degree_divModBits_remainder_lt (p a : BitStr) :
    (polyOfBits (divModBits p a).2).degree < (p.length : WithBot ℕ) := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro i hi
  exact coeff_polyOfBits_eq_zero _ _ ((divModBits_width p a).2.trans hi)

noncomputable def headBitProg : PolyTimeFun BitStr Bool :=
  congr ((casesList (const false) (fst.comp snd)).comp
    ((const ()).pair (PolyTimeFun.id _)))
    (fun a => a.headD false) (by intro a; cases a <;> rfl)

noncomputable def lastBitProg : PolyTimeFun BitStr Bool :=
  congr (headBitProg.comp PolyTimeFun.reverse)
    (fun a => a.getLastD false) (by
      intro a
      change a.reverse.headD false = a.getLastD false
      simp only [List.headD_eq_head?_getD, List.head?_reverse, List.getLastD_eq_getLast?])

noncomputable def divisionStepProg : PolyTimeFun (DivisionState × Bool) DivisionState :=
  let p := fst.comp fst
  let q := fst.comp (snd.comp fst)
  let r := snd.comp (snd.comp fst)
  p.pair ((cons (lastBitProg.comp r) q).pair
    (ite snd (xorBitsProg.comp ((shiftReduceProg.comp (p.pair r)).pair (oneBitsProg.comp p)))
      (shiftReduceProg.comp (p.pair r))))

theorem divisionStep_bounded : FoldBounded divisionStepProg (12 * X + 12) := by
  intro l s pre post h
  change esize (pre.foldl divisionStep s) ≤ _
  obtain ⟨hp, hq, hr⟩ := fold_divisionStep_width pre s
  have hqsize := esize_bitStr_le (pre.foldl divisionStep s).2.1
  have hrsize := esize_bitStr_le (pre.foldl divisionStep s).2.2
  have hqin := length_le_esize_list s.2.1
  have hrin := length_le_esize_list s.2.2
  have hpre : pre.length ≤ l.length := by rw [h, List.length_append]; omega
  have hlin := length_le_esize_list l
  have hs : esize s = esize s.1 + (esize s.2.1 + esize s.2.2 + 1) + 1 := rfl
  change esize (pre.foldl divisionStep s).1 +
    (esize (pre.foldl divisionStep s).2.1 + esize (pre.foldl divisionStep s).2.2 + 1) + 1 ≤ _
  rw [hp]
  simp only [esize_prod, hs, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X]
  omega

/-- Ambient Horner long division, with one iteration per dividend coefficient. -/
noncomputable def divisionFoldProg : PolyTimeFun (BitStr × BitStr) DivisionState :=
  congr ((foldl divisionStepProg (12 * X + 12) divisionStep_bounded).comp
    ((PolyTimeFun.reverse.comp snd).pair (fst.pair ((const []).pair (zeroBitsProg.comp fst)))))
    (fun s => divisionFold s.1 s.2) (by
      intro s
      change s.2.reverse.foldl divisionStep (s.1, [], zeroBits s.1) = _
      rw [List.foldl_reverse]
      rfl)

@[simp] theorem divisionFoldProg_apply (p a : BitStr) :
    divisionFoldProg (p, a) = divisionFold p a := rfl

noncomputable def isEmptyBitsProg : PolyTimeFun BitStr Bool :=
  congr ((casesList (const true) (const false)).comp ((const ()).pair (PolyTimeFun.id _)))
    List.isEmpty (by intro a; cases a <;> rfl)

/-- Uniform deterministic polynomial-time division by any binary monic polynomial. -/
noncomputable def divModBitsProg : PolyTimeFun (BitStr × BitStr) (BitStr × BitStr) :=
  congr (ite (isEmptyBitsProg.comp fst) ((normalizeBitsProg.comp snd).pair (const []))
    (((normalizeBitsProg.comp (fst.comp snd)).pair (normalizeBitsProg.comp (snd.comp snd))).comp
      divisionFoldProg))
    (fun s => divModBits s.1 s.2) (by intro s; rfl)

@[simp] theorem divModBitsProg_apply (p a : BitStr) :
    divModBitsProg (p, a) = divModBits p a := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryCanonical -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Canonical binary polynomial degrees and monic division -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Polynomial

/-- The polynomial represented by a coefficient list has degree below its width. -/
theorem degree_polyOfBits_lt_length (a : BitStr) :
    (polyOfBits a).degree < (a.length : WithBot ℕ) := by
  rw [degree_lt_iff_coeff_zero]
  exact fun i hi => coeff_polyOfBits_eq_zero a i hi

/-- Appending a leading one makes the represented monic modulus explicit. -/
theorem polyOfBits_append_true (p : BitStr) :
    polyOfBits (p ++ [true]) = polyOfBits p + X ^ p.length := by
  simp only [polyOfBits_eq_evalBits, evalBits_append, evalBits_cons, evalBits_nil,
    ofBool, if_true, mul_zero, add_zero, mul_one]

/-- Every lower-coefficient vector specifies a monic polynomial. -/
theorem monic_polyOfBits_append_true (p : BitStr) :
    (polyOfBits (p ++ [true])).Monic := by
  rw [polyOfBits_append_true]
  apply (monic_X.pow p.length).add_of_right
  simpa only [degree_X_pow] using degree_polyOfBits_lt_length p

/-- The degree of a supplied monic modulus is exactly its lower-coefficient width. -/
theorem natDegree_polyOfBits_append_true (p : BitStr) :
    (polyOfBits (p ++ [true])).natDegree = p.length := by
  rw [polyOfBits_append_true, natDegree_add_eq_right_of_degree_lt, natDegree_X_pow]
  simpa only [degree_X_pow] using degree_polyOfBits_lt_length p

/-- A list with a true leading bit decomposes into its lower coefficients and that bit. -/
theorem dropLast_append_true (a : BitStr) (h : a.getLastD false = true) :
    a.dropLast ++ [true] = a := by
  have hn : a ≠ [] := by intro he; simp [he] at h
  have hh : a.getLast hn = true := by
    cases a with
    | nil => exact (hn rfl).elim
    | cons b a => simpa only [List.getLast_eq_getLastD, List.getLastD_cons] using h
  simpa only [hh] using List.dropLast_append_getLast hn

/-- A coefficient list with leading bit one represents a monic polynomial. -/
theorem monic_polyOfBits_of_getLast (a : BitStr) (h : a.getLastD false = true) :
    (polyOfBits a).Monic := by
  rw [← dropLast_append_true a h]
  exact monic_polyOfBits_append_true _

/-- For a nonzero canonical representation, width is degree plus one. -/
theorem natDegree_add_one_of_getLast (a : BitStr) (h : a.getLastD false = true) :
    (polyOfBits a).natDegree + 1 = a.length := by
  have hn : a ≠ [] := by intro he; simp [he] at h
  have hl : 0 < a.length := List.length_pos_iff.mpr hn
  have hd := natDegree_polyOfBits_append_true a.dropLast
  rw [dropLast_append_true a h, List.length_dropLast] at hd
  omega

/-- Normalizing produces the empty list exactly when the polynomial is zero. -/
theorem normalizeBits_eq_nil_iff (a : BitStr) :
    normalizeBits a = [] ↔ polyOfBits a = 0 := by
  constructor
  · intro h
    rw [← polyOfBits_normalizeBits a, h]
    simp [polyOfBits]
  · intro h
    rcases normalizeBits_getLast a with hn | hn
    · exact hn
    · have hm := monic_polyOfBits_of_getLast _ hn
      rw [polyOfBits_normalizeBits, h] at hm
      exact (hm.ne_zero rfl).elim

/-- A normalized nonzero input has degree plus one coefficients. -/
theorem length_normalizeBits (a : BitStr) (ha : polyOfBits a ≠ 0) :
    (normalizeBits a).length = (polyOfBits a).natDegree + 1 := by
  rcases normalizeBits_getLast a with hn | hn
  · exact (ha ((normalizeBits_eq_nil_iff a).mp hn)).elim
  · simpa only [polyOfBits_normalizeBits] using (natDegree_add_one_of_getLast _ hn).symm

/-- Over the binary field, every nonzero polynomial represented by bits is monic. -/
theorem monic_polyOfBits (a : BitStr) (ha : polyOfBits a ≠ 0) :
    (polyOfBits a).Monic := by
  rcases normalizeBits_getLast a with hn | hn
  · exact (ha ((normalizeBits_eq_nil_iff a).mp hn)).elim
  · simpa only [polyOfBits_normalizeBits] using monic_polyOfBits_of_getLast _ hn

/-- The executable division agrees with Mathlib's monic quotient and remainder. -/
theorem divModBits_eq_div_modByMonic (p a : BitStr) :
    (polyOfBits (divModBits p a).1, polyOfBits (divModBits p a).2) =
      (polyOfBits a /ₘ polyOfBits (p ++ [true]), polyOfBits a %ₘ polyOfBits (p ++ [true])) := by
  have h := div_modByMonic_unique (polyOfBits (divModBits p a).1)
    (polyOfBits (divModBits p a).2) (monic_polyOfBits_append_true p) (And.intro
      (by simpa only [add_comm] using polyOfBits_divModBits p a)
      (by simpa only [degree_eq_natDegree (monic_polyOfBits_append_true p).ne_zero,
        natDegree_polyOfBits_append_true] using degree_divModBits_remainder_lt p a))
  exact Prod.ext h.1.symm h.2.symm

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryGCD -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/






section

/-!
# Deterministic binary polynomial gcd

Euclidean division decreases the canonical divisor width. The original divisor
list supplies the iteration budget, and a zero-divisor state is absorbing.
The same width bound holds for malformed states, so the ambient program has a
global polynomial bound rather than a promise only on well-formed inputs.
-/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

/-- Two successive remainders in the Euclidean algorithm. -/
abbrev GCDState := BitStr × BitStr

/-- One bounded Euclidean iteration; its second input serves only as fuel. -/
def gcdStep (s : GCDState) (_ : Bool) : GCDState :=
  if s.2.isEmpty then s else (s.2, (divModBits s.2.dropLast s.1).2)

/-- The divisor width decreases on every nonterminal step, even on malformed states. -/
theorem gcdStep_second_length (s : GCDState) (b : Bool) :
    (gcdStep s b).2.length ≤ s.2.length - 1 := by
  by_cases hs : s.2 = []
  · simp [gcdStep, hs]
  · simpa only [gcdStep, List.isEmpty_eq_false_iff.mpr hs, Bool.false_eq_true, if_false,
      List.length_dropLast] using (divModBits_width s.2.dropLast s.1).2

/-- Both state components stay within the original maximum width. -/
theorem gcdStep_width (s : GCDState) (b : Bool) :
    max (gcdStep s b).1.length (gcdStep s b).2.length ≤ max s.1.length s.2.length := by
  unfold gcdStep
  split
  · exact le_rfl
  · have h := (divModBits_width s.2.dropLast s.1).2
    simp only [List.length_dropLast] at h
    exact max_le (le_max_right _ _) (h.trans ((Nat.sub_le _ _).trans (le_max_right _ _)))

/-- An entire bounded loop retains the original width bound. -/
theorem fold_gcdStep_width (l : BitStr) (s : GCDState) :
    max (l.foldl gcdStep s).1.length (l.foldl gcdStep s).2.length ≤
      max s.1.length s.2.length := by
  induction l generalizing s with
  | nil => exact le_rfl
  | cons b l ih => exact (ih (gcdStep s b)).trans (gcdStep_width s b)

/-- Each fuel bit removes one possible remaining divisor coefficient. -/
theorem fold_gcdStep_second_length (l : BitStr) (s : GCDState) :
    (l.foldl gcdStep s).2.length ≤ s.2.length - l.length := by
  induction l generalizing s with
  | nil => simp
  | cons b l ih =>
    have hi := ih (gcdStep s b)
    have hs := gcdStep_second_length s b
    simp only [List.foldl_cons, List.length_cons]
    omega

/-- Binary polynomials are already normalized as elements of the gcd monoid. -/
theorem normalize_polyOfBits (a : BitStr) : normalize (polyOfBits a) = polyOfBits a := by
  by_cases h : polyOfBits a = 0
  · simp [h]
  · exact (monic_polyOfBits a h).normalize_eq_self

/-- Each division step preserves the polynomial gcd and the canonical-divisor invariant. -/
theorem gcdStep_correct (s : GCDState) (b : Bool)
    (hs : s.2 = [] ∨ s.2.getLastD false = true) :
    gcd (polyOfBits (gcdStep s b).1) (polyOfBits (gcdStep s b).2) =
      gcd (polyOfBits s.1) (polyOfBits s.2) ∧
    ((gcdStep s b).2 = [] ∨ (gcdStep s b).2.getLastD false = true) := by
  by_cases hz : s.2 = []
  · simp [gcdStep, hz]
  · have hlead : s.2.getLastD false = true := hs.resolve_left hz
    simp only [gcdStep, List.isEmpty_eq_false_iff.mpr hz, Bool.false_eq_true, if_false]
    refine ⟨?_, ?_⟩
    · have hdiv := polyOfBits_divModBits s.2.dropLast s.1
      rw [dropLast_append_true s.2 hlead] at hdiv
      have hd : polyOfBits s.2 ∣ polyOfBits s.1 - polyOfBits (divModBits s.2.dropLast s.1).2 := by
        refine ⟨polyOfBits (divModBits s.2.dropLast s.1).1, ?_⟩
        rw [← hdiv]
        ring
      rw [← gcd_eq_of_dvd_sub_right hd, gcd_comm]
    · unfold divModBits
      split
      · exact Or.inl rfl
      · exact normalizeBits_getLast _

/-- The complete Euclidean loop preserves the polynomial gcd. -/
theorem fold_gcdStep_correct (l : BitStr) (s : GCDState)
    (hs : s.2 = [] ∨ s.2.getLastD false = true) :
    gcd (polyOfBits (l.foldl gcdStep s).1) (polyOfBits (l.foldl gcdStep s).2) =
      gcd (polyOfBits s.1) (polyOfBits s.2) := by
  induction l generalizing s with
  | nil => rfl
  | cons b l ih =>
    have h := gcdStep_correct s b hs
    exact (ih (gcdStep s b) h.2).trans h.1

/-- The binary Euclidean algorithm uses one iteration per original divisor bit. -/
def gcdBits (a b : BitStr) : BitStr :=
  (b.foldl gcdStep (normalizeBits a, normalizeBits b)).1

/-- The executable algorithm computes Mathlib's normalized polynomial gcd. -/
theorem polyOfBits_gcdBits (a b : BitStr) :
    polyOfBits (gcdBits a b) = gcd (polyOfBits a) (polyOfBits b) := by
  have hlen := fold_gcdStep_second_length b (normalizeBits a, normalizeBits b)
  have hb := length_normalizeBits_le b
  have hz : (b.foldl gcdStep (normalizeBits a, normalizeBits b)).2 = [] := by
    apply List.length_eq_zero_iff.mp
    simp only at hlen
    omega
  have h := fold_gcdStep_correct b (normalizeBits a, normalizeBits b) (normalizeBits_getLast b)
  rw [hz, show polyOfBits [] = 0 by simp [polyOfBits], gcd_zero_right,
    normalize_polyOfBits, polyOfBits_normalizeBits, polyOfBits_normalizeBits] at h
  exact h

/-- Both Euclidean state entries retain a canonical binary representation. -/
theorem fold_gcdStep_canonical (l : BitStr) (s : GCDState)
    (ha : s.1 = [] ∨ s.1.getLastD false = true)
    (hb : s.2 = [] ∨ s.2.getLastD false = true) :
    ((l.foldl gcdStep s).1 = [] ∨ (l.foldl gcdStep s).1.getLastD false = true) ∧
    ((l.foldl gcdStep s).2 = [] ∨ (l.foldl gcdStep s).2.getLastD false = true) := by
  induction l generalizing s with
  | nil => exact ⟨ha, hb⟩
  | cons b l ih =>
    apply ih (gcdStep s b)
    · unfold gcdStep
      split
      · exact ha
      · exact hb
    · exact (gcdStep_correct s b hb).2

/-- The gcd output has no trailing zero coefficient. -/
theorem gcdBits_canonical (a b : BitStr) :
    gcdBits a b = [] ∨ (gcdBits a b).getLastD false = true :=
  (fold_gcdStep_canonical b (normalizeBits a, normalizeBits b)
    (normalizeBits_getLast a) (normalizeBits_getLast b)).1

/-- Output width is bounded by the larger input representation. -/
theorem gcdBits_width (a b : BitStr) : (gcdBits a b).length ≤ max a.length b.length := by
  have h := fold_gcdStep_width b (normalizeBits a, normalizeBits b)
  exact (le_max_left _ _).trans (h.trans (max_le_max
    (length_normalizeBits_le a) (length_normalizeBits_le b)))

noncomputable def isEmptyRemProg : PolyTimeFun BitStr Bool :=
  congr ((casesList (const true) (const false)).comp ((const ()).pair (PolyTimeFun.id _)))
    List.isEmpty (by intro a; cases a <;> rfl)

noncomputable def tailBitsProg : PolyTimeFun BitStr BitStr :=
  congr ((casesList (const []) (snd.comp snd)).comp ((const ()).pair (PolyTimeFun.id _)))
    List.tail (by intro a; cases a <;> rfl)

/-- Remove the implicit leading coefficient before passing a canonical divisor to division. -/
noncomputable def dropLastBitsProg : PolyTimeFun BitStr BitStr :=
  congr (PolyTimeFun.reverse.comp (tailBitsProg.comp PolyTimeFun.reverse)) List.dropLast (by
    intro a
    change a.reverse.tail.reverse = a.dropLast
    rw [List.tail_reverse, List.reverse_reverse])

@[simp] theorem dropLastBitsProg_apply (a : BitStr) : dropLastBitsProg a = a.dropLast := rfl

noncomputable def gcdStepProg : PolyTimeFun (GCDState × Bool) GCDState :=
  ite (isEmptyRemProg.comp (snd.comp fst)) fst
    ((snd.comp fst).pair (snd.comp (divModBitsProg.comp
      ((dropLastBitsProg.comp (snd.comp fst)).pair (fst.comp fst)))))

theorem gcdStep_bounded : FoldBounded gcdStepProg (10 * X + 10) := by
  intro l s pre post _
  change esize (pre.foldl gcdStep s) ≤ _
  have hw := fold_gcdStep_width pre s
  have h1 := esize_bitStr_le (pre.foldl gcdStep s).1
  have h2 := esize_bitStr_le (pre.foldl gcdStep s).2
  have hs1 := length_le_esize_list s.1
  have hs2 := length_le_esize_list s.2
  have hs : esize s = esize s.1 + esize s.2 + 1 := rfl
  change esize (pre.foldl gcdStep s).1 + esize (pre.foldl gcdStep s).2 + 1 ≤ _
  simp only [esize_prod, hs, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

/-- A fixed deterministic ambient program for binary polynomial gcd. -/
noncomputable def gcdBitsProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  congr (fst.comp ((foldl gcdStepProg (10 * X + 10) gcdStep_bounded).comp
    (snd.pair ((normalizeBitsProg.comp fst).pair (normalizeBitsProg.comp snd)))))
    (fun s => gcdBits s.1 s.2) (by intro s; rfl)

@[simp] theorem gcdBitsProg_apply (a b : BitStr) : gcdBitsProg (a, b) = gcdBits a b := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryExactDivision -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Total polynomial quotient on binary coefficient lists -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

/-- Polynomial quotient on arbitrary coefficient lists. A zero divisor returns zero;
for a nonzero divisor its canonical leading one is passed implicitly to monic division. -/
def quotientBits (a b : BitStr) : BitStr :=
  if (normalizeBits b).isEmpty then []
  else (divModBits (normalizeBits b).dropLast a).1

/-- The total quotient program agrees with Mathlib polynomial division. -/
theorem polyOfBits_quotientBits (a b : BitStr) :
    polyOfBits (quotientBits a b) = polyOfBits a / polyOfBits b := by
  by_cases hb : polyOfBits b = 0
  · rw [quotientBits, (normalizeBits_eq_nil_iff b).mpr hb]
    rw [hb]
    simp [polyOfBits]
  · have hn : normalizeBits b ≠ [] := mt (normalizeBits_eq_nil_iff b).mp hb
    have hl := (normalizeBits_getLast b).resolve_left hn
    have hd := congrArg Prod.fst (divModBits_eq_div_modByMonic (normalizeBits b).dropLast a)
    simp only [dropLast_append_true _ hl, polyOfBits_normalizeBits] at hd
    rw [quotientBits, List.isEmpty_eq_false_iff.mpr hn]
    simpa only [Bool.false_eq_true, if_false, modByMonic_eq_mod,
      divByMonic_eq_div _ (monic_polyOfBits b hb)] using hd

/-- Exact divisibility reconstructs the dividend, with no search or field enumeration. -/
theorem polyOfBits_quotientBits_mul (a b : BitStr) (hb : polyOfBits b ≠ 0)
    (hdiv : polyOfBits b ∣ polyOfBits a) :
    polyOfBits b * polyOfBits (quotientBits a b) = polyOfBits a := by
  rw [polyOfBits_quotientBits]
  exact EuclideanDomain.mul_div_cancel' hb hdiv

/-- Quotient width never exceeds dividend width, even for malformed inputs. -/
theorem quotientBits_width (a b : BitStr) : (quotientBits a b).length ≤ a.length := by
  unfold quotientBits
  split
  · exact Nat.zero_le _
  · exact (divModBits_width _ _).1

noncomputable def isEmptyDivProg : PolyTimeFun BitStr Bool :=
  congr ((casesList (const true) (const false)).comp ((const ()).pair (PolyTimeFun.id _)))
    List.isEmpty (by intro a; cases a <;> rfl)

/-- One uniform ambient program for polynomial quotient, hence for exact division. -/
noncomputable def quotientBitsProg : PolyTimeFun (BitStr × BitStr) BitStr :=
  ite (isEmptyDivProg.comp (normalizeBitsProg.comp snd)) (const [])
    (fst.comp (divModBitsProg.comp
      ((dropLastBitsProg.comp (normalizeBitsProg.comp snd)).pair fst)))

@[simp] theorem quotientBitsProg_apply (a b : BitStr) :
    quotientBitsProg (a, b) = quotientBits a b := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryArtinSchreierProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Effective substitution by the Artin–Schreier polynomial -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

/-- One Horner step for substitution by `X² + X`. Both XOR inputs have equal width. -/
def artinSchreierStep (a : BitStr) (b : Bool) : BitStr :=
  b :: xorBits (false :: a) (a ++ [false])

@[simp] theorem artinSchreierStep_length (a : BitStr) (b : Bool) :
    (artinSchreierStep a b).length = a.length + 2 := by
  simp [artinSchreierStep]

/-- The Horner step has its stated semantics in every characteristic-two ring. -/
theorem evalBits_artinSchreierStep {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (a : BitStr) (b : Bool) :
    evalBits z (artinSchreierStep a b) = ofBool b + (z ^ 2 + z) * evalBits z a := by
  rw [artinSchreierStep, evalBits_cons, evalBits_xor z _ _ (by simp)]
  simp only [evalBits_cons, evalBits_append, evalBits_nil, ofBool, Bool.false_eq_true,
    ↓reduceIte, mul_zero, add_zero, zero_add]
  ring

/-- Substitute `X² + X`, then remove redundant trailing zero coefficients. -/
def substituteArtinSchreierBits (a : BitStr) : BitStr :=
  normalizeBits (a.foldr (fun b s => artinSchreierStep s b) [])

theorem evalBits_substituteArtinSchreierBits {R : Type*} [CommRing R] [CharP R 2]
    (z : R) (a : BitStr) :
    evalBits z (substituteArtinSchreierBits a) = evalBits (z ^ 2 + z) a := by
  rw [substituteArtinSchreierBits, evalBits_normalizeBits]
  induction a with
  | nil => rfl
  | cons b a ih =>
    simp only [List.foldr_cons, evalBits_artinSchreierStep, evalBits_cons, ih]

/-- The executable substitution agrees with polynomial composition. -/
theorem polyOfBits_substituteArtinSchreierBits (a : BitStr) :
    polyOfBits (substituteArtinSchreierBits a) = (polyOfBits a).comp (X ^ 2 + X) := by
  rw [polyOfBits_eq_evalBits, evalBits_substituteArtinSchreierBits]
  exact (eval₂_polyOfBits Polynomial.C (X ^ 2 + X) a).symm

theorem fold_artinSchreierStep_length (l a : BitStr) :
    (l.foldl artinSchreierStep a).length = a.length + 2 * l.length := by
  induction l generalizing a with
  | nil => simp
  | cons b l ih =>
    rw [List.foldl_cons, ih, artinSchreierStep_length, List.length_cons]
    omega

noncomputable def artinSchreierStepProg : PolyTimeFun (BitStr × Bool) BitStr :=
  cons snd (xorBitsProg.comp ((cons (const false) fst).pair
    (append.comp (fst.pair (const [false])))))

theorem artinSchreierStep_bounded : FoldBounded artinSchreierStepProg (12 * X + 1) := by
  intro l s pre post h
  change esize (pre.foldl artinSchreierStep s) ≤ _
  have hw := fold_artinSchreierStep_length pre s
  have he := esize_bitStr_le (pre.foldl artinSchreierStep s)
  have hs := length_le_esize_bitStr s
  have hl := length_le_esize_bitStr l
  have hp : pre.length ≤ l.length := by rw [h, List.length_append]; omega
  simp only [eval_add, eval_mul, eval_ofNat, eval_X, esize_prod]
  omega

/-- A single ambient polynomial-time program for `X² + X` substitution. -/
noncomputable def substituteArtinSchreierBitsProg : PolyTimeFun BitStr BitStr :=
  congr (normalizeBitsProg.comp ((foldl artinSchreierStepProg (12 * X + 1)
    artinSchreierStep_bounded).comp (reverse.pair (const []))))
    substituteArtinSchreierBits (by
      intro a
      change normalizeBits (a.reverse.foldl artinSchreierStep []) = _
      rw [List.foldl_reverse]
      rfl)

@[simp] theorem substituteArtinSchreierBitsProg_apply (a : BitStr) :
    substituteArtinSchreierBitsProg a = substituteArtinSchreierBits a := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryPower -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Binary exponentiation in a polynomial-basis field

The exponent remains a little-endian bit string. The loop performs one squaring
and at most one multiplication per bit and keeps fixed-width coefficient vectors.
Its polynomial bound also holds for malformed inputs.
-/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

abbrev PowerState := BitStr × BitStr × BitStr

def powerStep (s : PowerState) (b : Bool) : PowerState :=
  (s.1, mulReduce s.1 s.2.1 s.2.1,
    if b then mulReduce s.1 s.2.2 s.2.1 else s.2.2)

theorem powerStep_width (s : PowerState) (b : Bool) :
    (powerStep s b).1 = s.1 ∧
    (powerStep s b).2.1.length ≤ s.2.1.length ∧
    (powerStep s b).2.2.length ≤ s.2.2.length := by
  refine ⟨rfl, length_mulReduce_le _ _ _, ?_⟩
  cases b
  · exact le_rfl
  · exact length_mulReduce_le _ _ _

theorem fold_powerStep_width (l : BitStr) (s : PowerState) :
    (l.foldl powerStep s).1 = s.1 ∧
    (l.foldl powerStep s).2.1.length ≤ s.2.1.length ∧
    (l.foldl powerStep s).2.2.length ≤ s.2.2.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, le_rfl, le_rfl⟩
  | cons b l ih =>
    obtain ⟨hp, ha, hc⟩ := ih (powerStep s b)
    obtain ⟨_, ha', hc'⟩ := powerStep_width s b
    exact ⟨hp, ha.trans ha', hc.trans hc'⟩

theorem fold_powerStep_length (l : BitStr) (p a c : BitStr)
    (ha : a.length = p.length) (hc : c.length = p.length) :
    (l.foldl powerStep (p, a, c)).2.2.length = p.length := by
  induction l generalizing a c with
  | nil => exact hc
  | cons b l ih =>
    change (l.foldl powerStep
      (p, mulReduce p a a, if b then mulReduce p c a else c)).2.2.length = _
    apply ih _ _ (length_mulReduce _ _ _ ha)
    cases b
    · exact hc
    · exact length_mulReduce _ _ _ hc

/-- Repeated squaring with a binary exponent. -/
def powerBits (p a e : BitStr) : BitStr :=
  (e.foldl powerStep (p, a, oneBits p)).2.2

theorem length_powerBits (p a e : BitStr) (ha : a.length = p.length) :
    (powerBits p a e).length = p.length :=
  fold_powerStep_length e p a (oneBits p) ha (length_oneBits p)

variable {R : Type*} [CommRing R] [CharP R 2]

theorem evalBits_fold_powerStep (z : R) (p a c e : BitStr)
    (hroot : z ^ p.length = evalBits z p)
    (ha : a.length = p.length) (hc : c.length = p.length) :
    evalBits z (e.foldl powerStep (p, a, c)).2.2 =
      evalBits z c * evalBits z a ^ bitsVal e := by
  induction e generalizing a c with
  | nil => simp [bitsVal]
  | cons b e ih =>
    change evalBits z (e.foldl powerStep
      (p, mulReduce p a a, if b then mulReduce p c a else c)).2.2 = _
    cases b
    · simp only [Bool.false_eq_true, if_false]
      rw [ih _ _ (length_mulReduce _ _ _ ha) hc, evalBits_mulReduce z p a a ha hroot]
      simp [bitsVal_cons, Nat.bit, pow_mul, pow_two]
    · simp only [if_true]
      rw [ih _ _ (length_mulReduce _ _ _ ha) (length_mulReduce _ _ _ hc),
        evalBits_mulReduce z p a a ha hroot, evalBits_mulReduce z p c a hc hroot]
      simp only [bitsVal_cons, Nat.bit, Bool.cond_true]
      rw [pow_add, pow_one, pow_mul]
      ring

/-- Correctness for every characteristic-two ring containing a root of the modulus. -/
theorem evalBits_powerBits (z : R) (p a e : BitStr) (hp : p ≠ [])
    (hroot : z ^ p.length = evalBits z p) (ha : a.length = p.length) :
    evalBits z (powerBits p a e) = evalBits z a ^ bitsVal e := by
  rw [powerBits, evalBits_fold_powerStep z p a _ e hroot ha (length_oneBits p),
    evalBits_oneBits z p hp, one_mul]

noncomputable def powerStepProg : PolyTimeFun (PowerState × Bool) PowerState :=
  let p := fst.comp fst
  let a := fst.comp (snd.comp fst)
  let c := snd.comp (snd.comp fst)
  p.pair ((mulReduceProg.comp (p.pair (a.pair a))).pair
    (ite snd (mulReduceProg.comp (p.pair (c.pair a))) c))

theorem powerStep_bounded : FoldBounded powerStepProg (9 * X + 9) := by
  intro l s pre post _
  change esize (pre.foldl powerStep s) ≤ _
  obtain ⟨hp, ha, hc⟩ := fold_powerStep_width pre s
  have ha0 := length_le_esize_list s.2.1
  have hc0 := length_le_esize_list s.2.2
  have hsa := esize_bitStr_le (pre.foldl powerStep s).2.1
  have hsc := esize_bitStr_le (pre.foldl powerStep s).2.2
  have hs : esize s = esize s.1 + (esize s.2.1 + esize s.2.2 + 1) + 1 := rfl
  rw [esize_prod, esize_prod, hp]
  grw [hsa, hsc, ha, hc, ha0, hc0]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, esize_prod]
  omega

/-- One uniform ambient program for exponentiation with binary exponent input. -/
noncomputable def powerBitsProg : PolyTimeFun (BitStr × BitStr × BitStr) BitStr :=
  congr ((snd.comp snd).comp
    ((foldl powerStepProg (9 * X + 9) powerStep_bounded).comp
      ((snd.comp snd).pair
        (fst.pair ((fst.comp snd).pair (oneBitsProg.comp fst))))))
    (fun a => powerBits a.1 a.2.1 a.2.2) (by intro a; rfl)

@[simp] theorem powerBitsProg_apply (p a e : BitStr) :
    powerBitsProg (p, a, e) = powerBits p a e := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryTrace -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-!
# Effective Frobenius iteration and trace

A fixed-width loop squares its current field element and adds it to a trace
accumulator. The loop count is unary, so `k` Frobenius operations take `poly(k)`
time even though the represented exponent is `2^k`.
-/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

def traceStep (s : PowerState) (_ : Unit) : PowerState :=
  (s.1, mulReduce s.1 s.2.1 s.2.1, xorBits s.2.2 s.2.1)

theorem traceStep_width (s : PowerState) (u : Unit) :
    (traceStep s u).1 = s.1 ∧
    (traceStep s u).2.1.length ≤ s.2.1.length ∧
    (traceStep s u).2.2.length ≤ s.2.2.length :=
  ⟨rfl, length_mulReduce_le _ _ _, by
    change (xorBits s.2.2 s.2.1).length ≤ _
    rw [length_xorBits]
    exact min_le_left _ _⟩

theorem fold_traceStep_width (u : Unary) (s : PowerState) :
    (u.foldl traceStep s).1 = s.1 ∧
    (u.foldl traceStep s).2.1.length ≤ s.2.1.length ∧
    (u.foldl traceStep s).2.2.length ≤ s.2.2.length := by
  induction u generalizing s with
  | nil => exact ⟨rfl, le_rfl, le_rfl⟩
  | cons b u ih =>
    obtain ⟨hp, ha, hc⟩ := ih (traceStep s b)
    obtain ⟨_, ha', hc'⟩ := traceStep_width s b
    exact ⟨hp, ha.trans ha', hc.trans hc'⟩

theorem fold_traceStep_length (u : Unary) (p a c : BitStr)
    (ha : a.length = p.length) (hc : c.length = p.length) :
    (u.foldl traceStep (p, a, c)).2.1.length = p.length ∧
    (u.foldl traceStep (p, a, c)).2.2.length = p.length := by
  induction u generalizing a c with
  | nil => exact ⟨ha, hc⟩
  | cons b u ih =>
    exact ih _ _ (length_mulReduce _ _ _ ha) (by simp [length_xorBits, ha, hc])

/-- Both the final Frobenius iterate and the sum of the preceding iterates. -/
def frobeniusTrace (p a : BitStr) (u : Unary) : BitStr × BitStr :=
  (u.foldl traceStep (p, a, zeroBits p)).2

theorem length_frobeniusTrace (p a : BitStr) (u : Unary) (ha : a.length = p.length) :
    (frobeniusTrace p a u).1.length = p.length ∧
    (frobeniusTrace p a u).2.length = p.length :=
  fold_traceStep_length u p a _ ha (length_zeroBits p)

variable {R : Type*} [CommRing R] [CharP R 2]

theorem evalBits_fold_traceStep (z : R) (p a c : BitStr) (u : Unary)
    (hroot : z ^ p.length = evalBits z p)
    (ha : a.length = p.length) (hc : c.length = p.length) :
    evalBits z (u.foldl traceStep (p, a, c)).2.1 = evalBits z a ^ (2 ^ u.length) ∧
    evalBits z (u.foldl traceStep (p, a, c)).2.2 =
      evalBits z c + ∑ i ∈ Finset.range u.length, evalBits z a ^ (2 ^ i) := by
  induction u generalizing a c with
  | nil => simp
  | cons b u ih =>
    obtain ⟨hi, hs⟩ := ih (mulReduce p a a) (xorBits c a)
      (length_mulReduce _ _ _ ha) (by simp [length_xorBits, ha, hc])
    change evalBits z (u.foldl traceStep (p, mulReduce p a a, xorBits c a)).2.1 = _ ∧
      evalBits z (u.foldl traceStep (p, mulReduce p a a, xorBits c a)).2.2 = _
    rw [hi, hs, evalBits_mulReduce z p a a ha hroot,
      evalBits_xor z c a (hc.trans ha.symm)]
    have hp (i : ℕ) : (evalBits z a * evalBits z a) ^ (2 ^ i) =
        evalBits z a ^ (2 ^ (i + 1)) := by
      rw [← pow_two, ← pow_mul, pow_succ']
    constructor
    · exact hp u.length
    · simp only [List.length_cons, Finset.sum_range_succ', hp, pow_zero, pow_one]
      ring

/-- Squaring and accumulating computes the Frobenius orbit and its trace sum. -/
theorem evalBits_frobeniusTrace (z : R) (p a : BitStr) (u : Unary)
    (hroot : z ^ p.length = evalBits z p) (ha : a.length = p.length) :
    evalBits z (frobeniusTrace p a u).1 = evalBits z a ^ (2 ^ u.length) ∧
    evalBits z (frobeniusTrace p a u).2 =
      ∑ i ∈ Finset.range u.length, evalBits z a ^ (2 ^ i) := by
  have h := evalBits_fold_traceStep z p a (zeroBits p) u hroot ha (length_zeroBits p)
  simpa only [frobeniusTrace, evalBits_zeroBits, zero_add] using h

/-- The accumulated sum is the algebraic trace, embedded into the extension field. -/
theorem evalBits_frobeniusTrace_trace {F : Type*} [Field F] [Finite F] [CharP F 2]
    [Algebra (ZMod 2) F] (z : F) (p a : BitStr)
    (hdegree : Module.finrank (ZMod 2) F = p.length)
    (hroot : z ^ p.length = evalBits z p) (ha : a.length = p.length) :
    evalBits z (frobeniusTrace p a (unary p.length)).2 =
      algebraMap (ZMod 2) F (Algebra.trace (ZMod 2) F (evalBits z a)) := by
  rw [(evalBits_frobeniusTrace z p a _ hroot ha).2,
    FiniteField.algebraMap_trace_eq_sum_pow, hdegree, length_unary]
  simp

noncomputable def traceStepProg : PolyTimeFun (PowerState × Unit) PowerState :=
  let p := fst.comp fst
  let a := fst.comp (snd.comp fst)
  let c := snd.comp (snd.comp fst)
  p.pair ((mulReduceProg.comp (p.pair (a.pair a))).pair (xorBitsProg.comp (c.pair a)))

theorem traceStep_bounded : FoldBounded traceStepProg (9 * X + 9) := by
  intro l s pre post _
  change esize (pre.foldl traceStep s) ≤ _
  obtain ⟨hp, ha, hc⟩ := fold_traceStep_width pre s
  have ha0 := length_le_esize_list s.2.1
  have hc0 := length_le_esize_list s.2.2
  have hsa := esize_bitStr_le (pre.foldl traceStep s).2.1
  have hsc := esize_bitStr_le (pre.foldl traceStep s).2.2
  have hs : esize s = esize s.1 + (esize s.2.1 + esize s.2.2 + 1) + 1 := rfl
  rw [esize_prod, esize_prod, hp]
  grw [hsa, hsc, ha, hc, ha0, hc0]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, esize_prod]
  omega

/-- Uniform computation of Frobenius iteration and the associated trace sum. -/
noncomputable def frobeniusTraceProg :
    PolyTimeFun (BitStr × BitStr × Unary) (BitStr × BitStr) :=
  congr (snd.comp ((foldl traceStepProg (9 * X + 9) traceStep_bounded).comp
    ((snd.comp snd).pair (fst.pair ((fst.comp snd).pair (zeroBitsProg.comp fst))))))
    (fun p => frobeniusTrace p.1 p.2.1 p.2.2) (by intro p; rfl)

@[simp] theorem frobeniusTraceProg_apply (p a : BitStr) (u : Unary) :
    frobeniusTraceProg (p, a, u) = frobeniusTrace p a u := rfl

end MIPRE.LowDegree.BinaryPolynomial

end

/- MIPRE.Foundations.LowDegree.BinaryFold -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Uniform sums and products of coefficient vectors -/

namespace MIPRE.LowDegree.BinaryPolynomial

open Cost Cost.PolyTimeFun Polynomial

def arithmeticStep (mul : Bool) (s : BitStr × BitStr) (b : BitStr) : BitStr × BitStr :=
  (s.1, if mul then mulReduce s.1 s.2 b else xorBits s.2 b)

theorem arithmeticStep_width (mul : Bool) (s : BitStr × BitStr) (b : BitStr) :
    (arithmeticStep mul s b).2.length ≤ s.2.length := by
  cases mul
  · change (xorBits s.2 b).length ≤ s.2.length
    rw [length_xorBits]
    exact min_le_left _ _
  · exact length_mulReduce_le _ _ _

theorem fold_arithmeticStep (mul : Bool) (l : List BitStr) (s : BitStr × BitStr) :
    (l.foldl (arithmeticStep mul) s).1 = s.1 ∧
      (l.foldl (arithmeticStep mul) s).2.length ≤ s.2.length := by
  induction l generalizing s with
  | nil => exact ⟨rfl, le_rfl⟩
  | cons b l ih =>
    obtain ⟨hp, hl⟩ := ih (arithmeticStep mul s b)
    exact ⟨hp, hl.trans (arithmeticStep_width mul s b)⟩

/-- Sum or product, starting from a supplied coefficient vector. -/
def arithmeticFold (mul : Bool) (p a : BitStr) (l : List BitStr) : BitStr :=
  (l.foldl (arithmeticStep mul) (p, a)).2

theorem arithmeticFold_cons (mul : Bool) (p a b : BitStr) (l : List BitStr) :
    arithmeticFold mul p a (b :: l) =
      arithmeticFold mul p (if mul then mulReduce p a b else xorBits a b) l := rfl

theorem arithmeticFold_add_width (p a : BitStr) (l : List BitStr) (ha : a.length = p.length)
    (hl : ∀ b ∈ l, b.length = p.length) :
    (arithmeticFold false p a l).length = p.length := by
  induction l generalizing a with
  | nil => exact ha
  | cons b l ih =>
    apply ih _ (by simp only [Bool.false_eq_true, if_false, length_xorBits, ha, hl b (by simp), min_self])
    exact fun c hc => hl c (by simp [hc])

variable {R : Type*} [CommRing R] [CharP R 2]

/-- A modular product fold computes the product of all decoded operands. -/
theorem evalBits_arithmeticFold_mul (z : R) (p a : BitStr) (l : List BitStr)
    (ha : a.length = p.length) (hroot : z ^ p.length = evalBits z p) :
    evalBits z (arithmeticFold true p a l) = evalBits z a * (l.map (evalBits z)).prod := by
  induction l generalizing a with
  | nil => simp [arithmeticFold]
  | cons b l ih =>
    rw [arithmeticFold_cons]
    simp only [if_true]
    rw [ih _ (length_mulReduce _ _ _ ha), evalBits_mulReduce z p _ _ ha hroot]
    simp only [List.map_cons, List.prod_cons, mul_assoc]

/-- A fixed-width XOR fold computes the sum of all decoded operands. -/
theorem evalBits_arithmeticFold_add (z : R) (p a : BitStr) (l : List BitStr)
    (ha : a.length = p.length) (hl : ∀ b ∈ l, b.length = p.length) :
    evalBits z (arithmeticFold false p a l) = evalBits z a + (l.map (evalBits z)).sum := by
  induction l generalizing a with
  | nil => simp [arithmeticFold]
  | cons b l ih =>
    have hb := hl b (by simp)
    rw [arithmeticFold_cons]
    simp only [Bool.false_eq_true, if_false]
    rw [ih _ (by simp only [length_xorBits, ha, hb, min_self])
      (fun c hc => hl c (by simp [hc])), evalBits_xor z a b (ha.trans hb.symm)]
    simp only [List.map_cons, List.sum_cons, add_assoc]

noncomputable def arithmeticStepProg (mul : Bool) :
    PolyTimeFun ((BitStr × BitStr) × BitStr) (BitStr × BitStr) :=
  (fst.comp fst).pair (ite (const mul)
    (mulReduceProg.comp ((fst.comp fst).pair ((snd.comp fst).pair snd)))
    (xorBitsProg.comp ((snd.comp fst).pair snd)))

theorem arithmeticStep_bounded (mul : Bool) :
    FoldBounded (arithmeticStepProg mul) (5 * X + 5) := by
  intro l s pre post _
  change esize (pre.foldl (arithmeticStep mul) s) ≤ _
  obtain ⟨hp, hw⟩ := fold_arithmeticStep mul pre s
  have hs : esize s = esize s.1 + esize s.2 + 1 := rfl
  have hi := length_le_esize_list s.2
  have ho := esize_bitStr_le (pre.foldl (arithmeticStep mul) s).2
  rw [esize_prod, hp]
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_X, esize_prod]
  omega

/-- Globally polynomial-time summation or multiplication of coefficient vectors.
The modulus and initial accumulator are explicit inputs. -/
noncomputable def arithmeticFoldProg (mul : Bool) :
    PolyTimeFun (BitStr × BitStr × List BitStr) BitStr :=
  congr (snd.comp
    ((foldl (arithmeticStepProg mul) (5 * X + 5) (arithmeticStep_bounded mul)).comp
      ((snd.comp snd).pair (fst.pair (fst.comp snd)))))
    (fun p => arithmeticFold mul p.1 p.2.1 p.2.2) (by intro p; rfl)

@[simp] theorem arithmeticFoldProg_apply (mul : Bool) (p a : BitStr) (l : List BitStr) :
    arithmeticFoldProg mul (p, a, l) = arithmeticFold mul p a l := rfl

end MIPRE.LowDegree.BinaryPolynomial

end


