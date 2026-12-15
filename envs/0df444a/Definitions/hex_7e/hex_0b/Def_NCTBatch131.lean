-- Prove2me | Definitions.hex_7e.hex_0b.Def_NCTBatch131
-- name    : NCTBatch131
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:38:28.447842+00:00
-- url     : https://prove2.me/theorems/7e0b02b2-b567-5508-be6d-6827413444a4
-- title:
--   Computing the polynomial of a routed circuit
-- statement:
--   An executable evaluator computes the field polynomial assigned to each routed gate. Its agreement with the mathematical polynomial justifies using the program to sample the local checks.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/SAT/CircuitFieldCorrect.lean
--   Companion modules in the same revision include MIPRE.Foundations.SAT.CircuitFieldEval.

import Definitions.hex_fc.hex_da.Def_NCTBatch121
import Definitions.hex_f3.hex_79.Def_NCTBatch054

/- MIPRE.Foundations.SAT.CircuitFieldEval -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-!
# Effective evaluation of the routed circuit polynomial

The evaluator multiplies the gate-consistency factors, retaining preceding
input-copy values for routing. It works directly on coefficient vectors and
never expands the polynomial into monomials.
-/

namespace MIPRE.SAT.Circuit

open Cost LowDegree LowDegree.BinaryPolynomial

/-- One gate-consistency factor, with its claimed gate value. -/
def factorBits (e : FieldEnv) (a : Gate × BitStr) : BitStr :=
  xorBits (xorBits (oneBits e.1) a.2) (gateBits e.1 (readInput e) e.2.2.1 a.1)

abbrev FieldState := FieldEnv × BitStr

/-- Append the gate to the routing history and multiply its consistency factor. -/
def fieldStep (s : FieldState) (a : Gate × BitStr) : FieldState :=
  ((s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2 ++ [a]),
    mulReduce s.1.1 s.2 (factorBits s.1 a))

theorem fieldStep_width_le (s : FieldState) (a : Gate × BitStr) :
    (fieldStep s a).2.length ≤ s.2.length := length_mulReduce_le _ _ _

/-- The fold retains the modulus and coordinates, stores only the scanned
history, and never increases its accumulator's coefficient width. -/
theorem fold_fieldStep (l : List (Gate × BitStr)) (s : FieldState) :
    (l.foldl fieldStep s).1 =
      (s.1.1, s.1.2.1, s.1.2.2.1, s.1.2.2.2 ++ l) ∧
    (l.foldl fieldStep s).2.length ≤ s.2.length := by
  induction l generalizing s with
  | nil => simp
  | cons a l ih =>
    obtain ⟨he, hw⟩ := ih (fieldStep s a)
    constructor
    · simpa [fieldStep, List.append_assoc] using he
    · exact hw.trans (fieldStep_width_le s a)

/-- Pair each actual gate with its supplied coordinate; short malformed
coordinate arrays use the empty vector. -/
def gatePairs (gs : List Gate) (w : List BitStr) : List (Gate × BitStr) :=
  (List.range gs.length).map (fun j => (gs.getD j (.const false), w.getD j []))

/-- The complete circuit polynomial evaluator on coefficient vectors. -/
def circuitBits (p : BitStr) (x w : List BitStr) (gs : List Gate) : BitStr :=
  mulReduce p
    ((gatePairs gs w).foldl fieldStep ((p, x, w, []), oneBits p)).2
    (w.getD (gs.length - 1) [])

section Programs

open Cost.PolyTimeFun Polynomial

noncomputable def factorBitsProg : PolyTimeFun (FieldEnv × (Gate × BitStr)) BitStr :=
  xorBitsProg.comp
    ((xorBitsProg.comp ((oneBitsProg.comp (fst.comp fst)).pair (snd.comp snd))).pair
      (gateBitsProg.comp (fst.pair (fst.comp snd))))

@[simp] theorem factorBitsProg_apply (e : FieldEnv) (a : Gate × BitStr) :
    factorBitsProg (e, a) = factorBits e a := rfl

noncomputable def fieldStepProg : PolyTimeFun (FieldState × (Gate × BitStr)) FieldState :=
  let e : PolyTimeFun (FieldState × (Gate × BitStr)) FieldEnv := fst.comp fst
  let p := fst.comp e
  let x := fst.comp (snd.comp e)
  let w := fst.comp (snd.comp (snd.comp e))
  let history := snd.comp (snd.comp (snd.comp e))
  (p.pair (x.pair (w.pair (append.comp (history.pair (cons snd (const []))))))).pair
    (mulReduceProg.comp (p.pair ((snd.comp fst).pair
      (factorBitsProg.comp (e.pair snd)))))

@[simp] theorem fieldStepProg_apply (s : FieldState) (a : Gate × BitStr) :
    fieldStepProg (s, a) = fieldStep s a := rfl

theorem fieldStep_bounded : FoldBounded fieldStepProg (5 * X + 5) := by
  intro l s pre post hl
  change esize (pre.foldl fieldStep s) ≤ _
  obtain ⟨he, hw⟩ := fold_fieldStep pre s
  have ha := esize_bitStr_le (pre.foldl fieldStep s).2
  have hi := length_le_esize_list s.2
  have hh := esize_list_append s.1.2.2.2 pre
  have hp := esize_list_append pre post
  rw [← hl] at hp
  have hs : esize s =
      (esize s.1.1 + (esize s.1.2.1 + (esize s.1.2.2.1 + esize s.1.2.2.2 + 1) + 1) + 1) +
        esize s.2 + 1 := rfl
  rw [esize_prod, he]
  simp only [esize_prod, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_ofNat, Polynomial.eval_X]
  omega

/-- The scan is an ambient polynomial-time program even on malformed inputs. -/
noncomputable def fieldScanProg : PolyTimeFun (List (Gate × BitStr) × FieldState) FieldState :=
  foldl fieldStepProg (5 * X + 5) fieldStep_bounded

@[simp] theorem fieldScanProg_apply (l : List (Gate × BitStr)) (s : FieldState) :
    fieldScanProg (l, s) = l.foldl fieldStep s := rfl

noncomputable def gatePairsProg : PolyTimeFun (List Gate × List BitStr) (List (Gate × BitStr)) :=
  let item : PolyTimeFun (ℕ × (List Gate × List BitStr)) (Gate × BitStr) :=
    ((ArrayProg.getD (.const false)).comp (fst.pair (fst.comp snd))).pair
      ((ArrayProg.getD []).comp (fst.pair (snd.comp snd)))
  congr ((mapWith item).comp
    ((range'P.comp ((const 0).pair (length.comp fst))).pair (PolyTimeFun.id _)))
    (fun p => gatePairs p.1 p.2) (by
      intro p
      simp only [comp_apply, mapWith_apply, pair_apply, range'P_apply, const_apply,
        length_apply, fst_apply, length_unary, id_apply, item, ArrayProg.getD_apply,
        snd_apply, gatePairs, List.range_eq_range'])

@[simp] theorem gatePairsProg_apply (p : List Gate × List BitStr) :
    gatePairsProg p = gatePairs p.1 p.2 := rfl

/-- Uniform polynomial-time evaluation of the routed circuit polynomial.
The input contains the modulus, external coordinates, gate coordinates, and gates. -/
noncomputable def circuitBitsProg :
    PolyTimeFun (BitStr × List BitStr × List BitStr × List Gate) BitStr :=
  let p : PolyTimeFun (BitStr × List BitStr × List BitStr × List Gate) BitStr := fst
  let x := fst.comp snd
  let w := fst.comp (snd.comp snd)
  let gs := snd.comp (snd.comp snd)
  let pairs := gatePairsProg.comp (gs.pair w)
  let state := (p.pair (x.pair (w.pair (const [])))).pair (oneBitsProg.comp p)
  let acc := snd.comp (fieldScanProg.comp (pairs.pair state))
  let last := unaryToBin.comp (tail.comp (length.comp gs))
  congr (mulReduceProg.comp (p.pair (acc.pair ((ArrayProg.getD []).comp (last.pair w)))))
    (fun a => circuitBits a.1 a.2.1 a.2.2.1 a.2.2.2) (by
      intro a
      simp only [p, x, w, gs, pairs, state, acc, last, comp_apply, mulReduceProg_apply,
        pair_apply, fst_apply, snd_apply, fieldScanProg_apply, gatePairsProg_apply,
        const_apply, oneBitsProg_apply, ArrayProg.getD_apply, unaryToBin_apply,
        tail_apply, length_apply, List.length_tail, length_unary, circuitBits])

@[simp] theorem circuitBitsProg_apply (p : BitStr) (x w : List BitStr) (gs : List Gate) :
    circuitBitsProg (p, x, w, gs) = circuitBits p x w gs := rfl

end Programs

end MIPRE.SAT.Circuit

end

/- MIPRE.Foundations.SAT.CircuitFieldCorrect -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-!
# Correctness of the executable circuit polynomial evaluator
-/

namespace MIPRE.SAT.Circuit

open Cost LowDegree LowDegree.BinaryPolynomial MvPolynomial Finset

/-- Routing history at a prefix of the actual circuit. -/
def fieldHistory (C : Circuit) (w : List BitStr) (k : ℕ) : List (Gate × BitStr) :=
  (List.range k).map (fun j => (C.gates.getD j (.const false), w.getD j []))

def fieldPrefix (C : Circuit) (p : BitStr) (x w : List BitStr) (k : ℕ) : FieldState :=
  (C.fieldHistory w k).foldl fieldStep ((p, x, w, []), oneBits p)

theorem fieldPrefix_env (C : Circuit) (p : BitStr) (x w : List BitStr) (k : ℕ) :
    (C.fieldPrefix p x w k).1 = (p, x, w, C.fieldHistory w k) := by
  simpa [fieldPrefix] using
    (fold_fieldStep (C.fieldHistory w k) ((p, x, w, []), oneBits p)).1

theorem fieldPrefix_succ (C : Circuit) (p : BitStr) (x w : List BitStr) (k : ℕ) :
    C.fieldPrefix p x w (k + 1) =
      fieldStep (C.fieldPrefix p x w k) (C.gates.getD k (.const false), w.getD k []) := by
  simp only [fieldPrefix, fieldHistory, List.range_succ, List.map_append,
    List.map_singleton, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem fieldPrefix_width (C : Circuit) (p : BitStr) (x w : List BitStr) (k : ℕ) :
    (C.fieldPrefix p x w k).2.length = p.length := by
  induction k with
  | zero => exact length_oneBits p
  | succ k ih =>
    rw [fieldPrefix_succ]
    change (mulReduce _ _ _).length = p.length
    rw [show (C.fieldPrefix p x w k).1.1 = p from
      congrArg Prod.fst (fieldPrefix_env C p x w k)]
    exact length_mulReduce _ _ _ ih

theorem readInput_fieldHistory (C : Circuit) (p : BitStr) (x w : List BitStr) (k i : ℕ) :
    readInput (p, x, w, C.fieldHistory w k) i =
      Sum.elim (fun j => x.getD j []) (fun j => w.getD j []) (C.inputRef k i) :=
  lastInputValue_range C k i (fun j => x.getD j []) (fun j => w.getD j [])

theorem width_getD (p : BitStr) (l : List BitStr)
    (h : ∀ b ∈ l, b.length = p.length) (i : ℕ) (hi : i < l.length) :
    (l.getD i []).length = p.length := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
  exact h _ (List.getElem_mem hi)

theorem gate_ref_width (C : Circuit) (hC : C.WellFormed) (p : BitStr)
    (w : List BitStr) (hwlen : C.size ≤ w.length) (hw : ∀ b ∈ w, b.length = p.length)
    (k : ℕ) (hk : k < C.size) :
    ∀ j ∈ (C.gates.getD k (.const false)).refs, (w.getD j []).length = p.length := by
  intro j hj
  have hr := hC.refs_lt k hk
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hj
  exact width_getD p w hw j (lt_of_lt_of_le (lt_trans (hr j hj) hk) hwlen)

theorem gate_input_width (C : Circuit) (hC : C.WellFormed) (p : BitStr)
    (x w : List BitStr) (hxlen : C.inputs ≤ x.length) (hwlen : C.size ≤ w.length)
    (hx : ∀ b ∈ x, b.length = p.length) (hw : ∀ b ∈ w, b.length = p.length)
    (k : ℕ) (hk : k < C.size) :
    ∀ i, C.gates.getD k (.const false) = .input i →
      (readInput (p, x, w, C.fieldHistory w k) i).length = p.length := by
  intro i hi
  rw [readInput_fieldHistory]
  rcases C.inputRef_cases k i with he | ⟨u, hu, he, _⟩
  · rw [he]
    have himem : Gate.input i ∈ C.gates := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some] at hi
      exact hi ▸ List.getElem_mem hk
    exact width_getD p x hx i ((hC.inputs_lt i himem).trans_le hxlen)
  · rw [he]
    exact width_getD p w hw u ((hu.trans hk).trans_le hwlen)

variable {F : Type*} [Field F] [CharP F 2]

/-- Each computed factor evaluates to the corresponding polynomial factor. -/
theorem evalBits_factorBits (C : Circuit) (hC : C.WellFormed) (z : F) (p : BitStr)
    (hp : p ≠ []) (hroot : z ^ p.length = BinaryPolynomial.evalBits z p)
    (x w : List BitStr) (hxlen : C.inputs ≤ x.length) (hwlen : C.size ≤ w.length)
    (hx : ∀ b ∈ x, b.length = p.length) (hw : ∀ b ∈ w, b.length = p.length)
    (k : ℕ) (hk : k < C.size) :
    BinaryPolynomial.evalBits z (factorBits (p, x, w, C.fieldHistory w k)
      (C.gates.getD k (.const false), w.getD k [])) =
      MvPolynomial.eval (Sum.elim (fun i => BinaryPolynomial.evalBits z (x.getD i []))
        (fun j => BinaryPolynomial.evalBits z (w.getD j []))) (C.consistencyFactor k) := by
  have hr := gate_ref_width C hC p w hwlen hw k hk
  have hi := gate_input_width C hC p x w hxlen hwlen hx hw k hk
  have hg := length_gateBits p (readInput (p, x, w, C.fieldHistory w k)) w
    (C.gates.getD k (.const false)) hi hr
  have hkwidth := width_getD p w hw k (hk.trans_le hwlen)
  have hl : (xorBits (oneBits p) (w.getD k [])).length = p.length := by
    simp only [length_xorBits, length_oneBits, hkwidth, min_self]
  unfold factorBits
  change BinaryPolynomial.evalBits z (xorBits (xorBits (oneBits p) (w.getD k []))
    (gateBits p (readInput (p, x, w, C.fieldHistory w k)) w
      (C.gates.getD k (.const false)))) = _
  rw [evalBits_xor z _ _ (hl.trans hg.symm),
    evalBits_xor z _ _ (by simpa using hkwidth.symm), evalBits_oneBits z p hp,
    evalBits_gateBits z p hp hroot _ _ _ hr]
  have he : (fun i => BinaryPolynomial.evalBits z (readInput (p, x, w, C.fieldHistory w k) i)) =
      (fun i => Sum.elim (fun j => BinaryPolynomial.evalBits z (x.getD j []))
        (fun j => BinaryPolynomial.evalBits z (w.getD j [])) (C.inputRef k i)) := by
    funext i
    rw [readInput_fieldHistory]
    cases C.inputRef k i <;> rfl
  rw [he, gateValue_eq_eval_gateArith]
  simp [consistencyFactor]

/-- The accumulator is precisely the product of the factors already scanned. -/
theorem evalBits_fieldPrefix (C : Circuit) (hC : C.WellFormed) (z : F) (p : BitStr)
    (hp : p ≠ []) (hroot : z ^ p.length = BinaryPolynomial.evalBits z p)
    (x w : List BitStr) (hxlen : C.inputs ≤ x.length) (hwlen : C.size ≤ w.length)
    (hx : ∀ b ∈ x, b.length = p.length) (hw : ∀ b ∈ w, b.length = p.length)
    (k : ℕ) (hk : k ≤ C.size) :
    BinaryPolynomial.evalBits z (C.fieldPrefix p x w k).2 =
      ∏ j ∈ range k, MvPolynomial.eval
        (Sum.elim (fun i => BinaryPolynomial.evalBits z (x.getD i [])) (fun i => BinaryPolynomial.evalBits z (w.getD i [])))
        (C.consistencyFactor j) := by
  induction k with
  | zero => simpa [fieldPrefix, fieldHistory] using evalBits_oneBits z p hp
  | succ k ih =>
    rw [fieldPrefix_succ]
    change BinaryPolynomial.evalBits z (mulReduce _ _ _) = _
    rw [show (C.fieldPrefix p x w k).1 = (p, x, w, C.fieldHistory w k) from
      fieldPrefix_env C p x w k]
    rw [evalBits_mulReduce z p _ _ (fieldPrefix_width C p x w k) hroot,
      evalBits_factorBits C hC z p hp hroot x w hxlen hwlen hx hw k (by omega),
      ih (by omega), Finset.prod_range_succ]

/-- The executable coefficient-vector evaluator computes the complete routed
circuit polynomial at every correctly sized field point. -/
theorem evalBits_circuitBits (C : Circuit) (hC : C.WellFormed) (z : F) (p : BitStr)
    (hp : p ≠ []) (hroot : z ^ p.length = BinaryPolynomial.evalBits z p)
    (x w : List BitStr) (hxlen : C.inputs ≤ x.length) (hwlen : C.size ≤ w.length)
    (hx : ∀ b ∈ x, b.length = p.length) (hw : ∀ b ∈ w, b.length = p.length) :
    BinaryPolynomial.evalBits z (circuitBits p x w C.gates) =
      MvPolynomial.eval (Sum.elim (fun i => BinaryPolynomial.evalBits z (x.getD i []))
        (fun j => BinaryPolynomial.evalBits z (w.getD j []))) C.routedArith := by
  change BinaryPolynomial.evalBits z (mulReduce p (C.fieldPrefix p x w C.size).2
    (w.getD (C.size - 1) [])) = _
  rw [evalBits_mulReduce z p _ _ (fieldPrefix_width C p x w C.size) hroot,
    evalBits_fieldPrefix C hC z p hp hroot x w hxlen hwlen hx hw C.size le_rfl]
  simp [routedArith]

/-- The evaluator always returns the supplied modulus width. -/
theorem length_circuitBits (C : Circuit) (p : BitStr) (x w : List BitStr) :
    (circuitBits p x w C.gates).length = p.length :=
  length_mulReduce p _ _ (fieldPrefix_width C p x w C.size)

/-- The same evaluator computes the polynomial on the exact finite coordinate
set used by the PCP, with the inputs followed by the gate variables. -/
theorem evalBits_circuitBits_finite (C : Circuit) (hC : C.WellFormed) (z : F) (p : BitStr)
    (hp : p ≠ []) (hroot : z ^ p.length = BinaryPolynomial.evalBits z p)
    (x w : List BitStr) (hxlen : x.length = C.inputs) (hwlen : w.length = C.size)
    (hx : ∀ b ∈ x, b.length = p.length) (hw : ∀ b ∈ w, b.length = p.length) :
    BinaryPolynomial.evalBits z (circuitBits p x w C.gates) =
      MvPolynomial.eval
        (Fin.addCases (fun i => BinaryPolynomial.evalBits z (x.getD i []))
          (fun j => BinaryPolynomial.evalBits z (w.getD j []))) C.finiteArith := by
  rw [evalBits_circuitBits C hC z p hp hroot x w hxlen.ge hwlen.ge hx hw]
  symm
  apply eval_killCompl_eq
  · intro i
    refine Fin.addCases (fun a => ?_) (fun b => ?_) i
    · simp
    · simp
  · intro v hv
    cases v with
    | inl i =>
      have hi : ¬ i < C.inputs := by
        intro hi
        exact hv ⟨Fin.castAdd C.size ⟨i, hi⟩, wireEmbedding_input C ⟨i, hi⟩⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : x.length ≤ i)]
    | inr j =>
      have hj : ¬ j < C.size := by
        intro hj
        exact hv ⟨Fin.natAdd C.inputs ⟨j, hj⟩, wireEmbedding_gate C ⟨j, hj⟩⟩
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega : w.length ≤ j)]

end MIPRE.SAT.Circuit

end


