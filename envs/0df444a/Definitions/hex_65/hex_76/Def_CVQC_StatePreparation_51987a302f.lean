-- Prove2me | Definitions.hex_65.hex_76.Def_CVQC_StatePreparation_51987a302f
-- name    : CVQC_StatePreparation_51987a302f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T19:20:47.501328+00:00
-- url     : https://prove2.me/theorems/6576d37d-af9d-551c-8cc1-8929289aaf03
-- title:
--   Decoding and injectivity of Hadamard–nonlocality question codes
-- statement:
--   - **HN Question Decoding.** The literal public encodings identify the complete underlying question, including the distinction between pure and mixed basis queries.
--
--   The corresponding formal source files are [Lem_QSampVerif_HNQuestionDecoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNQuestionDecoding.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_HNQuestionDecoding.lean

/-
MIT License

Copyright (c) 2026 Yi Lee

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

import Definitions.hex_8c.hex_20.Def_CVQC_StatePreparation_bdff5b77db
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2



set_option autoImplicit false

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity BoundedStackExecution

private theorem tuple_nonempty {s : Str} {ss : List Str} : tup (s :: ss) ≠ [] := by
  intro he
  have h := congrArg List.length he
  change (selfDelim s ++ tup ss).length = 0 at h
  rw [List.length_append, selfDelim_length] at h
  omega

/-- The self-delimiting tuple encoding uniquely determines every field. -/
theorem tup_inj : Function.Injective tup := by
  obtain ⟨first, _, hf⟩ := TupleFieldEmitter.extractField_polytime 0
  intro a
  induction a with
  | nil =>
    intro b h
    cases b with
    | nil => rfl
    | cons t ts => exact (tuple_nonempty h.symm).elim
  | cons s ss ih =>
    intro b he
    cases b with
    | nil => exact (tuple_nonempty he).elim
    | cons t ts =>
      have hs : first (tup (s :: ss)) = s := hf [] rfl s (tup ss)
      have ht : first (tup (t :: ts)) = t := hf [] rfl t (tup ts)
      have hst : s = t := hs.symm.trans ((congrArg first he).trans ht)
      subst t
      change selfDelim s ++ tup ss = selfDelim s ++ tup ts at he
      exact congrArg (s :: ·) (ih (List.append_cancel_left he))

private theorem tup_eq_iff {a b : List Str} : tup a = tup b ↔ a = b := tup_inj.eq_iff

private theorem unary_eq_iff {a b : ℕ} : unary a = unary b ↔ a = b := by
  constructor
  · intro h
    simpa [unary] using congrArg List.length h
  · exact congrArg unary

private theorem basisCode_inj {n : ℕ} : Function.Injective (@basisCode n) := by
  intro a b h
  cases a <;> cases b
  · simpa [basisCode, tup_eq_iff, unary_eq_iff, Fin.val_inj] using h
  · simp [basisCode, tup_eq_iff] at h
  · simp [basisCode, tup_eq_iff] at h
  · rename_i a b
    have he : List.ofFn (fun i => unary (a i).val) = List.ofFn (fun i => unary (b i).val) := by
      simpa [basisCode, tup_eq_iff] using h
    congr 1
    funext i
    have hi := congrArg (fun w : List Str => w[i.val]?) he
    simpa [List.getElem?_ofFn, i.isLt, unary_eq_iff, Fin.val_inj] using hi

private theorem parityCode_inj {n : ℕ} : Function.Injective (@parityCode n) := by
  intro a b h
  have he : basisCode a.1 = basisCode b.1 ∧ List.ofFn a.2 = List.ofFn b.2 := by
    simpa [parityCode, tup_eq_iff] using h
  exact Prod.ext (basisCode_inj he.1) (List.ofFn_injective he.2)

private theorem smallCode_inj {n : ℕ} : Function.Injective (@smallCode n) := by
  intro a b h
  have hp {a b : ParityLabel n} : parityCode a = parityCode b ↔ a = b := parityCode_inj.eq_iff
  cases a <;> cases b <;> simpa [smallCode, tup_eq_iff, unary_eq_iff, unary, hp] using h

private theorem observableCode_inj {n : ℕ} : Function.Injective (@observableCode n) := by
  intro a b h
  have he {a b : Small n} : smallCode a = smallCode b ↔ a = b := smallCode_inj.eq_iff
  cases a <;> cases b <;> simpa [observableCode, tup_eq_iff, unary_eq_iff, he, Fin.val_inj] using h

/-- The literal public encodings identify the complete underlying question,
including the distinction between pure and mixed basis queries. -/
theorem Question.code_injective {n : ℕ} : Function.Injective (@Question.code n) := by
  intro a b h
  have hb {a b : Basis n} : basisCode a = basisCode b ↔ a = b := basisCode_inj.eq_iff
  have ho {a b : Observable n} : observableCode a = observableCode b ↔ a = b := observableCode_inj.eq_iff
  have hl {a b : List (Observable n)} : a.map observableCode = b.map observableCode ↔ a = b :=
    ((List.map_injective_iff).mpr observableCode_inj).eq_iff
  cases a <;> cases b <;> simpa [Question.code, tup_eq_iff, unary_eq_iff, unary, hb, ho, hl] using h

/-- The loaded padded code also identifies the complete question, provided
both literal codes fit their fixed incoming-message bank. -/
theorem Question.loadedCode_eq {n cap : ℕ} {a b : Question n}
    (hA : a.code.length ≤ cap) (hB : b.code.length ≤ cap)
    (h : paddedBank cap a.code = paddedBank cap b.code) : a = b := by
  apply Question.code_injective
  have hLen : a.code.length = b.code.length := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with ha | hb
    · let i : Fin cap := ⟨a.code.length, ha.trans_le hB⟩
      have he := congrFun h (presenceWire cap i)
      rw [paddedBank_presence, paddedBank_presence] at he
      have hl : ¬ i.val < a.code.length := by exact Nat.lt_irrefl _
      have hr : i.val < b.code.length := ha
      simp [hl, hr] at he
    · let i : Fin cap := ⟨b.code.length, hb.trans_le hA⟩
      have he := congrFun h (presenceWire cap i)
      rw [paddedBank_presence, paddedBank_presence] at he
      have hl : i.val < a.code.length := hb
      have hr : ¬ i.val < b.code.length := by exact Nat.lt_irrefl _
      simp [hl, hr] at he
  apply List.ext_getElem hLen
  intro i ha hb
  let j : Fin cap := ⟨i, ha.trans_le hA⟩
  have he := congrFun h (payloadWire cap j)
  rw [paddedBank_payload, paddedBank_payload] at he
  exact (List.getD_eq_getElem _ _ ha).symm.trans (he.trans (List.getD_eq_getElem _ _ hb))

end QSampVerif.HNTest


