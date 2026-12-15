-- Prove2me | Definitions.hex_a4.hex_e5.Def_NCTBatch197
-- name    : NCTBatch197
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:42:54.377259+00:00
-- url     : https://prove2.me/theorems/a4e53026-7f23-5430-b3f5-1d5bab3a3b5f
-- title:
--   Compiling field questions and reading auxiliary answers
-- statement:
--   Programs form the field questions, parse the answers and read the auxiliary data. Their correctness equations identify the produced checks with the ones used by the honest strategy.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/Introspection/AdaptivePrefixFactor.lean
--   Companion modules in the same revision include MIPRE.Foundations.Introspection.HonestHidingAcceptance, MIPRE.Foundations.Introspection.FieldAnswerParserProg, MIPRE.Foundations.Introspection.FieldQuestionProg, MIPRE.Foundations.Introspection.AuxiliaryReadProgram, MIPRE.Foundations.Introspection.PauliRowsProg.

import Definitions.hex_dc.hex_30.Def_NCTBatch191
import Definitions.hex_ea.hex_fd.Def_NCTBatch168
import Definitions.hex_05.hex_85.Def_NCTBatch106
import Definitions.hex_02.hex_4b.Def_NCTBatch182
import Definitions.hex_d7.hex_8e.Def_NCTBatch143
import Definitions.hex_4d.hex_6a.Def_NCTBatch192
import Definitions.hex_fc.hex_da.Def_NCTBatch121
import Definitions.hex_1f.hex_92.Def_NCTBatch161

/- MIPRE.Foundations.Introspection.HonestHidingAcceptance -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Perfect acceptance along the honest adaptive hiding chain

A nonzero product of two neighboring honest measurements satisfies the actual
CL hiding check. The proof follows the same adaptive branches as the concrete
operators, using zero products to exclude incompatible earlier outcomes.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical Weyl
open scoped Kronecker
set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem exists_entry_ne_zero {I : Type*} (M : Matrix I I ℂ) (h : M ≠ 0) :
    ∃ i j, M i j ≠ 0 := by
  by_contra hn
  push Not at hn
  exact h (by ext i j; exact hn i j)

theorem hideRegister_supported (P : CL.CLFun F ι ℓ) (k : ℕ) (V : Finset ι)
    (h : P.SupportedOn V) (a : HideLabel F ι) (ha : hideRegister P k V h a ≠ 0) :
    CL.proj V a.1 = a.1 ∧ CL.proj V a.2.1 = a.2.1 ∧ CL.proj V a.2.2 = a.2.2 := by
  obtain ⟨x, x', hh⟩ := exists_entry_ne_zero _ ha
  exact hideRegister_entry_supported P k V h a x x' hh

theorem readRegister_supported (P : CL.CLFun F ι ℓ) (V : Finset ι)
    (h : P.SupportedOn V) (a : ReadLabel F ι) (ha : readRegister P V h a ≠ 0) :
    CL.proj V a.1 = a.1 ∧ CL.proj V a.2 = a.2 := by
  obtain ⟨x, x', hh⟩ := exists_entry_ne_zero _ ha
  exact readRegister_entry_supported P V h a x x' hh

set_option backward.isDefEq.respectTransparency false in
/-- Nonzero neighboring Hide products satisfy all four actual hiding comparisons. -/
theorem hideRegister_accepts_next (P : CL.CLFun F ι ℓ) (k : ℕ) (hk : k + 1 < ℓ)
    (V : Finset ι) (h : P.SupportedOn V) (a b : HideLabel F ι)
    (hab : hideRegister P k V h a * hideRegister P (k + 1) V h b ≠ 0) :
    CLChecks.hidingNext P k a b := by
  induction P generalizing V k a b with
  | zero => omega
  | cons S L next ih =>
      cases k with
      | zero =>
          simp only [hideRegister, hideRegister_zero_fun] at hab
          rw [stopHide_split S V h.1 L next, ← registerOp_mul] at hab
          have hm := (registerOp_ne_zero (coordinateSplit S V h.1) _).mp hab
          obtain ⟨bt, zc, ha, hb, hprod⟩ :=
            coarseOp_product_ne_zero (stopLabel S V) (joinHide S) _ _ a b hm
          change (synOf wX (CL.lperp (coordinateLinear L)) bt.1 ⊗ₖ proj wX bt.2) *
            (localRead L zc.1 ⊗ₖ stopHide (next (coordinateInsert S zc.1.1)) (V \ S) zc.2) ≠ 0 at hprod
          rw [stop_local_product] at hprod
          have hlabels : bt.1 = zc.1.2 ∧
              stopHideAnswer (next (coordinateInsert S zc.1.1)) (V \ S) bt.2 = zc.2 := by
            by_contra hn
            exact hprod (by simp [hn])
          rw [← ha, ← hb]
          change CLChecks.hidingNext _ 0 (stopLabel S V (bt.1, bt.2))
            (joinHide S (zc.1, zc.2))
          rw [← hlabels.2, hlabels.1]
          exact hidingNext_stop_join L next h zc.1 bt.2
      | succ k =>
          simp only [hideRegister] at hab
          rw [← registerOp_mul] at hab
          have hm := (registerOp_ne_zero (coordinateSplit S V h.1) _).mp hab
          obtain ⟨zu, zv, ha, hb, hprod⟩ :=
            coarseOp_product_ne_zero (joinHide S) (joinHide S) _ _ a b hm
          rcases zu with ⟨z, u⟩
          rcases zv with ⟨z', v⟩
          obtain ⟨hz, ht⟩ := adaptiveTensor_product_ne_zero
            (localRead L) (localRead_isPVM L) _ _ (z, u) (z', v) hprod
          dsimp only at hz
          subst z'
          have hu := hideRegister_supported (next (coordinateInsert S z.1)) k (V \ S) (h.2 _) u
            (by intro he; exact ht (by rw [he, zero_mul]))
          have hv := hideRegister_supported (next (coordinateInsert S z.1)) (k + 1) (V \ S) (h.2 _) v
            (by intro he; exact ht (by rw [he, mul_zero]))
          rw [← ha, ← hb]
          exact hidingNext_join L next h k z u v hu hv
            (ih (coordinateInsert S z.1) k (by omega) (V \ S) (h.2 _) u v ht)

theorem readRegister_zero_eq (P : CL.CLFun F ι 0) (V : Finset ι)
    (h : P.SupportedOn V) (a : ReadLabel F ι) :
    readRegister P V h a = if a = (0, 0) then 1 else 0 := by
  cases P
  rfl

set_option backward.isDefEq.respectTransparency false in
/-- The terminal Hide/Read product satisfies the actual common-prefix/full-dual check. -/
theorem hideRegister_accepts_read {A : Type*} (P : CL.CLFun F ι ℓ)
    (k : ℕ) (hk : k + 1 = ℓ) (V : Finset ι) (h : P.SupportedOn V)
    (a : HideLabel F ι) (b : ReadLabel F ι) (c : A)
    (hab : hideRegister P k V h a * readRegister P V h b ≠ 0) :
    CLChecks.hidingRead P a (b.1, b.2, c) := by
  induction P generalizing V k a b with
  | zero => omega
  | @cons n S L next ih =>
      cases k with
      | zero =>
          have hn : n = 0 := by omega
          subst n
          simp only [hideRegister, readRegister] at hab
          rw [stopHide_split S V h.1 L next, ← registerOp_mul] at hab
          have hm := (registerOp_ne_zero (coordinateSplit S V h.1) _).mp hab
          obtain ⟨bt, zc, ha, hb, hprod⟩ :=
            coarseOp_product_ne_zero (stopLabel S V) (joinRead S) _ _ a b hm
          change (synOf wX (CL.lperp (coordinateLinear L)) bt.1 ⊗ₖ proj wX bt.2) *
            (localRead L zc.1 ⊗ₖ readRegister (next (coordinateInsert S zc.1.1)) (V \ S) (h.2 _) zc.2) ≠ 0 at hprod
          rw [← Matrix.mul_kronecker_mul, localDual_mul_read, readRegister_zero_eq] at hprod
          have hdual : bt.1 = zc.1.2 := by
            by_contra hn
            exact hprod (by simp [hn])
          have htail : zc.2 = (0, 0) := by
            by_contra hn
            exact hprod (by simp [hn])
          rw [← ha, ← hb]
          simp [CLChecks.hidingRead, stopLabel, joinRead, hdual, htail]
      | succ k =>
          simp only [hideRegister, readRegister] at hab
          rw [← registerOp_mul] at hab
          have hm := (registerOp_ne_zero (coordinateSplit S V h.1) _).mp hab
          obtain ⟨zu, zv, ha, hb, hprod⟩ :=
            coarseOp_product_ne_zero (joinHide S) (joinRead S) _ _ a b hm
          rcases zu with ⟨z, u⟩
          rcases zv with ⟨z', v⟩
          obtain ⟨hz, ht⟩ := adaptiveTensor_product_ne_zero
            (localRead L) (localRead_isPVM L) _ _ (z, u) (z', v) hprod
          dsimp only at hz
          subst z'
          have hu := hideRegister_supported (next (coordinateInsert S z.1)) k (V \ S) (h.2 _) u
            (by intro he; exact ht (by rw [he, zero_mul]))
          have hv := readRegister_supported (next (coordinateInsert S z.1)) (V \ S) (h.2 _) v
            (by intro he; exact ht (by rw [he, mul_zero]))
          rw [← ha, ← hb]
          exact hidingRead_join L next (by omega) z u v c hu.1 hv.1
            (ih (coordinateInsert S z.1) k (by omega) (V \ S) (h.2 _) u v ht)

/-- Every rejected actual adjacent hiding comparison has zero honest operator product. -/
theorem hideOp_reject_next_zero (P : CL.CLFun F ι ℓ) (k : ℕ) (hk : k + 1 < ℓ)
    (h : P.SupportedOn Finset.univ) (a b : HideLabel F ι)
    (hab : ¬ CLChecks.hidingNext P k a b) : hideOp P k h a * hideOp P (k + 1) h b = 0 := by
  by_contra hn
  apply hab
  apply hideRegister_accepts_next P k hk Finset.univ h a b
  exact (registerOp_ne_zero univRestriction _).mp (by simpa only [hideOp, registerOp_mul] using hn)

/-- Every rejected terminal hiding/Read comparison has zero honest register product. -/
theorem hideOp_reject_read_zero {A : Type*} (P : CL.CLFun F ι ℓ) (k : ℕ) (hk : k + 1 = ℓ)
    (h : P.SupportedOn Finset.univ) (a : HideLabel F ι) (b : ReadLabel F ι) (c : A)
    (hab : ¬ CLChecks.hidingRead P a (b.1, b.2, c)) : hideOp P k h a * readOp P h b = 0 := by
  by_contra hn
  apply hab
  apply hideRegister_accepts_read P k hk Finset.univ h a b c
  exact (registerOp_ne_zero univRestriction _).mp
    (by simpa only [hideOp, readOp, registerOp_mul] using hn)

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.FieldAnswerParserProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Exact, bounded parsing of field-valued answer tables

The number of field elements is supplied in binary and the field width in
unary. Before allocating any list of blocks, the count is capped by the actual
answer length. The parser checks every width and exact re-encoding, including
the absence of trailing bits. Its polynomial bound therefore holds even when
a malformed short answer claims an exponentially large number of elements.

This supplies the payload parser for point, polynomial and full Pauli answers.
Question-type dispatch and the interpretation of field rows are separate.
-/

noncomputable section
namespace MIPRE.Introspection.FieldAnswerParser
open Cost Cost.PolyTimeFun Polynomial BinaryBlock DynamicParser SAT

theorem length_flatten_of_width (rows : List BitStr) (k : ℕ)
    (hw : ∀ row ∈ rows, row.length = k) : rows.flatten.length = rows.length * k := by
  induction rows with
  | nil => simp
  | cons row rows ih =>
    have hr := hw row (by simp)
    have ht := ih (fun r h => hw r (by simp [h]))
    simp only [List.flatten_cons, List.length_append, List.length_cons, hr, ht, Nat.add_mul, one_mul]
    omega

theorem splitBlocks_exact (n k : ℕ) (bs : BitStr) (hlen : bs.length = n * k) :
    (splitBlocks n k bs).flatten = bs ∧
      ∀ row ∈ splitBlocks n k bs, row.length = k := by
  induction n generalizing bs with
  | zero =>
    have hb : bs = [] := List.length_eq_zero_iff.mp (by simpa using hlen)
    simp [splitBlocks, hb]
  | succ n ih =>
    have hk : k ≤ bs.length := by rw [hlen, Nat.succ_mul]; omega
    have hd : (bs.drop k).length = n * k := by
      rw [List.length_drop, hlen, Nat.succ_mul]
      omega
    obtain ⟨hf, hw⟩ := ih (bs.drop k) hd
    constructor
    · simpa only [splitBlocks, List.flatten_cons, hf] using List.take_append_drop k bs
    · intro row hrow
      rcases List.mem_cons.mp hrow with rfl | hrow
      · simpa only [List.length_take] using Nat.min_eq_left hk
      · exact hw row hrow

/-- Candidate rows, with the binary count capped before the unary scan. -/
def rowsProg : PolyTimeFun (ℕ × Unary × BitStr) (List BitStr) :=
  splitBlocksProg.comp ((boundedOffset.comp ((snd.comp snd).pair fst)).pair snd)

@[simp] theorem rowsProg_apply (n : ℕ) (k : Unary) (bs : BitStr) :
    rowsProg (n, k, bs) = splitBlocks (min n bs.length) k.length bs := by
  simp [rowsProg, splitBlocksProg_apply]

/-- Validate the count, every block width, and the exact original bit string. -/
def readyProg : PolyTimeFun (ℕ × Unary × BitStr) Bool :=
  let width := unaryToBin.comp (fst.comp snd)
  let positive := ap₂ leNat (const 1) width
  let count := ap₂ ArrayProg.eqNat (unaryToBin.comp (length.comp rowsProg)) fst
  let widths := widthsProg.comp (width.pair rowsProg)
  let exactBytes := ap₂ ArrayProg.eqBits (flattenProg.comp rowsProg) (snd.comp snd)
  allBoolProg.comp (cons positive (cons count (cons widths (cons exactBytes (const [])))))

theorem readyProg_spec (n : ℕ) (k : Unary) (bs : BitStr) :
    readyProg (n, k, bs) = true ↔
      0 < k.length ∧ (rowsProg (n, k, bs)).length = n ∧
      (∀ row ∈ rowsProg (n, k, bs), row.length = k.length) ∧
      (rowsProg (n, k, bs)).flatten = bs := by
  simp [readyProg, flattenProg_apply, Nat.succ_le_iff]

theorem readyProg_iff_length (n : ℕ) (k : Unary) (bs : BitStr) :
    readyProg (n, k, bs) = true ↔ 0 < k.length ∧ bs.length = n * k.length := by
  rw [readyProg_spec]
  constructor
  · rintro ⟨hk, hn, hw, he⟩
    refine ⟨hk, ?_⟩
    rw [← he, length_flatten_of_width _ _ hw, hn]
  · rintro ⟨hk, hlen⟩
    have hn : n ≤ bs.length := by rw [hlen]; nlinarith
    have hr : rowsProg (n, k, bs) = splitBlocks n k.length bs := by
      rw [rowsProg_apply, Nat.min_eq_left hn]
    obtain ⟨he, hw⟩ := splitBlocks_exact n k.length bs hlen
    exact ⟨hk, by rw [hr, splitBlocks_length], by rwa [hr], by rwa [hr]⟩

/-- The flag must be checked before interpreting the candidate rows. -/
def parserProg : PolyTimeFun (ℕ × Unary × BitStr) (Bool × List BitStr) :=
  readyProg.pair rowsProg

theorem parserProg_flatten (rows : List BitStr) (k : ℕ) (hk : 0 < k)
    (hw : ∀ row ∈ rows, row.length = k) :
    parserProg (rows.length, unary k, rows.flatten) = (true, rows) := by
  have hn : rows.length ≤ rows.flatten.length := by
    rw [length_flatten_of_width rows k hw]
    nlinarith
  have hr : rowsProg (rows.length, unary k, rows.flatten) = rows := by
    rw [rowsProg_apply, length_unary, Nat.min_eq_left hn, splitBlocks_flatten k rows hw]
  have ready : readyProg (rows.length, unary k, rows.flatten) = true := by
    rw [readyProg_iff_length]
    exact ⟨by simpa using hk, by simpa using length_flatten_of_width rows k hw⟩
  change (readyProg _, rowsProg _) = _
  rw [ready, hr]

/-- Canonically encoded field vectors are returned exactly, without padding or loss. -/
theorem parserProg_vecBits {n k : ℕ} (E : BinField k) (hk : 0 < k)
    (v : Fin n → E.carrier) :
    parserProg (n, unary k, (E.vecBits v).flatten) = (true, E.vecBits v) := by
  simpa using parserProg_flatten (E.vecBits v) k hk (fun _ h => E.width_vecBits v h)

theorem fold_double (u : Unary) (a : ℕ) :
    u.foldl (fun n _ => Nat.bit false n) a = a * 2 ^ u.length := by
  induction u generalizing a with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons, ih]
    simp [Nat.bit_val, pow_succ, Nat.mul_assoc, Nat.mul_comm]

/-- Binary shifting computes an exponentially large count without unary allocation. -/
def scalePowerOfTwoProg : PolyTimeFun (ℕ × Unary) ℕ :=
  let step : PolyTimeFun (ℕ × Unit) ℕ := natBit.comp ((const false).pair fst)
  congr ((foldlAdd step (Polynomial.C 4) (by
    intro n u
    simpa [step] using esize_natBit_le false n)).comp (snd.pair fst))
    (fun p => p.1 * 2 ^ p.2.length) (by intro p; exact fold_double p.2 p.1)

@[simp] theorem scalePowerOfTwoProg_apply (a : ℕ) (u : Unary) :
    scalePowerOfTwoProg (a, u) = a * 2 ^ u.length := rfl

/-- Full Pauli payloads: dimension, field width, and raw answer bits. -/
def fullPauliParserProg : PolyTimeFun (Unary × Unary × BitStr) (Bool × List BitStr) :=
  parserProg.comp ((scalePowerOfTwoProg.comp ((const 1).pair fst)).pair snd)

theorem fullPauliParserProg_vecBits {m k : ℕ} (E : BinField k) (hk : 0 < k)
    (v : Fin (2 ^ m) → E.carrier) :
    fullPauliParserProg (unary m, unary k, (E.vecBits v).flatten) = (true, E.vecBits v) := by
  change parserProg (1 * 2 ^ (unary m).length, unary k, (E.vecBits v).flatten) = _
  simpa using parserProg_vecBits E hk v

end MIPRE.Introspection.FieldAnswerParser
end

end

/- MIPRE.Foundations.Introspection.FieldQuestionProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Extracting arithmetic inputs from Pauli questions

Basis index zero selects X and one selects Z. Axis directions are constructed
from the explicit binary seed selector; diagonal directions are already
present in the question's direction field.
-/

noncomputable section
namespace MIPRE.Introspection.FieldQuestionProgram
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryPolynomial
  PauliStageProgram SeedProgram

def selectedPoint : PolyTimeFun (ℕ × Fields) (List BitStr) :=
  ite (ArrayProg.eqNat.comp (fst.pair (const 1)))
    (pointZ.comp snd) (pointX.comp snd)

def selectedScalar : PolyTimeFun (ℕ × Fields) BitStr :=
  ite (ArrayProg.eqNat.comp (fst.pair (const 1)))
    (scalarZ.comp snd) (scalarX.comp snd)

@[simp] theorem selectedPoint_zero (fields : Fields) : selectedPoint (0, fields) = fields.1 := rfl
@[simp] theorem selectedPoint_one (fields : Fields) : selectedPoint (1, fields) = fields.2.1 := rfl
@[simp] theorem selectedScalar_zero (fields : Fields) :
    selectedScalar (0, fields) = fields.2.2.2.2.1 := rfl
@[simp] theorem selectedScalar_one (fields : Fields) :
    selectedScalar (1, fields) = fields.2.2.2.2.2 := rfl

def unitEntryProg : PolyTimeFun (ℕ × Unary × ℕ) BitStr :=
  let zero := shoupZeroProg.comp (fst.comp snd)
  ite (ArrayProg.eqNat.comp (fst.pair (snd.comp snd))) (oneBitsProg.comp zero) zero

theorem unitEntryProg_correct (k : ℕ) (hk : 1 ≤ k) (i j : ℕ) :
    unitEntryProg (i, unary k, j) =
      (shoupBinField k hk).toBits (if i = j then 1 else 0) := by
  simp only [unitEntryProg, PolyTimeFun.ite_apply, comp_apply, pair_apply, fst_apply,
    snd_apply, ArrayProg.eqNat_apply, decide_eq_true_eq, oneBitsProg_apply,
    shoupZeroProg_correct k hk, shoupBinField_oneBits k hk _ ((shoupBinField k hk).length_toBits 0)]
  split <;> rfl

/-- Width, dimension, and selected axis index. -/
def unitDirectionProg : PolyTimeFun (Unary × Unary × ℕ) (List BitStr) :=
  (mapWith unitEntryProg).comp
    ((range'P.comp ((const 0).pair (fst.comp snd))).pair (fst.pair (snd.comp snd)))

theorem unitDirectionProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ} (i : Fin m) :
    unitDirectionProg (unary k, unary m, i.val) =
      (shoupBinField k hk).vecBits (Pi.single i 1) := by
  have hr : List.range' 0 m = List.ofFn (fun j : Fin m => j.val) := by
    apply List.ext_getElem <;> simp
  simp only [unitDirectionProg, comp_apply, pair_apply, fst_apply, snd_apply,
    range'P_apply, const_apply, length_unary, hr, mapWith_apply, List.map_ofFn,
    Function.comp_def, unitEntryProg_correct k hk, BinField.vecBits]
  apply congrArg List.ofFn
  funext j
  congr 1
  simp [Pi.single_apply, Fin.ext_iff, eq_comm]

/-- Field width, selector width, dimension, followed by the canonical seed. -/
def axisDirectionProg : PolyTimeFun ((Unary × Unary × Unary) × BitStr) (List BitStr) :=
  let width := fst.comp fst
  let selectorWidth := fst.comp (snd.comp fst)
  let dimension := snd.comp (snd.comp fst)
  let axis := selectorProg.comp (width.pair (selectorWidth.pair snd))
  unitDirectionProg.comp (width.pair (dimension.pair axis))

theorem axisDirectionProg_correct (k : ℕ) (hk : 1 ≤ k) (j : ℕ) (hj : j ≤ k)
    (seed : (shoupBinField k hk).carrier) :
    axisDirectionProg ((unary k, unary j, unary (2 ^ j)), (shoupBinField k hk).toBits seed) =
      (shoupBinField k hk).vecBits (Pi.single (selector (shoupBinField k hk) j hj seed) 1) := by
  simp only [axisDirectionProg, comp_apply, pair_apply, fst_apply, snd_apply,
    selectorProg_correct (shoupBinField k hk) j hj, unitDirectionProg_correct k hk]

end MIPRE.Introspection.FieldQuestionProgram
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryReadProgram -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Executable full-register Introspect/Read comparison

The binary register length and original answer cutoff are input data. All
register fields have the full padded length. In particular the Read dual
answer is not required to vanish outside the original source register: the
same-depth padding puts those coordinates in the first zero-map factor.
The program checks canonical tuple syntax, the separate original answer
cutoff, and the strict outer cutoff before comparing the two relevant fields.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryProgram

open Cost Cost.PolyTimeFun CL.Detyping.Program
open CL.Detyping.DeciderProgram (lengthNat lengthNat_apply)
open SourceCompiler (GuardInput inputQ inputR inputLeft inputRight leftParts rightParts readInput)

def andCheck {α : Type*} [SizedEncoding α] (f g : PolyTimeFun α Bool) :
    PolyTimeFun α Bool := ite f g (const false)

theorem andCheck_iff {α : Type*} [SizedEncoding α] (f g : PolyTimeFun α Bool) (x : α) :
    andCheck f g x = true ↔ f x = true ∧ g x = true := by
  simp only [andCheck, PolyTimeFun.ite_apply, const_apply]
  cases f x <;> simp

def equal {α : Type*} [SizedEncoding α] {β : Type*} [SizedEncoding β]
    (f g : PolyTimeFun α β) : PolyTimeFun α Bool :=
  ap₂ treeEq (encoded.comp f) (encoded.comp g)

theorem equal_iff {α : Type*} [SizedEncoding α] {β : Type*} [SizedEncoding β]
    (f g : PolyTimeFun α β) (x : α) : equal f g x = true ↔ f x = g x := by
  simp only [equal, ap₂_apply, comp_apply, encoded_apply, treeEq_apply,
    decide_eq_true_eq, encode_injective.eq_iff]

def rightTriple : PolyTimeFun GuardInput (BitStr × BitStr × BitStr) :=
  DynamicParser.tripleParts.comp (inputRight.pair inputQ)

def outerCheck : PolyTimeFun GuardInput Bool :=
  andCheck (ap₂ leNat (inc.comp (lengthNat.comp inputLeft)) (SourceCompiler.eight.comp inputQ))
    (ap₂ leNat (inc.comp (lengthNat.comp inputRight)) (SourceCompiler.eight.comp inputQ))

theorem outerCheck_iff (x : GuardInput) : outerCheck x = true ↔
    (inputLeft x).length < 8 * inputQ x ∧ (inputRight x).length < 8 * inputQ x := by
  simp only [outerCheck, andCheck_iff, ap₂_apply, comp_apply, leNat_apply,
    decide_eq_true_eq, inc_apply, lengthNat_apply, SourceCompiler.eight_apply,
    Nat.add_one_le_iff]

/-- Full-Q pair format, including the original answer cutoff. -/
def pairLeft : PolyTimeFun GuardInput Bool :=
  DynamicParser.pairCheck.comp (inputLeft.pair (inputQ.pair inputR))

def pairRight : PolyTimeFun GuardInput Bool :=
  DynamicParser.pairCheck.comp (inputRight.pair (inputQ.pair inputR))

/-- Full-Q Read format: there is deliberately no original-subspace test on the dual field. -/
def readRight : PolyTimeFun GuardInput Bool :=
  (DynamicParser.tripleCheck false).comp (inputRight.pair (inputQ.pair inputR))

/-- The actual Introspect/Read branch, with all bounds supplied in binary. -/
def readingCheck : PolyTimeFun GuardInput Bool :=
  andCheck outerCheck <| andCheck pairLeft <| andCheck readRight <|
    andCheck (equal (fst.comp leftParts) (fst.comp rightTriple))
      (equal (snd.comp leftParts) (snd.comp (snd.comp rightTriple)))

theorem readingCheck_iff (x : GuardInput) : readingCheck x = true ↔
    (inputLeft x).length < 8 * inputQ x ∧ (inputRight x).length < 8 * inputQ x ∧
    AnswerParser.pairValid (inputQ x) (inputR x) (inputLeft x) ∧
    AnswerParser.tripleValid (inputQ x) (inputR x) false (inputRight x) ∧
    (leftParts x).1 = (rightTriple x).1 ∧ (leftParts x).2 = (rightTriple x).2.2 := by
  simp only [readingCheck, andCheck_iff, outerCheck_iff, pairLeft, readRight,
    comp_apply, pair_apply, DynamicParser.pairCheck_apply, DynamicParser.tripleCheck_apply,
    decide_eq_true_eq, equal_iff, fst_apply, snd_apply, and_assoc]

theorem toBits_injective {Q : ℕ} : Function.Injective (@CL.toBits Q) := by
  intro x y h
  simpa only [CL.ofBits_toBits] using congrArg (CL.ofBits Q) h

/-- Exact acceptance on full-register parsed answers, including arbitrary dual labels. -/
theorem readingCheck_vectors {Q R : ℕ} (hQ : 4 ≤ Q) (hR : 3 * R ≤ Q)
    (n s : ℕ) (y z zp : Fin Q → CL.𝔽₂) (a b : BitStr) :
    readingCheck (n,Q,R,s,AnswerParser.pairBits (CL.toBits y) a,
      AnswerParser.tripleBits (CL.toBits z) (CL.toBits zp) b) = true ↔
      a.length ≤ R ∧ b.length ≤ R ∧ CLChecks.reading (y,a) (z,zp,b) := by
  have hpair := AnswerParser.pairCheck_pairBits Q R (CL.toBits y) a
  have hread := AnswerParser.tripleCheck_tripleBits Q R false (CL.toBits z) (CL.toBits zp) b
  rw [AnswerParser.pairCheck_apply] at hpair
  rw [AnswerParser.tripleCheck_apply] at hread
  simp only [decide_eq_true_eq, CL.length_toBits, true_and,
    Bool.false_eq_true, if_false] at hpair hread
  rw [readingCheck_iff]
  simp only [SourceCompiler.inputQ, SourceCompiler.inputR, SourceCompiler.inputLeft,
    SourceCompiler.inputRight, SourceCompiler.leftParts, rightTriple,
    comp_apply, pair_apply, fst_apply, snd_apply, DynamicParser.pairParts_apply,
    DynamicParser.tripleParts_apply, AnswerParser.pairParts_pairBits _ _ _ (CL.length_toBits _),
    AnswerParser.tripleParts_tripleBits _ _ _ _ (CL.length_toBits _) (CL.length_toBits _),
    hpair, hread, toBits_injective.eq_iff, CLChecks.reading]
  constructor
  · rintro ⟨_,_,ha,hb,he⟩
    exact ⟨ha,hb,he⟩
  · rintro ⟨ha,hb,he⟩
    exact ⟨AnswerParser.pairBits_lt_outer Q R hQ hR _ _ (CL.length_toBits _) ha,
      AnswerParser.readBits_lt_outer Q R hQ hR _ _ _ (CL.length_toBits _) (CL.length_toBits _) hb,
      ha,hb,he⟩

/-- Reject arbitrary noncanonical input trees before running the supplied pure check. -/
def rawCheck (check : PolyTimeFun GuardInput Bool) : PolyTimeFun Data Bool :=
  andCheck (equal (PolyTimeFun.id Data) (encoded.comp readInput)) (check.comp readInput)

@[simp] theorem rawCheck_encode (check : PolyTimeFun GuardInput Bool) (x : GuardInput) :
    rawCheck check (encode x) = check x := by
  simp [rawCheck, andCheck, equal, SourceCompiler.readInput_encode]

/-- Total runtime on every raw tree, independently of source-program termination. -/
theorem rawCheck_haltsWithin (check : PolyTimeFun GuardInput Bool) (x : Data) :
    HaltsWithin (rawCheck check).code x ((rawCheck check).timeBound.eval x.size) := by
  obtain ⟨t,ht,hr⟩ := (rawCheck check).computes x
  exact ⟨_,t,ht,hr⟩

theorem readingCheck_typed {PauliType PauliAnswer : Type*} {Q R ℓ : ℕ}
    (L : Bool → CL.CLFun CL.𝔽₂ (Fin Q) ℓ) (X Z : PauliType)
    (projectPauli : PauliAnswer → Fin Q → CL.𝔽₂)
    (D : (Fin Q → CL.𝔽₂) → (Fin Q → CL.𝔽₂) → BitStr → BitStr → Bool)
    (DP : PauliType → PauliType → PauliAnswer → PauliAnswer → Bool)
    (hQ : 4 ≤ Q) (hR : 3*R ≤ Q) (n s : ℕ) (w : Bool)
    (y z zp : Fin Q → CL.𝔽₂) (a b : BitStr) :
    readingCheck (n,Q,R,s,AnswerParser.pairBits (CL.toBits y) a,
      AnswerParser.tripleBits (CL.toBits z) (CL.toBits zp) b) = true ↔
      a.length ≤ R ∧ b.length ≤ R ∧
      TypedPredicate.check L X Z projectPauli D DP (.inr (.introspect,w))
        (.inr (.read,w)) (.pair y a) (.read z zp b) = true := by
  classical
  rw [readingCheck_vectors hQ hR]
  simp [TypedPredicate.check,TypedPredicate.fits,TypedPredicate.directed]

end MIPRE.Introspection.AuxiliaryProgram
end

end

/- MIPRE.Foundations.Introspection.PauliRowsProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Packing the Pauli register into consecutive field rows -/

noncomputable section
namespace MIPRE.Introspection.PauliStageProgram
open Cost Cost.PolyTimeFun

def packRows : PolyTimeFun Fields (List BitStr) :=
  ap₂ append pointX (ap₂ append pointZ
    (seed.cons (ap₂ append direction (scalarX.cons (scalarZ.cons (const []))))))

@[simp] theorem packRows_apply (x z : List BitStr) (s : BitStr)
    (v : List BitStr) (rx rz : BitStr) :
    packRows (x, z, s, v, rx, rz) = x ++ (z ++ (s :: (v ++ [rx, rz]))) := rfl

def unpackRows : PolyTimeFun (Unary × List BitStr) Fields :=
  let x := ap₂ take snd fst
  let rest := ap₂ drop snd fst
  let z := ap₂ take rest fst
  let rest := ap₂ drop rest fst
  let s := (headD []).comp rest
  let rest := tail.comp rest
  let v := ap₂ take rest fst
  let rest := ap₂ drop rest fst
  pack x z s v ((headD []).comp rest) ((headD []).comp (tail.comp rest))

theorem unpackRows_packRows (m : ℕ) (x z : List BitStr) (s : BitStr)
    (v : List BitStr) (rx rz : BitStr)
    (hx : x.length = m) (hz : z.length = m) (hv : v.length = m) :
    unpackRows (unary m, packRows (x, z, s, v, rx, rz)) = (x, z, s, v, rx, rz) := by
  simp [unpackRows, pack, hx, hz, hv]

/-- Input to a row query: widths, type, stage, prefix rows, vector rows. -/
abbrev RowInput := Parameters × Tag × ℕ × List BitStr × List BitStr

def rowInput : PolyTimeFun RowInput Input :=
  let m := snd.comp (snd.comp fst)
  let u := fst.comp (snd.comp (snd.comp snd))
  let x := snd.comp (snd.comp (snd.comp snd))
  fst.pair ((fst.comp snd).pair ((ap₂ unpackRows m u).pair (ap₂ unpackRows m x)))

def linearRows : PolyTimeFun RowInput (List BitStr) :=
  packRows.comp (linear.comp ((fst.comp (snd.comp snd)).pair rowInput))

def marginalRows : PolyTimeFun RowInput (List BitStr) :=
  packRows.comp (marginal.comp ((fst.comp (snd.comp snd)).pair rowInput))

/-- Binary queries convert basis coordinates on entry and exit. -/
abbrev BinaryInput := Parameters × Tag × ℕ × BitStr × BitStr

def binaryInput : PolyTimeFun BinaryInput RowInput :=
  let k := fst.comp fst
  let m := snd.comp (snd.comp fst)
  let count := ap₂ append m (ap₂ append m (ap₂ append m (const (unary 3))))
  let u := BinaryBlock.decodeBlocksProg.comp
    (count.pair (k.pair (fst.comp (snd.comp (snd.comp snd)))))
  let x := BinaryBlock.decodeBlocksProg.comp
    (count.pair (k.pair (snd.comp (snd.comp (snd.comp snd)))))
  fst.pair ((fst.comp snd).pair ((fst.comp (snd.comp snd)).pair (u.pair x)))

def linearBits : PolyTimeFun BinaryInput BitStr :=
  BinaryBlock.encodeBlocksProg.comp ((fst.comp fst).pair (linearRows.comp binaryInput))

def marginalBits : PolyTimeFun BinaryInput BitStr :=
  BinaryBlock.encodeBlocksProg.comp ((fst.comp fst).pair (marginalRows.comp binaryInput))

end MIPRE.Introspection.PauliStageProgram
end

end

/- MIPRE.Foundations.Introspection.SourceCompiler -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Actual cross-introspection source compiler

The program computes the canonical register parameters, calls the original
sampler's dimension query at `2^n`, validates and unpads both Introspect
answers, then calls the original decider at `2^n`. Both source calls are
clocked. It is total on every raw input, for arbitrary source program texts.
This is the cross-Introspect edge component, not the remaining typed dispatch.
-/

noncomputable section

namespace MIPRE.Introspection.SourceCompiler

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping CL.Detyping.Program

def parameterStage (c lam : ℕ) : Prog :=
  routeOneCall ClockProgram.clockRoute (hardcode (boundsProg c) (encode lam)) treePair

theorem parameterStage_closed (c lam : ℕ) : (parameterStage c lam).WellScoped 1 :=
  routeOneCall_closed _ (hardcode_wellScoped (boundsProg_closed c) _) _

theorem parameterStage_runs (c lam : ℕ) (x : Data) : ∃ t,
    (parameterStage c lam).Runs x (.cons x
      (encode (registerBits c lam (ClockSimulation.indexReader x),
        originalBound lam (ClockSimulation.indexReader x)))) t := by
  obtain ⟨t,ht⟩ := boundsProg_runs c lam (ClockSimulation.indexReader x)
  exact routeOneCall_indirect _ (hardcode_wellScoped (boundsProg_closed c) _) treePair
    x _ x _ _ rfl (hardcode_time (boundsProg_closed c) ht)

def dimensionRoute : PolyTimeFun Data (Bool × Data) :=
  (const true).pair (ap₂ treePair
    (encoded.comp ((ClockSimulation.indexReader.comp treeHead).pair
      (const CL.Sampler.Query.dimension))) (PolyTimeFun.id Data))

def dimensionStage (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) : Prog :=
  routeOneCall dimensionRoute (ClockSimulation.prog k lam U S) treePair

theorem dimensionStage_closed (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog) :
    (dimensionStage k lam U S).WellScoped 1 :=
  routeOneCall_closed _ (ClockSimulation.prog_closed k lam U S) _

def dimensionResult (k lam : ℕ) (S : Prog) (n : ℕ) : Data :=
  clockedResult S (encode (2^n,CL.Sampler.Query.dimension)) (ansBound k lam n)

theorem dimensionStage_runs (k lam : ℕ) (U : ClockedUniversalMachine) (S : Prog)
    (x bounds : Data) : ∃ t, (dimensionStage k lam U S).Runs (.cons x bounds)
      (.cons (.cons x bounds) (dimensionResult k lam S (ClockSimulation.indexReader x))) t := by
  obtain ⟨t,ht⟩ := ClockSimulation.prog_runs k lam U S
    (encode (ClockSimulation.indexReader x,CL.Sampler.Query.dimension))
  have he : ClockSimulation.indexReader (encode
      (ClockSimulation.indexReader x,CL.Sampler.Query.dimension)) = ClockSimulation.indexReader x :=
    readNat_encode _
  rw [he] at ht
  rw [show encode (ClockSimulation.indexReader x,CL.Sampler.Query.dimension) =
      Data.cons (encode (ClockSimulation.indexReader x)) (encode CL.Sampler.Query.dimension) from rfl,
    ClockSimulation.reindexed_cons] at ht
  exact routeOneCall_indirect _ (ClockSimulation.prog_closed k lam U S) treePair
    (.cons x bounds) _ (.cons x bounds) _ t (by simp [dimensionRoute, encode_prod]) ht

def originalInput : PolyTimeFun Data Data := treeHead.comp treeHead
def returnedDimension : PolyTimeFun Data ℕ := readNat.comp (treeTail.comp treeTail)

def finalInput : PolyTimeFun Data GuardInput :=
  (AnswerParser.guardIndex.comp originalInput).pair
    ((readNat.comp (treeHead.comp (treeTail.comp treeHead))).pair
      ((readNat.comp (treeTail.comp (treeTail.comp treeHead))).pair
        (returnedDimension.pair ((AnswerParser.guardLeft.comp originalInput).pair
          (AnswerParser.guardRight.comp originalInput)))))

def Prepared (x : Data) : Prop :=
  originalInput x = encode (AnswerParser.guardIndex (originalInput x),
    AnswerParser.guardLeft (originalInput x),AnswerParser.guardRight (originalInput x)) ∧
  treeTail x = .cons (encode true) (encode (returnedDimension x))

instance (x : Data) : Decidable (Prepared x) := inferInstanceAs (Decidable (_ ∧ _))

def finalRoute : PolyTimeFun Data (Bool × Data) :=
  let orig := originalInput
  let canonical := encoded.comp ((AnswerParser.guardIndex.comp orig).pair
    ((AnswerParser.guardLeft.comp orig).pair (AnswerParser.guardRight.comp orig)))
  let success := ap₂ treePair (const (encode true)) (encoded.comp returnedDimension)
  let call := (const true).pair (ap₂ treePair (encoded.comp finalInput) (const Data.nil))
  let reject := const (false,encode false)
  ite (ap₂ treeEq orig canonical) (ite (ap₂ treeEq treeTail success) call reject) reject

theorem finalRoute_apply (x : Data) : finalRoute x = if Prepared x then
    (true,.cons (encode (finalInput x)) .nil) else (false,encode false) := by
  simp only [finalRoute, PolyTimeFun.ite_apply, ap₂_apply, comp_apply, treeEq_apply,
    encoded_apply, pair_apply, const_apply, treePair_apply, decide_eq_true_eq]
  by_cases hc : originalInput x = encode (AnswerParser.guardIndex (originalInput x),
      AnswerParser.guardLeft (originalInput x),AnswerParser.guardRight (originalInput x))
  · rw [if_pos hc]
    by_cases hr : treeTail x = .cons (encode true) (encode (returnedDimension x))
    · rw [if_pos hr,if_pos (show Prepared x from ⟨hc,hr⟩)]
    · rw [if_neg hr,if_neg (show ¬ Prepared x from fun h => hr h.2)]
  · rw [if_neg hc,if_neg (show ¬ Prepared x from fun h => hc h.1)]

def finalStage (k lam : ℕ) (U : ClockedUniversalMachine) (D : Prog) : Prog :=
  routeOneCall finalRoute (projectedProg (ClockSimulation.decider k lam U D).prog) snd

theorem finalStage_closed (k lam : ℕ) (U : ClockedUniversalMachine) (D : Prog) :
    (finalStage k lam U D).WellScoped 1 :=
  routeOneCall_closed _ (projectedProg_closed (ClockSimulation.decider k lam U D).closed) _

theorem finalStage_halts (k lam : ℕ) (U : ClockedUniversalMachine) (D : Prog) (x : Data) :
    Halts (finalStage k lam U D) x := by
  by_cases h : Prepared x
  · obtain ⟨r,t,ht⟩ := projectedProg_halts (ClockSimulation.decider k lam U D).closed
      (ClockSimulation.decider_halts k lam U D) (encode (finalInput x))
    obtain ⟨time,hr⟩ := routeOneCall_indirect finalRoute
      (projectedProg_closed (ClockSimulation.decider k lam U D).closed) snd x _ .nil r t
      (by rw [finalRoute_apply,if_pos h]) ht
    exact ⟨r,time,hr⟩
  · obtain ⟨t,ht⟩ := routeOneCall_direct finalRoute _ snd x (encode false)
      (by rw [finalRoute_apply,if_neg h])
    exact ⟨_,t,ht⟩

/-- The actual three-stage cross-Introspect component. -/
def crossProg (c k lam : ℕ) (U : ClockedUniversalMachine) (S D : Prog) : Prog :=
  .let_ (parameterStage c lam) (.let_ (dimensionStage k lam U S) (finalStage k lam U D))

theorem crossProg_closed (c k lam : ℕ) (U : ClockedUniversalMachine) (S D : Prog) :
    (crossProg c k lam U S D).WellScoped 1 :=
  ⟨parameterStage_closed c lam, (dimensionStage_closed k lam U S).mono (by omega) _,
    (finalStage_closed k lam U D).mono (by omega) _⟩

theorem crossProg_halts (c k lam : ℕ) (U : ClockedUniversalMachine) (S D : Prog) (x : Data) :
    Halts (crossProg c k lam U S D) x := by
  obtain ⟨t₁,h₁⟩ := parameterStage_runs c lam x
  obtain ⟨t₂,h₂⟩ := dimensionStage_runs k lam U S x
    (encode (registerBits c lam (ClockSimulation.indexReader x),
      originalBound lam (ClockSimulation.indexReader x)))
  obtain ⟨r,t₃,h₃⟩ := finalStage_halts k lam U D _
  exact ⟨r,_,Eval.let_ h₁ (Eval.append_of_wellScoped
    (Eval.let_ h₂ (Eval.append_of_wellScoped h₃ (finalStage_closed k lam U D) _))
    ⟨dimensionStage_closed k lam U S,(finalStage_closed k lam U D).mono (by omega) _⟩ _)⟩

end MIPRE.Introspection.SourceCompiler

end

end

/- MIPRE.Foundations.Introspection.FieldLineCheckProg -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/




section

/-! # Executable line-versus-point arithmetic

The program finds the first nonzero direction coordinate, checks membership
in the affine line, and evaluates the supplied polynomial at that parameter.
The zero direction denotes a singleton line and has parameter zero.
-/

noncomputable section
namespace MIPRE.Introspection.FieldLineCheck
open Cost Cost.PolyTimeFun SAT LowDegree.BinaryPolynomial
  LineProgram FieldPolynomialProgram CL.Detyping.Program

theorem firstPair_zero {F : Type*} [Zero F] [DecidableEq F]
    (l : List (F × F)) (h : ∀ p ∈ l, p.2 = 0) : firstPair l = (0, 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    have hl : ∀ p ∈ l, p.2 = 0 := fun p hp => h p (by simp [hp])
    simpa [firstPair, ha] using ih hl

/-- The canonical scalar parameter, including singleton lines. -/
def parameter {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (origin direction point : Fin m → F) : F :=
  coefficient (List.ofFn fun i => (point i - origin i, direction i))

theorem parameter_eq {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (origin direction point : Fin m → F) :
    parameter origin direction point =
      if h : ∃ j, direction j ≠ 0 then
        (point (Fin.find (fun j => direction j ≠ 0) h) -
          origin (Fin.find (fun j => direction j ≠ 0) h)) /
          direction (Fin.find (fun j => direction j ≠ 0) h)
      else 0 := by
  unfold parameter coefficient
  split
  · rename_i h
    rw [firstPair_ofFn (fun i => point i - origin i) direction h,
      if_pos (Fin.find_spec h), div_eq_mul_inv]
  · rename_i h
    have hz : ∀ i, direction i = 0 := by simpa using h
    rw [firstPair_zero _ (by
      intro p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      exact hz i)]
    simp

theorem membership_iff {F : Type*} [Field F] [DecidableEq F] {m : ℕ}
    (origin direction point : Fin m → F) :
    point = origin + parameter origin direction point • direction ↔
      ∃ t : F, point = origin + t • direction := by
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨t, ht⟩
    by_cases hd : ∃ j, direction j ≠ 0
    · have hp : parameter origin direction point = t := by
        rw [parameter_eq, dif_pos hd, ht]
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_sub_cancel_left]
        exact mul_div_cancel_right₀ t (Fin.find_spec hd)
      rw [hp]
      exact ht
    · have hz : direction = 0 := by ext i; simpa using (not_exists.mp hd i)
      simpa [hz] using ht

def subtractProg : PolyTimeFun (List BitStr × List BitStr) (List BitStr) :=
  (map xorBitsProg).comp zip

theorem subtractProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (x y : Fin m → (shoupBinField k hk).carrier) :
    subtractProg ((shoupBinField k hk).vecBits x, (shoupBinField k hk).vecBits y) =
      (shoupBinField k hk).vecBits (x - y) := by
  have hz : ((shoupBinField k hk).vecBits x).zip ((shoupBinField k hk).vecBits y) =
      List.ofFn (fun i => ((shoupBinField k hk).toBits (x i),
        (shoupBinField k hk).toBits (y i))) := by
    apply List.ext_getElem <;> simp [BinField.vecBits]
  change List.map xorBitsProg _ = _
  rw [zip_apply, hz]
  simp only [List.map_ofFn, Function.comp_def, xorBitsProg_apply,
    shoupXorBits_correct, BinField.vecBits, Pi.sub_apply, CharTwo.sub_eq_add]

/-- Width, origin, direction, and point. -/
def parameterProg : PolyTimeFun (Unary × List BitStr × List BitStr × List BitStr) BitStr :=
  let origin := fst.comp snd
  let direction := fst.comp (snd.comp snd)
  let point := snd.comp (snd.comp snd)
  let differences := subtractProg.comp (point.pair origin)
  coefficientBitsProg.comp (fst.pair (zip.comp (differences.pair direction)))

theorem parameterProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (origin direction point : Fin m → (shoupBinField k hk).carrier) :
    parameterProg (unary k, (shoupBinField k hk).vecBits origin,
      (shoupBinField k hk).vecBits direction, (shoupBinField k hk).vecBits point) =
      (shoupBinField k hk).toBits (parameter origin direction point) := by
  have hz : ((shoupBinField k hk).vecBits (point - origin)).zip
      ((shoupBinField k hk).vecBits direction) =
      (List.ofFn (fun i => (point i - origin i, direction i))).map
        (fun p => ((shoupBinField k hk).toBits p.1, (shoupBinField k hk).toBits p.2)) := by
    apply List.ext_getElem <;> simp [BinField.vecBits]
  simp only [parameterProg, comp_apply, pair_apply, fst_apply, snd_apply,
    subtractProg_correct, zip_apply, hz, coefficientBitsProg_correct, parameter]

def affineEntryProg : PolyTimeFun ((BitStr × BitStr) × Unary × BitStr) BitStr :=
  xorBitsProg.comp ((fst.comp fst).pair
    (shoupMulProg.comp ((fst.comp snd).pair ((snd.comp snd).pair (snd.comp fst)))))

def affineProg : PolyTimeFun (Unary × BitStr × List BitStr × List BitStr) (List BitStr) :=
  (mapWith affineEntryProg).comp
    ((zip.comp (snd.comp snd)).pair (fst.pair (fst.comp snd)))

theorem affineProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (t : (shoupBinField k hk).carrier)
    (origin direction : Fin m → (shoupBinField k hk).carrier) :
    affineProg (unary k, (shoupBinField k hk).toBits t,
      (shoupBinField k hk).vecBits origin, (shoupBinField k hk).vecBits direction) =
      (shoupBinField k hk).vecBits (origin + t • direction) := by
  have hz : ((shoupBinField k hk).vecBits origin).zip ((shoupBinField k hk).vecBits direction) =
      List.ofFn (fun i => ((shoupBinField k hk).toBits (origin i),
        (shoupBinField k hk).toBits (direction i))) := by
    apply List.ext_getElem <;> simp [BinField.vecBits]
  simp only [affineProg, comp_apply, pair_apply, fst_apply, snd_apply,
    zip_apply, hz, mapWith_apply, List.map_ofFn, Function.comp_def]
  simp only [BinField.vecBits, List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change xorBits ((shoupBinField k hk).toBits (origin i))
    (shoupMulProg (unary k, (shoupBinField k hk).toBits t,
      (shoupBinField k hk).toBits (direction i))) = _
  rw [shoupMulProg_encoding, shoupXorBits_correct]
  rfl

theorem vecBits_injective {k m : ℕ} (E : BinField k) :
    Function.Injective (E.vecBits : (Fin m → E.carrier) → List BitStr) := by
  intro x y h
  simp only [BinField.vecBits, List.map_ofFn] at h
  have he := List.ofFn_injective h
  funext i
  have hi := congrArg (fun f => E.ofBits (f i)) he
  simpa only [Function.comp_apply, E.ofBits_toBits] using hi

def memberProg : PolyTimeFun (Unary × List BitStr × List BitStr × List BitStr) Bool :=
  let expected := affineProg.comp
    (fst.pair (parameterProg.pair ((fst.comp snd).pair (fst.comp (snd.comp snd)))))
  treeEq.comp ((encoded.comp (snd.comp (snd.comp snd))).pair (encoded.comp expected))

theorem memberProg_correct (k : ℕ) (hk : 1 ≤ k) {m : ℕ}
    (origin direction point : Fin m → (shoupBinField k hk).carrier) :
    memberProg (unary k, (shoupBinField k hk).vecBits origin,
      (shoupBinField k hk).vecBits direction, (shoupBinField k hk).vecBits point) = true ↔
      ∃ t : (shoupBinField k hk).carrier, point = origin + t • direction := by
  simp only [memberProg, comp_apply, pair_apply, fst_apply, snd_apply,
    parameterProg_correct, affineProg_correct, encoded_apply, treeEq_apply,
    decide_eq_true_eq, encode_injective.eq_iff, (vecBits_injective (shoupBinField k hk)).eq_iff,
    membership_iff]

/-- The geometric line input, polynomial coefficients, and claimed point value. -/
def lineCheckProg : PolyTimeFun
    ((Unary × List BitStr × List BitStr × List BitStr) × List BitStr × BitStr) Bool :=
  let evaluated := shoupHornerProg.comp
    ((fst.comp fst).pair ((parameterProg.comp fst).pair (fst.comp snd)))
  ite (memberProg.comp fst)
    (ArrayProg.eqBits.comp (evaluated.pair (snd.comp snd))) (const false)

theorem lineCheckProg_correct (k : ℕ) (hk : 1 ≤ k) {m n : ℕ}
    (origin direction point : Fin m → (shoupBinField k hk).carrier)
    (f : Fin n → (shoupBinField k hk).carrier) (a : (shoupBinField k hk).carrier) :
    lineCheckProg ((unary k, (shoupBinField k hk).vecBits origin,
      (shoupBinField k hk).vecBits direction, (shoupBinField k hk).vecBits point),
      (shoupBinField k hk).vecBits f, (shoupBinField k hk).toBits a) = true ↔
      (∃ t : (shoupBinField k hk).carrier, point = origin + t • direction) ∧
        (∑ i, f i * parameter origin direction point ^ (i : ℕ)) = a := by
  have hi : Function.Injective (shoupBinField k hk).toBits := by
    intro x y h
    simpa only [(shoupBinField k hk).ofBits_toBits] using congrArg (shoupBinField k hk).ofBits h
  simp only [lineCheckProg, PolyTimeFun.ite_apply, comp_apply, pair_apply, fst_apply, snd_apply,
    parameterProg_correct, shoupHornerProg_ofFn, ArrayProg.eqBits_apply,
    const_apply, Bool.ite_eq_true_distrib, Bool.false_eq_true,
    decide_eq_true_eq, hi.eq_iff, memberProg_correct]
  split <;> simp_all

end MIPRE.Introspection.FieldLineCheck
end

end

/- MIPRE.Foundations.Introspection.AuxiliaryDualDecode -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/



section

/-! # Decoding quotient-valued hiding answers

The executable dual check only compares cosets of a row space. Decode each
reported register to the semantic canonical representative. This decoding is
used to return soundness to the existing finite game; it is not part of the
executable verifier and makes no computability claim about `Fintype.equivFin`.
-/

noncomputable section
namespace MIPRE.Introspection.AuxiliaryDual

open Finset CLChecks
variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem registerDual_proj {S : Finset (ι)} (L : CL.RegLinear F S) (x : ι → F) :
    CL.proj S (registerDual L x) = registerDual L x := by
  ext i
  by_cases hi : i ∈ S
  · simp [CL.proj_apply, hi]
  · simp [registerDual, LinearMap.comp_apply, coordinateInsert, CL.proj_apply, hi]

theorem registerDual_proj_input {S U : Finset (ι)} (L : CL.RegLinear F S)
    (hSU : S ⊆ U) (x : ι → F) : registerDual L (CL.proj U x) = registerDual L x := by
  simp only [registerDual, LinearMap.comp_apply, coordinateRestrict_proj hSU]

/-- The semantic dual map at a single reported stage. -/
def stageDual (P : CL.CLFun F (ι) ℓ) (k : ℕ) (y : ι → F) :
    (ι → F) →ₗ[F] (ι → F) := registerDual (stageLinear P k y)

theorem stageDual_apply {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (k : ℕ) (y x : ι → F) :
    stageDual P k y x = dualReadout P k y x := by
  rw [dualReadout_stageLinear hP]
  rfl

theorem stageDual_prefix_congr {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (k : ℕ) {y z : ι → F}
    (h : P.outputPrefix k y = P.outputPrefix k z) : stageDual P k y = stageDual P k z := by
  apply LinearMap.ext
  intro x
  rw [stageDual_apply hP, stageDual_apply hP,
    ← dualReadout_outputPrefix hP k y, ← dualReadout_outputPrefix hP k z, h]

/-- Selected registers are disjoint even for an unattainable reported output. -/
theorem stageFactors_disjoint {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (y : ι → F) {i j : ℕ} (hij : i < j) :
    Disjoint (P.factorOfPrefix i y) (P.factorOfPrefix j y) := by
  have hi : P.factorOfPrefix i y ⊆ prefixRegister P j y :=
    (factorOfPrefix_subset_prefixRegister P i y).trans
      (prefixRegister_mono P y (by omega))
  exact disjoint_of_subset_left hi
    (disjoint_of_subset_right (stageFactor_subset_residual hP j y) disjoint_sdiff)

/-- Decode all stage labels while preserving the original claimed output. -/
def decodeDual (P : CL.CLFun F (ι) ℓ) (y : ι → F) :
    (ι → F) →ₗ[F] (ι → F) := ∑ j ∈ range ℓ, stageDual P j y

theorem decodeDual_apply (P : CL.CLFun F (ι) ℓ) (y x : ι → F) :
    decodeDual P y x = ∑ j ∈ range ℓ, stageDual P j y x := by
  simp only [decodeDual, LinearMap.sum_apply]

/-- Projection of the decoded answer extracts exactly its selected dual block. -/
theorem proj_decodeDual {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (y x : ι → F) {k : ℕ} (hk : k < ℓ) :
    CL.proj (P.factorOfPrefix k y) (decodeDual P y x) = stageDual P k y x := by
  rw [decodeDual_apply, map_sum]
  rw [sum_eq_single k]
  · exact registerDual_proj _ _
  · intro j _ hj
    have hd : Disjoint (P.factorOfPrefix k y) (P.factorOfPrefix j y) := by
      rcases lt_or_gt_of_ne hj with h | h
      · exact (stageFactors_disjoint hP y h).symm
      · exact stageFactors_disjoint hP y h
    rw [stageDual, ← registerDual_proj (stageLinear P j y) x,
      CL.proj_proj_of_disjoint hd]
  · intro h
    exact (h (mem_range.mpr hk)).elim

/-- On every already visited register the decoder only uses that same raw prefix. -/
theorem proj_prefix_decodeDual {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) (y x : ι → F) {k : ℕ} (hk : k ≤ ℓ) :
    CL.proj (prefixRegister P k y) (decodeDual P y x) =
      ∑ j ∈ range k, stageDual P j y x := by
  induction k with
  | zero => simp [prefixRegister]
  | succ k ih =>
    have hd : Disjoint (prefixRegister P k y) (P.factorOfPrefix k y) :=
      disjoint_of_subset_right (stageFactor_subset_residual hP k y) disjoint_sdiff
    rw [prefixRegister_step, CL.proj_union_of_disjoint hd,
      ih (by omega), proj_decodeDual hP y x (by omega), sum_range_succ]

theorem outputPrefix_congr_le {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) {j k : ℕ} (hjk : j ≤ k) {y z : ι → F}
    (h : P.outputPrefix k y = P.outputPrefix k z) :
    P.outputPrefix j y = P.outputPrefix j z := by
  rw [← outputPrefix_outputPrefix hP y hjk, ← outputPrefix_outputPrefix hP z hjk, h]

/-- Equal raw dual prefixes remain equal after decoding, even when the untested
tails of the two claimed questions differ. -/
theorem proj_prefix_decodeDual_congr {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) {k : ℕ} (hk : k + 1 ≤ ℓ)
    {y z a b : ι → F} (hyz : P.outputPrefix k y = P.outputPrefix k z)
    (hab : CL.proj (prefixRegister P (k + 1) z) a =
      CL.proj (prefixRegister P (k + 1) z) b) :
    CL.proj (prefixRegister P (k + 1) z) (decodeDual P y a) =
      CL.proj (prefixRegister P (k + 1) z) (decodeDual P z b) := by
  have hr := prefixRegister_congr hP k hyz
  rw [← hr, proj_prefix_decodeDual hP y a hk, hr, proj_prefix_decodeDual hP z b hk]
  apply sum_congr rfl
  intro j hj
  have hjk : j ≤ k := by simpa only [mem_range, Nat.lt_succ_iff] using hj
  rw [stageDual_prefix_congr hP j (outputPrefix_congr_le hP hjk hyz)]
  have hs : P.factorOfPrefix j z ⊆ prefixRegister P (k + 1) z :=
    (factorOfPrefix_subset_prefixRegister P j z).trans
      (prefixRegister_mono P z (by omega))
  change registerDual (stageLinear P j z) a = registerDual (stageLinear P j z) b
  rw [← registerDual_proj_input (stageLinear P j z) hs a,
    ← registerDual_proj_input (stageLinear P j z) hs b, hab]

/-- The prefix preceding the last stage determines the entire dual decoder. -/
theorem decodeDual_prefix_congr {P : CL.CLFun F (ι) ℓ} {T : Finset (ι)}
    (hP : P.SupportedOn T) {y z : ι → F}
    (h : P.outputPrefix (ℓ - 1) y = P.outputPrefix (ℓ - 1) z) :
    decodeDual P y = decodeDual P z := by
  unfold decodeDual
  apply sum_congr rfl
  intro j hj
  apply stageDual_prefix_congr hP j
  exact outputPrefix_congr_le hP (by have := mem_range.mp hj; omega) h

end MIPRE.Introspection.AuxiliaryDual
end

end

/- MIPRE.Foundations.Introspection.ConditionalNormalizerIdeal -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/





section

/-! # Concrete ideal prefixes for honest hiding

The next Z prefix is a marginal of the adjacent honest hiding PVM. Thus its
commutation with the preceding honest hiding family follows from the proved
adjacent commutation, without a new commutation assumption.
-/

noncomputable section

namespace MIPRE.Introspection.Honest

open Finset Matrix Classical
open scoped Kronecker

set_option linter.unusedSectionVars false

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F] [Algebra (ZMod 2) F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- The ideal prefix retains an explicit zero operator for malformed labels. -/
def hidingPrefixOp (P : CL.CLFun F ι ℓ) (k : ℕ) :
    Option (ι → F) → Matrix (ι → F) (ι → F) ℂ :=
  readout (fun x => some ((P.truncate k).eval x))

@[simp] theorem hidingPrefixOp_none (P : CL.CLFun F ι ℓ) (k : ℕ) :
    hidingPrefixOp P k none = 0 := by
  ext x x'
  simp [hidingPrefixOp, readout, Matrix.diagonal_apply]

@[simp] theorem hidingPrefixOp_some (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    hidingPrefixOp P k (some y) = readout (P.truncate k).eval y := by
  ext x x'
  simp [hidingPrefixOp, readout, Matrix.diagonal_apply]

theorem hidingPrefixOp_isPVM (P : CL.CLFun F ι ℓ) (k : ℕ) :
    IsPVM (hidingPrefixOp P k) := readout_isPVM _

/-- The next ideal Z prefix commutes with every actual preceding honest Hide
operator, including prefixes whose readout projector is zero. -/
theorem hidingPrefixOp_commute_hideOp (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (y : Option (ι → F)) (a : HideLabel F ι) :
    Commute (hidingPrefixOp P (k + 1) y) (hideOp P k h a) := by
  cases y with
  | none => rw [hidingPrefixOp_none]; exact Commute.zero_left _
  | some y =>
    rw [hidingPrefixOp_some, ← hideOp_marginal P (k + 1) h y]
    apply Commute.sum_left
    intro b _
    exact (hideOp_commute_next P k h a (y, b)).symm

/-- The same explicit prefix commutes with any coarse family of the preceding
honest hiding measurement. This applies to the retained fine label in the
soundness induction. -/
theorem hidingPrefixOp_commute_coarse (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) {J : Type*} [Fintype J] [DecidableEq J]
    (f : HideLabel F ι → J) (y : Option (ι → F)) (j : J) :
    Commute (hidingPrefixOp P (k + 1) y) (fibSum (hideOp P k h) f j) :=
  commute_fibSum_right (hideOp P k h) (hidingPrefixOp P (k + 1))
    (hidingPrefixOp_commute_hideOp P k h) f y j

theorem hideOp_entry_prefix (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (a : HideLabel F ι) (x x' : ι → F)
    (ha : hideOp P k h a x x' ≠ 0) : (P.truncate k).eval x = a.1 := by
  have he := hideRegister_entry_nonzero P k univ h a
    (univRestriction x) (univRestriction x') ha
  simpa using he

theorem hideOp_prefix_fixed (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (a : HideLabel F ι) (ha : hideOp P k h a ≠ 0) :
    P.outputPrefix k a.1 = a.1 := by
  have hex : ∃ x x', hideOp P k h a x x' ≠ 0 := by
    by_contra hn
    apply ha
    ext x x'
    exact not_not.mp (by simpa using not_exists.mp (not_exists.mp hn x) x')
  obtain ⟨x, x', hx⟩ := hex
  rw [← hideOp_entry_prefix P k h a x x' hx, ← h.outputPrefix_eval]
  exact CLChecks.outputPrefix_outputPrefix h _ le_rfl

theorem readout_mul_hideOp (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (y : ι → F) (a : HideLabel F ι) :
    readout (P.truncate k).eval y * hideOp P k h a =
      if a.1 = y then hideOp P k h a else 0 := by
  ext x x'
  rw [readout, Matrix.diagonal_mul]
  by_cases he : hideOp P k h a x x' = 0
  · by_cases hy : a.1 = y <;> simp [he, hy]
  · rw [hideOp_entry_prefix P k h a x x' he]
    by_cases hy : a.1 = y <;> simp [hy]

/-- Interpret a register hiding label as a correctly formatted parsed answer. -/
def hideLabelAnswer (a : HideLabel F ι) : ParsedAnswer (ι → F) Unit Unit :=
  .hide a.1 a.2.1 a.2.2

def hideLabelCoarse (P : CL.CLFun F ι ℓ) (k : ℕ) (a : HideLabel F ι) :
    Option (HideLabel F ι) := TypedEstimates.hidingCoarse P k (hideLabelAnswer a)

def hideLabelNext (P : CL.CLFun F ι ℓ) (k : ℕ) (a : HideLabel F ι) :
    Option (ι → F) × Option (HideLabel F ι) :=
  TypedEstimates.hidingNextLater P k (hideLabelAnswer a)

/-- The next prefix selects exactly the conditioning key of an honest next
Hide outcome. The fixed-prefix property is proved from matrix support. -/
theorem hidingPrefixOp_mul_next (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (y : Option (ι → F)) (a : HideLabel F ι) :
    hidingPrefixOp P (k + 1) y * hideOp P (k + 1) h a =
      if (hideLabelNext P k a).1 = y then hideOp P (k + 1) h a else 0 := by
  by_cases ha : hideOp P (k + 1) h a = 0
  · simp [ha]
  have hfix := hideOp_prefix_fixed P (k + 1) h a ha
  cases y with
  | none => simp [hideLabelNext, hideLabelAnswer, TypedEstimates.hidingNextLater,
      TypedEstimates.hidingNextCondition]
  | some y =>
    rw [hidingPrefixOp_some, readout_mul_hideOp]
    simp only [hideLabelNext, hideLabelAnswer, TypedEstimates.hidingNextLater,
      TypedEstimates.hidingNextCondition, hfix, Option.some.injEq]

theorem hideLabel_guarded_of_check (P : CL.CLFun F ι ℓ) (k : ℕ)
    (h : P.SupportedOn univ) (a b : HideLabel F ι)
    (hab : CLChecks.hidingNext P k a b) :
    TypedEstimates.hidingNextGuarded P k (hideLabelNext P k b).1 (hideLabelCoarse P k a) =
      (hideLabelNext P k b).2 := by
  have hmatch : P.outputPrefix k a.1 = P.outputPrefix k (P.outputPrefix (k + 1) b.1) := by
    rw [CLChecks.outputPrefix_outputPrefix h _ (by omega)]
    exact hab.1
  unfold hideLabelNext hideLabelCoarse hideLabelAnswer
  change TypedEstimates.hidingNextGuarded P k (some (P.outputPrefix (k + 1) b.1)) _ = _
  rw [TypedEstimates.hidingNextGuarded_factor h k a.1 a.2.1 a.2.2 _ hmatch]
  simp only [TypedEstimates.hidingNextEarlier, TypedEstimates.hidingNextLater,
    TypedEstimates.hidingNextCondition, Option.map_some,
    CLChecks.dualReadout_outputPrefix h,
    show k + 2 = (k + 1) + 1 by omega, CLChecks.prefixRegister_outputPrefix_succ h]
  exact congrArg some (Prod.ext hab.1 (Prod.ext hab.2.2.2.symm hab.2.2.1))

set_option backward.isDefEq.respectTransparency false in
/-- Exact identification of the conditional ideal product with the next
honest hiding PVM coarsened by the actual test's retained answer map. Every
premise is supplied by the recursively constructed honest operators. -/
theorem hideOp_conditionalIdeal_eq_next (P : CL.CLFun F ι ℓ) (k : ℕ)
    (hk : k + 1 < ℓ) (h : P.SupportedOn univ)
    (p : Option (ι → F) × Option (HideLabel F ι)) :
    conditionalIdeal (hideOp P k h) (hidingPrefixOp P (k + 1))
      (fun y a => TypedEstimates.hidingNextGuarded P k y (hideLabelCoarse P k a)) p =
        fibSum (hideOp P (k + 1) h) (hideLabelNext P k) p := by
  have he := conditionalIdeal_eq_coarse_of_reject (hideOp P k h) (hideOp P (k + 1) h)
    (hidingPrefixOp P (k + 1))
    (fun y a => TypedEstimates.hidingNextGuarded P k y (hideLabelCoarse P k a))
    (hideLabelNext P k) (hideOp_isPVM P k h).toIn (hideOp_isPVM P (k + 1) h).toIn
    (hidingPrefixOp_commute_hideOp P k h) (hidingPrefixOp_mul_next P k h)
    (by
      intro a b hab
      apply hideOp_reject_next_zero P k hk h a b
      intro hcheck
      exact hab (hideLabel_guarded_of_check P k h a b hcheck)) p
  refine he.trans ?_
  simp only [fibSum, fibSumIn, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  by_cases ha : hideLabelNext P k a = p <;> simp [ha]

/-- The preceding ideal hiding family retains precisely the fine label used
by the parsed soundness induction. -/
def hideCoarseOp (P : CL.CLFun F ι ℓ) (k : ℕ) (h : P.SupportedOn univ) :
    Option (HideLabel F ι) → Matrix (ι → F) (ι → F) ℂ :=
  fibSum (hideOp P k h) (hideLabelCoarse P k)

theorem hideCoarseOp_isPVM (P : CL.CLFun F ι ℓ) (k : ℕ) (h : P.SupportedOn univ) :
    IsPVM (hideCoarseOp P k h) := isPVM_fibSum (hideOp_isPVM P k h) _

set_option backward.isDefEq.respectTransparency false in
/-- The guarded conditional ideal formed from the actual retained fine
family is exactly the next honest test-coarse measurement. -/
theorem hideCoarseOp_conditionalIdeal_eq_next (P : CL.CLFun F ι ℓ) (k : ℕ)
    (hk : k + 1 < ℓ) (h : P.SupportedOn univ)
    (p : Option (ι → F) × Option (HideLabel F ι)) :
    conditionalIdeal (hideCoarseOp P k h) (hidingPrefixOp P (k + 1))
      (TypedEstimates.hidingNextGuarded P k) p =
        fibSum (hideOp P (k + 1) h) (hideLabelNext P k) p := by
  have hc := coarseOp_comp (hideLabelCoarse P k)
    (TypedEstimates.hidingNextGuarded P k p.1) (hideOp P k h) p.2
  change fibSumIn (hideCoarseOp P k h) (TypedEstimates.hidingNextGuarded P k p.1) p.2 =
    fibSumIn (hideOp P k h)
      (fun a => TypedEstimates.hidingNextGuarded P k p.1 (hideLabelCoarse P k a)) p.2 at hc
  rw [conditionalIdeal, hc]
  exact hideOp_conditionalIdeal_eq_next P k hk h p

/-- Discard the now redundant old prefix and retain the new prefix, current
dual label, and tail. Dummy or inconsistent formats remain a dummy outcome. -/
def hideNextRetain : Option (ι → F) × Option (HideLabel F ι) → Option (HideLabel F ι)
  | (some y, some (_, yp, x)) => some (y, yp, x)
  | _ => none

set_option backward.isDefEq.respectTransparency false in
/-- Forgetting the redundant conditioning bookkeeping yields precisely the
next fine ideal hiding family, ready for the next induction stage. -/
theorem hideCoarseOp_conditionalIdeal_step (P : CL.CLFun F ι ℓ) (k : ℕ)
    (hk : k + 1 < ℓ) (h : P.SupportedOn univ) (z : Option (HideLabel F ι)) :
    fibSum (conditionalIdeal (hideCoarseOp P k h) (hidingPrefixOp P (k + 1))
      (TypedEstimates.hidingNextGuarded P k)) hideNextRetain z =
        hideCoarseOp P (k + 1) h z := by
  have he : conditionalIdeal (hideCoarseOp P k h) (hidingPrefixOp P (k + 1))
      (TypedEstimates.hidingNextGuarded P k) =
        fibSum (hideOp P (k + 1) h) (hideLabelNext P k) :=
    funext (hideCoarseOp_conditionalIdeal_eq_next P k hk h)
  rw [he]
  exact coarseOp_comp (hideLabelNext P k) hideNextRetain (hideOp P (k + 1) h) z

end MIPRE.Introspection.Honest

end
end

/- MIPRE.Foundations.Introspection.SourceCompilerCorrect -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Exact acceptance of the cross-introspection compiler

For a bounded original verifier the actual dimension query fits the clock.
Acceptance is precisely the complete format/cutoff/projection guard followed
by acceptance of the original decider at the exponential index.
-/

noncomputable section

namespace MIPRE.Introspection.SourceCompiler

open Cost Cost.Prog Cost.PolyTimeFun CL.Detyping CL.Detyping.Program

def preparedData (c k lam : ℕ) (S : Prog) (x : Data) : Data :=
  .cons (.cons x (encode (registerBits c lam (ClockSimulation.indexReader x),
    originalBound lam (ClockSimulation.indexReader x))))
    (dimensionResult k lam S (ClockSimulation.indexReader x))

theorem crossProg_run_final (c k lam : ℕ) (U : ClockedUniversalMachine) (S D : Prog)
    (x r : Data) (t : ℕ) (hr : (finalStage k lam U D).Runs (preparedData c k lam S x) r t) :
    ∃ time, (crossProg c k lam U S D).Runs x r time := by
  obtain ⟨t₁,h₁⟩ := parameterStage_runs c lam x
  obtain ⟨t₂,h₂⟩ := dimensionStage_runs k lam U S x
    (encode (registerBits c lam (ClockSimulation.indexReader x),
      originalBound lam (ClockSimulation.indexReader x)))
  exact ⟨_,Eval.let_ h₁ (Eval.append_of_wellScoped
    (Eval.let_ h₂ (Eval.append_of_wellScoped hr (finalStage_closed k lam U D) _))
    ⟨dimensionStage_closed k lam U S,(finalStage_closed k lam U D).mono (by omega) _⟩ _)⟩

theorem crossProg_accepts_final (c k lam : ℕ) (U : ClockedUniversalMachine) (S D : Prog)
    (x : Data) : (∃ t, (crossProg c k lam U S D).Runs x (encode true) t) ↔
      ∃ t, (finalStage k lam U D).Runs (preparedData c k lam S x) (encode true) t := by
  obtain ⟨r,t,hr⟩ := finalStage_halts k lam U D (preparedData c k lam S x)
  obtain ⟨time,ht⟩ := crossProg_run_final c k lam U S D x r t hr
  constructor
  · rintro ⟨ta,ha⟩
    exact ⟨t,(ht.deterministic ha).1 ▸ hr⟩
  · rintro ⟨ta,ha⟩
    exact ⟨time,(hr.deterministic ha).1 ▸ ht⟩

theorem finalStage_accepts_iff (k lam : ℕ) (U : ClockedUniversalMachine) (D : Prog)
    (x : Data) : (∃ t, (finalStage k lam U D).Runs x (encode true) t) ↔
      Prepared x ∧ GuardReady (finalInput x) ∧ ∃ t,
        (ClockSimulation.decider k lam U D).prog.Runs (projectedCall (finalInput x)) (encode true) t := by
  have hp := projectedProg_accepts_iff (ClockSimulation.decider k lam U D).closed
    (ClockSimulation.decider_halts k lam U D) (encode (finalInput x))
  simp only [RawReady, readInput_encode, true_and] at hp
  by_cases h : Prepared x
  · obtain ⟨r,t,hr⟩ := projectedProg_halts (ClockSimulation.decider k lam U D).closed
      (ClockSimulation.decider_halts k lam U D) (encode (finalInput x))
    obtain ⟨time,ht⟩ := routeOneCall_indirect finalRoute
      (projectedProg_closed (ClockSimulation.decider k lam U D).closed) snd x _ .nil r t
      (by rw [finalRoute_apply,if_pos h]) hr
    constructor
    · rintro ⟨ta,ha⟩
      exact ⟨h,hp.mp ⟨t,(ht.deterministic ha).1 ▸ hr⟩⟩
    · rintro ⟨_,hh⟩
      obtain ⟨ta,ha⟩ := hp.mpr hh
      exact ⟨time,(hr.deterministic ha).1 ▸ ht⟩
  · obtain ⟨time,ht⟩ := routeOneCall_direct finalRoute
      (projectedProg (ClockSimulation.decider k lam U D).prog) snd x (encode false)
      (by rw [finalRoute_apply,if_neg h])
    constructor
    · rintro ⟨ta,ha⟩
      cases encode_injective (ht.deterministic ha).1
    · rintro ⟨hh,_⟩
      exact (h hh).elim

/-- The actual sampler query, rather than an assumed dimension subroutine, fits exponent five. -/
theorem bounded_dimensionResult {ℓ lam n : ℕ} (V : Verifier ℓ) (hV : V.IsBounded lam)
    (hn : 1 ≤ n) : dimensionResult 5 lam V.sampler.prog n =
      .cons (encode true) (encode (V.sampler.dim (2^n))) := by
  have hl : 1 ≤ lam := by have := hV.two_le; omega
  have hR : 1 ≤ (2^n)^lam := Nat.one_le_pow _ _ (by positivity)
  have hsize : esize CL.Sampler.Query.dimension + 1 ≤
      esize (([false] : BitStr),([false] : BitStr),([false] : BitStr),([false] : BitStr)) + 1 := by decide
  have hb := legal_query_cost_le hl hn [false] [false] [false] [false] hR hR hR hR
  obtain ⟨r,t,ht,hr⟩ := (hV.1 (2^n) ((two_le_exp_index_iff n).mpr hn)).2.1
    (encode CL.Sampler.Query.dimension)
  obtain ⟨td,hd⟩ := V.sampler.runs_dimension (2^n)
  rw [dimensionResult, ClockProgram.clockedResult_eq_iff]
  refine ⟨t,ht.trans (?_ : (2^n)^lam * (esize CL.Sampler.Query.dimension+1)^lam ≤ ansBound 5 lam n),
    (hr.deterministic hd).1 ▸ hr⟩
  exact (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hsize lam)).trans hb

theorem finalInput_canonical (n Q R s : ℕ) (a b : BitStr) :
    finalInput (.cons (.cons (encode (n,a,b)) (encode (Q,R))) (.cons (encode true) (encode s))) =
      (n,Q,R,s,a,b) := by
  simp [finalInput, originalInput, returnedDimension, AnswerParser.guardIndex,
    AnswerParser.guardLeft, AnswerParser.guardRight, encode_prod, readNat_encode, readBits_encode]

theorem prepared_canonical (n Q R s : ℕ) (a b : BitStr) :
    Prepared (.cons (.cons (encode (n,a,b)) (encode (Q,R))) (.cons (encode true) (encode s))) := by
  simp [Prepared, originalInput, returnedDimension, AnswerParser.guardIndex,
    AnswerParser.guardLeft, AnswerParser.guardRight, encode_prod, readNat_encode, readBits_encode]

/-- Exact source-game interpretation, including the internal original-answer cutoff.
The sole verifier hypothesis is its existing boundedness definition. -/
theorem crossProg_original_iff {ℓ lam n : ℕ} (c : ℕ) (U : ClockedUniversalMachine)
    (V : Verifier ℓ) (hV : V.IsBounded lam) (hn : 1 ≤ n) (a b : BitStr) :
    (∃ t, (crossProg c 5 lam U V.sampler.prog V.decider.prog).Runs (encode (n,a,b)) (encode true) t) ↔
      let x : GuardInput := (n,registerBits c lam n,originalBound lam n,V.sampler.dim (2^n),a,b)
      GuardReady x ∧ V.decider.Accepts (2^n)
        ((leftParts x).1.take (inputDim x)) ((rightParts x).1.take (inputDim x))
        (leftParts x).2 (rightParts x).2 := by
  let x : GuardInput := (n,registerBits c lam n,originalBound lam n,V.sampler.dim (2^n),a,b)
  have hi : ClockSimulation.indexReader (encode (n,a,b)) = n := readNat_encode n
  rw [crossProg_accepts_final,finalStage_accepts_iff]
  simp only [preparedData,hi,bounded_dimensionResult V hV hn,finalInput_canonical,
    prepared_canonical,true_and]
  change (GuardReady x ∧ ∃ t, (ClockSimulation.decider 5 lam U V.decider.prog).prog.Runs
    (projectedCall x) (encode true) t) ↔ _
  rw [projectedCall_apply]
  constructor
  · rintro ⟨h,ha⟩
    obtain ⟨hx,hy,ha',hb⟩ := GuardReady_cutoffs h
    simp only [inputR, comp_apply, fst_apply, snd_apply, x, originalBound_eq] at hx hy ha' hb
    exact ⟨h,(ClockSimulation.original_decider_preserved U V hV hn _ _ _ _ hx hy ha' hb).mp ha⟩
  · rintro ⟨h,ha⟩
    obtain ⟨hx,hy,ha',hb⟩ := GuardReady_cutoffs h
    simp only [inputR, comp_apply, fst_apply, snd_apply, originalBound_eq] at hx hy ha' hb
    exact ⟨h,(ClockSimulation.original_decider_preserved U V hV hn _ _ _ _ hx hy ha' hb).mpr ha⟩

end MIPRE.Introspection.SourceCompiler

end

end

/- MIPRE.Foundations.Introspection.AdaptivePrefixFactor -/
/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/


section

/-! # Concrete tensor support of an adaptive CL prefix projector

A claimed prefix selects its used coordinates even outside the image of the
CL map. Membership in its fibre depends only on those coordinates. The ideal
prefix projector therefore acts as identity on their complement under the
explicit coordinate restriction equivalence.
-/

noncomputable section

namespace MIPRE.Introspection

open Finset Matrix Classical
open scoped Kronecker

set_option linter.unusedSectionVars false

namespace CLChecks

variable {F ι : Type*} [Field F] [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

/-- Agreement on the registers selected by a claimed prefix preserves its
fibre, without assuming that the claimed prefix is attainable. -/
theorem truncate_fibre_of_agree {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x x' : ι → F)
    (hag : ∀ i ∈ prefixRegister P k y, x i = x' i)
    (hx : (P.truncate k).eval x = y) : (P.truncate k).eval x' = y := by
  induction P generalizing T k y x x' with
  | zero => simpa using hx
  | cons S L next ih =>
    cases k with
    | zero => simpa using hx
    | succ k =>
      have he : CL.proj S x' = CL.proj S x := by
        ext i
        by_cases hi : i ∈ S
        · simp only [CL.proj_apply, if_pos hi]
          exact (hag i (mem_union_left _ hi)).symm
        · simp [CL.proj_apply, hi]
      have hL : L x' = L x := by rw [← L.apply_proj x', he, L.apply_proj]
      have hp := hP.proj_eval_truncate_succ k x
      rw [hx] at hp
      have ht : ((next (CL.proj S y)).truncate k).eval (CL.proj Sᶜ x) = CL.proj Sᶜ y := by
        rw [hp.1]
        exact hp.2.symm
      have ht' := ih (CL.proj S y) (hP.2 _) k (CL.proj Sᶜ y)
        (CL.proj Sᶜ x) (CL.proj Sᶜ x') (by
          intro i hi
          by_cases hiS : i ∈ S
          · simp [CL.proj_apply, hiS]
          · simpa only [CL.proj_apply, mem_compl, hiS, not_false_eq_true, if_true] using
              hag i (mem_union_right S hi)) ht
      rw [CL.CLFun.truncate_succ_cons, CL.CLFun.eval_cons, hL, ← hp.1, ht']
      ext i
      by_cases hi : i ∈ S <;> simp [CL.proj_apply, hi]

theorem truncate_fibre_congr {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x x' : ι → F)
    (hag : ∀ i ∈ prefixRegister P k y, x i = x' i) :
    (P.truncate k).eval x = y ↔ (P.truncate k).eval x' = y :=
  ⟨truncate_fibre_of_agree hP k y x x' hag,
    truncate_fibre_of_agree hP k y x' x (fun i hi => (hag i hi).symm)⟩

theorem truncate_fibre_proj {P : CL.CLFun F ι ℓ} {T : Finset ι}
    (hP : P.SupportedOn T) (k : ℕ) (y x : ι → F) :
    (P.truncate k).eval x = y ↔
      (P.truncate k).eval (CL.proj (prefixRegister P k y) x) = y :=
  truncate_fibre_congr hP k y x _ (fun i hi => by simp [CL.proj_apply, hi])

end CLChecks

namespace Honest

variable {F ι : Type*} [Field F] [Fintype F] [DecidableEq F]
  [Fintype ι] [DecidableEq ι] {ℓ : ℕ}

theorem insertRegister_ambientSplit (V : Finset ι) (x : ι → F) :
    insertRegister V (ambientSplit V x).1 = CL.proj V x := by
  ext i
  simp [insertRegister, ambientSplit, CL.proj_apply]

/-- The actual prefix projector on exactly the already used coordinates. -/
def prefixProjector (P : CL.CLFun F ι ℓ) (k : ℕ) (y : ι → F) :
    Matrix (CLChecks.prefixRegister P k y → F) (CLChecks.prefixRegister P k y → F) ℂ :=
  readout (fun u => (P.truncate k).eval (insertRegister (CLChecks.prefixRegister P k y) u)) y

/-- A general diagonal readout factorization under a concrete register split. -/
theorem readout_ambientSplit {Y : Type*} [Fintype Y] [DecidableEq Y]
    (V : Finset ι) (f : (ι → F) → Y) (g : (V → F) → Y) (y : Y)
    (hf : ∀ x, f x = y ↔ g (ambientSplit V x).1 = y) :
    readout f y = registerOp (ambientSplit V)
      (readout g y ⊗ₖ (1 : Matrix (↥(Vᶜ) → F) (↥(Vᶜ) → F) ℂ)) := by
  ext x x'
  simp only [registerOp_apply, Matrix.kroneckerMap_apply, readout, Matrix.diagonal_apply,
    Matrix.one_apply]
  by_cases he : x = x'
  · subst x'
    simp only [if_true, mul_one]
    exact if_congr (hf x) rfl rfl
  · have hs : ¬ ((ambientSplit V x).1 = (ambientSplit V x').1 ∧
        (ambientSplit V x).2 = (ambientSplit V x').2) := by
      intro h
      exact he ((ambientSplit V).injective (Prod.ext h.1 h.2))
    rcases not_and_or.mp hs with hs | hs <;> simp [he, hs]

/-- The adaptive ideal prefix has no action on unused coordinates. This is
an exact matrix identity for every claimed prefix, including empty fibres. -/
theorem hidingPrefixOp_factor [Algebra (ZMod 2) F]
    (P : CL.CLFun F ι ℓ) (hP : P.SupportedOn univ) (k : ℕ) (y : ι → F) :
    hidingPrefixOp P k (some y) = registerOp (ambientSplit (CLChecks.prefixRegister P k y))
      (prefixProjector P k y ⊗ₖ
        (1 : Matrix (↥((CLChecks.prefixRegister P k y)ᶜ) → F) _ ℂ)) := by
  rw [hidingPrefixOp_some]
  apply readout_ambientSplit
  intro x
  rw [insertRegister_ambientSplit]
  exact CLChecks.truncate_fibre_proj hP k y x

end Honest
end MIPRE.Introspection

end
end


