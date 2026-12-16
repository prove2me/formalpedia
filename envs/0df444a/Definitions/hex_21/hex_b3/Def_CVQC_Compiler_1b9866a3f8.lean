-- Prove2me | Definitions.hex_21.hex_b3.Def_CVQC_Compiler_1b9866a3f8
-- name    : CVQC_Compiler_1b9866a3f8
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T21:42:08.021522+00:00
-- url     : https://prove2.me/theorems/21b34542-6492-5cb3-852c-c2aa46f33d18
-- title:
--   Padded bounded-stack codecs and native prover runtime
-- statement:
--   - **Bounded Stack Padded Codec Serialization.** The padded input conversion has uniform native code for every capacity.
--   - **Bounded Stack Padded Serialization.** Uniform native serialization of the entire bounded padded simulator, from its unary cell capacity and step bound. Its code is independent of the loaded input.
--   - **Bounded Stack Uniform Prover.** The same padded round with the canonical singleton-layer serialization.
--   - **Runtime Response.** A runtime-generated message can occupy any read-only bank. Its supplied padding bits use the original prover input slot order.
--
--   The corresponding formal source files are [Lem_QSampVerif_BoundedStackPaddedCodecSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackPaddedCodecSerialization.lean), [Lem_QSampVerif_BoundedStackPaddedSerialization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackPaddedSerialization.lean), [Lem_QSampVerif_BoundedStackUniformProver](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackUniformProver.lean), [Lem_QSampVerif_NativeRuntimeResponse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRuntimeResponse.lean), [Lem_QSampVerif_NativeRuntimeTranscript](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRuntimeTranscript.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackPaddedCodecSerialization.lean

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

import Definitions.hex_11.hex_da.Def_CVQC_Compiler_9a003403a2
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_35.hex_12.Def_CVQC_Compiler_ee39de7cc3
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackPaddedCodecSerialization


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms.Complexity Turing UnaryTupleArithmetic NativeRoutedSerialization

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

private abbrev cvqcPrivate1_count (cap : ℕ) := fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap

private abbrev cvqcPrivate1_headCount := fieldHeader A.tm.Λ A.tm.σ

private def cvqcPrivate1_inputFamily : Family (fun c => 2 * c) (cvqcPrivate1_count A) 2 :=
  ⟨inputRoute A, inputTable A⟩

private theorem cvqcPrivate1_inputKind_bound (cap : ℕ) (o : Fin (cvqcPrivate1_count A cap)) :
    kindNumber A.tm.Γ A.tm.Λ A.tm.σ o < cvqcPrivate1_count A 1 := by
  rw [← fieldKind_eq_number cap o]
  apply Fin.isLt

private theorem cvqcPrivate1_inputTable_select (cap : ℕ) (o : Fin (cvqcPrivate1_count A cap)) :
    inputTable A cap o =
      inputTable A 1 ⟨kindNumber A.tm.Γ A.tm.Λ A.tm.σ o, cvqcPrivate1_inputKind_bound A cap o⟩ := by
  have hKind : (⟨kindNumber A.tm.Γ A.tm.Λ A.tm.σ o, cvqcPrivate1_inputKind_bound A cap o⟩ : Fin (cvqcPrivate1_count A 1)) =
      kindIndex (fieldKind ((fieldIndex cap).symm o)) := Fin.ext (fieldKind_eq_number cap o).symm
  rw [hKind]
  unfold inputTable kindIndex
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases (fieldIndex cap).symm o with l | (s | ⟨k, j, a⟩) <;> rfl

private theorem cvqcPrivate1_inputRoute_number (cap : ℕ) (o : Fin (cvqcPrivate1_count A cap)) (b : Fin 2) :
    (inputRoute A cap o b).map Fin.val =
      if o.val < cvqcPrivate1_headCount A then none else some (2 * positionNumber A.tm.Γ A.tm.Λ A.tm.σ o + b.val) := by
  rw [← fieldPosition_eq_number cap o]
  obtain ⟨k, rfl⟩ := (fieldIndex (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) cap).surjective o
  rw [Equiv.symm_apply_apply]
  rcases k with l | (s | ⟨k, j, a⟩)
  · rw [fieldIndex_label]
    have hl := (Fintype.equivFin A.tm.Λ l).isLt
    have h : (Fintype.equivFin A.tm.Λ l).val < cvqcPrivate1_headCount A := by unfold cvqcPrivate1_headCount fieldHeader; omega
    rw [if_pos h, inputRoute, Equiv.symm_apply_apply]
    rfl
  · rw [fieldIndex_state]
    have hs := (Fintype.equivFin A.tm.σ s).isLt
    have h : Fintype.card A.tm.Λ + (Fintype.equivFin A.tm.σ s).val < cvqcPrivate1_headCount A :=
      by unfold cvqcPrivate1_headCount fieldHeader; omega
    rw [if_pos h, inputRoute, Equiv.symm_apply_apply]
    rfl
  · rw [fieldIndex_cell]
    have h : ¬Fintype.card A.tm.Λ + (Fintype.card A.tm.σ +
        ((Fintype.equivFin (Σ k : A.tm.K, A.tm.Γ k) ⟨k, a⟩).val +
          Fintype.card (Σ k : A.tm.K, A.tm.Γ k) * j.val)) < cvqcPrivate1_headCount A := by unfold cvqcPrivate1_headCount fieldHeader; omega
    rw [if_neg h, inputRoute, Equiv.symm_apply_apply]
    rfl

/-- The padded input conversion has uniform native code for every capacity. -/
theorem inputCodec_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = encCirc (singletonLayers (inputCodec A cap)) := by
  let hSize : HasProgram (fun a : Fin 2 → ℕ => 2 * a 0) := mul (constant 2) (argument 0)
  let hCount : HasProgram (fun a : Fin 2 → ℕ => cvqcPrivate1_count A (a 0)) := fieldCount_hasProgram (argument 0)
  let hCount₁ : HasProgram (fun a : Fin 1 → ℕ => cvqcPrivate1_count A (a 0)) := fieldCount_hasProgram (argument 0)
  let code (_ j : ℕ) := kindNumber A.tm.Γ A.tm.Λ A.tm.σ j
  let source (_ j : ℕ) :=
    if j / 2 < cvqcPrivate1_headCount A then 0 else 2 * positionNumber A.tm.Γ A.tm.Λ A.tm.σ (j / 2) + j % 2
  let enabled (_ j : ℕ) := if j / 2 < cvqcPrivate1_headCount A then 0 else 1
  have hSlot := argument (k := 2) 1
  have hi := UnaryFixedDivision.div hSlot 2
  have hj := UnaryFixedDivision.mod hSlot 2
  have hSrc : HasProgram (fun a : Fin 2 → ℕ => source (a 0) (a 1)) :=
    ifLt hi (constant (cvqcPrivate1_headCount A)) (constant 0)
      (add (mul (constant 2) (positionNumber_hasProgram (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) hi)) hj)
  have hEn : HasProgram (fun a : Fin 2 → ℕ => enabled (a 0) (a 1)) :=
    ifLt hi (constant (cvqcPrivate1_headCount A)) (constant 0) (constant 1)
  have hs (cap : ℕ) (j : Fin (cvqcPrivate1_count A cap * 2)) :
      source cap j.val = (((cvqcPrivate1_inputFamily A).layout cap).gather.route j |>.map Fin.val).getD 0 := by
    let k : Fin (cvqcPrivate1_count A cap) × Fin 2 := finProdFinEquiv.symm j
    change source cap j.val = ((inputRoute A cap k.1 k.2).map Fin.val).getD 0
    rw [cvqcPrivate1_inputRoute_number]
    have h : k.1.val = j.val / 2 := rfl
    have h' : k.2.val = j.val % 2 := rfl
    rw [h, h']
    by_cases hj : j.val / 2 < cvqcPrivate1_headCount A <;> simp [source, hj]
  have he (cap : ℕ) (j : Fin (cvqcPrivate1_count A cap * 2)) :
      enabled cap j.val = if (((cvqcPrivate1_inputFamily A).layout cap).gather.route j).isSome then 1 else 0 := by
    let k : Fin (cvqcPrivate1_count A cap) × Fin 2 := finProdFinEquiv.symm j
    change enabled cap j.val = if (inputRoute A cap k.1 k.2).isSome then 1 else 0
    have hm : (inputRoute A cap k.1 k.2).isSome = ((inputRoute A cap k.1 k.2).map Fin.val).isSome :=
      Option.isSome_map.symm
    rw [hm, cvqcPrivate1_inputRoute_number]
    have h : k.1.val = j.val / 2 := rfl
    have h' : k.2.val = j.val % 2 := rfl
    rw [h, h']
    by_cases hj : j.val / 2 < cvqcPrivate1_headCount A <;> simp [enabled, hj]
  exact (cvqcPrivate1_inputFamily A).circuit_polytime hSize hCount hCount₁ (inputTable A 1) code
    (kindNumber_hasProgram hSlot) (cvqcPrivate1_inputKind_bound A) (cvqcPrivate1_inputTable_select A) source enabled hSrc hEn hs he

private def cvqcPrivate1_outputFamily : Family (cvqcPrivate1_count A) (fun c => 2 * c) 2 :=
  ⟨outputRoute A, outputTable⟩

private def cvqcPrivate1_outputSymbol (b : Bool) : ℕ :=
  (kindIndex (.inr (.inr ⟨A.tm.k₁, A.outputAlphabet.symm b⟩)) :
    Fin (cvqcPrivate1_count A 1)).val

private theorem cvqcPrivate1_outputRoute_number (cap : ℕ) (o : Fin (2 * cap)) (b : Fin 2) :
    (outputRoute A cap o b).map Fin.val =
      some ((if b.val < 1 then cvqcPrivate1_outputSymbol A false else cvqcPrivate1_outputSymbol A true) +
        cellStride A.tm.Γ * (o.val / 2)) := by
  have hBool : (decide (b = 1)) = if b.val < 1 then false else true := by
    fin_cases b <;> rfl
  let letter := A.outputAlphabet.symm (decide (b = 1))
  have hn : cvqcPrivate1_outputSymbol A (decide (b = 1)) =
      Fintype.card A.tm.Λ + (Fintype.card A.tm.σ +
        (Fintype.equivFin (Σ k : A.tm.K, A.tm.Γ k) ⟨A.tm.k₁, letter⟩).val) := by
    change (fieldIndex 1 (.inr (.inr ⟨A.tm.k₁, 0, letter⟩))).val = _
    rw [fieldIndex_cell]
    simp
  have hn' : cvqcPrivate1_outputSymbol A (decide (b = 1)) =
      if b.val < 1 then cvqcPrivate1_outputSymbol A false else cvqcPrivate1_outputSymbol A true := by
    rw [hBool]
    split <;> rfl
  rw [← hn', hn]
  unfold outputRoute
  simp only [Option.map_some, fieldIndex_cell, Nat.add_assoc]
  rfl

/-- The padded output conversion has uniform native code for every capacity. -/
theorem outputCodec_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = encCirc (singletonLayers (outputCodec A cap)) := by
  let hSize : HasProgram (fun a : Fin 2 → ℕ => 2 * a 0) := mul (constant 2) (argument 0)
  let hSize₁ : HasProgram (fun a : Fin 1 → ℕ => 2 * a 0) := mul (constant 2) (argument 0)
  let hCount : HasProgram (fun a : Fin 2 → ℕ => cvqcPrivate1_count A (a 0)) := fieldCount_hasProgram (argument 0)
  let code (_ j : ℕ) := j % 2
  let source (_ j : ℕ) :=
    (if j % 2 < 1 then cvqcPrivate1_outputSymbol A false else cvqcPrivate1_outputSymbol A true) + cellStride A.tm.Γ * ((j / 2) / 2)
  have hSlot := argument (k := 2) 1
  have hi := UnaryFixedDivision.div hSlot 2
  have hj := UnaryFixedDivision.mod hSlot 2
  have hSrc : HasProgram (fun a : Fin 2 → ℕ => source (a 0) (a 1)) :=
    add (ifLt hj (constant 1) (constant (cvqcPrivate1_outputSymbol A false)) (constant (cvqcPrivate1_outputSymbol A true)))
      (mul (constant (cellStride A.tm.Γ)) (UnaryFixedDivision.div hi 2))
  have hCode (cap : ℕ) (j : Fin (2 * cap)) : code cap j.val < 2 := Nat.mod_lt _ (by decide)
  have hTable (cap : ℕ) (j : Fin (2 * cap)) :
      outputTable cap j = outputTable 1 ⟨code cap j.val, hCode cap j⟩ := by
    unfold outputTable
    dsimp only [code]
    rw [Nat.mod_mod]
  have hs (cap : ℕ) (j : Fin ((2 * cap) * 2)) :
      source cap j.val = (((cvqcPrivate1_outputFamily A).layout cap).gather.route j |>.map Fin.val).getD 0 := by
    let k : Fin (2 * cap) × Fin 2 := finProdFinEquiv.symm j
    change source cap j.val = ((outputRoute A cap k.1 k.2).map Fin.val).getD 0
    rw [cvqcPrivate1_outputRoute_number]
    rfl
  exact (cvqcPrivate1_outputFamily A).circuit_polytime hCount hSize hSize₁ (outputTable 1) code hj hCode hTable
    source (fun _ _ => 1) hSrc (constant 1) hs (fun _ _ => rfl)

end

end QSampVerif.BoundedStackExecution.Padded

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackPaddedSerialization


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms.Complexity Turing E261Clock NativeRoundSerializer UnaryTupleArithmetic

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

theorem inputWidth_hasProgram {k : ℕ} {cap : (Fin k → ℕ) → ℕ} (hc : HasProgram cap) :
    HasProgram (fun a => inputCodecWidth A (cap a)) := by
  let C := fun a => fieldCount A.tm.Γ A.tm.Λ A.tm.σ (cap a)
  have hC : HasProgram C := fieldCount_hasProgram hc
  exact add (mul (constant 2) hc)
    (add (add (add hC (mul hC (constant 2))) (constant 2)) (constant 5))

theorem historyWidth_hasProgram {k : ℕ} {cap t : (Fin k → ℕ) → ℕ}
    (hc : HasProgram cap) (ht : HasProgram t) :
    HasProgram (fun a => historyWidth A.tm.m (cap a) (t a)) :=
  mul (add ht (constant 1)) (nativeStepWidth_hasProgram A.tm.m hc)

private abbrev cvqcPrivate2_count (cap : ℕ) := fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap

private def cvqcPrivate2_copyLayout (start : Bool) (cap t : ℕ) :
    NativeWireGather.Layout (width A cap t) (cvqcPrivate2_count A cap) (cvqcPrivate2_count A cap) :=
  if start then startCopy A cap t else finishCopy A cap t

private theorem cvqcPrivate2_copyCircuit_polytime (start : Bool) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (NativeWireGather.circuit (cvqcPrivate2_copyLayout A start cap t))) := by
  let D := ℕ × ℕ
  let args (d : D) : Fin 2 → ℕ := ![d.1, d.2]
  let L (d : D) := cvqcPrivate2_copyLayout A start d.1 d.2
  let e (d : D) (i : Fin (cvqcPrivate2_count A d.1)) :=
    NativeWireGather.pairEmbedding ((L d).input i) ((L d).output i) ((L d).disjoint i i)
  let inW (a : Fin 3 → ℕ) := inputCodecWidth A (a 0)
  let runW (a : Fin 3 → ℕ) := historyWidth A.tm.m (a 0) (a 1)
  let stepW (a : Fin 3 → ℕ) := nativeStepWidth A.tm.m (a 0)
  let src (a : Fin 3 → ℕ) := if start then 2 * a 0 + a 2 else inW a + (a 2 + stepW a * a 1)
  let dst (a : Fin 3 → ℕ) := if start then inW a + a 2 else inW a + runW a + a 2
  let value (j : Fin 2) (a : Fin 3 → ℕ) := if j = 0 then src a else dst a
  have hI : HasProgram inW := inputWidth_hasProgram A (argument 0)
  have hR : HasProgram runW := historyWidth_hasProgram A (argument 0) (argument 1)
  have hS : HasProgram stepW := nativeStepWidth_hasProgram A.tm.m (argument 0)
  have hValue : ∀ j, HasProgram (value j) := by
    intro j
    by_cases hj : j = 0
    · cases start
      · simp only [value, if_pos hj, src, Bool.false_eq_true, if_false]
        exact add hI (add (argument 2) (mul hS (argument 1)))
      · simp only [value, if_pos hj, src, if_true]
        exact add (mul (constant 2) (argument 0)) (argument 2)
    · cases start
      · simp only [value, if_neg hj, dst, Bool.false_eq_true, if_false]
        exact add (add hI hR) (argument 2)
      · simp only [value, if_neg hj, dst, if_true]
        exact add hI (argument 2)
  have hPlacement (d : D) (i : Fin (cvqcPrivate2_count A d.1)) (j : Fin 2) :
      value j (Fin.snoc (args d) i.val) = (e d i j).val := by
    have h0 : Fin.snoc (α := fun _ : Fin 3 => ℕ) (args d) i.val 0 = d.1 := rfl
    have h1 : Fin.snoc (α := fun _ : Fin 3 => ℕ) (args d) i.val 1 = d.2 := rfl
    have h2 : Fin.snoc (α := fun _ : Fin 3 => ℕ) (args d) i.val 2 = i.val := rfl
    by_cases h : j = 0
    · subst j
      cases start
      · simp only [value, if_pos rfl, src, Bool.false_eq_true, if_false, h0, h1, h2, inW, stepW]
        rfl
      · simp only [value, if_pos rfl, src, if_true, h0, h2]
        rfl
    · simp only [value, if_neg h]
      change _ = (if j = 0 then (L d).input i else (L d).output i).val
      rw [if_neg h]
      cases start
      · simp only [dst, Bool.false_eq_true, if_false, h0, h1, h2, inW, runW]
        rfl
      · simp only [dst, if_true, h0, h2, inW]
        change inputCodecWidth A d.1 + i.val =
          inputCodecWidth A d.1 + (i.val + nativeStepWidth A.tm.m d.1 * 0)
        rw [Nat.mul_zero, Nat.add_zero]
  let n (a : Fin 2 → ℕ) := cvqcPrivate2_count A (a 0)
  have hn : HasProgram n := fieldCount_hasProgram (argument 0)
  obtain ⟨f, hf, hs⟩ := NativeCopySerialization.circuit_polytime args hn e value hValue hPlacement
  refine ⟨f, hf, fun cap t => ?_⟩
  have h := hs (cap, t)
  have hRoute : ∀ j, (L (cap, t)).route j = some j := by
    intro j
    cases start <;> rfl
  have he := NativeCopySerialization.circuit_eq_gather (L (cap, t)) hRoute
  exact h.trans (congrArg (fun p => encCirc (singletonLayers p)) he)

private theorem cvqcPrivate2_flatten_singletons {n : ℕ} (p : Layered n) :
    (singletonLayers p).flatten = p.flatten := by
  simpa only [singletonLayers, List.flatMap] using List.flatMap_singleton' p.flatten

private theorem cvqcPrivate2_flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (p : Layered n) :
    (Steane.embedCircuit e p).flatten = p.flatten.map (Steane.embedInstr e) := by
  rw [Steane.embedCircuit, List.map_flatten]

private theorem cvqcPrivate2_prefixParameter_polytime {target : ℕ → Str}
    (hf : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap, f (unary cap) = target cap) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap (_t : ℕ), f (input ![cap, _t]) = target cap := by
  obtain ⟨f, hp, hf⟩ := hf
  obtain ⟨first, hFirst, hF⟩ := argument (k := 2) 0
  refine ⟨f ∘ first, hp.comp hFirst, fun cap t => ?_⟩
  change f (first (input ![cap, t])) = _
  rw [hF]
  exact hf cap

private theorem cvqcPrivate2_embed_polytime {localW ambientW : ℕ → ℕ → ℕ}
    (p : ∀ cap t, Layered (localW cap t)) (e : ∀ cap t, Fin (localW cap t) ↪ Fin (ambientW cap t))
    (base : ℕ → ℕ → ℕ) (hb : HasProgram (fun a : Fin 2 → ℕ => base (a 0) (a 1)))
    (hFits : ∀ cap t, base cap t + localW cap t ≤ ambientW cap t)
    (he : ∀ cap t j, (e cap t j).val = base cap t + j.val)
    (hf : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (p cap t))) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (Steane.embedCircuit (e cap t) (p cap t))) := by
  obtain ⟨f, hF, hs⟩ := hf
  obtain ⟨b, hB, hBase⟩ := hb
  obtain ⟨move, hMove, hm⟩ := offsetCircuit_polytime
  refine ⟨move ∘ (fun w => tup [b w, f w]), hMove.comp (hB.tup2 hF), fun cap t => ?_⟩
  change move (tup [b (input ![cap, t]), f (input ![cap, t])]) = _
  rw [hBase, hs]
  change move (tup [unary (base cap t), encCirc (singletonLayers (p cap t))]) = _
  rw [hm _ _ (base cap t) (hFits cap t)]
  have hw : wireOffset (base cap t) (hFits cap t) = e cap t := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    exact (he cap t j).symm
  rw [hw]
  apply congrArg encCirc
  change ((Steane.embedCircuit (e cap t) (singletonLayers (p cap t))).flatten.map (fun g => [g])) =
    ((Steane.embedCircuit (e cap t) (p cap t)).flatten.map (fun g => [g]))
  rw [cvqcPrivate2_flatten_embed, cvqcPrivate2_flatten_singletons, ← cvqcPrivate2_flatten_embed]

private def cvqcPrivate2_placedParts (cap t : ℕ) : List (Layered (width A cap t)) :=
  [singletonLayers (Steane.embedCircuit (frontend A cap t) (inputCodec A cap)),
   singletonLayers (NativeWireGather.circuit (startCopy A cap t)),
   singletonLayers (Steane.embedCircuit (worker A cap t) (historyCircuit A.tm.m cap t)),
   singletonLayers (NativeWireGather.circuit (finishCopy A cap t)),
   singletonLayers (Steane.embedCircuit (backend A cap t) (outputCodec A cap))]

/-- Uniform native serialization of the entire bounded padded simulator, from
its unary cell capacity and step bound. Its code is independent of the loaded input. -/
theorem circuit_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = encCirc (singletonLayers (circuit A cap t)) := by
  obtain ⟨front, hFront, hFrontSpec⟩ := cvqcPrivate2_embed_polytime (fun c _ => inputCodec A c) (frontend A)
    (fun _ _ => 0) (constant 0) (fun _ _ => by omega) (fun _ _ j => by
        change j.val = 0 + j.val
        simp) (cvqcPrivate2_prefixParameter_polytime (inputCodec_polytime A))
  obtain ⟨beginCopy, hBegin, hBeginSpec⟩ := cvqcPrivate2_copyCircuit_polytime A true
  obtain ⟨middle, hMiddle, hMiddleSpec⟩ := cvqcPrivate2_embed_polytime (historyCircuit A.tm.m) (worker A)
    (fun c _ => inputCodecWidth A c) (inputWidth_hasProgram A (argument 0))
    (fun _ _ => by omega) (fun _ _ _ => rfl) (historyCircuit_polytime A.tm.m)
  obtain ⟨endCopy, hEnd, hEndSpec⟩ := cvqcPrivate2_copyCircuit_polytime A false
  obtain ⟨back, hBack, hBackSpec⟩ := cvqcPrivate2_embed_polytime (fun c _ => outputCodec A c) (backend A)
    (fun c t => inputCodecWidth A c + historyWidth A.tm.m c t)
    (add (inputWidth_hasProgram A (argument 0)) (historyWidth_hasProgram A (argument 0) (argument 1)))
    (fun _ _ => le_rfl) (fun _ _ _ => rfl) (cvqcPrivate2_prefixParameter_polytime (outputCodec_polytime A))
  let fs := [front, beginCopy, middle, endCopy, back]
  have hTuple : PolyTimeComputable (fun w => tup (fs.map fun f => f w)) := by
    apply tuple_polytime
    intro f hf
    simp [fs] at hf
    rcases hf with rfl | rfl | rfl | rfl | rfl
    · exact hFront
    · exact hBegin
    · exact hMiddle
    · exact hEnd
    · exact hBack
  obtain ⟨join, hJoin, hj⟩ := joinCircuitCodes_polytime
  refine ⟨join ∘ (fun w => tup (fs.map fun f => f w)), hJoin.comp hTuple, fun cap t => ?_⟩
  have hFrame : tup (fs.map fun f => f (input ![cap, t])) = tup ((cvqcPrivate2_placedParts A cap t).map encCirc) := by
    simp [fs, cvqcPrivate2_placedParts, hFrontSpec, hBeginSpec, hMiddleSpec, hEndSpec, hBackSpec, cvqcPrivate2_copyLayout]
  change join (tup (fs.map fun f => f (input ![cap, t]))) = _
  rw [hFrame, hj]
  have hFlat : (cvqcPrivate2_placedParts A cap t).flatten.flatten = (circuit A cap t).flatten := by
    simp only [cvqcPrivate2_placedParts, List.flatten_cons, List.flatten_nil, List.append_nil, List.flatten_append,
      cvqcPrivate2_flatten_singletons, circuit, List.append_assoc]
  simp only [singletonLayers, hFlat]

end

end QSampVerif.BoundedStackExecution.Padded

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackUniformProver


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution.Padded

open QAlgorithms QAlgorithms.Complexity Turing E261Clock NativeRoundSerializer UnaryTupleArithmetic

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool)
variable [∀ k, Fintype (A.tm.Γ k)]

/-- The same padded round with the canonical singleton-layer serialization. -/
def uniformStep (cap t : ℕ) : RoundStep (width A cap t) :=
  { roundStep A cap t with circ := singletonLayers (circuit A cap t) }

def uniformProver (cap t : ℕ) : Prover :=
  ⟨width A cap t, [uniformStep A cap t]⟩

theorem uniformProver_valid (cap t : ℕ) : (uniformProver A cap t).Valid := by
  intro s hs
  have he : s = uniformStep A cap t := List.mem_singleton.mp hs
  subst s
  obtain ⟨hi, ho, _⟩ := roundStep_valid A cap t
  exact ⟨hi, ho, singletonLayers_layerOk _⟩

private theorem cvqcPrivate3_codecOutputWidth {k : ℕ} {cap : (Fin k → ℕ) → ℕ} (hCap : HasProgram cap) :
    HasProgram (fun a => outputCodecWidth A (cap a)) := by
  have hn := fieldCount_hasProgram (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) hCap
  have hm := mul (constant 2) hCap
  exact add hn (add (add (add hm (mul hm (constant 2))) (constant 2)) (constant 5))

private theorem cvqcPrivate3_bank_polytime {base len ambient : ℕ → ℕ → ℕ}
    (e : ∀ cap t, Fin (len cap t) ↪ Fin (ambient cap t))
    (hBase : HasProgram (fun a : Fin 2 → ℕ => base (a 0) (a 1)))
    (hLen : HasProgram (fun a : Fin 2 → ℕ => len (a 0) (a 1)))
    (hFits : ∀ cap t, base cap t + len cap t ≤ ambient cap t)
    (he : ∀ cap t j, (e cap t j).val = base cap t + j.val) :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = wireList (List.ofFn (e cap t)) := by
  obtain ⟨emit, hEmit, hs⟩ := bankWireList_polytime
  obtain ⟨baseField, hb, hB⟩ := hBase
  obtain ⟨lenField, hl, hL⟩ := hLen
  refine ⟨emit ∘ (fun w => tup [baseField w, lenField w]), hEmit.comp (hb.tup2 hl), fun cap t => ?_⟩
  change emit (tup [baseField (input ![cap, t]), lenField (input ![cap, t])]) = _
  rw [hB, hL]
  change emit (tup [unary (base cap t), unary (len cap t)]) = _
  have hw : wireOffset (base cap t) (hFits cap t) = e cap t := by
    apply Function.Embedding.ext
    intro j
    apply Fin.ext
    exact (he cap t j).symm
  rw [hs _ _ _ (hFits cap t), hw, List.ofFn_eq_map]

/-- Serialize the complete valid one-round prover, including its width and
ordered input and report wires, from the unary simulator bounds. -/
theorem uniformProver_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ cap t,
      f (input ![cap, t]) = (uniformProver A cap t).encode := by
  have hCap := argument (k := 2) 0
  have hTime := argument (k := 2) 1
  have hInput := inputWidth_hasProgram A hCap
  have hHistory := historyWidth_hasProgram A hCap hTime
  have hOutput := cvqcPrivate3_codecOutputWidth A hCap
  have hLength : HasProgram (fun a : Fin 2 → ℕ => 2 * a 0) := mul (constant 2) hCap
  have hn := fieldCount_hasProgram (Γ := A.tm.Γ) (Λ := A.tm.Λ) (σ := A.tm.σ) hCap
  obtain ⟨widthField, hWidth, hWidthSpec⟩ := add (add hInput hHistory) hOutput
  obtain ⟨ins, hIns, hi⟩ := cvqcPrivate3_bank_polytime (inputWire A)
    (base := fun _ _ => 0) (constant 0) hLength (fun cap t => by
      change 0 + 2 * cap ≤ inputCodecWidth A cap + historyWidth A.tm.m cap t + outputCodecWidth A cap
      unfold inputCodecWidth
      omega) (fun _ _ j => by change j.val = 0 + j.val; simp)
  obtain ⟨outs, hOuts, ho⟩ := cvqcPrivate3_bank_polytime (outputWire A)
    (base := fun c t => inputCodecWidth A c + historyWidth A.tm.m c t + fieldCount A.tm.Γ A.tm.Λ A.tm.σ c)
    (add (add hInput hHistory) hn) hLength (fun cap t => by
      change inputCodecWidth A cap + historyWidth A.tm.m cap t + fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap + 2 * cap ≤
        inputCodecWidth A cap + historyWidth A.tm.m cap t + outputCodecWidth A cap
      change _ ≤ inputCodecWidth A cap + historyWidth A.tm.m cap t +
        (fieldCount A.tm.Γ A.tm.Λ A.tm.σ cap + (2 * cap + (2 * cap) * 2 + 2 + 5))
      omega) (fun c t j => by
        change inputCodecWidth A c + historyWidth A.tm.m c t + (fieldCount A.tm.Γ A.tm.Λ A.tm.σ c + j.val) =
          inputCodecWidth A c + historyWidth A.tm.m c t + fieldCount A.tm.Γ A.tm.Λ A.tm.σ c + j.val
        omega)
  obtain ⟨code, hCode, hc⟩ := circuit_polytime A
  let parts := [ins, code, outs]
  have hp : PolyTimeComputable (fun w => tup (parts.map fun f => f w)) := by
    apply tuple_polytime
    intro f hf
    simp [parts] at hf
    rcases hf with rfl | rfl | rfl
    · exact hIns
    · exact hCode
    · exact hOuts
  let wrap := fun w => tup [w]
  have hWrap : PolyTimeComputable wrap := by
    have eq : wrap = selfDelim := by funext w; simp [wrap, tup]
    exact eq.symm ▸ StringTransducers.selfDelim_polytime
  refine ⟨fun w => tup [widthField w, wrap (tup (parts.map fun f => f w))],
    hWidth.tup2 (hWrap.comp hp), fun cap t => ?_⟩
  simp [parts, wrap, uniformProver, uniformStep, roundStep, Prover.encode, hWidthSpec, hi, ho, hc, width]

/-- Bounds computable from the common input give an actual QPT one-round
prover family under the paper's published uniformity definition. -/
theorem uniformProver_qpt (cap t : ℕ → TargetCircuit → ℕ)
    (hBounds : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input ![cap lam C, t lam C]) :
    IsQPTProver (fun lam C => uniformProver A (cap lam C) (t lam C)) := by
  obtain ⟨bounds, hBounds, hb⟩ := hBounds
  obtain ⟨encode, hEncode, he⟩ := uniformProver_polytime A
  refine ⟨fun lam C => uniformProver_valid A (cap lam C) (t lam C),
    encode ∘ bounds, hEncode.comp hBounds, fun lam C => ?_⟩
  simp [hb, he]

private theorem cvqcPrivate3_power_hasProgram {k : ℕ} {v : (Fin k → ℕ) → ℕ} (hv : HasProgram v) (d : ℕ) :
    HasProgram (fun a => v a ^ d) := by
  induction d with
  | zero => exact constant 1
  | succ d ih =>
    simpa only [pow_succ] using mul ih hv

theorem polynomial_hasProgram {k : ℕ} {v : (Fin k → ℕ) → ℕ} (hv : HasProgram v)
    (p : Polynomial ℕ) : HasProgram (fun a => p.eval (v a)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [Polynomial.eval_add] using add hp hq
  | monomial d c =>
    simpa only [Polynomial.eval_monomial] using mul (constant c) (cvqcPrivate3_power_hasProgram hv d)

/-- An actual uniformly generated one-round prover realizes any fixed
polynomial-time string computation on padded messages up to its prescribed
polynomial-time common-input bound. -/
theorem exists_qpt_classicalProver {f : Str → Str} (hf : PolyTimeComputable f)
    (N : ℕ → TargetCircuit → ℕ)
    (hN : ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ lam C, g (commonInput lam C) = unary (N lam C)) :
    ∃ capacity : Polynomial ℕ, ∃ F : ℕ → TargetCircuit → Prover, IsQPTProver F ∧
      ∀ lam C (w : Str), w.length ≤ N lam C →
      ∃ step : RoundStep (F lam C).n, (F lam C).steps = [step] ∧
        ∃ y, runLayered step.circ (loadX step.inW (padEnc w) (zeroState (F lam C).n)) = basisAmplitudes y ∧
          step.outW.map y = List.ofFn (paddedBank (capacity.eval (N lam C)) (f w)) := by
  obtain ⟨M⟩ := hf
  let B := FiniteStackAlphabet.normalize M
  let _ (k : B.tm.K) : Fintype (B.tm.Γ k) := FiniteStackAlphabet.normalizeAlphabet M k
  let capacity := Polynomial.X + B.time * Polynomial.C (pushMax B.tm.m)
  let A := B.toTM2ComputableAux
  let cellCap := fun lam C => capacity.eval (N lam C)
  let timeCap := fun lam C => B.time.eval (N lam C)
  let F := fun lam C => uniformProver A (cellCap lam C) (timeCap lam C)
  have hBounds : ∃ f : Str → Str, PolyTimeComputable f ∧ ∀ lam C,
      f (commonInput lam C) = input ![cellCap lam C, timeCap lam C] := by
    obtain ⟨g, hg, hgs⟩ := hN
    obtain ⟨c, hc, hcs⟩ := polynomial_hasProgram (argument (k := 1) 0) capacity
    obtain ⟨t, ht, hts⟩ := polynomial_hasProgram (argument (k := 1) 0) B.time
    let packed := selfDelim ∘ g
    have hp : PolyTimeComputable packed := StringTransducers.selfDelim_polytime.comp hg
    refine ⟨fun w => tup [c (packed w), t (packed w)], (hc.comp hp).tup2 (ht.comp hp), fun lam C => ?_⟩
    have hInput : packed (commonInput lam C) = input ![N lam C] := by
      simp [packed, hgs, input, tup, List.ofFn_succ]
    change tup [c (packed (commonInput lam C)), t (packed (commonInput lam C))] = _
    rw [hInput, hcs, hts]
    rfl
  refine ⟨capacity, F, uniformProver_qpt A cellCap timeCap hBounds, fun lam C w hw => ?_⟩
  refine ⟨uniformStep A (cellCap lam C) (timeCap lam C), rfl, ?_⟩
  have hMono (p : Polynomial ℕ) : Monotone p.eval := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq =>
      intro a b h
      simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
    | monomial d c =>
      intro a b h
      simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h d)
  have ht : B.time.eval w.length ≤ timeCap lam C := hMono B.time hw
  have hc : w.length + timeCap lam C * pushMax B.tm.m ≤ cellCap lam C := by
    simpa only [cellCap, timeCap, capacity, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_mul, Polynomial.eval_C]
      using Nat.add_le_add_right hw (timeCap lam C * pushMax B.tm.m)
  obtain ⟨y, hy, hOut⟩ := roundStep_correct B w (cellCap lam C) (timeCap lam C) ht hc
  refine ⟨y, ?_, hOut⟩
  change runLayered (singletonLayers (circuit A (cellCap lam C) (timeCap lam C)))
    (loadX (roundStep A (cellCap lam C) (timeCap lam C)).inW (padEnc w)
      (zeroState (width A (cellCap lam C) (timeCap lam C)))) = basisAmplitudes y
  rw [singletonLayers_run]
  exact hy

end

end QSampVerif.BoundedStackExecution.Padded

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRuntimeResponse


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open NativePacket (coreWire packetWire withPacket withPacket_embed)

/-- A runtime-generated message can occupy any read-only bank. Its supplied
padding bits use the original prover input slot order. -/
structure MessageBank (slots tape : ℕ) where
  input : Fin slots ↪ Fin tape
  scratch : Fin (slots + 4) ↪ Fin tape
  apart : ∀ i j, input i ≠ scratch j

private theorem cvqcPrivate4_run_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append

private theorem cvqcPrivate4_numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]

private def cvqcPrivate4_responseLayout {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    NativeGroupedOr.Layout (n + tape) n s.inW.length :=
  NativeGroupedOr.packetLayout bank.input bank.scratch bank.apart

/-- Load the classically computed message from physical wires and apply the
unchanged prover step. Initialize the loader workspace before the first use. -/
def runtimeResponse {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    Layered (n + tape) :=
  NativeGroupedOr.circuit s.inW (cvqcPrivate4_responseLayout s bank) ++
    Steane.embedCircuit (coreWire n tape) (singletonLayers s.circ)

theorem runtimeResponse_run {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape)
    (msg : Str) (a : Qubits tape) (ψ : QState n)
    (hInput : ∀ i, a (bank.input i) = (padEnc msg).getD i.val false)
    (hScratch : ∀ j, a (bank.scratch j) = false) :
    runLayered (runtimeResponse s bank) (withPacket ψ a) =
      withPacket (runLayered s.circ (loadX s.inW (padEnc msg) ψ)) a := by
  rw [runtimeResponse, cvqcPrivate4_run_append, cvqcPrivate4_responseLayout,
    NativeGroupedOr.withPacket_run _ _ _ _ _ _ _ hInput hScratch,
    withPacket_embed, singletonLayers_run]

theorem runtimeResponse_valid {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    ∀ l ∈ runtimeResponse s bank, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with h | h
  · exact NativeGroupedOr.circuit_valid s.inW (cvqcPrivate4_responseLayout s bank) _ h
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (singletonLayers_layerOk s.circ) _ h

theorem runtimeResponse_numInstr_le {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    numInstr (runtimeResponse s bank) ≤
      s.inW.length * (3 + 35 * (126 * (s.inW.length + 1) + 92)) + numInstr s.circ := by
  simp only [runtimeResponse, cvqcPrivate4_numInstr_append, NativeRoutedLookup.embedCircuit_numInstr,
    singletonLayers_numInstr]
  exact Nat.add_le_add_right (NativeGroupedOr.circuit_numInstr_le s.inW (cvqcPrivate4_responseLayout s bank)) _

/-- Keep the runtime tape and the prover data while recording exactly the
original raw reply into fresh wires. -/
def runtimeRecord {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    Layered (n + tape + s.outW.length) :=
  Steane.embedCircuit (coreWire (n + tape) s.outW.length) (runtimeResponse s bank) ++
    copyReport (coreWire n tape) s.outW

/-- Every report fiber and every preserved tape coordinate agree with the
literal projected branch of the actual quantum prover response. -/
theorem runtimeRecord_fiber {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape)
    (msg : Str) (a : Qubits tape) (ψ : QState n)
    (hInput : ∀ i, a (bank.input i) = (padEnc msg).getD i.val false)
    (hScratch : ∀ j, a (bank.scratch j) = false) (x : Qubits (n + tape + s.outW.length)) :
    let report := x ∘ packetWire (n + tape) s.outW.length
    let core := x ∘ coreWire (n + tape) s.outW.length
    runLayered (runtimeRecord s bank) (withPacket (withPacket ψ a) (fun _ => false)) x =
      withPacket (response (some s) msg ψ report) a core := by
  dsimp only
  rw [runtimeRecord, cvqcPrivate4_run_append, withPacket_embed, runtimeResponse_run s bank msg a ψ hInput hScratch,
    copyReport_withPacket]
  let core := x ∘ coreWire (n + tape) s.outW.length
  let report := x ∘ packetWire (n + tape) s.outW.length
  let φ := runLayered s.circ (loadX s.inW (padEnc msg) ψ)
  by_cases hReport : ∀ j : Fin s.outW.length, core (coreWire n tape (s.outW.get j)) = report j
  · have h' : ∀ j : Fin s.outW.length, (core ∘ coreWire n tape) (s.outW.get j) = report j := hReport
    change (if ∀ j : Fin s.outW.length, core (coreWire n tape (s.outW.get j)) = report j
      then withPacket φ a core else 0) = withPacket (project s.outW report φ) a core
    simp only [NativePacket.withPacket, project, if_pos hReport, if_pos h']
  · have h' : ¬ ∀ j : Fin s.outW.length, (core ∘ coreWire n tape) (s.outW.get j) = report j := hReport
    change (if ∀ j : Fin s.outW.length, core (coreWire n tape (s.outW.get j)) = report j
      then withPacket φ a core else 0) = withPacket (project s.outW report φ) a core
    simp only [NativePacket.withPacket, project, if_neg hReport, if_neg h', ite_self]

theorem runtimeRecord_numInstr_le {n tape : ℕ} (s : RoundStep n) (bank : MessageBank s.inW.length tape) :
    numInstr (runtimeRecord s bank) ≤
      s.inW.length * (3 + 35 * (126 * (s.inW.length + 1) + 92)) + numInstr s.circ + s.outW.length := by
  simp only [runtimeRecord, cvqcPrivate4_numInstr_append, NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add (runtimeResponse_numInstr_le s bank) (copyReport_numInstr_le _ _)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRuntimeTranscript


set_option autoImplicit false

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open NativePacket (coreWire packetWire withPacket)

private def cvqcPrivate5_tapeStep {n tape : ℕ} (s : RoundStep n) (b : MessageBank s.inW.length tape) :
    RoundStep (n + tape) where
  inW := []
  circ := runtimeResponse s b
  outW := s.outW.map (coreWire n tape)

/-- Reuse the original prover steps with messages read from an immutable
runtime buffer. The buffer may have been prepared coherently before execution. -/
abbrev runtimeProver (P : Prover) (tape : ℕ)
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape) : Prover where
  n := P.n + tape
  steps := List.ofFn fun i => cvqcPrivate5_tapeStep (P.steps[i.val]) (bank i)

/-- Every loaded slot in the runtime buffer is the original padded message
bit, and every reused loading workspace is clean. -/
def RuntimeReady (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (cutoff : ℕ) : Prop :=
  ∀ i, i.val < cutoff → (∀ j, a ((bank i).input j) = (padEnc (message i.val)).getD j.val false) ∧
       (∀ j, a ((bank i).scratch j) = false)

private def cvqcPrivate5_reportEquiv {n tape : ℕ} (out : List (Fin n)) :
    Qubits (out.map (coreWire n tape)).length ≃ Qubits out.length :=
  Equiv.arrowCongr (finCongr (List.length_map (f := coreWire n tape))) (Equiv.refl Bool)

private theorem cvqcPrivate5_reportEquiv_raw {n tape : ℕ} (out : List (Fin n)) (a : Qubits (out.map (coreWire n tape)).length) :
    List.ofFn (cvqcPrivate5_reportEquiv out a) = List.ofFn a := by
  symm
  exact List.ofFn_congr (List.length_map (f := coreWire n tape)) a

private theorem cvqcPrivate5_project_map_withPacket {n tape : ℕ} (out : List (Fin n))
    (a : Qubits (out.map (coreWire n tape)).length) (ψ : QState n) (t : Qubits tape) :
    project (out.map (coreWire n tape)) a (withPacket ψ t) =
      withPacket (project out (cvqcPrivate5_reportEquiv out a) ψ) t := by
  funext x
  let e := finCongr (List.length_map (as := out) (f := coreWire n tape))
  have hReport :
      (∀ j : Fin (out.map (coreWire n tape)).length, x ((out.map (coreWire n tape)).get j) = a j) ↔
        (∀ j : Fin out.length, (x ∘ coreWire n tape) (out.get j) = cvqcPrivate5_reportEquiv out a j) := by
    constructor
    · intro h j
      have he := h (e.symm j)
      change x ((out.map (coreWire n tape))[(e.symm j).val]) = a (e.symm j) at he
      rw [List.getElem_map] at he
      exact he
    · intro h j
      have he := h (e j)
      have hAE : cvqcPrivate5_reportEquiv out a (e j) = a j := congrArg a (e.symm_apply_apply j)
      rw [hAE] at he
      change x ((out.map (coreWire n tape))[j.val]) = a j
      rw [List.getElem_map]
      exact he
  by_cases hm : ∀ j : Fin (out.map (coreWire n tape)).length, x ((out.map (coreWire n tape)).get j) = a j
  · simp only [project, NativePacket.withPacket, if_pos hm, if_pos (hReport.mp hm)]
  · simp only [project, NativePacket.withPacket, if_neg hm,
      if_neg (fun h => hm (hReport.mpr h)), ite_self]

private theorem cvqcPrivate5_tapeStep_project {n tape : ℕ} (s : RoundStep n)
    (bank : MessageBank s.inW.length tape) (msg : Str) (a : Qubits tape) (ψ : QState n)
    (hInput : ∀ i, a (bank.input i) = (padEnc msg).getD i.val false)
    (hScratch : ∀ j, a (bank.scratch j) = false)
    (b : Qubits (s.outW.map (coreWire n tape)).length) :
    response (some (cvqcPrivate5_tapeStep s bank)) [] (withPacket ψ a) b =
      withPacket (response (some s) msg ψ (cvqcPrivate5_reportEquiv s.outW b)) a := by
  have hNil : loadX ([] : List (Fin (n + tape))) (padEnc []) (withPacket ψ a) = withPacket ψ a := by
    funext x
    simp [loadX, xmask]
  change project (s.outW.map (coreWire n tape)) b
      (runLayered (runtimeResponse s bank) (loadX [] (padEnc []) (withPacket ψ a))) = _
  rw [hNil, runtimeResponse_run s bank msg a ψ hInput hScratch, cvqcPrivate5_project_map_withPacket]
  rfl

private theorem cvqcPrivate5_runFrom_empty_round (P : Prover) (accept : Transcript → Bool)
    (i k : ℕ) (tr : Transcript) (ψ : QState P.n) :
    let B := party (fun _ => []) accept
    runFrom B P (some [true]) i (k + 1) tr ψ =
      match P.steps[i]? with
      | none => runFrom B P (some [true]) (i + 1) k (tr ++ [([], [])]) ψ
      | some s => ∑ b : Qubits s.outW.length,
          runFrom B P (some [true]) (i + 1) k (tr ++ [([], List.ofFn b)]) (response (some s) [] ψ b) := by
  dsimp only
  let B := party (fun _ => []) accept
  change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
    | none => runFrom B P (some [true]) (i + 1) k (tr ++ [([], [])]) ψ
    | some s => ∑ b : Qubits s.outW.length,
        runFrom B P (some [true]) (i + 1) k (tr ++ [([], List.ofFn b)]) (response (some s) [] ψ b)) = _
  simp
  cases P.steps[i]? <;> rfl

/-- Runtime computation changes outgoing message storage but leaves the
original raw reply distribution and every terminal decision unchanged on a
fixed tape assignment. This proof covers an arbitrary finite prefix. -/
theorem runFrom_runtimeProver_eq (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (cutoff : ℕ) (ready : RuntimeReady P bank a message cutoff)
    (accept : List Str → Bool) (i k : ℕ) (tr runTr : Transcript) (hLen : tr.length = i) (hCut : i + k ≤ cutoff)
    (hSame : tr.map Prod.snd = runTr.map Prod.snd) (ψ : QState P.n) :
    runFrom (party (fun tr => message tr.length) (fun tr => accept (tr.map Prod.snd)))
      P (some [true]) i k tr ψ =
    runFrom (party (fun _ => []) (fun tr => accept (tr.map Prod.snd)))
      (runtimeProver P tape bank) (some [true]) i k runTr (withPacket ψ a) := by
  induction k generalizing i tr runTr ψ with
  | zero =>
    change bornWeight ψ * (if some [accept (tr.map Prod.snd)] = some [true] then 1 else 0) =
      bornWeight (withPacket ψ a) * (if some [accept (runTr.map Prod.snd)] = some [true] then 1 else 0)
    have hw : bornWeight (withPacket ψ a) = bornWeight ψ := by
      simpa [bornWeight] using NativePacket.withPacket_event ψ a (fun _ => true)
    rw [hSame, hw]
  | succ k ih =>
    have hStep :
        (runtimeProver P tape bank).steps[i]? =
          if h : i < P.steps.length then some (cvqcPrivate5_tapeStep P.steps[i] (bank ⟨i, h⟩)) else none :=
      List.getElem?_ofFn
    let A := party (fun tr => message tr.length) (fun tr => accept (tr.map Prod.snd))
    let B := party (fun _ => []) (fun tr => accept (tr.map Prod.snd))
    let next (b : Str) (φ : QState P.n) := runFrom A P (some [true]) (i + 1) k (tr ++ [(message i, b)]) φ
    let nextTape (b : Str) (φ : QState (P.n + tape)) :=
      runFrom B (runtimeProver P tape bank) (some [true]) (i + 1) k (runTr ++ [([], b)]) φ
    have hAdvance (b : Str) (φ : QState P.n) : next b φ = nextTape b (withPacket φ a) :=
      ih (i + 1) (tr ++ [(message i, b)]) (runTr ++ [([], b)])
        (by simp [hLen]) (by omega) (by simp [hSame]) φ
    have firstRun :
        runFrom A P (some [true]) i (k + 1) tr ψ =
        match P.steps[i]? with
        | none => next [] ψ
        | some s => ∑ b : Qubits s.outW.length, next (List.ofFn b) (response (some s) (message i) ψ b) := by
      change ((2 : ℝ) ^ (0 : ℕ))⁻¹ * (∑ _ : Qubits 0, match P.steps[i]? with
        | none => runFrom A P (some [true]) (i + 1) k (tr ++ [(message tr.length, [])]) ψ
        | some s => ∑ b : Qubits s.outW.length,
          runFrom A P (some [true]) (i + 1) k (tr ++ [(message tr.length, List.ofFn b)])
            (response (some s) (message tr.length) ψ b)) = _
      simp only [hLen, pow_zero, inv_one, one_mul]
      simp [next]
    have secondRun :
        runFrom B (runtimeProver P tape bank) (some [true]) i (k + 1) runTr (withPacket ψ a) =
        match (runtimeProver P tape bank).steps[i]? with
        | none => nextTape [] (withPacket ψ a)
        | some s => ∑ b : Qubits s.outW.length, nextTape (List.ofFn b) (response (some s) [] (withPacket ψ a) b) := by
      have he := cvqcPrivate5_runFrom_empty_round (runtimeProver P tape bank) (fun tr => accept (tr.map Prod.snd))
        i k runTr (withPacket ψ a)
      dsimp only at he
      exact he.trans (by cases (runtimeProver P tape bank).steps[i]? <;> rfl)
    change runFrom A P (some [true]) i (k + 1) tr ψ =
      runFrom B (runtimeProver P tape bank) (some [true]) i (k + 1) runTr (withPacket ψ a)
    rw [firstRun, secondRun, hStep]
    by_cases hi : i < P.steps.length
    · have hOld := List.getElem?_eq_getElem (l := P.steps) hi
      rw [hOld, dif_pos hi]
      let s := P.steps[i]
      let sb := bank ⟨i, hi⟩
      let e := cvqcPrivate5_reportEquiv (tape := tape) s.outW
      have hReady := ready ⟨i, hi⟩ (show i < cutoff by omega)
      change (∑ b : Qubits s.outW.length, next (List.ofFn b) (response (some s) (message i) ψ b)) =
        ∑ b : Qubits (s.outW.map (coreWire P.n tape)).length, nextTape (List.ofFn b) (response (some (cvqcPrivate5_tapeStep s sb)) [] (withPacket ψ a) b)
      symm
      refine Fintype.sum_equiv e _ _ (fun b => ?_)
      rw [cvqcPrivate5_tapeStep_project s sb (message i) a ψ hReady.1 hReady.2, ← cvqcPrivate5_reportEquiv_raw s.outW b]
      exact (hAdvance _ _).symm
    · have hOld : P.steps[i]? = none := List.getElem?_eq_none_iff.mpr (Nat.le_of_not_gt hi)
      rw [hOld, dif_neg hi]
      exact hAdvance _ _

/-- One circuit reads all runtime-generated messages and records each physical
response. The predicate of its raw reports has exactly the original value. -/
theorem runtimeCircuit_event (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (rounds : ℕ)
    (ready : RuntimeReady P bank a message rounds) (accept : List Str → Bool) (ψ : QState P.n) :
    let R := runtimeProver P tape bank
    let go : ℕ → Str := fun _ => []
    let out := runLayered (coherentCircuit R go 0 rounds)
      (Steane.onRegister (coherentDataWire R 0 rounds) (withPacket ψ a))
    runFrom (party (fun tr => message tr.length) (fun tr => accept (tr.map Prod.snd)))
      P (some [true]) 0 rounds [] ψ =
        ∑ x : Qubits (coherentWidth R 0 rounds),
          if accept ((pathTranscript R go 0 rounds (coherentPath R 0 rounds x)).map Prod.snd)
          then ‖out x‖ ^ 2 else 0 := by
  let R := runtimeProver P tape bank
  let detect : Transcript → Bool := fun tr => accept (tr.map Prod.snd)
  dsimp only
  rw [runFrom_runtimeProver_eq P bank a message rounds ready accept 0 rounds [] [] rfl (by omega) rfl]
  have he := runFrom_eq_paths R (fun _ => []) detect (fun _ => []) rounds (fun _ _ => rfl)
    0 rounds [] rfl (by omega) (withPacket ψ a)
  have hs := coherentCircuit_event R (fun _ => []) 0 rounds (withPacket ψ a) detect
  exact he.trans hs.symm


private theorem cvqcPrivate5_runtimeRound_withPacket (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (cutoff : ℕ) (ready : RuntimeReady P bank a message cutoff)
    (i : ℕ) (hi : i < cutoff) (ψ : QState P.n) :
    ∀ result : Outcome (runtimeProver P tape bank).steps[i]?,
      ∃ φ : QState P.n, response (runtimeProver P tape bank).steps[i]? [] (withPacket ψ a) result =
        withPacket φ a := by
  have hStep : (runtimeProver P tape bank).steps[i]? =
      if h : i < P.steps.length then some (cvqcPrivate5_tapeStep P.steps[i] (bank ⟨i, h⟩)) else none :=
    List.getElem?_ofFn
  rw [hStep]
  by_cases hP : i < P.steps.length
  · rw [dif_pos hP]
    intro result
    let s := P.steps[i]
    let b := bank ⟨i, hP⟩
    have h := ready ⟨i, hP⟩ hi
    exact ⟨_, cvqcPrivate5_tapeStep_project s b (message i) a ψ h.1 h.2 result⟩
  · rw [dif_neg hP]
    intro result
    exact ⟨ψ, rfl⟩

theorem runtimePath_withPacket (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (cutoff : ℕ) (ready : RuntimeReady P bank a message cutoff)
    (i k : ℕ) (hCutoff : i + k ≤ cutoff) (ψ : QState P.n) (path : Path (runtimeProver P tape bank) i k) :
    ∃ φ : QState P.n, pathState (runtimeProver P tape bank) (fun _ => []) i k path (withPacket ψ a) = withPacket φ a := by
  induction k generalizing i ψ with
  | zero => exact ⟨ψ, rfl⟩
  | succ k ih =>
    let R := runtimeProver P tape bank
    change Outcome R.steps[i]? × Path R (i + 1) k at path
    obtain ⟨o, rest⟩ := path
    obtain ⟨χ, hχ⟩ := cvqcPrivate5_runtimeRound_withPacket P bank a message cutoff ready i (by omega) ψ o
    change ∃ φ : QState P.n, pathState R (fun _ => []) (i + 1) k rest (response R.steps[i]? [] (withPacket ψ a) o) =
      withPacket φ a
    rw [hχ]
    exact ih (i + 1) (by omega) χ rest

/-- All nonzero fibers of the runtime recorder retain the original prepared
tape assignment. This holds for arbitrary prover states and transcripts. -/
theorem runtimeCircuit_tape_support (P : Prover) {tape : ℕ}
    (bank : (i : Fin P.steps.length) → MessageBank (P.steps[i.val]).inW.length tape)
    (a : Qubits tape) (message : ℕ → Str) (rounds : ℕ)
    (ready : RuntimeReady P bank a message rounds) (ψ : QState P.n) :
    let R := runtimeProver P tape bank
    let data := coherentDataWire R 0 rounds
    let out := runLayered (coherentCircuit R (fun _ => []) 0 rounds) (Steane.onRegister data (withPacket ψ a))
    ∀ x : Qubits (coherentWidth R 0 rounds), out x ≠ 0 → x ∘ (packetWire P.n tape).trans data = a := by
  let R := runtimeProver P tape bank
  let data := coherentDataWire R 0 rounds
  dsimp only
  intro x hx
  have hFiber := coherentCircuit_fiber R (fun _ => []) 0 rounds (withPacket ψ a) x
  obtain ⟨φ, hφ⟩ := runtimePath_withPacket P bank a message rounds ready 0 rounds
    (by omega) ψ (coherentPath R 0 rounds x)
  rw [hφ] at hFiber
  change runLayered (coherentCircuit R (fun _ => []) 0 rounds) (Steane.onRegister data (withPacket ψ a)) x ≠ 0 at hx
  rw [hFiber] at hx
  by_contra h
  exact hx (if_neg h)

end QSampVerif.NativeFixedTranscript

end


