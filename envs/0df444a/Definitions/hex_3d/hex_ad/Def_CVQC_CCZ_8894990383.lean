-- Prove2me | Definitions.hex_3d.hex_ad.Def_CVQC_CCZ_8894990383
-- name    : CVQC_CCZ_8894990383
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T21:09:01.920199+00:00
-- url     : https://prove2.me/theorems/3dadc7a5-b5ed-51fa-8990-94fbe173270b
-- title:
--   CCZ Native Original Outcome Chart
-- statement:
--   - **CCZ Native Original Outcome Chart.** The chronological accepted-row equivalence reads exactly the same local original report as the physical CCZ outcome projection.
--   - **CCZ Native Original Reconstructed Refinement Budget.** All strict decoded labels of the original one-bad Bell bank share one uniform retained-key weight bound, including the exact trap test.
--
--   The corresponding formal source files are [Lem_QSampVerif_CCZNativeOriginalOutcomeChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOutcomeChart.lean), [Lem_QSampVerif_CCZNativeOriginalReconstructedRefinementBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalReconstructedRefinementBudget.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_CCZNativeOriginalOutcomeChart.lean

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

import Definitions.hex_f7.hex_20.Def_CVQC_CCZ_5a1ac1f293
import Definitions.hex_59.hex_6a.Def_CVQC_QuantumCircuits_3b7f762f12
import Definitions.hex_d4.hex_38.Def_CVQC_CCZ_47baa1a343


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalOutcomeChart


set_option autoImplicit false
set_option maxHeartbeats 610000
set_option maxRecDepth 4800
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.CCZInjection

open TrapCode Distillation NativeFixedTranscript
open scoped Classical

private abbrev cvqcPrivate1_W (v k : ℕ) := Fin (nativeUseLayerGroupWidth v k) → ZMod 2

private theorem cvqcPrivate1_outcomeAt_index_cast (v : ℕ) (raw : ∀ k, cvqcPrivate1_W v k)
    (accept : ∀ k, cvqcPrivate1_W v k → Finset (cvqcPrivate1_W v k)) (k h : ℕ)
    (y : FutureUseOutcomes (nativeUseLayerGroupWidth v) raw accept k h)
    {a b : ℕ} (e : a = b) (ha : k ≤ a) (hb : a < k+h) :
    (Equiv.cast (congrArg (fun j => ↥(accept j (raw j))) e))
      (futureUseOutcomeAt v raw accept k h y a ha hb) =
        futureUseOutcomeAt v raw accept k h y b (e ▸ ha) (e ▸ hb) := by
  cases e
  rfl

/-- The chronological accepted-row equivalence reads exactly the same
local original report as the physical CCZ outcome projection. -/
theorem nativeUseOutcomeAt_terminalReadOutcomesEquiv (v : ℕ) (raw : ∀ k, cvqcPrivate1_W v k)
    (accept : ∀ k, cvqcPrivate1_W v k → Finset (cvqcPrivate1_W v k)) (k h : ℕ)
    (y : ∀ i : Fin h, ↥(accept (k+i) (raw (k+i)))) (i : Fin h) :
    futureUseOutcomeAt v raw accept k h (terminalReadOutcomesEquiv raw accept k h y)
      (k+i) (by omega) (by omega) = y i := by
  induction h generalizing k with
  | zero => exact i.elim0
  | succ h ih =>
    refine Fin.cases ?_ (fun s => ?_) i
    · simp only [terminalReadOutcomesEquiv,futureUseOutcomeAt,
        dif_pos (show k = k+((0 : Fin (h+1)) : ℕ) by simp)]
      rfl
    · let C (j : ℕ) := ↥(accept j (raw j))
      let e (s : Fin h) : k+(s.succ : ℕ) = k+1+(s : ℕ) := by simp only [Fin.val_succ]; omega
      let tail (s : Fin h) : C (k+1+s) := Equiv.cast (congrArg C (e s)) (y s.succ)
      have hNot : k ≠ k+(s.succ : ℕ) := by simp only [Fin.val_succ]; omega
      simp only [terminalReadOutcomesEquiv,futureUseOutcomeAt,dif_neg hNot]
      change futureUseOutcomeAt v raw accept (k+1) h (terminalReadOutcomesEquiv raw accept (k+1) h tail)
        (k+(s.succ : ℕ)) _ _ = y s.succ
      apply (Equiv.cast (congrArg C (e s))).injective
      exact (cvqcPrivate1_outcomeAt_index_cast v raw accept (k+1) h _ (e s) _ _).trans (ih (k+1) tail s)

/-- The fourteen original invocation outcome tables retain every
accepted hidden word from the complete original physical history. -/
theorem nativeUseLocalOutcomeTables_injective (v : ℕ)
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tr : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (raw : Fin 14 → UseRawRecord v) (b : Fin 14 → UseDecodedRecord) :
    Function.Injective (fun y i s => nativeUseLocalOutcomeTable v split tr π raw b i y s) := by
  intro y z h
  let raw' := nativeUseLayerOriginalRawAt v split tr π raw b
  let test := nativeUseLayerOriginalAcceptAt v split tr π raw b
  let E := terminalReadOutcomesEquiv raw' test 0 (14*10)
  apply E.symm.injective
  funext j
  let i := (nativeUseLayerAddress j).1
  let s := (nativeUseLayerAddress j).2
  have hj : nativeUseLocalCut i s = j := finProdFinEquiv.apply_symm_apply j
  let A (i : ℕ) := ↥(test i (raw' i))
  let cast := Equiv.cast (congrArg A (Nat.zero_add j.val))
  apply cast.injective
  have hObs := nativeUseLocalOutcomeTable_word_injective v split tr π raw b i s y z (congrFun (congrFun h i) s)
  dsimp only at hObs
  have hY := nativeUseOutcomeAt_terminalReadOutcomesEquiv v raw' test 0 (14*10) (E.symm y) j
  have hZ := nativeUseOutcomeAt_terminalReadOutcomesEquiv v raw' test 0 (14*10) (E.symm z) j
  change futureUseOutcomeAt v raw' test 0 (14*10) (E (E.symm y)) (0+j.val) _ _ = E.symm y j at hY
  change futureUseOutcomeAt v raw' test 0 (14*10) (E (E.symm z)) (0+j.val) _ _ = E.symm z j at hZ
  rw [E.apply_symm_apply] at hY hZ
  rw [← hY,← hZ]
  let episodeZero := Nat.zero_add j.val
  have hn : j.val < 14*10 := j.isLt
  have hy := cvqcPrivate1_outcomeAt_index_cast v raw' test 0 (14*10) y episodeZero (by omega) (by omega)
  have hz := cvqcPrivate1_outcomeAt_index_cast v raw' test 0 (14*10) z episodeZero (by omega) (by omega)
  change cast _ = cast _
  rw [hy,hz]
  let j₀ := nativeUseLocalCut i s
  let e := congrArg Fin.val hj
  have hObs' := congrArg (Equiv.cast (congrArg A e)) hObs
  change (Equiv.cast (congrArg A e)) (futureUseOutcomeAt v raw' test 0 (14*10) y j₀ _ _) =
    (Equiv.cast (congrArg A e)) (futureUseOutcomeAt v raw' test 0 (14*10) z j₀ _ _) at hObs'
  have hOne (x : FutureUseOutcomes (nativeUseLayerGroupWidth v) raw' test 0 (14*10)) :=
    cvqcPrivate1_outcomeAt_index_cast v raw' test 0 (14*10) x e (Nat.zero_le _) j₀.isLt
  exact (hOne y).symm.trans (hObs'.trans (hOne z))

end QSampVerif.CCZInjection

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_CCZNativeOriginalReconstructedRefinementBudget


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 6100
set_option synthInstance.maxSize 512
set_option backward.isDefEq.respectTransparency true

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate2_Bank (v : ℕ) := OriginalDecoderRetainedPacket → Report v
private abbrev cvqcPrivate2_Tape (v : ℕ) := ∀ k : Fin (14*10),
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2) ×
  (Fin ((nativeUseLayerGroup k).width v) → ZMod 2)

private theorem cvqcPrivate2_decoderRow_trace {A : Type*} [Fintype A] (ψ : A → ℂ) :
    (amplitudeDensity ψ).trace.re = nativePlainMass ψ := by
  simp only [nativePlainMass,amplitudeDensity,Matrix.trace_vecMulVec,dotProduct,Pi.star_apply,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Complex.star_def,Complex.mul_conj,Complex.ofReal_re,Complex.normSq_eq_norm_sq]

/-- All strict decoded labels of the original one-bad Bell bank share
one uniform retained-key weight bound, including the exact trap test. -/
theorem originalDecoderReconstructed_allLabels_uniformBound {v ambient : ℕ} {R : Type} {O : Type*}
    [Fintype R] [DecidableEq R] [Fintype O]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (F : NativePacketPathFields ambient)
    (d : OriginalDecoderPauliTape v) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (bad : Fin 14) (u : cvqcPrivate2_Tape v)
    (syn : SyndromeRegisters (Pad (Positions v))) (η : R → ℂ)
    (G : Matrix O (OriginalDecoderPadReference v R) ℂ)
    (hWidth : ∀ j : Fin 11, 2*(3*7^v) ≤ ((List.ofFn (F.raw j)).take cap).length)
    (j : Fin 11 × Fin 2) :
    let E := originalDecoderRetainedReportEquiv v R
    let P (o : OriginalDecoderOutsidePads v) := originalDecoderRetainedPad π o (1 : Matrix R R ℂ)
    let ξ := originalDecoderReconstructedRows π bad syn η
    let q := originalDecoderAbsolutePauliTape d
    (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹ *
      (∑ o : OriginalDecoderOutsidePads v, ∑ decoded : Fin 11 → BellLabel,
        (originalDecoderLiteralClearDensity π cap F decoded q ξ (G * P o)).trace.re) ≤
      if (oneBadReadSupport v split bad u syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
          (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked then
        refMass ((liveReference (cvqcPrivate2_Bank v) (amplitudeDensity η)).submatrix E E) G
      else 0 := by
  intro E P ξ q
  let c := (Fintype.card (OriginalDecoderOutsidePads v) : ℝ)⁻¹
  let D := Fin 11 → BellLabel
  let Y (b : D) := OriginalDecoderLabelOutcomes π cap F b
  let ξ₁ := originalDecoderReconstructedRows π bad syn (fun _ : Unit => 1)
  let row (b : D) (y : Y b) := originalDecoderLiteralClearRow π cap F b q ξ₁ y
  let A := originalDecoderRetainedReportEquiv v Unit
  let f (b : D) (y : Y b) (a : cvqcPrivate2_Bank v) := row b y (A.symm (a,()))
  by_cases hTest : (oneBadReadSupport v split bad u syn (originalDecoderHistoryPads q) (.inr j)).map π.symm.toEmbedding ⊆
      (oneBadReadBasis (split := split) (bad := bad) (.inr j)).unchecked
  · rw [if_pos hTest]
    have hφ (b : D) (y : Y b) : originalDecoderLiteralClearRow π cap F b q ξ y =
        fun a => f b y (E a).1 * η (E a).2 := by
      funext a
      exact originalDecoderReconstructedLiteralClearRow_tensor π cap F b d bad syn η y a
    have hTerm (o : OriginalDecoderOutsidePads v) (b : D) :
        (originalDecoderLiteralClearDensity π cap F b q ξ (G * P o)).trace.re =
          ∑ y : Y b, nativePlainMass (G *ᵥ (P o *ᵥ fun a => f b y (E a).1 * η (E a).2)) := by
      rw [originalDecoderLiteralClearDensity_rows]
      simp only [Matrix.trace_sum,Complex.re_sum,hφ,Matrix.mulVec_mulVec,cvqcPrivate2_decoderRow_trace]
      rfl
    have hBound := originalDecoderLiteralClearRows_totalMass_le π cap F q ξ₁
    simp only [ξ₁,originalDecoderReconstructedRows_weight,norm_one,one_pow,Fintype.sum_unique] at hBound
    have hLocal (b : D) (y : Y b) : nativePlainMass (f b y) = nativePlainMass (row b y) := by
      change (∑ a : cvqcPrivate2_Bank v, ‖row b y (A.symm (a,()))‖ ^ 2) = ∑ x, ‖row b y x‖ ^ 2
      rw [← Equiv.sum_comp A.symm (fun x => ‖row b y x‖ ^ 2),Fintype.sum_prod_type]
      simp only [Fintype.sum_unique,PUnit.default_eq_unit]
    let μ := refMass ((liveReference (cvqcPrivate2_Bank v) (amplitudeDensity η)).submatrix E E) G
    have hRef : 0 ≤ μ := by
      have h := originalDecoderRetainedPad_referenceMass π (fun _ : cvqcPrivate2_Bank v => (1 : ℂ)) η G
      dsimp only at h
      change _ = nativePlainMass (fun _ : cvqcPrivate2_Bank v => (1 : ℂ)) * μ at h
      rw [← mul_le_mul_iff_left₀ (show 0 < nativePlainMass (fun _ : cvqcPrivate2_Bank v => (1 : ℂ)) by
        simp [nativePlainMass]),mul_comm μ,← h,zero_mul]
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
    let value (o : OriginalDecoderOutsidePads v) (b : D) (y : Y b) :=
      nativePlainMass (G *ᵥ (P o *ᵥ fun a => f b y (E a).1 * η (E a).2))
    have hAverage (b : D) (y : Y b) : c * (∑ o : OriginalDecoderOutsidePads v, value o b y) =
        nativePlainMass (row b y) * μ := by
      rw [← hLocal]
      exact originalDecoderRetainedPad_referenceMass π (f b y) η G
    simp only [hTerm]
    change c * (∑ o : OriginalDecoderOutsidePads v, ∑ b : D, ∑ y : Y b, value o b y) ≤ μ
    rw [Finset.sum_comm,Finset.mul_sum]
    have hSwap (b : D) : (∑ o : OriginalDecoderOutsidePads v, ∑ y : Y b, value o b y) =
        ∑ y : Y b, ∑ o : OriginalDecoderOutsidePads v, value o b y := Finset.sum_comm
    simp only [hSwap,Finset.mul_sum,hAverage,← Finset.sum_mul]
    exact (mul_le_mul_of_nonneg_right hBound hRef).trans_eq (one_mul _)
  · rw [if_neg hTest]
    have hZero (o : OriginalDecoderOutsidePads v) (b : D) :
        originalDecoderLiteralClearDensity π cap F b q ξ (G * P o) = 0 :=
      originalDecoderReconstructedRows_trapZero π cap F b d split bad u syn η (G * P o) hWidth j hTest
    simp only [hZero,Matrix.trace_zero,Complex.zero_re,Finset.sum_const_zero,mul_zero,le_refl]

end QSampVerif.TriorthogonalCCZ

end


