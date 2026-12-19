-- Prove2me | Definitions.hex_a7.hex_83.Def_CVQC_GraphState_7d4b252c36
-- name    : CVQC_GraphState_7d4b252c36
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:46:23.448042+00:00
-- url     : https://prove2.me/theorems/a783f74b-ed23-5d5e-af8e-b8e4832bd6ca
-- title:
--   MBQC Original Selected Gauged
-- statement:
--   - **MBQC Original Selected Gauged.** Apply the original selected-resource endpoint to clear inputs that already include the terminal character gauge. The same discarded clear row is used on both arms, independently of the ciphertext row.
--   - **MBQC Original Terminal Recorded Product.** The actual original graph has a single terminal clear product on its independent copied records. The original shared binary pad and the selected terminal reader can act on this product without exposing any private decoded record to the prover.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalSelectedGauged](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedGauged.lean), [Lem_QSampVerif_NativeMBQCOriginalTerminalRecordedProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalTerminalRecordedProduct.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalSelectedGauged.lean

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

import Definitions.hex_40.hex_e7.Def_CVQC_GraphState_58cf1b9431


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalSelectedGauged


set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms NativeFixedTranscript
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate1_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev cvqcPrivate1_Basis (I S : Type*) := (I → Bool) × S

/-- Apply the original selected-resource endpoint to clear inputs
that already include the terminal character gauge. The same discarded
clear row is used on both arms, independently of the ciphertext row. -/
def mbqcOriginalTerminalSelectedGauged {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (P : Matrix (cvqcPrivate1_Basis A S) (cvqcPrivate1_Basis A S) ℂ)
    (G H : (cvqcPrivate1_Drop e → Bool) → Matrix O (cvqcPrivate1_Basis A S) ℂ)
    (ψ φ : cvqcPrivate1_Basis I S → ℂ) : Matrix O O ℂ :=
  let _ : Fintype (cvqcPrivate1_Drop e) := Fintype.ofFinite _
  let _ : DecidableEq (cvqcPrivate1_Drop e) := Classical.decEq _
  let E := mbqcOriginalTerminalSelectionBasis e S
  ∑ z : cvqcPrivate1_Drop e → Bool, ∑ a : cvqcPrivate1_Drop e → Bool,
    Matrix.vecMulVec (G z *ᵥ (P *ᵥ fun x => ψ (E.symm (a,x))))
      (star (H z *ᵥ (P *ᵥ fun x => φ (E.symm (a,x)))))

/-- The gauged endpoint is exactly the original selected terminal
map, with rectangular ciphertext operators unchanged. -/
theorem mbqcOriginalTerminalSelectedCoherentAt_gauged {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (G H : Matrix O (cvqcPrivate1_Basis I S) ℂ) (ψ φ : cvqcPrivate1_Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    mbqcOriginalTerminalSelectedCoherentAt e τ p aux G H ψ φ f g =
      mbqcOriginalTerminalSelectedGauged e (mbqcOriginalTerminalBankPauli p aux)
        (mbqcOriginalTerminalSelectedOperator e τ G f) (mbqcOriginalTerminalSelectedOperator e τ H g)
        (mbqcOriginalTerminalCharacterGauge (S := S) f *ᵥ ψ) (mbqcOriginalTerminalCharacterGauge (S := S) g *ᵥ φ) :=
  by
    unfold mbqcOriginalTerminalSelectedGauged
    exact mbqcOriginalTerminalSelectedCoherentAt_kets e τ p aux G H ψ φ f g

@[simp]
theorem mbqcOriginalTerminalSelectedGauged_zero_left {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (P : Matrix (cvqcPrivate1_Basis A S) (cvqcPrivate1_Basis A S) ℂ)
    (G H : (cvqcPrivate1_Drop e → Bool) → Matrix O (cvqcPrivate1_Basis A S) ℂ) (φ : cvqcPrivate1_Basis I S → ℂ) :
    mbqcOriginalTerminalSelectedGauged e P G H 0 φ = 0 := by
  simp only [mbqcOriginalTerminalSelectedGauged,Pi.zero_apply,show (fun _ : cvqcPrivate1_Basis A S => (0 : ℂ)) = 0 from rfl,
    Matrix.mulVec_zero,Matrix.zero_vecMulVec,Finset.sum_const_zero]

@[simp]
theorem mbqcOriginalTerminalSelectedGauged_zero_right {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (P : Matrix (cvqcPrivate1_Basis A S) (cvqcPrivate1_Basis A S) ℂ)
    (G H : (cvqcPrivate1_Drop e → Bool) → Matrix O (cvqcPrivate1_Basis A S) ℂ) (ψ : cvqcPrivate1_Basis I S → ℂ) :
    mbqcOriginalTerminalSelectedGauged e P G H ψ 0 = 0 := by
  simp only [mbqcOriginalTerminalSelectedGauged,Pi.zero_apply,show (fun _ : cvqcPrivate1_Basis A S => (0 : ℂ)) = 0 from rfl,
    Matrix.mulVec_zero,star_zero,Matrix.vecMulVec_zero,Finset.sum_const_zero]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalRecordedProduct


set_option autoImplicit false
set_option maxHeartbeats 9400000
set_option maxRecDepth 13700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate2_I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev cvqcPrivate2_Rows (plans : List MBQCCopyPlan) := Σ i : cvqcPrivate2_I plans, Fin plans[i].shape.rows
private abbrev cvqcPrivate2_W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The actual original graph has a single terminal clear product on
its independent copied records. The original shared binary pad and
the selected terminal reader can act on this product without exposing
any private decoded record to the prover. -/
theorem mbqcOriginalRosterTerminalRecordedProduct {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : cvqcPrivate2_I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, cvqcPrivate2_W (mbqcOriginalRosterCuts plans S cap mode step j) × cvqcPrivate2_W (mbqcOriginalRosterCuts plans S cap mode step j))
    (bit : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : cvqcPrivate2_I plans, 0 < plans[i].shape.columns)
    (w : MBQCOriginalRosterCoherentSide n plans S k) (v : ∀ i, MBQCOriginalCopyFactor plans k i) (η : S → ℂ)
    (hClear : w.clear = mbqcOriginalRosterClearProduct (fun i => (v i).clear) η)
    (hCharge : w.charge = fun i => (v i).charge) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    let owner := mbqcOriginalGraphRecordOwner plans
    let valid (j : ℕ) (_ : k ≤ j) (hj : j < k+h) : ∃ i, owner j = some i :=
      ⟨mbqcOriginalEdgeCopy plans (hj.trans_le hTime),mbqcOriginalGraphRecordOwner_of_lt plans (hj.trans_le hTime)⟩
    let E := mbqcOriginalRosterTerminalFlatEquiv plans S hEnd hCols
    let F := mbqcOriginalRosterTerminalFlatCharacters plans hEnd hCols
    let q := MBQCOriginalCopyChoices.padTape pauli k h
    let b := MBQCOriginalCopyChoices.ofFunction bit k h
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    ∀ (d : MBQCOriginalDecodedWords m k h),
    let out := mbqcOriginalDecodedWordsRun m advance k h q d b w
    let split := mbqcOriginalAddressedRecords owner m k h valid d
    (if mbqcOriginalDecodedWordsPass m accept k h d then
      mbqcOriginalTerminalCharacterGauge (F out.charge) *ᵥ (out.clear ∘ E.symm) else 0) =
      fun p => (∏ i, mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli bit hEnd i (hCols i) (v i)
        (split i,fun a => p.1 ⟨i,a⟩)) * η p.2 := by
  intro D m accept owner valid E F q b advance d out split
  let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit
  let u i := mbqcOriginalAddressedRecordRun owner m next i k h (split i) (v i)
  have hMask := mbqcOriginalAddressedRecords_pass owner m accept k h valid d
  by_cases hPass : mbqcOriginalDecodedWordsPass m accept k h d
  · have hLocal i : mbqcOriginalAddressedRecordPass owner m accept i k h (split i) := hMask.mpr hPass i
    have hFactors := mbqcOriginalRosterDecodedWords_recordedFactors plans cap mode step raw angle pauli bit k h hTime
      w v η hClear hCharge d
    change out.clear = mbqcOriginalRosterClearProduct (fun i => (u i).clear) η ∧ out.charge = fun i => (u i).charge at hFactors
    rw [if_pos hPass]
    have hProduct := mbqcOriginalRosterTerminalCoherentProduct plans hEnd hCols out u η hFactors.1 hFactors.2
    rw [hProduct]
    funext p
    congr 1
    refine Finset.prod_congr rfl (fun i _ => ?_)
    unfold mbqcOriginalRosterRecordedTerminalFactor decodedCopyVector
    exact (if_pos (decide_eq_true (hLocal i))).symm
  · rw [if_neg hPass]
    obtain ⟨i,hi⟩ := not_forall.mp (fun h => hPass (hMask.mp h))
    funext p
    let factor i := mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli bit hEnd i (hCols i) (v i)
      (split i,fun a => p.1 ⟨i,a⟩)
    have hZero : factor i = 0 := by
      unfold factor mbqcOriginalRosterRecordedTerminalFactor decodedCopyVector
      exact if_neg (fun h => hi (of_decide_eq_true h))
    change 0 = (∏ i, factor i) * η p.2
    rw [Finset.prod_eq_zero (Finset.mem_univ i) hZero,zero_mul]

end

end QSampVerif

end


