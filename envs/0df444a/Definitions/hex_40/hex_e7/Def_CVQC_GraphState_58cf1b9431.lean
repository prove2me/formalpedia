-- Prove2me | Definitions.hex_40.hex_e7.Def_CVQC_GraphState_58cf1b9431
-- name    : CVQC_GraphState_58cf1b9431
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:44:16.461806+00:00
-- url     : https://prove2.me/theorems/40e7d557-9269-5f6b-a283-8ebe5725eb58
-- title:
--   MBQC Original Terminal Selected Reference
-- statement:
--   - **MBQC Original Terminal Selected Reference.** A terminal discarded-row basis label gives exactly the rectangular ciphertext operator used by the original selected-resource replay.
--   - **MBQC Original Graph Cipher Frame.** At the actual cut a change to the copied secret decoded letter or the clear factor preserves the full original ciphertext and charges.
--   - **MBQC Original Recorded Terminal Model.** The charged clear factor of one original copy on its true terminal rows, with its whole private decoded word retained in a common basis. Rejected native records have zero amplitude.
--   - **MBQC Original Roster Real History.** Read the original Pauli and decoder labels at one global measured clock in the logical copy's exact local cut chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedReference](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedReference.lean), [Lem_QSampVerif_NativeMBQCOriginalGraphCipherFrame](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalGraphCipherFrame.lean), [Lem_QSampVerif_NativeMBQCOriginalRecordedTerminalModel](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRecordedTerminalModel.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterRealHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterRealHistory.lean), [Lem_QSampVerif_NativeMBQCOriginalStrictRecordEquiv](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalStrictRecordEquiv.lean), [Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedKets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedKets.lean), [Lem_QSampVerif_NativeMBQCOriginalRosterTraceLabels](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalRosterTraceLabels.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedReference.lean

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

import Definitions.hex_67.hex_31.Def_CVQC_GraphState_05825276ee
import Definitions.hex_9d.hex_e1.Def_CVQC_GraphState_077577a1c5
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_f4.hex_7a.Def_CVQC_GraphState_3bc4625d3f
import Definitions.hex_c3.hex_33.Def_CVQC_GraphState_270b30585d
import Definitions.hex_6e.hex_91.Def_CVQC_GraphState_5ef79d6287


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedReference


set_option autoImplicit false
set_option maxHeartbeats 6700000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation MBQCPadWord
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev cvqcPrivate1_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev cvqcPrivate1_Basis (I S : Type*) := (I → Bool) × S

/-- A terminal discarded-row basis label gives exactly the rectangular
ciphertext operator used by the original selected-resource replay. -/
def mbqcOriginalTerminalSelectedOperator {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (G : Matrix O (cvqcPrivate1_Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (z : cvqcPrivate1_Drop e → Bool) : Matrix O (cvqcPrivate1_Basis A S) ℂ :=
  let _ : Fintype (cvqcPrivate1_Drop e) := Fintype.ofFinite _
  let _ : DecidableEq (cvqcPrivate1_Drop e) := Classical.decEq _
  let _ : DecidableEq (cvqcPrivate1_Drop e → Bool) := Classical.decEq _
  let _ : DecidableEq (cvqcPrivate1_Basis A S) := Classical.decEq _
  let E := mbqcOriginalTerminalSelectionBasis e S
  let U := mbqcOriginalTerminalCharacterGauge (S := S) f
  let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
  discardedResourceResidual ((c • (G*U)).submatrix id E.symm) z

/-- The discarded-row reference average, including the original charged
terminal gauge, preserves exactly the joint ciphertext reference mass. -/
theorem mbqcOriginalTerminalSelectedOperator_reference {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S] [Fintype O]
    (e : A ↪ I) (τ : I → ZMod 4) (G : Matrix O (cvqcPrivate1_Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (Ω : Matrix S S ℂ) :
    let _ : DecidableEq (cvqcPrivate1_Drop e) := Classical.decEq _
    let _ : Fintype (cvqcPrivate1_Drop e) := Fintype.ofFinite _
    (∑ z : cvqcPrivate1_Drop e → Bool, refMass (liveReference (A → Bool) Ω) (mbqcOriginalTerminalSelectedOperator e τ G f z)) =
      refMass (liveReference (I → Bool) Ω) G := by
  intro _ _
  let _ : DecidableEq (cvqcPrivate1_Drop e → Bool) := Classical.decEq _
  let _ : DecidableEq (cvqcPrivate1_Basis A S) := Classical.decEq _
  let E := mbqcOriginalTerminalSelectionBasis e S
  let U := mbqcOriginalTerminalCharacterGauge (S := S) f
  let c := ∏ i, equatorCharacter (f i).1 (-(τ i).val)
  let K := c • (G*U)
  let L := K.submatrix id E.symm
  let start := liveReference (I → Bool) Ω
  let kept := liveReference (A → Bool) Ω
  let full := liveReference (cvqcPrivate1_Drop e → Bool) kept
  have hGram : (∑ z : cvqcPrivate1_Drop e → Bool, refMass kept (discardedResourceResidual L z)) = refMass full L := by
    simp only [refMass,← Complex.re_sum,← Matrix.trace_sum]
    exact congrArg (fun M : Matrix O O ℂ => M.trace.re)
      (by simpa only [full,liveReference,Complex.ofReal_inv,Complex.ofReal_natCast] using
        discardedResourceResidual_reconstruct L kept)
  have hRef : full.submatrix E E = start := by
    let split : (I → Bool) ≃ (cvqcPrivate1_Drop e → Bool) × (A → Bool) :=
      ((Equiv.prodUnique (I → Bool) Unit).symm.trans (mbqcOriginalTerminalSelectionBasis e Unit)).trans
        ((Equiv.refl (cvqcPrivate1_Drop e → Bool)).prodCongr (Equiv.prodUnique (A → Bool) Unit))
    have hE : E = ((split.prodCongr (Equiv.refl S)).trans (Equiv.prodAssoc _ _ _)) := by
      ext p : 1
      rfl
    rw [hE]
    exact mbqcLiveReference_regroup split Ω
  change (∑ z : cvqcPrivate1_Drop e → Bool, refMass kept (discardedResourceResidual L z)) = refMass start G
  rw [hGram,refMass_reindex_columns,Equiv.symm_symm,hRef]
  exact mbqcOriginalTerminalCharacterGauge_refMass f τ G Ω

private theorem cvqcPrivate1_leftResponse_reference {A B I : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq B]
    (Ω : Matrix A A ℂ) (G : Matrix B A ℂ) (K : I → Matrix B B ℂ)
    (hK : (∑ i, (K i)ᴴ * K i) = 1) :
    (∑ i, refMass Ω (K i * G)) = refMass Ω G := by
  let X := G * Ω * Gᴴ
  simp only [refMass,← Complex.re_sum]
  apply congrArg Complex.re
  calc
    _ = ∑ i, (((K i)ᴴ * K i) * X).trace := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Matrix.conjTranspose_mul]
      have hEval : (K i * G) * Ω * (Gᴴ * (K i)ᴴ) = (K i * X) * (K i)ᴴ := by
        simp only [X,Matrix.mul_assoc]
      rw [hEval,Matrix.trace_mul_comm,Matrix.mul_assoc]
    _ = _ := by rw [← Matrix.trace_sum,← Matrix.sum_mul,hK,Matrix.one_mul]

/-- The complete original terminal response, its public inverse, and the
exact discarded-row basis refinement preserve the live reference on
the actual selected-resource entry of the following protocol. -/
theorem mbqcOriginalTerminalSelectedResponse_reference {A I S : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (P : Prover) (next : Transcript → Str) (start count : ℕ) (past : Transcript)
    (e : A ↪ I) (τ : I → ZMod 4) (G : Matrix (Qubits P.n) (cvqcPrivate1_Basis I S) ℂ)
    (f : I → MBQCOriginalKeyCharacter) (Ω : Matrix S S ℂ) :
    let _ : DecidableEq (cvqcPrivate1_Drop e) := Classical.decEq _
    let _ : Fintype (cvqcPrivate1_Drop e) := Fintype.ofFinite _
    let U := mbqcOriginalTerminalBankUndo τ
    let K (a : Path P start count) := (adaptivePathKraus P next start count a past * G) * U
    (∑ a : Path P start count, ∑ z : cvqcPrivate1_Drop e → Bool,
      refMass (liveReference (A → Bool) Ω) (mbqcOriginalTerminalSelectedOperator e τ (K a) f z)) =
      refMass (liveReference (I → Bool) Ω) G := by
  intro _ _ U K
  let T (i : I) := gateT ^ (-((τ i).val : ZMod 8)).val
  let V := rowTensor T
  have hAdj : Vᴴ = rowTensor (fun i => (T i)ᴴ) := by
    ext x y
    simp only [V,rowTensor,Matrix.conjTranspose_apply,Matrix.of_apply,star_prod]
  have hV : V * Vᴴ = 1 := by
    rw [hAdj]
    change rowTensor T * rowTensor (fun i => (T i)ᴴ) = _
    rw [rowTensor_mul]
    have hT (i : I) : T i * (T i)ᴴ = 1 := mul_eq_one_comm.mp (mbqcGateTPower_isometry _)
    simp only [hT,rowTensor_one]
  have hKeep : U * liveReference (I → Bool) Ω * Uᴴ = liveReference (I → Bool) Ω :=
    liveReference_unitary V hV Ω
  let B (a : Path P start count) := adaptivePathKraus P next start count a past
  have hTerm (a : Path P start count) :
      (∑ z : cvqcPrivate1_Drop e → Bool, refMass (liveReference (A → Bool) Ω) (mbqcOriginalTerminalSelectedOperator e τ (K a) f z)) =
        refMass (liveReference (I → Bool) Ω) (B a * G) := by
    rw [mbqcOriginalTerminalSelectedOperator_reference]
    change refMass _ ((B a * G) * U) = _
    simp only [refMass,Matrix.conjTranspose_mul,Matrix.mul_assoc]
    rw [show U * (liveReference (I → Bool) Ω * (Uᴴ * (Gᴴ * (B a)ᴴ))) =
      (U * liveReference (I → Bool) Ω * Uᴴ) * (Gᴴ * (B a)ᴴ) by simp only [Matrix.mul_assoc],hKeep]
  simp only [hTerm]
  exact cvqcPrivate1_leftResponse_reference (liveReference (I → Bool) Ω) G B (adaptivePathKraus_gram P next start count past)

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalGraphCipherFrame


set_option autoImplicit false
set_option maxHeartbeats 7500000
set_option maxRecDepth 12000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate2_W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- At the actual cut a change to the copied secret decoded letter or
the clear factor preserves the full original ciphertext and charges. -/
theorem mbqcOriginalRosterCoherentAdvance_cipherFrame {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (u v : MBQCOriginalRosterCoherentSide n plans S k)
    (hCipher : u.cipher = v.cipher) (hCharge : u.charge = v.charge)
    (q : cvqcPrivate2_W (mbqcOriginalRosterCuts plans S cap mode step k) × cvqcPrivate2_W (mbqcOriginalRosterCuts plans S cap mode step k))
    (d d' : cvqcPrivate2_W (mbqcOriginalRosterCuts plans S cap mode step k)) (b : Bool) :
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle k
    (advance u q d b).cipher = (advance v q d' b).cipher ∧ (advance u q d b).charge = (advance v q d' b).charge := by
  intro advance
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let C := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  have hCut : D = C := by unfold D C; rw [mbqcOriginalRosterCuts,dif_pos hk]
  let L : C.CoherentLaw (raw k) := ⟨mbqcOriginalRosterCutAt_coherentAdvance plans hk cap mode (step k) (raw k),
    nativeMBQCOriginalRosterCutAt_coherentAverage plans hk cap mode (step k) (raw k)⟩
  have hTransport (X : MBQCOriginalRosterCut plans S k (step k)) (he : X = C)
      (a : X.Angle) (q₀ : cvqcPrivate2_W X × cvqcPrivate2_W X) (d₀ d₁ : cvqcPrivate2_W X) :
      let advance := (he.symm ▸ L : X.CoherentLaw (raw k)).nextSide a
      (advance u q₀ d₀ b).cipher = (advance v q₀ d₁ b).cipher ∧
        (advance u q₀ d₀ b).charge = (advance v q₀ d₁ b).charge := by
    subst X
    exact mbqcOriginalRosterCutAt_coherentCipherFrame plans hk cap mode (step k) (raw k)
      a u v hCipher hCharge q₀ d₀ d₁ b
  unfold advance mbqcOriginalRosterCoherentAdvance
  simp only [dif_pos hk]
  exact hTransport D hCut (angle k) q d d'

/-- Over the entire actual original graph raw history, the paired
ciphertext and source charge depend only on the public angle, Pauli
and Fourier tapes. All secret decoded tapes yield the same coefficient. -/
theorem mbqcOriginalRosterDecodedWords_cipherFrame {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (u v : MBQCOriginalRosterCoherentSide n plans S k)
    (hCipher : u.cipher = v.cipher) (hCharge : u.charge = v.charge) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let advance := mbqcOriginalRosterCoherentAdvance plans cap mode step raw angle
    ∀ (q : FutureUseMasks m k h) (d d' : MBQCOriginalDecodedWords m k h)
      (b : MBQCOriginalCopyChoices (fun _ => Bool) k h),
        let left := mbqcOriginalDecodedWordsRun m advance k h q d b u
        let right := mbqcOriginalDecodedWordsRun m advance k h q d' b v
        left.cipher = right.cipher ∧ left.charge = right.charge := by
  induction h generalizing k with
  | zero => intro m advance q d d' b; exact ⟨hCipher,hCharge⟩
  | succ h ih =>
    intro m advance q d d' b
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    obtain ⟨d',ds'⟩ := d'
    obtain ⟨b,bs⟩ := b
    let L := advance k u q d b
    let R := advance k v q d' b
    have hk : k < mbqcPlanEdgeRounds plans := by omega
    obtain ⟨hFrame,hTable⟩ := mbqcOriginalRosterCoherentAdvance_cipherFrame plans hk cap mode step raw angle
      u v hCipher hCharge q d d' b
    exact ih (k+1) (by omega) L R hFrame hTable qs ds ds' bs

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRecordedTerminalModel


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12500

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript Distillation CCZInjection
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate3_I (plans : List MBQCCopyPlan) := Fin plans.length
private abbrev cvqcPrivate3_R (plans : List MBQCCopyPlan) (i : cvqcPrivate3_I plans) := Fin plans[i].shape.rows
private abbrev cvqcPrivate3_W {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*} {s : RoundStep n}
    (D : MBQCOriginalRosterCut plans S k s) := NativeMeasuredWord D.width

/-- The charged clear factor of one original copy on its true
terminal rows, with its whole private decoded word retained in a
common basis. Rejected native records have zero amplitude. -/
def mbqcOriginalRosterRecordedTerminalFactor {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : cvqcPrivate3_I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j) × cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b : ℕ → Bool) (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (i : cvqcPrivate3_I plans) (hCols : 0 < plans[i].shape.columns) (v : MBQCOriginalCopyFactor plans k i) :
    let m j := (mbqcOriginalRosterCuts plans S cap mode step j).width
    let owner := mbqcOriginalGraphRecordOwner plans
    (MBQCOriginalCopyChoices (fun j => MBQCOriginalAddressedWord owner m j i) k h × (cvqcPrivate3_R plans i → Bool)) → ℂ :=
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let m j := (D j).width
  let owner := mbqcOriginalGraphRecordOwner plans
  let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli b
  decodedCopyVector (fun d => decide (mbqcOriginalAddressedRecordPass owner m (fun j => (D j).accept) i k h d))
    (fun d => mbqcOriginalRosterTerminalCopyFactor plans hEnd i hCols
      (mbqcOriginalAddressedRecordRun owner m next i k h d v))

/-- The actual local factor has norm at most its incoming norm, with
its original admitted decoded record retained and its clear
terminal gauge and coordinate transition included. -/
theorem mbqcOriginalRosterRecordedTerminalFactor_mass_le {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : cvqcPrivate3_I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j) × cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (i : cvqcPrivate3_I plans) (hCols : 0 < plans[i].shape.columns) (v : MBQCOriginalCopyFactor plans k i) :
    bornWeight (mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b hEnd i hCols v) ≤
      bornWeight v.clear := by
  unfold mbqcOriginalRosterRecordedTerminalFactor
  dsimp only
  rw [bornWeight_decodedCopyVector]
  simp only [mbqcOriginalRosterTerminalCopyFactor_mass]
  have h := mbqcOriginalRosterRecordedCopy_mass_le plans cap mode step raw angle pauli b k h hTime i v
  simpa only [bornWeight_decodedCopyVector] using h

/-- The two Fourier arms have equal recorded terminal factors on the
same actual clear inputs and supported choices outside the union of
their damaged original source copies. -/
theorem mbqcOriginalRosterRecordedTerminalFactor_agrees {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : cvqcPrivate3_I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j) × cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b b' : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : cvqcPrivate3_I plans, 0 < plans[i].shape.columns)
    (damagedLeft damagedRight : Finset (cvqcPrivate3_I plans))
    (left right : ∀ i, MBQCOriginalCopyFactor plans k i)
    (hInit : ∀ i ∉ damagedLeft ∪ damagedRight, left i = right i)
    (hBit : ∀ i ∉ damagedLeft ∪ damagedRight, ∀ j, k ≤ j → j < k+h →
      mbqcOriginalGraphRecordOwner plans j = some i → b j = b' j) :
    ∀ i ∉ damagedLeft ∪ damagedRight,
      mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b hEnd i (hCols i) (left i) =
        mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b' hEnd i (hCols i) (right i) := by
  intro i hi
  have h := mbqcOriginalRosterRecordedTerminalCopy_agrees plans cap mode step raw angle pauli b b' hTime hEnd hCols
    damagedLeft damagedRight left right hInit hBit i hi
  unfold mbqcOriginalRosterRecordedTerminalFactor
  dsimp only
  apply congrArg (decodedCopyVector _)
  exact funext h

/-- Odd parts on an initially uncharged copy annihilate its entire
original recorded terminal factor. This holds on the whole private
record, including original rejected rows. -/
theorem mbqcOriginalRosterRecordedTerminalFactor_clean_odd {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : cvqcPrivate3_I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j) × cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j))
    (bit : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (i : cvqcPrivate3_I plans) (hCols : 0 < plans[i].shape.columns) (v : MBQCOriginalCopyFactor plans k i) (hv : v.charge = 0)
    (hOdd : ∃ j, k ≤ j ∧ j < k+h ∧ mbqcOriginalGraphRecordOwner plans j = some i ∧ bit j = true) :
    mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli bit hEnd i hCols v = 0 := by
  let D := mbqcOriginalRosterCuts plans S cap mode step
  let m j := (D j).width
  let owner := mbqcOriginalGraphRecordOwner plans
  let next := mbqcOriginalRecordedFactorAdvance plans cap mode step raw angle pauli bit
  funext ⟨d,p⟩
  let accepted := mbqcOriginalAddressedRecordPass owner m (fun j => (D j).accept) i k h d
  let out := mbqcOriginalAddressedRecordRun owner m next i k h d v
  change (if decide accepted then mbqcOriginalRosterTerminalCopyFactor plans hEnd i hCols out p else 0) = 0
  by_cases hPass : accepted
  · have hClean := mbqcOriginalRosterRecordedCopy_clean plans cap mode step raw angle pauli bit i k h hTime v hv d hPass
    have hZero : out.clear = 0 := hClean.2 (Or.inr hOdd)
    rw [if_pos (decide_eq_true hPass)]
    let E := mbqcOriginalRosterTerminalVertex plans hEnd i hCols
    have hCleanWord : (fun p : cvqcPrivate3_R plans i → Bool => out.clear (p ∘ E)) = 0 := by
      rw [hZero]
      rfl
    change (mbqcOriginalTerminalCopyGauge (out.charge ∘ E.symm) *ᵥ (fun p => out.clear (p ∘ E))) p = 0
    rw [hCleanWord,Matrix.mulVec_zero]
    rfl
  · exact if_neg (fun hp => hPass (of_decide_eq_true hp))

/-- Source charge confined to the two original damaged sets makes
the recorded copy factors agree outside their union on each
nonzero pair. The only discarded pair choices have a zero local
factor and hence give a zero clear product. -/
theorem mbqcOriginalRosterRecordedTerminalFactor_clean_agrees {n k h : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ)
    (mode : cvqcPrivate3_I plans → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (raw : ∀ j, Qubits (step j).outW.length)
    (angle : ∀ j, (mbqcOriginalRosterCuts plans S cap mode step j).Angle)
    (pauli : ∀ j, cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j) × cvqcPrivate3_W (mbqcOriginalRosterCuts plans S cap mode step j))
    (b b' : ℕ → Bool) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (hEnd : mbqcPlanEdgeRounds plans ≤ physicalReadPathEnd k h)
    (hCols : ∀ i : cvqcPrivate3_I plans, 0 < plans[i].shape.columns)
    (damagedLeft damagedRight : Finset (cvqcPrivate3_I plans)) (left right : ∀ i, MBQCOriginalCopyFactor plans k i)
    (hInitial : ∀ i ∉ damagedLeft ∪ damagedRight, (left i).clear = (right i).clear ∧
      (left i).charge = 0 ∧ (right i).charge = 0) :
    let a i := mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b hEnd i (hCols i) (left i)
    let c i := mbqcOriginalRosterRecordedTerminalFactor plans cap mode step raw angle pauli b' hEnd i (hCols i) (right i)
    (∀ i, a i ≠ 0) → (∀ i, c i ≠ 0) → ∀ i ∉ damagedLeft ∪ damagedRight, a i = c i := by
  intro a c hA hC
  have hInit (i : cvqcPrivate3_I plans) (hi : i ∉ damagedLeft ∪ damagedRight) : left i = right i := by
    obtain ⟨hClear,hLeft,hRight⟩ := hInitial i hi
    cases hL : left i with
    | mk ψ f =>
      cases hR : right i with
      | mk φ g =>
        simp only [hL,hR] at hClear hLeft hRight
        exact congrArg₂ (MBQCOriginalCopyFactor.mk (plans := plans) (k := k) (i := i)) hClear (hLeft.trans hRight.symm)
  have hBit (i : cvqcPrivate3_I plans) (hi : i ∉ damagedLeft ∪ damagedRight) (j : ℕ) (hJ : k ≤ j) (hj : j < k+h)
      (hOwner : mbqcOriginalGraphRecordOwner plans j = some i) : b j = b' j := by
    obtain ⟨_,hLeft,hRight⟩ := hInitial i hi
    have hB : b j = false := by
      by_contra hb
      exact hA i (mbqcOriginalRosterRecordedTerminalFactor_clean_odd plans cap mode step raw angle pauli b hTime hEnd
        i (hCols i) (left i) hLeft ⟨j,hJ,hj,hOwner,Bool.eq_true_of_not_eq_false hb⟩)
    have hB' : b' j = false := by
      by_contra hb
      exact hC i (mbqcOriginalRosterRecordedTerminalFactor_clean_odd plans cap mode step raw angle pauli b' hTime hEnd
        i (hCols i) (right i) hRight ⟨j,hJ,hj,hOwner,Bool.eq_true_of_not_eq_false hb⟩)
    exact hB.trans hB'.symm
  exact mbqcOriginalRosterRecordedTerminalFactor_agrees plans cap mode step raw angle pauli b b' hTime hEnd hCols
    damagedLeft damagedRight left right hInit hBit

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterRealHistory


set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 9970

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation MBQCRealTrajectory
open scoped Classical Matrix

noncomputable section

namespace MBQCOriginalRosterRealRecords

variable {plans : List MBQCCopyPlan} (T : MBQCOriginalRosterRealRecords plans)

private abbrev cvqcPrivate4_Label {n k : ℕ} {S : Type*} {step : RoundStep n} (D : MBQCOriginalRosterCut plans S k step) :=
  NativeMeasuredWord D.width × NativeMeasuredWord D.width
private abbrev cvqcPrivate4_Word {n k : ℕ} {S : Type*} {step : RoundStep n} (D : MBQCOriginalRosterCut plans S k step) :=
  NativeMeasuredWord D.width

private theorem cvqcPrivate4_rosterCut_at {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) :
    mbqcOriginalRosterCuts plans S cap mode step k = mbqcOriginalRosterCutAt plans S hk cap mode (step k) := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]

/-- Read the original Pauli and decoder labels at one global measured
clock in the logical copy's exact local cut chart. -/
def stepAgreesAt {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (good : Fin plans.length → Prop)
    (q : cvqcPrivate4_Label (mbqcOriginalRosterCuts plans S cap mode step k))
    (d : cvqcPrivate4_Word (mbqcOriginalRosterCuts plans S cap mode step k)) : Prop :=
  ∀ hk : k < mbqcPlanEdgeRounds plans, good (mbqcOriginalEdgeCopy plans hk) →
    T.stepAgrees (S := S) hk cap mode (step k) ((congrArg cvqcPrivate4_Label (cvqcPrivate4_rosterCut_at hk cap mode step)).mp q)
      ((congrArg cvqcPrivate4_Word (cvqcPrivate4_rosterCut_at hk cap mode step)).mp d)

/-- The whole native decoded history agrees with the logical real-copy
records at exactly the original participating measured cuts. -/
def historyAgrees {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (good : Fin plans.length → Prop) :
    (k h : ℕ) →
      FutureUseMasks (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width) k h →
      NativeFramedOutcomes (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).width)
        (fun j => (mbqcOriginalRosterCuts plans S cap mode step j).accept) k h → Prop
  | _,0,_,_ => True
  | k,h+1,q,d => T.stepAgreesAt (S := S) cap mode step good q.1 d.1.val ∧
      historyAgrees (S := S) cap mode step good (k+1) h q.2 d.2

private theorem cvqcPrivate4_clearStep_reindex {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (s : RoundStep n)
    (good : Fin plans.length → Prop)
    (hMode : ∀ j, good j → mode j = fun a b => .real (T.angles j a b))
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (hInput : ∀ j, good j → u j = T.factor k j)
    (D : MBQCOriginalRosterCut plans S k s) (hD : D = mbqcOriginalRosterCutAt plans S hk cap mode s)
    (q : cvqcPrivate4_Label D) (d : cvqcPrivate4_Word D)
    (hTrace : good (mbqcOriginalEdgeCopy plans hk) →
      T.stepAgrees (S := S) hk cap mode s ((congrArg cvqcPrivate4_Label hD).mp q) ((congrArg cvqcPrivate4_Word hD).mp d)) :
    ∃ v : ∀ j, MBQCOriginalRosterCopyWords plans (k+1) j → ℂ,
      D.clear (mbqcOriginalRosterClearProduct u η) q d = mbqcOriginalRosterClearProduct v η ∧
      ∀ j, good j → v j = T.factor (k+1) j := by
  subst D
  exact T.clearStep hk cap mode s good hMode u η hInput q d hTrace

/-- Every complete original accepted decoded path realizes all of its
unaffected real-copy factors together, alongside arbitrary other native
copy factors and the unchanged reference. -/
theorem clearPath {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (good : Fin plans.length → Prop) (hMode : ∀ j, good j → mode j = fun a b => .real (T.angles j a b))
    (k h : ℕ) (hTime : k+h ≤ mbqcPlanEdgeRounds plans)
    (u : ∀ j, MBQCOriginalRosterCopyWords plans k j → ℂ) (η : S → ℂ)
    (hInput : ∀ j, good j → u j = T.factor k j) :
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h),
      T.historyAgrees (S := S) cap mode step good k h q d →
      ∃ v : ∀ j, MBQCOriginalRosterCopyWords plans (physicalReadPathEnd k h) j → ℂ,
        nativeFramedClearPath accept (fun j => (D j).clear) k h q d (mbqcOriginalRosterClearProduct u η) =
          mbqcOriginalRosterClearProduct v η ∧
        ∀ j, good j → v j = T.factor (physicalReadPathEnd k h) j := by
  induction h generalizing k with
  | zero =>
    intro D m accept q d _
    exact ⟨u,rfl,hInput⟩
  | succ h ih =>
    intro D m accept q d hTrace
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    have hk : k < mbqcPlanEdgeRounds plans := by omega
    have hOne : T.stepAgreesAt (S := S) cap mode step good q d.val := hTrace.1
    have hTail : T.historyAgrees (S := S) cap mode step good (k+1) h qs ds := hTrace.2
    obtain ⟨v,hV,hState⟩ := T.cvqcPrivate4_clearStep_reindex hk cap mode (step k) good hMode u η hInput
      (D k) (cvqcPrivate4_rosterCut_at hk cap mode step) q d.val (hOne hk)
    obtain ⟨w,hW,hGood⟩ := ih (k+1) (by omega) v hState qs ds hTail
    refine ⟨w,?_,hGood⟩
    change nativeFramedClearPath accept (fun j => (D j).clear) (k+1) h qs ds
      ((D k).clear (mbqcOriginalRosterClearProduct u η) q d.val) = _
    rw [hV]
    exact hW

private theorem cvqcPrivate4_terminalVertex_row {k : ℕ} (hk : mbqcPlanEdgeRounds plans ≤ k)
    (j : Fin plans.length) (hc : 0 < plans[j].shape.columns) (v : MBQCOriginalRosterVertex plans k j) :
    (mbqcOriginalRosterTerminalVertex plans hk j hc v).val = v.val.1.val := by
  let edges := brickworkEdges plans[j].shape.rows plans[j].shape.columns
  have ht : edges.take (mbqcOriginalCopyProgress plans k j) = edges := by
    rw [mbqcOriginalCopyProgress_terminal plans hk j]
    exact List.take_length
  change (((Equiv.cast (congrArg (MBQCOriginalLiveVertex plans[j].shape.rows plans[j].shape.columns) ht)) v).val.1).val = _
  exact congrArg (fun z : Fin plans[j].shape.rows × Fin plans[j].shape.columns => z.1.val)
    (mbqcOriginalLiveCast_address ht v)

private theorem cvqcPrivate4_realCopyTerminal {rows cols k : ℕ} (hk : k = (brickworkEdges rows cols).length)
    (hc : 0 < cols) (angle : ℕ → ℕ → ZMod 8) (u : QState rows)
    (flip sign decoded : Fin rows → Fin cols → Bool) (p : MBQCOriginalCopyBasis rows cols Unit k) :
    mbqcOriginalRealLive hc (mbqcOriginalRealLogicalPrefix angle flip sign decoded u k) p =
      mbqcOriginalRealLogicalPrefix angle flip sign decoded u (brickworkEdges rows cols).length
        (fun row => p.1 (mbqcOriginalRealFront rows cols k hc row)) := by
  subst k
  exact mbqcOriginalRealLive_terminal hc _ p

/-- At the original retained terminal bank the real factor is exactly
its completed logical circuit, with the same physical row chart. -/
theorem factor_terminal {k : ℕ} (hk : mbqcPlanEdgeRounds plans ≤ k) (j : Fin plans.length)
    (p : Fin plans[j].shape.rows → Bool) :
    let hCol := T.positiveColumns j
    let E := mbqcOriginalRosterTerminalVertex plans hk j hCol
    T.factor k j (p ∘ E) =
      mbqcOriginalRealLogicalPrefix (T.angles j) (T.flip j) (T.sign j) (T.decoded j) (T.input j)
        (brickworkEdges plans[j].shape.rows plans[j].shape.columns).length p := by
  intro hc E
  let r := mbqcOriginalCopyProgress plans k j
  have hEnd := mbqcOriginalCopyProgress_terminal plans hk j
  have hTerminal := cvqcPrivate4_realCopyTerminal hEnd hc (T.angles j) (T.input j) (T.flip j) (T.sign j) (T.decoded j) (p ∘ E,())
  change T.factor k j (p ∘ E) = _ at hTerminal
  have hRows : (fun i : Fin plans[j].shape.rows =>
      (p ∘ E) (mbqcOriginalRealFront plans[j].shape.rows plans[j].shape.columns r hc i)) = p := by
    funext i
    change p (E (mbqcOriginalRealFront plans[j].shape.rows plans[j].shape.columns r hc i)) = p i
    congr 1
    exact Fin.ext (cvqcPrivate4_terminalVertex_row hk j hc _)
  rw [hTerminal,hRows]

end MBQCOriginalRosterRealRecords

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalStrictRecordEquiv


set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 11000

namespace QSampVerif

open QAlgorithms NativeFixedTranscript CCZInjection Distillation
open scoped Classical

noncomputable section

private abbrev cvqcPrivate5_W (m : ℕ → ℕ) (j : ℕ) := NativeMeasuredWord (m j)

/-- Reindex the original sequence of strict decoded subtypes as
one full native tape satisfying the same exact checks. -/
def mbqcOriginalStrictRecordEquiv (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate5_W m j)) :
    (k h : ℕ) → NativeFramedOutcomes m accept k h ≃
      {d : MBQCOriginalDecodedWords m k h // mbqcOriginalDecodedWordsPass m accept k h d}
  | _,0 => {
      toFun := fun u => ⟨u,trivial⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => Subtype.eta _ _ }
  | k,h+1 => by
    let e := mbqcOriginalStrictRecordEquiv m accept (k+1) h
    change (↥(accept k) × NativeFramedOutcomes m accept (k+1) h) ≃
      {d : cvqcPrivate5_W m k × MBQCOriginalDecodedWords m (k+1) h // d.1 ∈ accept k ∧
        mbqcOriginalDecodedWordsPass m accept (k+1) h d.2}
    exact ((Equiv.refl _).prodCongr e).trans Equiv.subtypeProdEquivProd.symm

/-- Forgetting only the strict subtype proofs from a native recorded
row reproduces its exact full chronological original string. -/
theorem mbqcOriginalStrictRecordEquiv_succ {m : ℕ → ℕ} {accept : ∀ j, Finset (cvqcPrivate5_W m j)}
    (k h : ℕ) (d : ↥(accept k)) (t : NativeFramedOutcomes m accept (k+1) h) :
    (mbqcOriginalStrictRecordEquiv m accept k (h+1) (d,t)).val =
      (d.val,(mbqcOriginalStrictRecordEquiv m accept (k+1) h t).val) := rfl

/-- The physical strict decoded path equals the full-word evaluator on
the same native private record. The proof parameter does not change
any carried quantum operator. -/
theorem nativeOriginalCoherentSidePath_eq_decodedWordsRun {X : ℕ → Type*} (m : ℕ → ℕ)
    (accept : ∀ j, Finset (cvqcPrivate5_W m j)) (next : ∀ j, X j → cvqcPrivate5_W m j × cvqcPrivate5_W m j → cvqcPrivate5_W m j → Bool → X (j+1))
    (k h : ℕ) (q : FutureUseMasks m k h) (d : NativeFramedOutcomes m accept k h)
    (b : MBQCOriginalCopyChoices (fun _ => Bool) k h) (u : X k) :
    nativeOriginalCoherentSidePath m accept next k h q d b u =
      mbqcOriginalDecodedWordsRun m next k h q (mbqcOriginalStrictRecordEquiv m accept k h d).val b u := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    obtain ⟨q,qs⟩ := q
    obtain ⟨d,ds⟩ := d
    obtain ⟨b,bs⟩ := b
    exact ih (k+1) qs ds bs (next k u q d.val b)

/-- The accepted physical decoded record average is identical to the
underlying complete record sum with its exact local masking. -/
theorem mbqcOriginalStrictRecord_sum {M : Type*} [AddCommMonoid M]
    (m : ℕ → ℕ) (accept : ∀ j, Finset (cvqcPrivate5_W m j)) (k h : ℕ)
    (weight : MBQCOriginalDecodedWords m k h → M) :
    (∑ d : NativeFramedOutcomes m accept k h, weight (mbqcOriginalStrictRecordEquiv m accept k h d).val) =
      ∑ d : MBQCOriginalDecodedWords m k h, if mbqcOriginalDecodedWordsPass m accept k h d then weight d else 0 := by
  rw [(mbqcOriginalStrictRecordEquiv m accept k h).sum_comp (fun d => weight d.val)]
  rw [← Finset.sum_filter,← Finset.sum_subtype_eq_sum_filter,Finset.subtype_univ]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalTerminalSelectedKets


set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 10500

namespace QSampVerif

open QAlgorithms NativeFixedTranscript MBQCPadWord
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate6_Drop {A I : Type*} (e : A ↪ I) := {i : I // i ∉ Set.range e}
private abbrev cvqcPrivate6_Basis (I S : Type*) := (I → Bool) × S

/-- The original selected clear branch on a fixed discarded plaintext
record. The original retained rows and external spectator are unchanged. -/
def mbqcOriginalTerminalSelectedClear {A I S : Type*} [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (ψ : cvqcPrivate6_Basis I S → ℂ) (f : I → MBQCOriginalKeyCharacter)
    (z : cvqcPrivate6_Drop e → Bool) : cvqcPrivate6_Basis A S → ℂ :=
  fun a => (mbqcOriginalTerminalCharacterGauge (S := S) f *ᵥ ψ) ((mbqcOriginalTerminalSelectionBasis e S).symm (z,a))

private theorem cvqcPrivate6_selectedTrace_vecMulVec {A B : Type*} [Fintype A]
    (u v : A × B → ℂ) :
    mbqcOriginalSelectedTrace (Matrix.vecMulVec u (star v)) =
      ∑ a : A, Matrix.vecMulVec (fun b => u (a,b)) (star (fun b => v (a,b))) := by
  ext x y
  simp only [mbqcOriginalSelectedTrace,Matrix.of_apply,Matrix.vecMulVec_apply,Matrix.sum_apply,Pi.star_apply]

private theorem cvqcPrivate6_selected_dyad_action {A O : Type*} [Fintype A]
    (G H : Matrix O A ℂ) (P : Matrix A A ℂ) (u v : A → ℂ) :
    G * (P * Matrix.vecMulVec u (star v) * Pᴴ) * Hᴴ =
      Matrix.vecMulVec (G *ᵥ (P *ᵥ u)) (star (H *ᵥ (P *ᵥ v))) := by
  simp only [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- The precise original selected continuation carries two distinct
discarded records. The averaged ciphertext basis label determines its
shared rectangular operator, and the traced clear record determines
both sides' retained plaintext. Both records are summed coherently with
the same full physical original replies and surviving private pad. -/
theorem mbqcOriginalTerminalSelectedCoherentAt_kets {A I S O : Type*}
    [Fintype A] [Fintype I] [DecidableEq I] [Fintype S] [DecidableEq S]
    (e : A ↪ I) (τ : I → ZMod 4) (p : A → ZMod 2 × ZMod 2) (aux : Matrix S S ℂ)
    (G H : Matrix O (cvqcPrivate6_Basis I S) ℂ) (ψ φ : cvqcPrivate6_Basis I S → ℂ) (f g : I → MBQCOriginalKeyCharacter) :
    let _ : Fintype (cvqcPrivate6_Drop e) := Fintype.ofFinite _
    let _ : DecidableEq (cvqcPrivate6_Drop e) := Classical.decEq _
    let P := mbqcOriginalTerminalBankPauli p aux
    let L := mbqcOriginalTerminalSelectedOperator e τ G f
    let R := mbqcOriginalTerminalSelectedOperator e τ H g
    mbqcOriginalTerminalSelectedCoherentAt e τ p aux G H ψ φ f g =
      ∑ z : cvqcPrivate6_Drop e → Bool, ∑ a : cvqcPrivate6_Drop e → Bool,
        Matrix.vecMulVec (L z *ᵥ (P *ᵥ mbqcOriginalTerminalSelectedClear e ψ f a))
          (star (R z *ᵥ (P *ᵥ mbqcOriginalTerminalSelectedClear e φ g a))) := by
  intro _ _ P L R
  let E := mbqcOriginalTerminalSelectionBasis e S
  let u := (mbqcOriginalTerminalCharacterGauge (S := S) f *ᵥ ψ) ∘ E.symm
  let v := (mbqcOriginalTerminalCharacterGauge (S := S) g *ᵥ φ) ∘ E.symm
  let ρ := mbqcOriginalSelectedTrace (Matrix.vecMulVec u (star v))
  change (∑ z : cvqcPrivate6_Drop e → Bool, L z * (P * ρ * Pᴴ) * (R z)ᴴ) = _
  rw [show ρ = _ from cvqcPrivate6_selectedTrace_vecMulVec u v]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Matrix.mul_sum,Matrix.sum_mul,Matrix.mul_sum,Matrix.sum_mul]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  exact cvqcPrivate6_selected_dyad_action (L z) (R z) P _ _

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCOriginalRosterTraceLabels


set_option autoImplicit false
set_option maxHeartbeats 7200000
set_option maxRecDepth 9970

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript CCZInjection Distillation
open scoped Classical

noncomputable section

private abbrev cvqcPrivate7_W := NativeMeasuredWord

private def cvqcPrivate7_oneBit {m : ℕ} (h : m = 1) (q : cvqcPrivate7_W m) : Bool :=
  decide (q ((finCongr h).symm 0) = 1)

private theorem cvqcPrivate7_oneBit_cast {a b : ℕ} (e : a = b) (h : b = 1) (q : cvqcPrivate7_W a) :
    cvqcPrivate7_oneBit h ((Equiv.cast (congrArg cvqcPrivate7_W e)) q) = cvqcPrivate7_oneBit (e.trans h) q := by
  subst b
  rfl

private theorem cvqcPrivate7_oneBit_measureChart {m : ℕ} (h : m = 1) (q : cvqcPrivate7_W m) :
    nativeMBQCMeasuredBit ((Equiv.cast (congrArg cvqcPrivate7_W h)) q) = cvqcPrivate7_oneBit h q := by
  subst m
  rfl

/-- A verified horizontal address is precisely its original measured
clock, with no renumbering around the vertical graph rounds. -/
theorem mbqcOriginalRosterSiteClock_at {k : ℕ} (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans)
    (r c : ℕ)
    (edge : let i := mbqcOriginalEdgeCopy plans hk
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal r c)) :
    let i := mbqcOriginalEdgeCopy plans hk
    let v := mbqcOriginalHorizontalLeft edge
    mbqcOriginalRosterSiteClock plans i (v.val.1,⟨v.val.2.val,by
      have hIn := (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,edge⟩)).2.2.2
      change c+1 < plans[i].shape.columns at hIn
      change c < _
      omega⟩) = k := by
  intro i v
  let sizes := mbqcOriginalEdgeSizes plans
  let off := (mbqcCopyAtRound sizes k).2
  have hr : r < plans[i].shape.rows := v.val.1.isLt
  have hc : c+1 < plans[i].shape.columns :=
    (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,edge⟩)).2.2.2
  have hRound : off = brickworkHorizontalRound plans[i].shape.rows r c :=
    brickworkHorizontalRound_of_index hr hc edge
  have hOff := mbqcCopyAtRound_offset sizes k
  have hPre := mbqcCopyAtRound_prefix_le sizes k
  change off = k-(sizes.take i.val).sum at hOff
  change (sizes.take i.val).sum ≤ k at hPre
  change (sizes.take i.val).sum + brickworkHorizontalRound plans[i].shape.rows r c = k
  omega

private theorem cvqcPrivate7_toCopyWidth {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n) :
    (mbqcOriginalRosterCuts plans S cap mode step k).width = (mbqcOriginalRosterCutAt plans S hk cap mode (step k)).width := by
  rw [mbqcOriginalRosterCuts,dif_pos hk]

/-- The measured Pauli array in the native roster chart, reindexed to
its canonical public geometry. -/
def mbqcOriginalRosterPublicReadWord {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (a : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width) (j : ℕ) :
    cvqcPrivate7_W (mbqcOriginalRosterGraphWidth plans j) :=
  (Equiv.cast (congrArg cvqcPrivate7_W (mbqcOriginalRosterCuts_public_width plans S cap mode step j))) (a j)

private theorem cvqcPrivate7_siteOneBit_at {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (a : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width) (r c : ℕ)
    (edge : let i := mbqcOriginalEdgeCopy plans hk
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal r c)) :
    let i := mbqcOriginalEdgeCopy plans hk
    let v := mbqcOriginalHorizontalLeft edge
    let vc : Fin (plans[i].shape.columns-1) := ⟨c,by
      have hIn := (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,edge⟩)).2.2.2
      change c+1 < plans[i].shape.columns at hIn
      omega⟩
    mbqcOriginalRosterSiteFlip plans
        (fun j => (mbqcOriginalRosterPublicReadWord (S := S) plans cap mode step a j,0)) i (v.val.1,vc) =
      nativeMBQCMeasuredBit (mbqcOriginalCopyHorizontalWord edge
        ((Equiv.cast (congrArg cvqcPrivate7_W (cvqcPrivate7_toCopyWidth (S := S) plans hk cap mode step))) (a k))) := by
  intro i v vc
  let j := mbqcOriginalRosterSiteClock plans i (v.val.1,vc)
  let width := mbqcOriginalRosterGraphWidth plans
  have hClock : j = k := mbqcOriginalRosterSiteClock_at plans hk r c edge
  let hPublic : width j = 1 := mbqcOriginalRosterSiteClock_width plans i (v.val.1,vc)
  let hCopy : (mbqcOriginalRosterCutAt plans S hk cap mode (step k)).width = 1 := by
    change mbqcOriginalCopyMeasuredWidth plans[i].shape.rows plans[i].shape.columns
      (mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2 = 1
    have hHere : (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? = some (.horizontal r c) := edge
    simp only [mbqcOriginalCopyMeasuredWidth,hHere]
  let book := mbqcOriginalRosterPublicReadWord (S := S) plans cap mode step a
  have hBitClock {x y : ℕ} (he : x = y) (hx : width x = 1) (hy : width y = 1) :
      cvqcPrivate7_oneBit hx (book x) = cvqcPrivate7_oneBit hy (book y) := by subst y; rfl
  let w := cvqcPrivate7_toCopyWidth (S := S) plans hk cap mode step
  change cvqcPrivate7_oneBit hPublic (book j) = nativeMBQCMeasuredBit ((Equiv.cast (congrArg cvqcPrivate7_W hCopy))
    ((Equiv.cast (congrArg cvqcPrivate7_W w)) (a k)))
  rw [hBitClock hClock hPublic (hClock ▸ hPublic),
    cvqcPrivate7_oneBit_measureChart hCopy ((Equiv.cast (congrArg cvqcPrivate7_W w)) (a k)),cvqcPrivate7_oneBit_cast w hCopy (a k)]
  exact cvqcPrivate7_oneBit_cast (mbqcOriginalRosterCuts_public_width plans S cap mode step k) (hClock ▸ hPublic) (a k)

/-- Collect the exact bit of one original read word at each real-copy
horizontal site, using the unshortened native graph address. -/
def mbqcOriginalRosterRealReadTable {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (a : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (j : Fin plans.length) (r : Fin plans[j].shape.rows) (c : Fin plans[j].shape.columns) : Bool :=
  if hc : c.val+1 < plans[j].shape.columns then
    mbqcOriginalRosterSiteFlip plans (fun k => (mbqcOriginalRosterPublicReadWord (S := S) plans cap mode step a k,0))
      j (r,⟨c.val,by omega⟩)
  else false

/-- The exact copied chronological record of each real original graph
copy. Its X history also defines the original public trap support. -/
def mbqcOriginalRosterRealRecords_ofTrace {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (angles : Fin plans.length → ℕ → ℕ → ZMod 8) (input : ∀ j : Fin plans.length, QState plans[j].shape.rows)
    (q : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width × cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (d : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width) : MBQCOriginalRosterRealRecords plans where
  positiveColumns := hCols
  angles := angles
  input := input
  flip := mbqcOriginalRosterRealReadTable (S := S) plans cap mode step (fun j => (q j).1)
  sign := mbqcOriginalRosterRealReadTable (S := S) plans cap mode step (fun j => (q j).2)
  decoded := mbqcOriginalRosterRealReadTable (S := S) plans cap mode step d

private theorem cvqcPrivate7_realReadTable_at {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (hk : k < mbqcPlanEdgeRounds plans) (cap : ℕ)
    (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode) (step : ℕ → RoundStep n)
    (a : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width) (r c : ℕ)
    (edge : let i := mbqcOriginalEdgeCopy plans hk
      (brickworkEdges plans[i].shape.rows plans[i].shape.columns)[(mbqcCopyAtRound (mbqcOriginalEdgeSizes plans) k).2]? =
        some (.horizontal r c)) :
    let i := mbqcOriginalEdgeCopy plans hk
    let v := mbqcOriginalHorizontalLeft edge
    mbqcOriginalRosterRealReadTable (S := S) plans cap mode step a i v.val.1 v.val.2 =
      nativeMBQCMeasuredBit (mbqcOriginalCopyHorizontalWord edge
        ((Equiv.cast (congrArg cvqcPrivate7_W (cvqcPrivate7_toCopyWidth (S := S) plans hk cap mode step))) (a k))) := by
  intro i v
  have hBound : v.val.2.val+1 < plans[i].shape.columns :=
    (brickworkEdges_inGrid _ _ (List.mem_iff_getElem?.mpr ⟨_,edge⟩)).2.2.2
  rw [mbqcOriginalRosterRealReadTable,dif_pos hBound]
  exact cvqcPrivate7_siteOneBit_at plans hk cap mode step a r c edge

private theorem cvqcPrivate7_rosterReadLabel_one {n k : ℕ} {plans : List MBQCCopyPlan} {S : Type*}
    {s : RoundStep n} {D E : MBQCOriginalRosterCut plans S k s} (h : D = E) (q : cvqcPrivate7_W D.width × cvqcPrivate7_W D.width) :
    let Q := (congrArg (fun D : MBQCOriginalRosterCut plans S k s => cvqcPrivate7_W D.width × cvqcPrivate7_W D.width) h).mp q
    let U := Equiv.cast (congrArg cvqcPrivate7_W (congrArg MBQCOriginalRosterCut.width h))
    Q = (U q.1,U q.2) := by
  subst E
  rfl

/-- The canonical native arrays supply the precise three real-copy
letters at every original measured graph clock. -/
theorem mbqcOriginalRosterRealRecords_ofTrace_stepAgrees {n k : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (angles : Fin plans.length → ℕ → ℕ → ZMod 8) (input : ∀ j : Fin plans.length, QState plans[j].shape.rows)
    (q : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width × cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (d : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width) (good : Fin plans.length → Prop) :
    let T := mbqcOriginalRosterRealRecords_ofTrace plans cap mode step hCols angles input q d
    T.stepAgreesAt (S := S) cap mode step good (q k) (d k) := by
  intro T hk _ r c edge
  let D := mbqcOriginalRosterCuts plans S cap mode step k
  let E := mbqcOriginalRosterCutAt plans S hk cap mode (step k)
  let i := mbqcOriginalEdgeCopy plans hk
  let v := mbqcOriginalHorizontalLeft edge
  let w := mbqcOriginalCopyHorizontalWord edge
  let hDE : D = E := by unfold D mbqcOriginalRosterCuts; rw [dif_pos hk]
  let U := Equiv.cast (congrArg cvqcPrivate7_W (cvqcPrivate7_toCopyWidth (S := S) plans hk cap mode step))
  let Q := (congrArg (fun D : MBQCOriginalRosterCut plans S k (step k) => cvqcPrivate7_W D.width × cvqcPrivate7_W D.width) hDE).mp (q k)
  change T.flip i v.val.1 v.val.2 = nativeMBQCMeasuredBit (w Q.1) ∧
    T.sign i v.val.1 v.val.2 = nativeMBQCMeasuredBit (w Q.2) ∧
    T.decoded i v.val.1 v.val.2 = nativeMBQCMeasuredBit (w (U (d k)))
  rw [show Q = (U (q k).1,U (q k).2) from cvqcPrivate7_rosterReadLabel_one hDE (q k)]
  exact ⟨cvqcPrivate7_realReadTable_at plans hk cap mode step (fun j => (q j).1) r c edge,
    cvqcPrivate7_realReadTable_at plans hk cap mode step (fun j => (q j).2) r c edge,
    cvqcPrivate7_realReadTable_at plans hk cap mode step d r c edge⟩

/-- Every complete native Pauli and decoder path yields its canonical
recorded real copy at every matched original site. -/
theorem mbqcOriginalRosterRealRecords_ofTrace_historyAgrees {n : ℕ} {S : Type*} [Fintype S] [DecidableEq S]
    (plans : List MBQCCopyPlan) (cap : ℕ) (mode : Fin plans.length → ℕ → ℕ → MBQCHorizontalMode)
    (step : ℕ → RoundStep n) (hCols : ∀ j : Fin plans.length, 0 < plans[j].shape.columns)
    (angles : Fin plans.length → ℕ → ℕ → ZMod 8) (input : ∀ j : Fin plans.length, QState plans[j].shape.rows)
    (q : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width × cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width)
    (d : ∀ j, cvqcPrivate7_W (mbqcOriginalRosterCuts plans S cap mode step j).width) (good : Fin plans.length → Prop)
    (k h : ℕ) :
    let T := mbqcOriginalRosterRealRecords_ofTrace plans cap mode step hCols angles input q d
    let D := mbqcOriginalRosterCuts plans S cap mode step
    let m j := (D j).width
    let accept j := (D j).accept
    ∀ (p : FutureUseMasks m k h) (read : NativeFramedOutcomes m accept k h),
      mbqcFramedTraceAgrees q d k h p read → T.historyAgrees (S := S) cap mode step good k h p read := by
  intro T D m accept p read hTrace
  induction h generalizing k with
  | zero => exact trivial
  | succ h ih =>
    obtain ⟨p,ps⟩ := p
    obtain ⟨read,reads⟩ := read
    obtain ⟨hp,hRead,hTail⟩ := hTrace
    refine ⟨?_,ih (k+1) ps reads hTail⟩
    rw [← hp,← hRead]
    exact mbqcOriginalRosterRealRecords_ofTrace_stepAgrees plans cap mode step hCols angles input q d good

end

end QSampVerif

end


