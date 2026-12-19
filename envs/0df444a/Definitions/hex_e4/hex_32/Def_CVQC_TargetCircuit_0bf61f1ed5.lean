-- Prove2me | Definitions.hex_e4.hex_32.Def_CVQC_TargetCircuit_0bf61f1ed5
-- name    : CVQC_TargetCircuit_0bf61f1ed5
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T20:22:15.355469+00:00
-- url     : https://prove2.me/theorems/e4325e1a-02a7-54a5-b74f-ea9081aadb91
-- title:
--   Target Terminal Pauli Chart
-- statement:
--   - **Target Terminal Pauli Chart.** The literal terminal row has precisely one authenticated packet at its actual width in the native chronological read tape.
--   - **Target Terminal Pauli Rows.** Group the terminal Z clear rows at a fixed original arbitrary response and Pauli history. The returned matrix still uses the full ciphertext map of that history and its surviving work registers.
--   - **Target Terminal Deletion.** A terminal boundary keeps the unread output packets and exactly the same external reference. No measured output packet stays in this chart.
--   - **Target Gate Matrices.** The original H pad transport in next-gate coordinates, preserving its unchanged future and retired reference.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetTerminalPauliChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalPauliChart.lean), [Lem_QSampVerif_ProtocolTargetTerminalPauliRows](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalPauliRows.lean), [Lem_QSampVerif_ProtocolTargetTerminalDeletion](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalDeletion.lean), [Lem_QSampVerif_ProtocolTargetGateMatrices](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGateMatrices.lean), [Lem_QSampVerif_ProtocolTargetTerminalBoundaryPads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalBoundaryPads.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalPauliChart.lean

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

import Definitions.hex_59.hex_6a.Def_CVQC_QuantumCircuits_3b7f762f12
import Definitions.hex_90.hex_aa.Def_CVQC_Authentication_93d760f659
import Definitions.hex_d5.hex_e6.Def_CVQC_TargetCircuit_d7fde49581
import Definitions.hex_3c.hex_c5.Def_CVQC_TargetCircuit_c63114bac8
import Definitions.hex_a4.hex_28.Def_CVQC_TargetCircuit_84803dd432


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalPauliChart


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8600
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation CCZInjection NativeFixedTranscript RealCompilerLayout
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate1_TerminalWidth (v : ℕ) := 3*7^v

private abbrev cvqcPrivate1_TerminalStart (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length

private theorem cvqcPrivate1_targetTerminalReadDescriptor (lam : ℕ) (C : TargetCircuit) (i : Fin C.outW.length) :
    (targetReadRounds lam C)[cvqcPrivate1_TerminalStart lam C+i.val]? = some (.terminalZ i.val) := by
  exact targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm i)

private def cvqcPrivate1_terminalReadPacketEquiv (v : ℕ) (d : Option TargetReadRound)
    {i : ℕ} (e : d = some (.terminalZ i)) : NativeMeasuredWord (targetRoundPadWidth v d) ≃ Report v :=
  (Equiv.arrowCongr (finCongr (congrArg (targetRoundPadWidth v) e)) (Equiv.refl (ZMod 2))).trans
    (useReportWord v).symm

/-- The literal terminal row has precisely one authenticated packet at
its actual width in the native chronological read tape. -/
def targetTerminalReadPacketEquiv (v lam : ℕ) (C : TargetCircuit) (i : Fin C.outW.length) :
    NativeMeasuredWord (targetReadPadWidth v lam C (cvqcPrivate1_TerminalStart lam C+i.val)) ≃ Report v :=
  cvqcPrivate1_terminalReadPacketEquiv v _ (cvqcPrivate1_targetTerminalReadDescriptor lam C i)

theorem targetTerminalReadPacketEquiv_symm_dot (v lam : ℕ) (C : TargetCircuit)
    (i : Fin C.outW.length) (x y : Report v) :
    (targetTerminalReadPacketEquiv v lam C i).symm x ⬝ᵥ
      (targetTerminalReadPacketEquiv v lam C i).symm y = x ⬝ᵥ y := by
  have h (d : Option TargetReadRound) (e : d = some (.terminalZ i.val)) :
      (cvqcPrivate1_terminalReadPacketEquiv v d e).symm x ⬝ᵥ (cvqcPrivate1_terminalReadPacketEquiv v d e).symm y = x ⬝ᵥ y := by
    subst d
    exact Equiv.sum_comp finProdFinEquiv.symm (fun p => x p * y p)
  exact h _ (cvqcPrivate1_targetTerminalReadDescriptor lam C i)

theorem targetTerminalReadPacketEquiv_symm_table (v lam : ℕ) (C : TargetCircuit)
    (i : Fin C.outW.length) (x : Report v) :
    let e : cvqcPrivate1_TerminalWidth v = targetReadPadWidth v lam C (cvqcPrivate1_TerminalStart lam C+i.val) :=
      congrArg (targetRoundPadWidth v) (cvqcPrivate1_targetTerminalReadDescriptor lam C i).symm
    (targetTerminalReadPacketEquiv v lam C i).symm x =
      (Equiv.cast (congrArg NativeMeasuredWord e)) (useReportWord v x) := by
  have h (d : Option TargetReadRound) (e : d = some (.terminalZ i.val)) :
      (cvqcPrivate1_terminalReadPacketEquiv v d e).symm x =
        (Equiv.cast (congrArg NativeMeasuredWord (congrArg (targetRoundPadWidth v) e.symm))) (useReportWord v x) := by
    subst d
    rfl
  exact h _ (cvqcPrivate1_targetTerminalReadDescriptor lam C i)

private theorem cvqcPrivate1_targetTerminalReadPacketEquiv_add (v lam : ℕ) (C : TargetCircuit) (i : Fin C.outW.length)
    (x y : NativeMeasuredWord (targetReadPadWidth v lam C (cvqcPrivate1_TerminalStart lam C+i.val))) :
    targetTerminalReadPacketEquiv v lam C i (x+y) =
      targetTerminalReadPacketEquiv v lam C i x + targetTerminalReadPacketEquiv v lam C i y := rfl

private theorem cvqcPrivate1_terminalReadPacketEquiv_accept {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (i : Fin C.outW.length) {d : Option TargetReadRound} (hD : d = some (.terminalZ i.val))
    (x : NativeMeasuredWord (targetRoundPadWidth v d)) :
    x ∈ targetRoundNativeAccept π b output d ↔
      MeasurementBasis.z.decode v π ⟨0,0⟩ (cvqcPrivate1_terminalReadPacketEquiv v d hD x) = some (output i) := by
  subst d
  change ((x : NativeMeasuredWord (cvqcPrivate1_TerminalWidth v)) ∈
      (if h : i.val < C.outW.length then strictUseMeasurementWords .z v π (output ⟨i.val,h⟩) else ∅)) ↔
    MeasurementBasis.z.decode v π ⟨0,0⟩ ((useReportWord v).symm x) = some (output i)
  simp only [dif_pos i.isLt,strictUseMeasurementWords,Finset.mem_filter,Finset.mem_univ,true_and]

/-- The private strict fibre of the native terminal round is exactly
the zero-pad decoder on its literal physical packet coordinates. -/
theorem targetTerminalReadPacketEquiv_accept {v lam ambient : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (i : Fin C.outW.length)
    (x : NativeMeasuredWord (targetReadPadWidth v lam C (cvqcPrivate1_TerminalStart lam C+i.val))) :
    x ∈ (targetNativePauliPath π cap b output step msg raw).accept (cvqcPrivate1_TerminalStart lam C+i.val) ↔
      MeasurementBasis.z.decode v π ⟨0,0⟩ (targetTerminalReadPacketEquiv v lam C i x) = some (output i) :=
  cvqcPrivate1_terminalReadPacketEquiv_accept π b output i (cvqcPrivate1_targetTerminalReadDescriptor lam C i) x

/-- Flatten just the private Pauli or strict clear packet table. The
original varying-width public reports are separate and stay on the path. -/
def targetTerminalReadWord (v lam : ℕ) (C : TargetCircuit) :
    (∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (cvqcPrivate1_TerminalStart lam C+i.val))) ≃
      NativeMeasuredWord (C.outW.length*cvqcPrivate1_TerminalWidth v) :=
  (Equiv.piCongrRight (targetTerminalReadPacketEquiv v lam C)).trans
    (nativeTerminalPauliReport v C.outW.length).symm

theorem targetTerminalReadWord_packet (v lam : ℕ) (C : TargetCircuit)
    (w : ∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (cvqcPrivate1_TerminalStart lam C+i.val))) :
    nativeTerminalPauliReport v C.outW.length (targetTerminalReadWord v lam C w) =
      fun i => targetTerminalReadPacketEquiv v lam C i (w i) :=
  by
    simp only [targetTerminalReadWord,Equiv.trans_apply,Equiv.apply_symm_apply]
    rfl

theorem targetTerminalReadWord_add (v lam : ℕ) (C : TargetCircuit)
    (x y : ∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (cvqcPrivate1_TerminalStart lam C+i.val))) :
    targetTerminalReadWord v lam C (x+y) = targetTerminalReadWord v lam C x + targetTerminalReadWord v lam C y := by
  apply (nativeTerminalPauliReport v C.outW.length).injective
  rw [show ∀ a b, nativeTerminalPauliReport v C.outW.length (a+b) =
    nativeTerminalPauliReport v C.outW.length a + nativeTerminalPauliReport v C.outW.length b from fun _ _ => rfl]
  simp only [targetTerminalReadWord_packet]
  funext i
  exact cvqcPrivate1_targetTerminalReadPacketEquiv_add v lam C i (x i) (y i)

theorem targetTerminalReadWord_mem {v lam ambient : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length)
    (w : ∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (cvqcPrivate1_TerminalStart lam C+i.val))) :
    targetTerminalReadWord v lam C w ∈ nativeTerminalPauliAccept v C.outW.length π output ↔
      ∀ i : Fin C.outW.length, w i ∈ (targetNativePauliPath π cap b output step msg raw).accept (cvqcPrivate1_TerminalStart lam C+i.val) := by
  simp only [nativeTerminalPauliAccept,Finset.mem_filter,Finset.mem_univ,true_and,
    targetTerminalReadWord_packet,decodeRegisterZ_eq_some]
  exact forall_congr' fun i => (targetTerminalReadPacketEquiv_accept π cap b output step msg raw i (w i)).symm

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalPauliRows


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9700

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode Distillation CCZInjection NativeFixedTranscript RealCompilerLayout
open scoped Matrix Classical

noncomputable section

private abbrev cvqcPrivate2_TerminalStart (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length

private abbrev cvqcPrivate2_Word (v lam : ℕ) (C : TargetCircuit) (j : ℕ) :=
  NativeMeasuredWord (targetReadPadWidth v lam C j)

private abbrev cvqcPrivate2_TerminalWord (v n : ℕ) := NativeMeasuredWord (n*(3*7^v))

private def cvqcPrivate2_targetTerminalAcceptedRowsEquiv {v lam ambient : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    let R := targetNativePauliPath π cap b output step msg raw
    let k := cvqcPrivate2_TerminalStart lam C
    let h := C.outW.length
    (∀ i : Fin h, ↥(R.accept (k+i))) ≃ ↥(nativeTerminalPauliAccept v h π output) :=
  Equiv.subtypePiEquivPi.symm.trans
    ((targetTerminalReadWord v lam C).subtypeEquiv
      (fun w => (targetTerminalReadWord_mem π cap b output step msg raw w).symm))

/-- Group the terminal Z clear rows at a fixed original arbitrary
response and Pauli history. The returned matrix still uses the full
ciphertext map of that history and its surviving work registers. -/
theorem targetNativeTerminalPauliRows_eq {v lam ambient : ℕ} {C : TargetCircuit} {L : ℕ → Type*} {Outer : Type*}
    [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    let R := targetNativePauliPath π cap b output step msg raw
    let m := targetReadPadWidth v lam C
    let k := cvqcPrivate2_TerminalStart lam C
    let h := C.outW.length
    let last := physicalReadPathEnd k h
    let select (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : cvqcPrivate2_Word v lam C j) := R.accept j
    ∀ (U : ∀ j, Matrix (cvqcPrivate2_Word v lam C j × L (j+1)) (L j) ℂ)
      (chart : ∀ j, k ≤ j → j < k+h → L j ≃ cvqcPrivate2_Word v lam C j × L (j+1)),
    (∀ j (h₁ : k ≤ j) (h₂ : j < k+h) (u : L j → ℂ), U j *ᵥ u = u ∘ (chart j h₁ h₂).symm) →
    ∀ (source : Qubits h → L last → ℂ) (ψ : L k → ℂ)
      (F : Matrix Outer (L last) ℂ),
    (∀ (w : ∀ i : Fin h, cvqcPrivate2_Word v lam C (k+i)) r,
      ψ ((terminalReadBasis k h chart).symm (terminalReadWordsEquiv (cvqcPrivate2_Word v lam C) k h w,r)) =
        nativeTerminalPauliInput π source (targetTerminalReadWord v lam C w,r)) →
    ∀ q : FutureUseMasks m k h,
    let table := (futureUseMasksEquiv m k h).symm q
    let qFlat := (targetTerminalReadWord v lam C (fun i => (table i).1),
      targetTerminalReadWord v lam C (fun i => (table i).2))
    (∑ y : FutureUseOutcomes m select accept k h,
      amplitudeDensity (F *ᵥ loadedSuffixPlain m L U select accept k h q y ψ)) =
    ∑ y ∈ nativeTerminalPauliAccept v h π output,
      let u (r : L last) := nativeTerminalPauliInput π source (y+qFlat.1,r)
      physicalConjugation F (amplitudeDensity u) := by
  intro R m k h last select accept U chart hU source ψ F hInput q table qFlat
  let eTable := terminalReadOutcomesEquiv select accept k h
  let e := eTable.symm.trans (cvqcPrivate2_targetTerminalAcceptedRowsEquiv π cap b output step msg raw)
  have hFlat (y : FutureUseOutcomes m select accept k h) :
      (e y).val = targetTerminalReadWord v lam C (fun i => (eTable.symm y i).val) := rfl
  have hRow (y : FutureUseOutcomes m select accept k h) :
      loadedSuffixPlain m L U select accept k h q y ψ =
        fun r => nativeTerminalPauliInput π source ((e y).val+qFlat.1,r) := by
    let a := eTable.symm y
    have hSlice := loadedSuffixPlain_terminalReadBasis U select accept k h chart hU q y ψ
    have hShift : terminalReadShifted select accept k h q y =
        terminalReadWordsEquiv (cvqcPrivate2_Word v lam C) k h (fun i => (a i).val+(table i).1) := by
      have he := terminalReadShifted_table (m := m) select accept k h table a
      have hTable : futureUseMasksEquiv m k h table = q := (futureUseMasksEquiv m k h).apply_symm_apply q
      have hRows : terminalReadOutcomesEquiv (m := m) select accept k h a = y := eTable.apply_symm_apply y
      rw [hTable,hRows] at he
      exact he
    rw [hSlice,hShift]
    funext r
    rw [hInput]
    apply congrArg (fun w => nativeTerminalPauliInput π source (w,r))
    exact (targetTerminalReadWord_add v lam C (fun i => (a i).val) (fun i => (table i).1)).trans
      (congrArg (·+qFlat.1) (hFlat y).symm)
  let term (y : cvqcPrivate2_TerminalWord v h) :=
    let u (r : L last) := nativeTerminalPauliInput π source (y+qFlat.1,r)
    physicalConjugation F (amplitudeDensity u)
  calc
    _ = ∑ y : FutureUseOutcomes m select accept k h, term (e y).val := by
      apply Finset.sum_congr rfl
      intro y _
      rw [hRow]
      exact (physicalConjugation_dyad F _ _).symm
    _ = ∑ y : ↥(nativeTerminalPauliAccept v h π output), term y.val :=
      e.sum_comp (fun y : ↥(nativeTerminalPauliAccept v h π output) => term y.val)
    _ = _ := Finset.sum_coe_sort _ _

/-- The terminal clear rows give their exact accepted conditional
operator after an arbitrary fixed ciphertext map. -/
private theorem cvqcPrivate2_nativeTerminalPauliClearRows_lowWeight {R B : Type*} [Fintype R] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) (b : Qubits packets)
    (F : Matrix B R ℂ) (q : cvqcPrivate2_TerminalWord v packets × cvqcPrivate2_TerminalWord v packets)
    (hLow : ∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).card < 3^v) :
    (∑ y ∈ nativeTerminalPauliAccept v packets π b,
      let u (r : R) := nativeTerminalPauliInput π ψ (y+q.1,r)
      physicalConjugation F (amplitudeDensity u)) =
    if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v packets q j) then
      physicalConjugation F (amplitudeDensity (ψ b)) else 0 := by
  simp only [amplitudeDensity,← map_sum,nativeTerminalPauliPlainRows_lowWeight π ψ b q hLow]
  split
  · rfl
  · exact map_zero _

/-- A trapped clear terminal row has zero output through the same fixed
ciphertext operator, including when its Pauli weight is high. -/
private theorem cvqcPrivate2_nativeTerminalPauliClearRows_trapZero {R B : Type*} [Fintype R] {v packets : ℕ}
    (π : Equiv.Perm (Positions v)) (ψ : Qubits packets → R → ℂ) (b : Qubits packets)
    (F : Matrix B R ℂ) (q : cvqcPrivate2_TerminalWord v packets × cvqcPrivate2_TerminalWord v packets) (j : Fin packets)
    (hTrap : ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v packets q j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked) :
    (∑ y ∈ nativeTerminalPauliAccept v packets π b,
      let u (r : R) := nativeTerminalPauliInput π ψ (y+q.1,r)
      physicalConjugation F (amplitudeDensity u)) = 0 := by
  apply Finset.sum_eq_zero
  intro y hy
  have hz := nativeTerminalPauliDiagonal_trapZero π ψ b (fun _ => F) q j hTrap y hy
  rw [nativePacketDecodedPauliBranch_apply] at hz
  have hSign : PauliBinary.sign (q.2 ⬝ᵥ (y+q.1)) ≠ 0 := PauliBinary.sign_ne_zero _
  have hZero : F *ᵥ (fun r => nativeTerminalPauliInput π ψ (y+q.1,r)) = 0 :=
    (smul_eq_zero.mp hz).resolve_left hSign
  simp only [amplitudeDensity,physicalConjugation_dyad,hZero]
  ext z w
  simp only [Matrix.vecMulVec_apply,Pi.zero_apply,Pi.star_apply,zero_mul,Matrix.zero_apply]

/-- The terminal clear law holds for any fixed outer operator on the
remaining chart. In particular the operator may be formed directly
from every original raw reply on a prover of any workspace width. -/
theorem targetNativeTerminalPauliRows_ofOperator {v lam ambient : ℕ} {C : TargetCircuit} {L : ℕ → Type*} {Outer : Type*}
    [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    let R := targetNativePauliPath π cap b output step msg raw
    let m := targetReadPadWidth v lam C
    let k := cvqcPrivate2_TerminalStart lam C
    let h := C.outW.length
    let last := physicalReadPathEnd k h
    let select (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : cvqcPrivate2_Word v lam C j) := R.accept j
    ∀ (U : ∀ j, Matrix (cvqcPrivate2_Word v lam C j × L (j+1)) (L j) ℂ)
      (chart : ∀ j, k ≤ j → j < k+h → L j ≃ cvqcPrivate2_Word v lam C j × L (j+1)),
    (∀ j (h₁ : k ≤ j) (h₂ : j < k+h) (u : L j → ℂ), U j *ᵥ u = u ∘ (chart j h₁ h₂).symm) →
    ∀ (source : Qubits h → L last → ℂ) (ψ : L k → ℂ)
      (F : Matrix Outer (L last) ℂ),
    (∀ (w : ∀ i : Fin h, cvqcPrivate2_Word v lam C (k+i)) r,
      ψ ((terminalReadBasis k h chart).symm (terminalReadWordsEquiv (cvqcPrivate2_Word v lam C) k h w,r)) =
        nativeTerminalPauliInput π source (targetTerminalReadWord v lam C w,r)) →
    ∀ q : FutureUseMasks m k h,
    let table := (futureUseMasksEquiv m k h).symm q
    let qFlat := (targetTerminalReadWord v lam C (fun i => (table i).1),
      targetTerminalReadWord v lam C (fun i => (table i).2))
    let result := ∑ y : FutureUseOutcomes m select accept k h,
      amplitudeDensity (F *ᵥ loadedSuffixPlain m L U select accept k h q y ψ)
    ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).card < 3^v) →
      result = if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h qFlat j) then
        physicalConjugation F (amplitudeDensity (source output)) else 0) ∧
    (∀ j, ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked → result = 0) := by
  intro R m k h last select accept U chart hU source ψ F hInput q table qFlat result
  have hRows : result =
      ∑ y ∈ nativeTerminalPauliAccept v h π output,
        let u (r : L last) := nativeTerminalPauliInput π source (y+qFlat.1,r)
        physicalConjugation F (amplitudeDensity u) :=
    targetNativeTerminalPauliRows_eq π cap b output step msg raw U chart hU source ψ F hInput q
  exact ⟨fun hLow => hRows.trans (cvqcPrivate2_nativeTerminalPauliClearRows_lowWeight π source output F qFlat hLow),
    fun j hTrap => hRows.trans (cvqcPrivate2_nativeTerminalPauliClearRows_trapZero π source output F qFlat j hTrap)⟩

/-- The literal terminal Pauli path has the compiled conditional row
whenever its low-weight errors pass the original decoder. A checked
trap hit kills the same chronological branch at any Pauli weight. -/
theorem targetNativeTerminalPauliRows_factor {v lam ambient : ℕ} {C : TargetCircuit} {L A : ℕ → Type*}
    [∀ j, Fintype (L j)] [∀ j, DecidableEq (L j)] [∀ j, Fintype (A j)]
    (π : Equiv.Perm (Positions v)) (cap : ℕ) (b : TargetPadRefinement lam C) (output : Qubits C.outW.length)
    (step : ℕ → RoundStep ambient) (msg : ℕ → Str) (raw : ∀ k, Qubits (step k).outW.length) :
    let R := targetNativePauliPath π cap b output step msg raw
    let m := targetReadPadWidth v lam C
    let k := cvqcPrivate2_TerminalStart lam C
    let h := C.outW.length
    let last := physicalReadPathEnd k h
    let select (j : ℕ) := R.select j (R.raw j)
    let accept (j : ℕ) (_ : cvqcPrivate2_Word v lam C j) := R.accept j
    ∀ (U : ∀ j, Matrix (cvqcPrivate2_Word v lam C j × L (j+1)) (L j) ℂ)
      (chart : ∀ j, k ≤ j → j < k+h → L j ≃ cvqcPrivate2_Word v lam C j × L (j+1)),
    (∀ j (h₁ : k ≤ j) (h₂ : j < k+h) (u : L j → ℂ), U j *ᵥ u = u ∘ (chart j h₁ h₂).symm) →
    ∀ (source : Qubits h → L last → ℂ) (ψ : L k → ℂ)
      (physical : ∀ j, cvqcPrivate2_Word v lam C j × A j ≃ Qubits ambient)
      (W : ∀ j, Matrix (cvqcPrivate2_Word v lam C j × L (j+1)) (L j) ℂ)
      (K : Matrix (Qubits ambient) (L k) ℂ)
      (endPad : Matrix (L last) (L last) ℂ),
    (∀ (w : ∀ i : Fin h, cvqcPrivate2_Word v lam C (k+i)) r,
      ψ ((terminalReadBasis k h chart).symm (terminalReadWordsEquiv (cvqcPrivate2_Word v lam C) k h w,r)) =
        nativeTerminalPauliInput π source (targetTerminalReadWord v lam C w,r)) →
    ∀ q : FutureUseMasks m k h,
    let table := (futureUseMasksEquiv m k h).symm q
    let qFlat := (targetTerminalReadWord v lam C (fun i => (table i).1),
      targetTerminalReadWord v lam C (fun i => (table i).2))
    let F := R.fixedPauliOperator physical W k h q K * endPad
    let result := ∑ y : FutureUseOutcomes m select accept k h,
      amplitudeDensity (R.fixedPauliOperator physical W k h q K *ᵥ
        (endPad *ᵥ loadedSuffixPlain m L U select accept k h q y ψ))
    ((∀ j, (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).card < 3^v) →
      result = if ∀ j, MeasurementBasis.z.undetectedFlip v π (nativeTerminalPauliErrors v h qFlat j) then
        physicalConjugation F (amplitudeDensity (source output)) else 0) ∧
    (∀ j, ¬ (MeasurementBasis.z.flipSupport (nativeTerminalPauliErrors v h qFlat j)).map π.symm.toEmbedding ⊆
      MeasurementBasis.z.unchecked → result = 0) := by
  intro R m k h last select accept U chart hU source ψ physical W K endPad hInput q table qFlat F result
  simp only [result,Matrix.mulVec_mulVec]
  exact targetNativeTerminalPauliRows_ofOperator π cap b output step msg raw U chart hU source ψ F hInput q

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalDeletion


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8900

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval TrapCode Distillation CCZInjection NativeFixedTranscript RealCompilerLayout TriorthogonalCCZ
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate3_Start (lam : ℕ) (C : TargetCircuit) :=
  targetReadGateStart lam C (compiledTargetWord lam C).length

private abbrev cvqcPrivate3_Remaining (lam : ℕ) (C : TargetCircuit) (j : ℕ) :=
  {i : Fin C.outW.length // j ≤ cvqcPrivate3_Start lam C+i.val}

/-- A terminal boundary keeps the unread output packets and exactly the
same external reference. No measured output packet stays in this chart. -/
abbrev TargetTerminalDeleteBasis (v lam : ℕ) (C : TargetCircuit) (R : Type*) (j : ℕ) :=
  (cvqcPrivate3_Remaining lam C j → Report v) × R

private def cvqcPrivate3_targetTerminalDeleteOrdinal (lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) : Fin C.outW.length :=
  ⟨j-cvqcPrivate3_Start lam C,by omega⟩

private theorem cvqcPrivate3_targetTerminalDeleteOrdinal_clock (lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    cvqcPrivate3_Start lam C+(cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj').val = j := by
  change cvqcPrivate3_Start lam C+(j-cvqcPrivate3_Start lam C) = j
  omega

private def cvqcPrivate3_targetTerminalDeleteSplit {v lam : ℕ} {C : TargetCircuit} {R : Type*} (j : ℕ)
    (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    TargetTerminalDeleteBasis v lam C R j ≃ Report v × TargetTerminalDeleteBasis v lam C R (j+1) := by
  let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
  have hClock : cvqcPrivate3_Start lam C+i.val = j := cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj'
  let head : cvqcPrivate3_Remaining lam C j := ⟨i,hClock.ge⟩
  let tail (r : cvqcPrivate3_Remaining lam C (j+1)) : cvqcPrivate3_Remaining lam C j := ⟨r.val,(Nat.le_succ j).trans r.property⟩
  refine {
    toFun := fun x => (x.1 head,(x.1 ∘ tail,x.2))
    invFun := fun x =>
      (fun q => if he : q.val = i then x.1 else x.2.1 ⟨q.val,by
        have hq := q.property
        have hn : q.val.val ≠ i.val := fun he' => he (Fin.ext he')
        omega⟩,x.2.2)
    left_inv := ?_
    right_inv := ?_ }
  · intro x
    apply Prod.ext
    · funext q
      change (if he : q.val = i then x.1 head else x.1 (tail ⟨q.val,_⟩)) = x.1 q
      split
      · next he => exact congrArg x.1 (Subtype.ext he.symm)
      · rfl
    · rfl
  · intro x
    apply Prod.ext
    · change (if he : head.val = i then x.1 else _) = x.1
      exact dif_pos (show head.val = i from rfl)
    · apply Prod.ext
      · funext q
        have hn : q.val ≠ i := by
          intro he
          have hq := q.property
          rw [he,hClock] at hq
          omega
        change (if he : q.val = i then x.1 else x.2.1 ⟨q.val,_⟩) = x.2.1 q
        rw [dif_neg hn]
      · rfl

/-- Delete exactly the output packet at the original native read
clock. The first component is its permuted physical word and the second
component retains every other packet and reference coordinate. -/
def targetTerminalDeleteChart (v lam : ℕ) (C : TargetCircuit) (R : Type*) (π : Equiv.Perm (Positions v))
    (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    TargetTerminalDeleteBasis v lam C R j ≃
      NativeMeasuredWord (targetReadPadWidth v lam C j) × TargetTerminalDeleteBasis v lam C R (j+1) :=
  let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
  let clock := cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj'
  let report := (Equiv.arrowCongr π (Equiv.refl (ZMod 2))).trans (targetTerminalReadPacketEquiv v lam C i).symm
  let word := report.trans (Equiv.cast (congrArg (fun j => NativeMeasuredWord (targetReadPadWidth v lam C j)) clock))
  (cvqcPrivate3_targetTerminalDeleteSplit j hj hj').trans (word.prodCongr (Equiv.refl _))

private def cvqcPrivate3_targetTerminalDeleteTuple {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (report : RegisterBasis v C.outW.length) (reference : R) (j : ℕ) : TargetTerminalDeleteBasis v lam C R j :=
  (report ∘ Subtype.val,reference)

private theorem cvqcPrivate3_targetTerminalDeleteChart_tuple {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (π : Equiv.Perm (Positions v)) (report : RegisterBasis v C.outW.length) (reference : R)
    (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
    let clock := cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj'
    let word := (Equiv.cast (congrArg (fun j => NativeMeasuredWord (targetReadPadWidth v lam C j)) clock))
      ((targetTerminalReadPacketEquiv v lam C i).symm (report i ∘ π.symm))
    targetTerminalDeleteChart v lam C R π j hj hj' (cvqcPrivate3_targetTerminalDeleteTuple report reference j) =
      (word,cvqcPrivate3_targetTerminalDeleteTuple report reference (j+1)) := rfl

private theorem cvqcPrivate3_targetTerminalDelete_done_empty (lam : ℕ) (C : TargetCircuit)
    (i : cvqcPrivate3_Remaining lam C (physicalReadPathEnd (cvqcPrivate3_Start lam C) C.outW.length)) : False := by
  have h : cvqcPrivate3_Start lam C + C.outW.length ≤ cvqcPrivate3_Start lam C+i.val.val :=
    (physicalReadPathEnd_eq_add (cvqcPrivate3_Start lam C) C.outW.length).symm.trans_le i.property
  exact (Nat.not_le_of_gt i.val.isLt) (Nat.le_of_add_le_add_left h)

/-- Once all terminal packets have been measured, the surviving basis
is exactly the reference which was outside those packets at the start. -/
def targetTerminalDeleteResidual (v lam : ℕ) (C : TargetCircuit) (R : Type*) :
    TargetTerminalDeleteBasis v lam C R (physicalReadPathEnd (cvqcPrivate3_Start lam C) C.outW.length) ≃ R where
  toFun := Prod.snd
  invFun r := (fun i => (cvqcPrivate3_targetTerminalDelete_done_empty lam C i).elim,r)
  left_inv _x := Prod.ext (funext fun i => (cvqcPrivate3_targetTerminalDelete_done_empty lam C i).elim) rfl
  right_inv _ := rfl

/-- The terminal input is unpermuted on the output packets. The read
chart supplies the trap permutation when each packet is consumed. -/
def targetTerminalDeleteInput {R : Type*} (v lam : ℕ) (C : TargetCircuit)
    (source : Qubits C.outW.length → R → ℂ) (x : TargetTerminalDeleteBasis v lam C R (cvqcPrivate3_Start lam C)) : ℂ :=
  encodeRegister v C.outW.length (Equiv.refl _) (fun _ => ⟨0,0⟩) source
    (fun i => x.1 ⟨i,Nat.le_add_right ..⟩) x.2

private theorem cvqcPrivate3_targetTerminalDeleteCast_word {v lam : ℕ} {C : TargetCircuit}
    (w : ∀ i : Fin C.outW.length, NativeMeasuredWord (targetReadPadWidth v lam C (cvqcPrivate3_Start lam C+i.val)))
    {i j : Fin C.outW.length} (h : i = j) (e : cvqcPrivate3_Start lam C+i.val = cvqcPrivate3_Start lam C+j.val) :
    (Equiv.cast (congrArg (fun k => NativeMeasuredWord (targetReadPadWidth v lam C k)) e)) (w i) = w j := by
  subst j
  rfl

/-- Instantiation of the terminal input chart by deleting the actual
output packets in their declared order. The basis seen by the joint
terminal diagonal uses the original physical permutation and leaves
exactly the reference outside the complete output packet set. -/
theorem targetTerminalDeleteInput_chart {R : Type*} (v lam : ℕ) (C : TargetCircuit)
    (π : Equiv.Perm (Positions v)) (source : Qubits C.outW.length → R → ℂ) :
    let k := cvqcPrivate3_Start lam C
    let h := C.outW.length
    let m := targetReadPadWidth v lam C
    let chart := targetTerminalDeleteChart v lam C R π
    ∀ (w : ∀ i : Fin h, NativeMeasuredWord (m (k+i.val)))
      (r : TargetTerminalDeleteBasis v lam C R (physicalReadPathEnd k h)),
      targetTerminalDeleteInput v lam C source
        ((terminalReadBasis k h chart).symm (terminalReadWordsEquiv (NativeMeasuredWord ∘ m) k h w,r)) =
      nativeTerminalPauliInput π (fun b (t : TargetTerminalDeleteBasis v lam C R (physicalReadPathEnd k h)) => source b t.2)
        (targetTerminalReadWord v lam C w,r) := by
  intro k h m chart w r
  let report (i : Fin h) := targetTerminalReadPacketEquiv v lam C i (w i) ∘ π
  let x (j : ℕ) := cvqcPrivate3_targetTerminalDeleteTuple (lam := lam) report r.2 j
  let word (j : ℕ) : NativeMeasuredWord (m j) :=
    if hj : k ≤ j then
      if hj' : j < k+h then
        let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
        (Equiv.cast (congrArg (fun j => NativeMeasuredWord (m j))
          (cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj'))) (w i)
      else 0
    else 0
  have hStep j (hj : k ≤ j) (hj' : j < k+h) :
      chart j hj hj' (x j) = (word j,x (j+1)) := by
    let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
    have hReport : report i ∘ π.symm = targetTerminalReadPacketEquiv v lam C i (w i) := by
      funext a
      simp only [report,Function.comp_apply,Equiv.apply_symm_apply]
    have hSame := cvqcPrivate3_targetTerminalDeleteChart_tuple π report r.2 j hj hj'
    dsimp only at hSame
    rw [hReport,Equiv.symm_apply_apply] at hSame
    simpa only [x,word,dif_pos hj,dif_pos hj'] using hSame
  have hAt (i : Fin h) : word (k+i.val) = w i := by
    have hj : k ≤ k+i.val := Nat.le_add_right ..
    have hj' : k+i.val < k+h := Nat.add_lt_add_left i.isLt _
    let j := cvqcPrivate3_targetTerminalDeleteOrdinal lam C (k+i.val) hj hj'
    have hOrdinal : j = i := Fin.ext (Nat.add_sub_cancel_left ..)
    simpa only [word,dif_pos hj,dif_pos hj'] using
      (cvqcPrivate3_targetTerminalDeleteCast_word w hOrdinal (cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C (k+i.val) hj hj'))
  have hLast : x (physicalReadPathEnd k h) = r :=
    Prod.ext (funext fun i => (cvqcPrivate3_targetTerminalDelete_done_empty lam C i).elim) rfl
  have hTrajectory := terminalReadBasis_of_trajectory word x k h chart hStep
  rw [hLast,show (fun i : Fin h => word (k+i.val)) = w from funext hAt] at hTrajectory
  have hRestore :
      (terminalReadBasis k h chart).symm (terminalReadWordsEquiv (NativeMeasuredWord ∘ m) k h w,r) = x k :=
    (terminalReadBasis k h chart).symm_apply_eq.mpr hTrajectory.symm
  rw [hRestore,targetTerminalDeleteInput]
  simp only [x,cvqcPrivate3_targetTerminalDeleteTuple,nativeTerminalPauliInput,targetTerminalReadWord_packet,Function.comp_apply]
  unfold encodeRegister
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [report,cipherBasis,encrypt,rawZIndex,zero_dotProduct,PauliBinary.sign_zero,one_mul,add_zero]
  rfl

/-- The literal terminal read matrix is the basis change from the still
live chart to its measured output word and the smaller live chart. -/
def targetTerminalDeleteMatrix (v lam : ℕ) (C : TargetCircuit) (R : Type*) [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    Matrix (NativeMeasuredWord (targetReadPadWidth v lam C j) × TargetTerminalDeleteBasis v lam C R (j+1))
      (TargetTerminalDeleteBasis v lam C R j) ℂ :=
  (1 : Matrix (TargetTerminalDeleteBasis v lam C R j) (TargetTerminalDeleteBasis v lam C R j) ℂ).submatrix
    (targetTerminalDeleteChart v lam C R π j hj hj').symm id

theorem targetTerminalDeleteMatrix_apply (v lam : ℕ) (C : TargetCircuit) (R : Type*) [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length)
    (u : TargetTerminalDeleteBasis v lam C R j → ℂ) :
    targetTerminalDeleteMatrix v lam C R π j hj hj' *ᵥ u =
      u ∘ (targetTerminalDeleteChart v lam C R π j hj hj').symm := by
  unfold targetTerminalDeleteMatrix
  rw [show id = (Equiv.refl (TargetTerminalDeleteBasis v lam C R j) : _ → _) from rfl,
    Matrix.submatrix_mulVec_equiv]
  simp only [Equiv.refl_symm,Matrix.one_mulVec]
  rfl

private def cvqcPrivate3_targetTerminalDeleteStartBasis (v lam : ℕ) (C : TargetCircuit) (R : Type*) :
    RegisterBasis v C.outW.length × R ≃ TargetTerminalDeleteBasis v lam C R (cvqcPrivate3_Start lam C) where
  toFun p := cvqcPrivate3_targetTerminalDeleteTuple p.1 p.2 _
  invFun x := (fun i => x.1 ⟨i,Nat.le_add_right ..⟩,x.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The initial delete-chart basis is the literal original output packet
placement, read in unpermuted coordinates, and its untouched physical
complement. This works with the output placement from the actual
selector-dependent live register. -/
def targetTerminalDeletePhysicalBasis {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v)) :
    Qubits ambient ≃ TargetTerminalDeleteBasis v lam C (AmbientPacketReference place) (cvqcPrivate3_Start lam C) :=
  (ambientPacketBasis place).trans
    (((Equiv.piCongrRight (fun _ : Fin C.outW.length => Equiv.arrowCongr π.symm (Equiv.refl (ZMod 2)))).prodCongr
      (Equiv.refl _)).trans (cvqcPrivate3_targetTerminalDeleteStartBasis v lam C (AmbientPacketReference place)))

/-- The actual compact-register input in the original output placement is
the same clear terminal input, transported through the physical basis.
All outside coordinates retain their original amplitudes. -/
theorem targetTerminalDeleteInput_physical {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v))
    (source : Qubits C.outW.length → AmbientPacketReference place → ℂ) (x : Qubits ambient) :
    targetTerminalDeleteInput v lam C source (targetTerminalDeletePhysicalBasis (lam := lam) (C := C) place π x) =
      ambientPacketState place (encodeRegister v C.outW.length π (fun _ => ⟨0,0⟩) source) x := by
  let a := ambientPacketBasis place x
  change encodeRegister v C.outW.length (Equiv.refl _) (fun _ => ⟨0,0⟩) source (fun i => a.1 i ∘ π) a.2 =
    encodeRegister v C.outW.length π (fun _ => ⟨0,0⟩) source a.1 a.2
  unfold encodeRegister
  apply Finset.sum_congr rfl
  intro b _
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  simp only [cipherBasis,encrypt,rawZIndex,zero_dotProduct,PauliBinary.sign_zero,one_mul,add_zero]
  rfl

/-- The computational-basis coordinates of the original ambient state
still present at the terminal clock, with π removed on the live packets. -/
def targetTerminalDeletePhysicalState {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v))
    (x : Qubits ambient) (j : ℕ) : TargetTerminalDeleteBasis v lam C (AmbientPacketReference place) j :=
  let a := ambientPacketBasis place x
  cvqcPrivate3_targetTerminalDeleteTuple (fun i => a.1 i ∘ π) a.2 j

theorem targetTerminalDeletePhysicalState_start {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v)) (x : Qubits ambient) :
    targetTerminalDeletePhysicalState (lam := lam) place π x (cvqcPrivate3_Start lam C) =
      targetTerminalDeletePhysicalBasis (lam := lam) place π x := rfl

/-- At the literal terminal clock the deleted row is precisely the
previously selected output packet in the original ambient wire map. -/
theorem targetTerminalDeleteChart_physical {v lam ambient : ℕ} {C : TargetCircuit}
    (place : Fin C.outW.length × Fin (3*7^v) ↪ Fin ambient) (π : Equiv.Perm (Positions v))
    (x : Qubits ambient) (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
    let clock := cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj'
    let packet (a : Positions v) := packetBit (x (place (i,finProdFinEquiv a)))
    let emitted := (Equiv.cast (congrArg (fun j => NativeMeasuredWord (targetReadPadWidth v lam C j)) clock))
      ((targetTerminalReadPacketEquiv v lam C i).symm packet)
    targetTerminalDeleteChart v lam C (AmbientPacketReference place) π j hj hj'
        (targetTerminalDeletePhysicalState (lam := lam) place π x j) =
      (emitted,targetTerminalDeletePhysicalState (lam := lam) place π x (j+1)) := by
  intro i clock packet emitted
  let a := ambientPacketBasis place x
  let report (i : Fin C.outW.length) := a.1 i ∘ π
  have hRead : report i ∘ π.symm = packet := by
    funext p
    simp only [report,Function.comp_apply,Equiv.apply_symm_apply]
    exact ambientPacketBasis_used place x i p
  have h := cvqcPrivate3_targetTerminalDeleteChart_tuple π report a.2 j hj hj'
  dsimp only at h
  rw [hRead] at h
  exact h

private def cvqcPrivate3_targetTerminalDeleteClockEquiv (v lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    Report v ≃ NativeMeasuredWord (targetReadPadWidth v lam C j) :=
  let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
  let e := cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj'
  (targetTerminalReadPacketEquiv v lam C i).symm.trans
    (Equiv.cast (congrArg (fun k => NativeMeasuredWord (targetReadPadWidth v lam C k)) e))

private theorem cvqcPrivate3_targetTerminalDeleteClockEquiv_add (v lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) (x y : Report v) :
    cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' (x+y) =
      cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' x + cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' y := by
  let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
  let e := targetTerminalReadPacketEquiv v lam C i
  have hAdd : e.symm (x+y) = e.symm x + e.symm y := rfl
  have step {a b : ℕ} (h : a = b) (u w : NativeMeasuredWord a) :
      (Equiv.cast (congrArg NativeMeasuredWord h)) (u+w) =
        (Equiv.cast (congrArg NativeMeasuredWord h)) u + (Equiv.cast (congrArg NativeMeasuredWord h)) w := by
    cases h
    rfl
  unfold cvqcPrivate3_targetTerminalDeleteClockEquiv
  simp only [Equiv.trans_apply]
  rw [show (targetTerminalReadPacketEquiv v lam C i).symm (x+y) = e.symm x + e.symm y from hAdd]
  exact step (congrArg (targetReadPadWidth v lam C) (cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj')) _ _

private theorem cvqcPrivate3_targetTerminalDeleteClockEquiv_dot (v lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) (x y : Report v) :
    cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' x ⬝ᵥ cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' y = x ⬝ᵥ y := by
  have step {a b : ℕ} (h : a = b) (u w : NativeMeasuredWord a) :
      (Equiv.cast (congrArg NativeMeasuredWord h)) u ⬝ᵥ (Equiv.cast (congrArg NativeMeasuredWord h)) w = u ⬝ᵥ w := by
    cases h
    rfl
  unfold cvqcPrivate3_targetTerminalDeleteClockEquiv
  simp only [Equiv.trans_apply]
  rw [step (congrArg (targetReadPadWidth v lam C) (cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj'))]
  exact targetTerminalReadPacketEquiv_symm_dot v lam C _ x y

/-- Read the original X/Z mask of the packet consumed at this precise
literal terminal clock, in that row's native measured-word basis. -/
def targetTerminalDeleteMask (v lam : ℕ) (C : TargetCircuit) (keys : Fin C.outW.length → Pad (Positions v))
    (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    NativeMeasuredWord (targetReadPadWidth v lam C j) × NativeMeasuredWord (targetReadPadWidth v lam C j) :=
  let pack := cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj'
  let p := keys (cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj')
  (pack p.x,pack p.z)

private theorem cvqcPrivate3_targetTerminalDeleteMask_entry {v lam : ℕ} {C : TargetCircuit}
    (keys : Fin C.outW.length → Pad (Positions v)) (π : Equiv.Perm (Positions v))
    (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) (x y : Report v) :
    let pack := cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj'
    let p := keys (cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj')
    wordPadMatrix (targetTerminalDeleteMask v lam C keys j hj hj') (pack x) (pack (y ∘ π.symm)) =
      if y = rawZIndex π p x then PauliBinary.sign (p.z ⬝ᵥ (x+p.x)) else 0 := by
  intro pack p
  have hAdd : pack (x+p.x) = pack x + pack p.x := cvqcPrivate3_targetTerminalDeleteClockEquiv_add v lam C j hj hj' x p.x
  have hEq : pack (y ∘ π.symm) = pack (x+p.x) ↔ y = rawZIndex π p x := by
    rw [pack.injective.eq_iff]
    constructor
    · intro h
      funext a
      simpa only [Function.comp_apply, Equiv.symm_apply_apply, rawZIndex] using congrFun h (π a)
    · intro h
      funext a
      simpa only [Function.comp_apply, Equiv.apply_symm_apply, rawZIndex] using congrFun h (π.symm a)
  rw [wordPadMatrix_entry]
  change (if pack (y ∘ π.symm) = pack x + pack p.x then
    PauliBinary.sign (pack p.z ⬝ᵥ pack (y ∘ π.symm)) else 0) = _
  rw [← hAdd]
  by_cases hy : pack (y ∘ π.symm) = pack (x+p.x)
  · rw [if_pos hy, if_pos (hEq.mp hy), hy, cvqcPrivate3_targetTerminalDeleteClockEquiv_dot]
  · rw [if_neg hy, if_neg (fun h => hy (hEq.mpr h))]

/-- The whole surviving pad at a terminal cut. The same quantum reference
is carried until and after the final physical read. -/
def targetTerminalDeletePad {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (π : Equiv.Perm (Positions v)) (keys : Fin C.outW.length → Pad (Positions v))
    (T : Matrix R R ℂ) (j : ℕ) :
    Matrix (TargetTerminalDeleteBasis v lam C R j) (TargetTerminalDeleteBasis v lam C R j) ℂ :=
  packetBankPadMatrix π (fun i : cvqcPrivate3_Remaining lam C j => keys i.val) ⊗ₖ T

private def cvqcPrivate3_targetTerminalDeleteIndexSplit (lam : ℕ) (C : TargetCircuit) (j : ℕ)
    (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    Unit ⊕ cvqcPrivate3_Remaining lam C (j+1) ≃ cvqcPrivate3_Remaining lam C j := by
  let i := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
  have hc := cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj'
  let head : cvqcPrivate3_Remaining lam C j := ⟨i,hc.ge⟩
  let tail (u : cvqcPrivate3_Remaining lam C (j+1)) : cvqcPrivate3_Remaining lam C j := ⟨u.val,by omega⟩
  refine Equiv.ofBijective (Sum.elim (fun _ => head) tail) ⟨?_,?_⟩
  · rintro (a | a) (b | b) h
    · cases a; cases b; rfl
    · have hb : b.val = i := (congrArg Subtype.val h).symm
      have hb' := b.property
      rw [hb,hc] at hb'
      omega
    · have ha : a.val = i := congrArg Subtype.val h
      have ha' := a.property
      rw [ha,hc] at ha'
      omega
    · exact congrArg Sum.inr (Subtype.ext (congrArg (fun t : cvqcPrivate3_Remaining lam C j => t.val) h))
  · intro a
    by_cases ha : a.val = i
    · exact ⟨.inl (), Subtype.ext ha.symm⟩
    · have hb : a.val.val ≠ i.val := fun h => ha (Fin.ext h)
      exact ⟨.inr ⟨a.val,by omega⟩,rfl⟩

private theorem cvqcPrivate3_targetTerminalDeletePad_cut {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (π : Equiv.Perm (Positions v)) (keys : Fin C.outW.length → Pad (Positions v))
    (T : Matrix R R ℂ) (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length)
    (x y : TargetTerminalDeleteBasis v lam C R j) :
    let W := targetTerminalDeleteChart v lam C R (Equiv.refl _) j hj hj'
    let U := targetTerminalDeleteChart v lam C R π j hj hj'
    targetTerminalDeletePad π keys T j x y =
      (wordPadMatrix (targetTerminalDeleteMask v lam C keys j hj hj') ⊗ₖ
        targetTerminalDeletePad π keys T (j+1)) (W x) (U y) := by
  intro W U
  let e := cvqcPrivate3_targetTerminalDeleteIndexSplit lam C j hj hj'
  let g (a : cvqcPrivate3_Remaining lam C j) := if y.1 a = rawZIndex π (keys a.val) (x.1 a) then
    PauliBinary.sign ((keys a.val).z ⬝ᵥ (x.1 a+(keys a.val).x)) else 0
  have hProd : (∏ a, g a) = g (e (.inl ())) * ∏ a : cvqcPrivate3_Remaining lam C (j+1), g (e (.inr a)) := by
    rw [← Equiv.prod_comp e g, Fintype.prod_sum_type, Fintype.prod_unique]
  have hw : (W x).1 = cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' (x.1 (e (.inl ()))) := rfl
  have hu : (U y).1 = cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' (y.1 (e (.inl ())) ∘ π.symm) := rfl
  simp only [targetTerminalDeletePad, Matrix.kroneckerMap_apply, packetBankPadMatrix_entry_prod, hw, hu]
  change (∏ a, g a) * T x.2 y.2 = _
  rw [hProd, cvqcPrivate3_targetTerminalDeleteMask_entry]
  exact mul_assoc _ _ _

private theorem cvqcPrivate3_terminalDeleteMatrix_mul_left {A B : Type*} [Fintype A] [DecidableEq A]
    (e : B ≃ A) (P : Matrix A A ℂ) :
    ((1 : Matrix A A ℂ).submatrix e id) * P = P.submatrix e id := by
  change ((1 : Matrix A A ℂ).submatrix e (Equiv.refl A)) * P.submatrix (Equiv.refl A) id = _
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul]

private theorem cvqcPrivate3_terminalDeleteMatrix_mul_right {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (e : B ≃ A) (P : Matrix B B ℂ) :
    P * ((1 : Matrix A A ℂ).submatrix e id) = P.submatrix id e.symm := by
  rw [show P = (P.submatrix id e.symm).submatrix id e from by
    ext x y
    exact congrArg (P x) (e.symm_apply_apply y).symm]
  rw [Matrix.submatrix_mul_equiv, Matrix.mul_one]
  ext x y
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply]

/-- The physical terminal read transports exactly the measured packet's
original word pad, leaving every other output and the full unmeasured
reference in the next chart. -/
theorem targetTerminalDeletePad_transport {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    [Fintype R] [DecidableEq R] (π : Equiv.Perm (Positions v)) (keys : Fin C.outW.length → Pad (Positions v))
    (T : Matrix R R ℂ) (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    let W := targetTerminalDeleteMatrix v lam C R (Equiv.refl _) j hj hj'
    let U := targetTerminalDeleteMatrix v lam C R π j hj hj'
    W * targetTerminalDeletePad π keys T j =
      (wordPadMatrix (targetTerminalDeleteMask v lam C keys j hj hj') ⊗ₖ
        targetTerminalDeletePad π keys T (j+1)) * U := by
  intro W U
  let w := targetTerminalDeleteChart v lam C R (Equiv.refl _) j hj hj'
  let u := targetTerminalDeleteChart v lam C R π j hj hj'
  let P := targetTerminalDeletePad (lam := lam) π keys T j
  let D := wordPadMatrix (targetTerminalDeleteMask v lam C keys j hj hj') ⊗ₖ
    targetTerminalDeletePad (lam := lam) π keys T (j+1)
  have hw : W * P = P.submatrix w.symm id := cvqcPrivate3_terminalDeleteMatrix_mul_left w.symm P
  have hu : D * U = D.submatrix id u := cvqcPrivate3_terminalDeleteMatrix_mul_right u.symm D
  change W * P = D * U
  rw [hw,hu]
  ext x y
  have h := cvqcPrivate3_targetTerminalDeletePad_cut π keys T j hj hj'
    ((targetTerminalDeleteChart v lam C R (Equiv.refl _) j hj hj').symm x) y
  simpa only [Matrix.submatrix_apply, Equiv.apply_symm_apply, id_eq] using h

theorem targetTerminalDeleteMask_at {v lam : ℕ} {C : TargetCircuit}
    (keys : Fin C.outW.length → Pad (Positions v)) (i : Fin C.outW.length)
    (hj : cvqcPrivate3_Start lam C ≤ cvqcPrivate3_Start lam C+i.val) (hj' : cvqcPrivate3_Start lam C+i.val < cvqcPrivate3_Start lam C+C.outW.length) :
    let e : 3*7^v = targetReadPadWidth v lam C (cvqcPrivate3_Start lam C+i.val) :=
      congrArg (targetRoundPadWidth v)
        (targetReadRound_terminal lam C (Fin.cast (targetTerminalWires_length lam C).symm i)).symm
    targetTerminalDeleteMask v lam C keys (cvqcPrivate3_Start lam C+i.val) hj hj' =
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) e))
        (useReportWord v (keys i).x,useReportWord v (keys i).z) := by
  intro e
  let j := cvqcPrivate3_Start lam C+i.val
  let a := cvqcPrivate3_targetTerminalDeleteOrdinal lam C j hj hj'
  have hOrd : a = i := by
    apply Fin.ext
    change cvqcPrivate3_Start lam C+i.val-cvqcPrivate3_Start lam C = i.val
    omega
  have hPack (x : Report v) : cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' x =
      (Equiv.cast (congrArg NativeMeasuredWord e)) (useReportWord v x) := by
    exact (cvqcPrivate3_targetTerminalDeleteCast_word (fun s => (targetTerminalReadPacketEquiv v lam C s).symm x)
      hOrd (cvqcPrivate3_targetTerminalDeleteOrdinal_clock lam C j hj hj')).trans
        (targetTerminalReadPacketEquiv_symm_table v lam C i x)
  have hCast {a b : ℕ} (h : a = b) (x z : NativeMeasuredWord a) :
      (Equiv.cast (congrArg (fun w => NativeMeasuredWord w × NativeMeasuredWord w) h)) (x,z) =
        ((Equiv.cast (congrArg NativeMeasuredWord h)) x,(Equiv.cast (congrArg NativeMeasuredWord h)) z) := by
    cases h
    rfl
  change (cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' (keys a).x,
      cvqcPrivate3_targetTerminalDeleteClockEquiv v lam C j hj hj' (keys a).z) = _
  rw [hOrd, hCast e]
  exact Prod.ext (hPack _) (hPack _)

/-- The same terminal read operation at every valid suffix clock. Outside
the suffix its value will not be used. -/
def targetTerminalDeleteMatrixAt (v lam : ℕ) (C : TargetCircuit) (R : Type*) [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (j : ℕ) :
    Matrix (NativeMeasuredWord (targetReadPadWidth v lam C j) × TargetTerminalDeleteBasis v lam C R (j+1))
      (TargetTerminalDeleteBasis v lam C R j) ℂ :=
  if hj : cvqcPrivate3_Start lam C ≤ j then
    if hj' : j < cvqcPrivate3_Start lam C+C.outW.length then targetTerminalDeleteMatrix v lam C R π j hj hj' else 0
  else 0

theorem targetTerminalDeleteMatrixAt_isometry (v lam : ℕ) (C : TargetCircuit) (R : Type*) [Fintype R] [DecidableEq R]
    (π : Equiv.Perm (Positions v)) (j : ℕ) (hj : cvqcPrivate3_Start lam C ≤ j) (hj' : j < cvqcPrivate3_Start lam C+C.outW.length) :
    (targetTerminalDeleteMatrixAt v lam C R π j)ᴴ * targetTerminalDeleteMatrixAt v lam C R π j = 1 := by
  simp only [targetTerminalDeleteMatrixAt, dif_pos hj, dif_pos hj', targetTerminalDeleteMatrix,
    Matrix.conjTranspose_submatrix, Matrix.conjTranspose_one]
  rw [Matrix.submatrix_mul_equiv, Matrix.one_mul, Matrix.submatrix_id_id]

theorem targetTerminalDeletePad_residual {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    (π : Equiv.Perm (Positions v)) (keys : Fin C.outW.length → Pad (Positions v)) (T : Matrix R R ℂ) :
    let j := physicalReadPathEnd (cvqcPrivate3_Start lam C) C.outW.length
    let e := targetTerminalDeleteResidual v lam C R
    (targetTerminalDeletePad π keys T j).submatrix e.symm e.symm = T := by
  intro j e
  let : IsEmpty (cvqcPrivate3_Remaining lam C j) := ⟨cvqcPrivate3_targetTerminalDelete_done_empty lam C⟩
  ext x y
  simp [targetTerminalDeletePad, Matrix.kroneckerMap_apply, packetBankPadMatrix_entry_prod, e,
    targetTerminalDeleteResidual]

private abbrev cvqcPrivate3_TerminalWordPad (m : ℕ → ℕ) (k : ℕ) := NativeMeasuredWord (m k) × NativeMeasuredWord (m k)

private theorem cvqcPrivate3_terminalTransportOfTable {B : ℕ → Type*} [∀ j, Fintype (B j)] (m : ℕ → ℕ)
    (W U : ∀ j, Matrix (NativeMeasuredWord (m j) × B (j+1)) (B j) ℂ)
    (P : ∀ j, Matrix (B j) (B j) ℂ) (k h : ℕ)
    (q : ∀ i : Fin h, cvqcPrivate3_TerminalWordPad m (k+i.val))
    (hRead : ∀ i : Fin h, W (k+i.val) * P (k+i.val) =
      (wordPadMatrix (q i) ⊗ₖ P (k+i.val+1)) * U (k+i.val)) :
    loadedPadTransportAlong m B W U P P k h (futureUseMasksEquiv m k h q) := by
  induction h generalizing k with
  | zero => rfl
  | succ h ih =>
    let e (i : Fin h) : k+(i.succ : ℕ) = (k+1)+i := by simp only [Fin.val_succ]; omega
    let tail (i : Fin h) : cvqcPrivate3_TerminalWordPad m ((k+1)+i.val) := cast (congrArg (cvqcPrivate3_TerminalWordPad m) (e i)) (q i.succ)
    let zero : Fin (h+1) := ⟨0,Nat.zero_lt_succ _⟩
    let head : cvqcPrivate3_TerminalWordPad m k := q zero
    change (∃ phase : ZMod 2, W k * P k = PauliBinary.sign phase •
      ((wordPadMatrix head ⊗ₖ P (k+1)) * U k)) ∧
        loadedPadTransportAlong m B W U P P (k+1) h (futureUseMasksEquiv m (k+1) h tail)
    refine ⟨⟨0,?_⟩,ih (k+1) tail ?_⟩
    · rw [PauliBinary.sign_zero, one_smul]
      exact hRead zero
    · intro i
      have hLift {a b : ℕ} (eq : a = b) (p : cvqcPrivate3_TerminalWordPad m a)
          (hp : W a * P a = (wordPadMatrix p ⊗ₖ P (a+1)) * U a) :
          W b * P b = (wordPadMatrix (cast (congrArg (cvqcPrivate3_TerminalWordPad m) eq) p) ⊗ₖ P (b+1)) * U b := by
        cases eq
        exact hp
      exact hLift (e i) (q i.succ) (hRead i.succ)

/-- The original complete terminal key tape transports through every
literal physical output read. The ciphertext cut uses the original wire
basis, while the clear cut places the trap permutation on the read row. -/
theorem targetTerminalDelete_originalPadTransport {v lam : ℕ} {C : TargetCircuit} {R : Type*}
    [Fintype R] [DecidableEq R] (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (keys : Fin (ambientWidth C.n (targetTicketBits lam C)) → Report v × Report v) (T : Matrix R R ℂ) :
    let k := cvqcPrivate3_Start lam C
    let m := targetReadPadWidth v lam C
    let B := TargetTerminalDeleteBasis v lam C R
    let W := targetTerminalDeleteMatrixAt v lam C R (Equiv.refl _)
    let U := targetTerminalDeleteMatrixAt v lam C R π
    let P := targetTerminalDeletePad (lam := lam) π (padComponents _ ∘ keys ∘ targetOutputSelection lam C h) T
    loadedPadTransportAlong m B W U P P k C.outW.length (targetTerminalPadReadEquiv v lam C h keys).1 := by
  intro k m B W U P
  rw [targetTerminalPadReadEquiv_table]
  apply cvqcPrivate3_terminalTransportOfTable
  intro i
  let j := k+i.val
  have hj : k ≤ j := Nat.le_add_right ..
  have hj' : j < k+C.outW.length := Nat.add_lt_add_left i.isLt _
  have hAt := targetTerminalDeletePad_transport (lam := lam) π
    (padComponents _ ∘ keys ∘ targetOutputSelection lam C h) T j hj hj'
  rw [targetTerminalDeleteMask_at _ i hj hj'] at hAt
  have hw : W (k+i.val) = targetTerminalDeleteMatrix v lam C R (Equiv.refl _) j hj hj' := by
    simp only [W, targetTerminalDeleteMatrixAt, dif_pos (show cvqcPrivate3_Start lam C ≤ k+i.val from hj),
      dif_pos (show k+i.val < cvqcPrivate3_Start lam C+C.outW.length from hj')]
    rfl
  have hu : U (k+i.val) = targetTerminalDeleteMatrix v lam C R π j hj hj' := by
    simp only [U, targetTerminalDeleteMatrixAt, dif_pos (show cvqcPrivate3_Start lam C ≤ k+i.val from hj),
      dif_pos (show k+i.val < cvqcPrivate3_Start lam C+C.outW.length from hj')]
    rfl
  rw [hw, hu]
  exact hAt

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGateMatrices


set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

private abbrev cvqcPrivate4_Width (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)
private abbrev cvqcPrivate4_HWord (v : ℕ) := NativeMeasuredWord (1*(3*7^v+3*7^v))

/-- The original H pad transport in next-gate coordinates, preserving its
unchanged future and retired reference. -/
theorem targetGateHadamardMaskTransport {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (i : Fin (compiledTargetWord lam C).length) (r : Fin (cvqcPrivate4_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .h r)
    (π : Equiv.Perm (Positions v)) (old : RegisterKeys v (cvqcPrivate4_Width lam C))
    (p₀ p₁ : Pad (Positions v)) (b : BellLabel)
    (T : Matrix (TargetGateOutside v lam C R i) (TargetGateOutside v lam C R i) ℂ) :
    let Ref := TargetGateOutside v lam C R i
    let Before := TargetGateBoundaryBasis v lam C R i
    let After := TargetGateBoundaryBasis v lam C R (i.val+1)
    let e₀ := targetGateHadamardInput R i r hGate
    let e₁ := (targetGateHadamardOutput R i r hGate).symm
    let H := loadedHadamardPreparation v (cvqcPrivate4_Width lam C) r Ref
    let W := preparePhysicalBellRead v 1 (Equiv.refl _) H
    let frame := Function.update (fun _ : Fin (cvqcPrivate4_Width lam C) => (false,false)) r b
    let F := packetBankPadMatrix (Equiv.refl _) (fun j => ⟨dataMask (frame j).1,dataMask (frame j).2⟩) ⊗ₖ (1 : Matrix Ref Ref ℂ)
    let U := ((1 : Matrix (cvqcPrivate4_HWord v) (cvqcPrivate4_HWord v) ℂ) ⊗ₖ Fᴴ) * preparePhysicalBellRead v 1 π H
    let P := packetPairPadMatrix v π p₀ p₁ ⊗ₖ (packetBankPadMatrix π old ⊗ₖ T)
    let key := Function.update old r (absorbLogicalFrame π p₁ b.1 b.2)
    let Q := packetBankPadMatrix π key ⊗ₖ T
    let pad := physicalBellWordPad v 1 (fun _ => old r) (fun _ => p₀)
    let rows : cvqcPrivate4_HWord v × After ≃ cvqcPrivate4_HWord v × (RegisterBasis v (cvqcPrivate4_Width lam C) × Ref) :=
      (Equiv.refl _).prodCongr e₁
    let W' : Matrix (cvqcPrivate4_HWord v × After) Before ℂ := W.submatrix rows e₀
    let U' : Matrix (cvqcPrivate4_HWord v × After) Before ℂ := U.submatrix rows e₀
    ∃ phase : ZMod 2, W' * P.submatrix e₀ e₀ = PauliBinary.sign phase •
      ((wordPadMatrix pad ⊗ₖ Q.submatrix e₁ e₁) * U') := by
  intro Ref Before After e₀ e₁ H W frame F U P key Q pad rows W' U'
  obtain ⟨phase,hPhase⟩ := targetHadamardNativeOriginalPad_transport v (cvqcPrivate4_Width lam C) π r p₀ p₁ old b T
  exact ⟨phase,nativePacketPadTransport_reindex e₀ e₁ W U P Q pad phase hPhase⟩

/-- The ten-read CCZ window has the adjacent whole-gate basis at both
ends and its exact local native loaded basis at every internal cut. -/
def TargetCCZGateWindowBasis {lam : ℕ} {C : TargetCircuit} (v : ℕ) (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (operand : Fin 3 ↪ Fin (cvqcPrivate4_Width lam C))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (j : ℕ) : Type :=
  if j = 0 then TargetGateBoundaryBasis v lam C R i
  else if j = 10 then TargetGateBoundaryBasis v lam C R (i.val+1)
  else TargetCCZPauliRegister v split tracks (TargetCCZGateOutside v lam C R i operand) j

noncomputable def targetCCZGateWindowEquiv {v lam : ℕ} {C : TargetCircuit} (R : Type)
    (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (cvqcPrivate4_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz x y z)
    (operand : Fin 3 ↪ Fin (cvqcPrivate4_Width lam C)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (j : ℕ) :
    TargetCCZGateWindowBasis v R i operand split tracks j ≃
      TargetCCZPauliRegister v split tracks (TargetCCZGateOutside v lam C R i operand) j := by
  by_cases h₀ : j = 0
  · subst j
    rw [TargetCCZGateWindowBasis,if_pos rfl]
    change _ ≃ NativeUseRegister v split tracks 0 (TargetCCZGateOutside v lam C R i operand)
    exact targetGateCCZInput R i x y z hGate operand split tracks selected
  by_cases h₁ : j = 10
  · subst j
    rw [TargetCCZGateWindowBasis,if_neg h₀,if_pos rfl]
    change _ ≃ NativeUseRegister v split tracks 10 (TargetCCZGateOutside v lam C R i operand)
    exact (targetGateCCZOutput R i x y z hGate operand split tracks).symm
  simp only [TargetCCZGateWindowBasis,if_neg h₀,if_neg h₁]
  exact Equiv.refl _

noncomputable instance targetCCZGateWindowFintype {lam : ℕ} {C : TargetCircuit} (v : ℕ) (R : Type) [Fintype R]
    (i : Fin (compiledTargetWord lam C).length) (operand : Fin 3 ↪ Fin (cvqcPrivate4_Width lam C))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2) (j : ℕ) :
    Fintype (TargetCCZGateWindowBasis v R i operand split tracks j) := by
  unfold TargetCCZGateWindowBasis
  split <;> try infer_instance
  split <;> infer_instance

/-- Each original CCZ local preparation and its terminal pad can be
carried directly between the adjacent compiled gate basis types. -/
theorem targetCCZGateWindowMaskTransport {v lam : ℕ} {C : TargetCircuit} (R : Type) [Fintype R]
    (i : Fin (compiledTargetWord lam C).length) (x y z : Fin (cvqcPrivate4_Width lam C)) (hGate : (compiledTargetWord lam C)[i] = .ccz x y z)
    (operand : Fin 3 ↪ Fin (cvqcPrivate4_Width lam C)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (selected : Fin 3 → Bool) (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (p : OriginalUsePads v)
    (T : Matrix (TargetCCZGateOutside v lam C R i operand) (TargetCCZGateOutside v lam C R i operand) ℂ) :
    let Ref := TargetCCZGateOutside v lam C R i operand
    letI : Fintype Ref := targetCCZGateOutsideFintype v R i operand
    let B := TargetCCZGateWindowBasis v R i operand split tracks
    let m := nativeUseLayerGroupWidth v
    let e := targetCCZGateWindowEquiv R i x y z hGate operand split tracks selected
    let W (j : ℕ) := (targetCCZPauliPrepareAt (R := Ref) v split tracks j).submatrix ((Equiv.refl _).prodCongr (e (j+1))) (e j)
    let U (j : ℕ) := (targetCCZPauliClearAt (R := Ref) v split tracks π b j).submatrix ((Equiv.refl _).prodCongr (e (j+1))) (e j)
    let E := (targetCCZPauliPadTapeEquiv split tracks π b) p
    let P (j : ℕ) := (targetCCZPauliPadAt split tracks π b p T j).submatrix (e j) (e j)
    let Q (j : ℕ) := (targetCCZPauliFinalPadAt split tracks π E.1 E.2.2 T j).submatrix (e j) (e j)
    (∀ j < 10, (W j)ᴴ * W j = 1) ∧ loadedPadTransportAlong m B W U P Q 0 10 E.2.1 := by
  intro Ref B m e W U E P Q
  refine ⟨fun j hj => ?_,?_⟩
  · exact nativePacketPreparation_reindex_isometry (e j) (e (j+1)) _
      (targetCCZPauliPrepareAt_unitary (R := Ref) v split tracks j hj)
  · exact nativePacketPadTransportAlong_reindex m e _ _ _ _ 0 10 E.2.1
      (targetCCZPauliPadTransportAlong split tracks π b p T)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalBoundaryPads


set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 9500

namespace QSampVerif

open QAlgorithms RealCompilerLayout TrapCode CCZInjection Distillation TriorthogonalCCZ NativeFixedTranscript
open scoped Classical Matrix Kronecker

noncomputable section

private abbrev cvqcPrivate5_Last (lam : ℕ) (C : TargetCircuit) := (compiledTargetWord lam C).length
private abbrev cvqcPrivate5_Start (lam : ℕ) (C : TargetCircuit) := targetReadGateStart lam C (cvqcPrivate5_Last lam C)
private abbrev cvqcPrivate5_Full (lam : ℕ) (C : TargetCircuit) := ambientWidth C.n (targetTicketBits lam C)

abbrev TargetTerminalGateReference (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (R : Type) :=
  RegisterBasis v (targetGoodWorkWidth lam C h) × targetGatePastBasis v lam C R (cvqcPrivate5_Last lam C)

private def cvqcPrivate5_targetTerminalGateOutputIndex (lam : ℕ) (C : TargetCircuit) :
    Fin C.outW.length ≃ {i : Fin C.outW.length // cvqcPrivate5_Start lam C ≤ cvqcPrivate5_Start lam C+i.val} where
  toFun i := ⟨i,Nat.le_add_right ..⟩
  invFun := Subtype.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

private def cvqcPrivate5_targetTerminalGateFuture (v lam : ℕ) (C : TargetCircuit) :
    targetGateFutureBasis v lam C (cvqcPrivate5_Last lam C) (cvqcPrivate5_Last lam C-cvqcPrivate5_Last lam C) ≃ Unit :=
  Equiv.cast (congrArg (targetGateFutureBasis v lam C (cvqcPrivate5_Last lam C)) (Nat.sub_self _))

/-- At the last gate boundary the unopened resource basis is empty. The
terminal delete chart keeps precisely the actual nonoutput live packets
and the previously retired/external reference. -/
def targetTerminalGateBasis (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (R : Type) :
    TargetGateBoundaryBasis v lam C R (cvqcPrivate5_Last lam C) ≃
      TargetTerminalDeleteBasis v lam C (TargetTerminalGateReference v lam C h R) (cvqcPrivate5_Start lam C) :=
  let split := (selectedRegister (targetOutputSelection lam C h) (Report v)).trans
    ((Equiv.refl _).prodCongr (Equiv.arrowCongr (targetWorkNumbering lam C h) (Equiv.refl _)))
  let dropUnit : Unit × targetGatePastBasis v lam C R (cvqcPrivate5_Last lam C) ≃
      targetGatePastBasis v lam C R (cvqcPrivate5_Last lam C) :=
    ⟨Prod.snd, fun x => ((),x), by rintro ⟨⟨⟩, x⟩; rfl, fun _ => rfl⟩
  let discard := ((cvqcPrivate5_targetTerminalGateFuture v lam C).prodCongr (Equiv.refl _)).trans dropUnit
  ((split.prodCongr discard).trans (Equiv.prodAssoc _ _ _)).trans
    ((Equiv.arrowCongr (cvqcPrivate5_targetTerminalGateOutputIndex lam C) (Equiv.refl _)).prodCongr (Equiv.refl _))

theorem targetTerminalGateBasis_at (v lam : ℕ) (C : TargetCircuit) (h : C.outW.Nodup) (R : Type)
    (x : TargetGateBoundaryBasis v lam C R (cvqcPrivate5_Last lam C)) :
    targetTerminalGateBasis v lam C h R x =
      (fun i => x.1 (targetOutputSelection lam C h i.val),
        targetTerminalWorkBasis lam C h (fun j => x.1 j.val), x.2.2) := rfl

private theorem cvqcPrivate5_targetTerminalGateFuturePad_one {v lam : ℕ} {C : TargetCircuit}
    (π : Equiv.Perm (Positions v)) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (i j : ℕ) (hj : j = 0)
    (p : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) i j)
    (x y : targetGateFutureBasis v lam C i j) :
    targetGateFuturePad π split tracks b i j p x y = 1 := by
  subst j
  change (if x = y then (1 : ℂ) else 0) = 1
  split
  · rfl
  · next h => exact (h (@Subsingleton.elim Unit _ x y)).elim

/-- The final whole-gate pad becomes the exact original output pad on the
terminal delete chart and the untouched work/retired pad on its reference. -/
theorem targetTerminalGateBoundaryPad {v lam : ℕ} {C : TargetCircuit} {R : Type}
    (h : C.outW.Nodup) (π : Equiv.Perm (Positions v))
    (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (b : TargetPadRefinement lam C) (T : Matrix R R ℂ) (keys : Fin (cvqcPrivate5_Full lam C) → Report v × Report v)
    (future : targetFreshPadSuffix (targetCompiledGatePadCut π split tracks b) (cvqcPrivate5_Last lam C) (cvqcPrivate5_Last lam C-cvqcPrivate5_Last lam C))
    (past : targetGatePastKeys v lam C (cvqcPrivate5_Last lam C)) :
    let e := targetTerminalGateBasis v lam C h R
    let k := padComponents (Positions v) ∘ keys
    let out := packetBankPadMatrix π (fun i : {i : Fin C.outW.length // cvqcPrivate5_Start lam C ≤ cvqcPrivate5_Start lam C+i.val} =>
      k (targetOutputSelection lam C h i.val))
    let work := packetBankPadMatrix π (targetTerminalWorkKeys lam C h k)
    let old := targetGatePastPad π T (cvqcPrivate5_Last lam C) past
    (targetGateBoundaryPad π split tracks b (cvqcPrivate5_Last lam C) T keys future past).submatrix e.symm e.symm =
      out ⊗ₖ (work ⊗ₖ old) := by
  intro e k out work old
  let o := targetOutputSelection lam C h
  let E := cvqcPrivate5_targetTerminalGateOutputIndex lam C
  let W := targetWorkNumbering lam C h
  let F := selectedRegister o (Report v)
  have hLive (x y : RegisterBasis v (cvqcPrivate5_Full lam C)) : packetBankPadMatrix π k x y =
      packetBankPadMatrix π (k ∘ o) (F x).1 (F y).1 *
        packetBankPadMatrix π (fun j : OutsideSelection o => k j.val) (F x).2 (F y).2 := by
    have hb := congrArg (fun M => M (F x) (F y)) (targetPacketBankPadMatrix_focus o π k)
    simpa only [F, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.kroneckerMap_apply] using hb
  have hOut (x y : RegisterBasis v C.outW.length) :
      out (x ∘ E.symm) (y ∘ E.symm) = packetBankPadMatrix π (k ∘ o) x y := by
    change packetBankPadMatrix π ((k ∘ o) ∘ E.symm) (x ∘ E.symm) (y ∘ E.symm) = _
    have h := congrArg (fun M => M (x ∘ E.symm) (y ∘ E.symm)) (packetBankPadMatrix_relabel E.symm π (k ∘ o))
    simpa only [Matrix.submatrix_apply, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] using h.symm
  have hWork (x y : OutsideSelection o → Report v) :
      work (x ∘ W.symm) (y ∘ W.symm) = packetBankPadMatrix π (fun j : OutsideSelection o => k j.val) x y := by
    change packetBankPadMatrix π ((fun j : OutsideSelection o => k j.val) ∘ W.symm)
      (x ∘ W.symm) (y ∘ W.symm) = _
    have h := congrArg (fun M => M (x ∘ W.symm) (y ∘ W.symm))
      (packetBankPadMatrix_relabel W.symm π (fun j : OutsideSelection o => k j.val))
    simpa only [Matrix.submatrix_apply, Equiv.symm_symm, Function.comp_assoc, Equiv.symm_comp_self,
      Function.comp_id] using h.symm
  ext a c
  obtain ⟨x,r⟩ := e.surjective a
  obtain ⟨y,s⟩ := e.surjective c
  subst a; subst c
  simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  change packetBankPadMatrix π k x.1 y.1 *
      (targetGateFuturePad π split tracks b (cvqcPrivate5_Last lam C) _ future x.2.1 y.2.1 * old x.2.2 y.2.2) = _
  rw [cvqcPrivate5_targetTerminalGateFuturePad_one π split tracks b _ _ (Nat.sub_self _), one_mul, hLive]
  rw [show e x = ((F x.1).1 ∘ E.symm,(F x.1).2 ∘ W.symm,x.2.2) from rfl,
    show e y = ((F y.1).1 ∘ E.symm,(F y.1).2 ∘ W.symm,y.2.2) from rfl]
  simp only [Matrix.kronecker_apply, hOut, hWork, mul_assoc]

end

end QSampVerif

end


