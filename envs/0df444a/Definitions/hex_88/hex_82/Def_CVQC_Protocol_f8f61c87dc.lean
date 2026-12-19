-- Prove2me | Definitions.hex_88.hex_82.Def_CVQC_Protocol_f8f61c87dc
-- name    : CVQC_Protocol_f8f61c87dc
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T02:59:59.406164+00:00
-- url     : https://prove2.me/theorems/8882db76-1e1b-5153-b4cd-be53918c0d4b
-- title:
--   Original graph output and native compiled readout
-- statement:
--   The clear output of an original graph copy factors into the normalized resource word and its spare rows, with a unit-modulus phase. The compiled target has the protocol’s accepted output width.
--
--   Formal sources
--
--   - [Lem_QSampVerif_ProtocolOriginalCleanGraphLeaf](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalCleanGraphLeaf.lean)
--   - [Lem_QSampVerif_ProtocolNativeGroupedCompiledOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolNativeGroupedCompiledOutput.lean)
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolOriginalCleanGraphLeaf.lean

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

import Definitions.hex_4f.hex_fe.Def_CVQC_GraphState_2b66f8c565
import Definitions.hex_67.hex_80.Def_CVQC_Protocol_a13f9c49e3
import Definitions.hex_70.hex_91.Def_CVQC_TargetCircuit_ad354713d8
import Definitions.hex_67.hex_12.Def_CVQC_ProtocolGroupedBellEffects
import Definitions.hex_d0.hex_39.Def_CVQC_ProtocolProtectedPostBell
import Definitions.hex_05.hex_c0.Def_CVQC_ProtocolProjectedBellEffects
import Definitions.hex_50.hex_8a.Def_CVQC_ProtocolOriginalGraphRecordedRows


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolOriginalCleanGraphLeaf


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 11200

namespace QSampVerif.PreparationTreeKind

open QAlgorithms QAlgorithms.Complexity HonestSourceEval Distillation NativeFixedTranscript TrapCode
open MBQCRealTrajectory PauliBinary TrapCopy
open scoped Classical Matrix

/-- The exact clear output of a selected original ideal graph copy
factors into the normalized resource word and its three original spare
rows. Its fixed-slot padding contributes one unit-modulus phase. -/
theorem originalClearGraphOutput (k : PreparationTreeKind) (v : ℕ) (hv : 1 ≤ v)
    (order : Bool) (π : Equiv.Perm (Fin (3*7^v))) :
    let n := k.physicalWires v
    let plan := fixedGateSlotCopyPlan (k.preparationSlots v π order) none
    let θ (r c : ℕ) := plan.angles.getD (c*(n+2)+r) 0
    let out := logicalOutput (show 2 ≤ n+2 by omega) θ plan.shape.columns (MBQCRecordedCopy.plusRows (n+2))
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ x : Qubits (n+2),
      out x = z * (k.plainResourceColumn v order π ((bitsEquiv _).symm (x ∘ k.resourceEmbedding v)) * ((Real.sqrt 2 : ℂ)⁻¹)^3) := by
  intro n plan θ out
  obtain ⟨z,hz,hOutput⟩ := fixedSlot_output (k.preparationSlots v π order) (MBQCRecordedCopy.plusRows (n+2))
  refine ⟨z,hz,?_⟩
  intro x
  let a := (bitsEquiv (n+2)).symm x
  have hBits : bitsOfZMod a = x := by rw [← bitsEquiv_apply]; exact (bitsEquiv _).apply_symm_apply _
  have hReport : k.terminalRegisterReport v a = k.resourceReportEquiv v (x ∘ k.resourceEmbedding v) := by
    funext j p
    unfold terminalRegisterReport
    rw [Function.comp_apply,resourceRow_flat]
    rfl
  have hRun := k.run_brickworkPadded_preparationSlots v hv order π a
  rw [hBits,hReport] at hRun
  have hOut := congrFun hOutput x
  change out x = z * runLayered (brickworkPaddedCircuit ((k.preparationSlots v π order).map Option.toList))
    (MBQCRecordedCopy.plusRows (n+2)) x at hOut
  rw [hOut,hRun]
  simp only [plainResourceColumn,Equiv.apply_symm_apply]
  rfl

end QSampVerif.PreparationTreeKind

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolNativeGroupedCompiledOutput


set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 10500

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout NativeFixedTranscript NativeLabel
open scoped Classical Matrix

theorem compiledTarget_outputWidth (lam : ℕ) (C : TargetCircuit) :
    C.outW.length = (compiledTargetCircuit lam C).outW.length :=
  (List.length_map ..).symm

/-- The original verifier's accepted sample has the exact alphabet of
the compiled law used in Theorem 14.5. -/
theorem protocolNativeAcceptedOutput_compiledWidth (V : ClassicalVerifier)
    (hWidth : ∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
      sample.length = (targetTerminalWires lam C).length) :
    ∀ lam C tape tr sample, V.output (V.view (commonInput lam C) tape tr) = some sample →
      sample.length = (compiledTargetCircuit lam C).outW.length := by
  intro lam C tape tr sample h
  exact (hWidth lam C tape tr sample h).trans
    ((targetTerminalWires_length lam C).trans (compiledTarget_outputWidth lam C))

private theorem cvqcPrivate10_nativeOutputBits_cast {n m : ℕ} (h : n = m) (z : Qubits n) :
    nativeOutputBits m (Equiv.cast (congrArg Qubits h) z) = nativeOutputBits n z := by
  cases h
  rfl

theorem compiledTarget_outputDist_atWord (lam : ℕ) (C : TargetCircuit) (z : Qubits C.outW.length) :
    let E := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
    (compiledTargetCircuit lam C).outputDist (E z) = compiledTargetLaw lam C (some (List.ofFn z)) := by
  intro E
  rw [← compiledTargetCircuit_pushSome]
  have hWord : List.ofFn (E z) = List.ofFn z := cvqcPrivate10_nativeOutputBits_cast (compiledTarget_outputWidth lam C) z
  rw [← hWord]
  change _ = ∑ w : Qubits (compiledTargetCircuit lam C).outW.length,
    if List.ofFn w = List.ofFn (E z) then (compiledTargetCircuit lam C).outputDist w else 0
  simp only [List.ofFn_injective.eq_iff,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- All source sectors contribute to one common complex grouped readout.
Each sector retains the same original source public setup, later tape
and stopped signed matrix for every terminal test. -/
noncomputable def protocolNativeGroupedReadoutAverage {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (x : Str) (P : Prover) (width : ℕ)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i)) :
    Qubits width → ℂ :=
  fun z => ∑ i, (weight i : ℂ) * protocolNativeGroupedReadout S (p i) V x P (k i) width (later i) (log i) (ρ i) z

/-- The source's real grouped terminal tests are exactly weighted tests
of this one finite accepted output, including the acceptance flag. -/
theorem acceptedExpectation_protocolNativeGroupedReadoutAverage {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (x : Str) (P : Prover) (width : ℕ)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i))
    (D : QDistinguisher) :
    let Y := protocolNativeGroupedReadoutAverage S V x P width weight p k later log ρ
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits width) (fun z => (Y z).re)) =
      ∑ i, weight i * nativeSourceHistoryObservable P.n (k i)
        (fun records => protocolGroupedSourceEffect S (p i) V x P (fun s => nativeOutputWord width (some s))
          (fun z => D.accept (some (nativeOutputBits width z))) (later i) (log i records)) (ρ i) := by
  intro Y
  rw [acceptedExpectation_nativeOutput]
  unfold Y protocolNativeGroupedReadoutAverage
  simp only [Complex.re_sum,Complex.re_ofReal_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  calc
    _ = weight i * ∑ z, D.accept (some (nativeOutputBits width z)) *
        (protocolNativeGroupedReadout S (p i) V x P (k i) width (later i) (log i) (ρ i) z).re := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun z _ => mul_left_comm ..)
    _ = _ := congrArg (weight i * ·)
      (protocolNativeGroupedReadout_weighted S (p i) V x P (k i) width (later i) (log i) (ρ i)
        (fun z => D.accept (some (nativeOutputBits width z)))).symm

private theorem cvqcPrivate10_protocolNativeGroupedReadoutAverage_cast {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (x : Str) (P : Prover) {n m : ℕ} (h : n = m)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i))
    (z : Qubits n) :
    protocolNativeGroupedReadoutAverage S V x P m weight p k later log ρ (Equiv.cast (congrArg Qubits h) z) =
      protocolNativeGroupedReadoutAverage S V x P n weight p k later log ρ z := by
  cases h
  rfl

/-- Center the actual grouped source output at the compiled benchmark.
The literal accepted alphabet and the compiled quantum output alphabet
are the same finite words, so this transport costs no error. -/
theorem protocolNativeGroupedReadoutAverage_compiled_centered {I : Type*} [Fintype I]
    (S : QFHEScheme) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (P : Prover)
    (weight : I → ℝ) (p : I → RSPPublicSetup) (k : I → ℕ) (later : I → Str)
    (log : I → List NativeSourcePublicRecord → RSPAttemptLog) (ρ : ∀ i, NativeSourcePublicState P.n (k i)) :
    let x := commonInput lam C
    let compiled := compiledTargetCircuit lam C
    let original := protocolNativeGroupedReadoutAverage S V x P C.outW.length weight p k later log ρ
    let Y := protocolNativeGroupedReadoutAverage S V x P compiled.outW.length weight p k later log ρ
    acceptedL1 (centerAccepted (fun z => (compiled.outputDist z : ℂ)) Y) =
      acceptedL1 (centerAccepted (fun z => (compiledTargetLaw lam C (some (List.ofFn z)) : ℂ)) original) := by
  intro x compiled original Y
  let E := Equiv.cast (congrArg Qubits (compiledTarget_outputWidth lam C))
  have hY (z : Qubits C.outW.length) : Y (E z) = original z :=
    cvqcPrivate10_protocolNativeGroupedReadoutAverage_cast S V x P (compiledTarget_outputWidth lam C) weight p k later log ρ z
  have hSum : (∑ z, Y z) = ∑ z, original z := by
    rw [← E.sum_comp Y]
    exact Finset.sum_congr rfl (fun z _ => hY z)
  unfold acceptedL1
  rw [← E.sum_comp (fun z => ‖centerAccepted (fun w => (compiled.outputDist w : ℂ)) Y z‖)]
  apply Finset.sum_congr rfl
  intro z _
  change ‖Y (E z) - (∑ w, Y w) * (compiled.outputDist (E z) : ℂ)‖ =
    ‖original z - (∑ w, original w) * (compiledTargetLaw lam C (some (List.ofFn z)) : ℂ)‖
  rw [hY,hSum,compiledTarget_outputDist_atWord]

end QSampVerif.HNTest.NativeMeasurement

end


