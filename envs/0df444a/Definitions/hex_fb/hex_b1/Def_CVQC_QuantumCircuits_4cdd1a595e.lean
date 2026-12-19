-- Prove2me | Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e
-- name    : CVQC_QuantumCircuits_4cdd1a595e
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T14:21:57.849484+00:00
-- url     : https://prove2.me/theorems/fbb1d60a-1b34-5032-9d5b-8d17f2e9dc57
-- title:
--   Authenticated Gate Program
-- statement:
--   - **Authenticated Gate Program.** The only work for an aligned CNOT is the transversal Clifford on the two placed packets. Its output packets stay at the same addresses.
--   - **Placed Hadamards.** Selected Hadamards act by the full product kernel on those wires, retaining the identical ambient basis indices everywhere else.
--   - **Shared Pipeline Branch.** An arbitrary data vector with a specified classical basis assignment on its complementary wires.
--   - **Shared Pipeline Evaluation.** The current interval consists of fresh zero wires. The shared data and all preceding workspace wires may carry an arbitrary joint quantum state.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeAuthenticatedGateProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAuthenticatedGateProgram.lean), [Lem_QSampVerif_NativePlacedHadamards](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePlacedHadamards.lean), [Lem_QSampVerif_NativeSharedPipelineBranch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineBranch.lean), [Lem_QSampVerif_NativeSharedPipelineEvaluation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineEvaluation.lean), [Lem_QSampVerif_NativeSharedPipelineWorkspace](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineWorkspace.lean), [Lem_QSampVerif_NativeSharedPipelineLiteral](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineLiteral.lean), [Lem_QSampVerif_NativeSharedPipelineReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineReplay.lean), [Lem_QSampVerif_NativeSharedAdaptiveOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedAdaptiveOutput.lean), [Lem_QSampVerif_NativeSharedAdaptiveRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedAdaptiveRecords.lean), [Lem_QSampVerif_NativeSharedProtocolOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedProtocolOutput.lean), [Lem_QSampVerif_NativeRelativeArena](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeRelativeArena.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAuthenticatedGateProgram.lean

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

import Definitions.hex_ce.hex_33.Def_CVQC_CCZ_826aa7c2f6
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Definitions.hex_90.hex_4d.Def_CVQC_Compiler_51be4d0eb5
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAuthenticatedGateProgram


set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity TrapCode CCZInjection TriorthogonalCCZ

/-- The only work for an aligned CNOT is the transversal Clifford on the
two placed packets. Its output packets stay at the same addresses. -/
def nativeAlignedCNOTEval {n ambient : ℕ} (place : Fin 2 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval [PacketGate.cnot (Function.Embedding.refl (Fin 2))] [] place

theorem nativeAlignedCNOTProgram_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 2 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      n ≤ gates →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeAlignedCNOTEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime [PacketGate.cnot (Function.Embedding.refl (Fin 2))] []
  exact ⟨f,hf,fun place gates reports hg => h place gates reports (by simpa using hg) (by simp)⟩

def nativeReadPacketGateWord : MeasurementBasis → List (PacketGate 1)
  | .x => [PacketGate.hadamard 0]
  | .z => []

/-- Measurement in X changes basis on the placed packet. Measurement in
Z reads the same physical wire order directly. -/
def nativePacketReadEval {n ambient : ℕ} (basis : MeasurementBasis) (place : Fin 1 × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval (nativeReadPacketGateWord basis) [0] place

theorem nativePacketReadProgram_polytime (basis : MeasurementBasis) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin 1 × Fin n ↪ Fin ambient) (gates reports : ℕ),
      n ≤ gates → n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativePacketReadEval basis place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime (nativeReadPacketGateWord basis) [0]
  refine ⟨f,hf,fun place gates reports hg hr => h place gates reports ?_ (by simpa using hr)⟩
  cases basis
  · simp [nativeReadPacketGateWord]
  · simpa [nativeReadPacketGateWord] using hg

def bellReadPacketRole {pairs : ℕ} (i : Fin pairs) (j : Fin 2) : Fin (pairs*2) := finProdFinEquiv (i,j)

def bellReadAddressPair {pairs : ℕ} (i : Fin pairs) : Fin 2 ↪ Fin (pairs*2) where
  toFun := bellReadPacketRole i
  inj' := fun _ _ h => congrArg Prod.snd (finProdFinEquiv.injective h)

/-- Each Bell group uses the original aligned CNOT from the first packet
to the second, then rotates the first packet into X basis for readout. -/
def nativeBellReadGateWord (pairs : ℕ) : List (PacketGate (pairs*2)) :=
  (List.finRange pairs).map (PacketGate.cnot ∘ bellReadAddressPair) ++
    (List.finRange pairs).map (fun i => PacketGate.hadamard (bellReadPacketRole i 0))

def nativeBellReadEval {pairs n ambient : ℕ} (place : Fin (pairs*2) × Fin n ↪ Fin ambient) : EvalCircuit :=
  packetCliffordEval (nativeBellReadGateWord pairs) (List.finRange (pairs*2)) place

theorem nativeBellReadGateWord_length (pairs : ℕ) : (nativeBellReadGateWord pairs).length = pairs*2 := by
  simp [nativeBellReadGateWord,Nat.mul_two]

/-- The public fixed-width program for a parallel Bell read emits the
paired X and Z raw packets in physical coordinate order. -/
theorem nativeBellReadProgram_polytime (pairs : ℕ) : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ {n ambient : ℕ} (place : Fin (pairs*2) × Fin n ↪ Fin ambient) (gates reports : ℕ),
      pairs*2*n ≤ gates → pairs*2*n ≤ reports →
      f (tup [unary ambient,unary gates,unary reports,packetRows place,unary n]) =
        NativeProgramEncoding.evalProgram ambient gates reports (nativeBellReadEval place) le_rfl := by
  obtain ⟨f,hf,h⟩ := packetCliffordProgramFromRows_polytime (nativeBellReadGateWord pairs) (List.finRange (pairs*2))
  refine ⟨f,hf,fun place gates reports hg hr => h place gates reports ?_ ?_⟩
  · simpa only [nativeBellReadGateWord_length] using hg
  · simpa only [List.length_finRange] using hr

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePlacedHadamards


set_option autoImplicit false
set_option maxRecDepth 4200
set_option maxHeartbeats 1600000

namespace QSampVerif.TriorthogonalCCZ

open QAlgorithms QAlgorithms.Complexity
open scoped BigOperators

private def cvqcPrivate2_qubitsConsEquiv (n : ℕ) : Bool × Qubits n ≃ Qubits (n+1) where
  toFun a := Fin.cons a.1 a.2
  invFun x := (x 0,Fin.tail x)
  left_inv a := by cases a; simp
  right_inv x := by
    funext i
    cases i using Fin.cases <;> simp [Fin.tail]

private def cvqcPrivate2_headOmitted {n ambient : ℕ} (e : Fin (n+1) ↪ Fin ambient) : Fin n ↪ Fin ambient :=
  ⟨fun i => e i.succ,fun _ _ h => Fin.succ_inj.mp (e.injective h)⟩

private theorem cvqcPrivate2_replaceTail_head {n ambient : ℕ} (e : Fin (n+1) ↪ Fin ambient) (x : Qubits ambient) (b : Qubits n) :
    Steane.replaceBits (cvqcPrivate2_headOmitted e) x b (e 0) = x (e 0) :=
  Steane.replaceBits_outside _ _ _ _ (fun ⟨i,h⟩ => Fin.succ_ne_zero i (e.injective h))

private theorem cvqcPrivate2_replaceHeadTail {n ambient : ℕ} (e : Fin (n+1) ↪ Fin ambient) (x : Qubits ambient)
    (h : Bool) (b : Qubits n) :
    Function.update (Steane.replaceBits (cvqcPrivate2_headOmitted e) x b) (e 0) h = Steane.replaceBits e x (Fin.cons h b) := by
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i,rfl⟩ := hj
    cases i using Fin.cases with
    | zero => rw [Function.update_self,Steane.replaceBits_inside,Fin.cons_zero]
    | succ i =>
      rw [Function.update_of_ne (fun he => Fin.succ_ne_zero i (e.injective he)),Steane.replaceBits_inside,Fin.cons_succ]
      exact Steane.replaceBits_inside (cvqcPrivate2_headOmitted e) x b i
  · rw [Function.update_of_ne (fun h => hj ⟨0,h.symm⟩),Steane.replaceBits_outside e _ _ _ hj]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨i,h⟩ => hj ⟨i.succ,h⟩)

/-- Selected Hadamards act by the full product kernel on those wires,
retaining the identical ambient basis indices everywhere else. -/
theorem runPlacedHadamards {n ambient : ℕ} (e : Fin n ↪ Fin ambient) (ψ : QState ambient) (x : Qubits ambient) :
    runLayered (List.ofFn fun i : Fin n => [Instr.h (e i)]) ψ x =
      ∑ b : Qubits n, (∏ i, hMat (x (e i)) (b i)) * ψ (Steane.replaceBits e x b) := by
  classical
  induction n generalizing ψ with
  | zero =>
    have h : ∀ b : Qubits 0, Steane.replaceBits e x b = x := by
      intro b
      funext j
      exact Steane.replaceBits_outside e x b j (fun ⟨i,_⟩ => i.elim0)
    simp [runLayered,h]
  | succ n ih =>
    let next := cvqcPrivate2_headOmitted e
    have hLayers : (List.ofFn fun i : Fin (n+1) => [Instr.h (e i)]) =
        [Instr.h (e 0)] :: List.ofFn (fun i : Fin n => [Instr.h (next i)]) := by
      rw [List.ofFn_succ]
      rfl
    rw [hLayers]
    change runLayered (List.ofFn fun i : Fin n => [Instr.h (next i)]) (apply1 hMat (e 0) ψ) x = _
    rw [ih next (apply1 hMat (e 0) ψ),← Equiv.sum_comp (cvqcPrivate2_qubitsConsEquiv n),Fintype.sum_prod_type]
    simp only [apply1,cvqcPrivate2_qubitsConsEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,
      Fin.cons_zero,Fin.cons_succ,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro h _
    apply Finset.sum_congr rfl
    intro t _
    change (∏ i : Fin n, hMat (x (e i.succ)) (t i)) *
      (hMat (Steane.replaceBits (cvqcPrivate2_headOmitted e) x t (e 0)) h *
        ψ (Function.update (Steane.replaceBits (cvqcPrivate2_headOmitted e) x t) (e 0) h)) = _
    rw [cvqcPrivate2_replaceTail_head,cvqcPrivate2_replaceHeadTail]
    ring

end QSampVerif.TriorthogonalCCZ

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineBranch


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeProgramEncoding BoundedStackExecution E261Clock
open NativeFixedTranscript NativeRoundSerializer HNTest.NativeMeasurement
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- An arbitrary data vector with a specified classical basis assignment on
its complementary wires. -/
def dataWithWorkspace {n m : ℕ} (e : Fin n ↪ Fin m) (φ : QState n) (basis : Qubits m) : QState m :=
  fun x => if ∀ j ∉ Set.range e, x j = basis j then φ (x ∘ e) else 0

private theorem cvqcPrivate3_loaded_dataWorkspace {n m : ℕ} (e : Fin n ↪ Fin m) (φ : QState n) (w : List (Fin m)) (msg : Str)
    (hMask : ∀ i, xmask w msg (e i) = false) :
    loadX w msg (dataWithWorkspace e φ (fun _ => false)) = dataWithWorkspace e φ (xmask w msg) := by
  funext x
  let y (j : Fin m) := xor (x j) (xmask w msg j)
  have hData : y ∘ e = x ∘ e := by
    funext j
    change xor (x (e j)) (xmask w msg (e j)) = x (e j)
    rw [hMask,Bool.xor_false]
  have hOutside : (∀ j ∉ Set.range e, y j = false) ↔ ∀ j ∉ Set.range e, x j = xmask w msg j := by
    have hXor (p q : Bool) : xor p q = false ↔ p = q := by cases p <;> cases q <;> decide
    exact ⟨fun h j hj => (hXor ..).mp (h j hj),fun h j hj => (hXor ..).mpr (h j hj)⟩
  change (if ∀ j ∉ Set.range e, y j = false then φ (y ∘ e) else 0) = _
  rw [hData]
  exact if_congr hOutside rfl rfl

private theorem cvqcPrivate3_embedded_dataWorkspace {n m : ℕ} (e : Fin n ↪ Fin m) (φ : QState n) (basis : Qubits m) (c : Layered n) :
    runLayered (Steane.embedCircuit e c) (dataWithWorkspace e φ basis) = dataWithWorkspace e (runLayered c φ) basis := by
  funext x
  rw [Steane.runEmbedded_apply]
  have hBefore (v : Qubits n) : dataWithWorkspace e φ basis (Steane.replaceBits e x v) =
      if ∀ j ∉ Set.range e, x j = basis j then φ v else 0 := by
    have hData : Steane.replaceBits e x v ∘ e = v := funext (Steane.replaceBits_inside _ _ _)
    have hOutside (j : Fin m) (hj : j ∉ Set.range e) : Steane.replaceBits e x v j = x j :=
      Steane.replaceBits_outside _ _ _ _ hj
    unfold dataWithWorkspace
    rw [hData]
    exact if_congr (forall_congr' fun j => imp_congr_right fun hj => by rw [hOutside j hj]) rfl rfl
  rw [show (fun v => dataWithWorkspace e φ basis (Steane.replaceBits e x v)) =
    (fun v => if ∀ j ∉ Set.range e, x j = basis j then φ v else 0) from funext hBefore]
  change _ = (if ∀ j ∉ Set.range e, x j = basis j then runLayered c φ (x ∘ e) else 0)
  by_cases h : ∀ j ∉ Set.range e, x j = basis j
  · simp only [if_pos h]
  · simp only [if_neg h,Steane.runLayered_zero]

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The new compiler and report registers contribute a workspace amplitude
that depends only on the message and the observed word. -/
def PipelineBounds.branchWorkspace (d : PipelineBounds) (msg : Str) (reply : Qubits d.reports) : QState (d.width M.toTM2ComputableAux) :=
  let A := M.toTM2ComputableAux
  let L := d.layout A
  let W := d.compilerWires A
  let mask := xmask (List.ofFn (d.inputWire A)) (padEnc msg)
  fun x => runLayered (W.preparation d.fits (Padded.circuit A d.cap d.time))
    (dataWithWorkspace (dataWire L) (fun _ => 1) mask) (reportXorBasis L reply x)

/-- On the exact compiler input bytes, a raw report branch factors into
the direct native data projection and the private workspace amplitude.
The report comparison includes the literal ordering and padding. -/
theorem PipelineBounds.rawResponse_eval (d : PipelineBounds) (c : Layered d.data) (reports : List (Fin d.data))
    (hGates : c.flatten.length ≤ d.gates)
    (hDecoder : f (evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl) =
      rawEvalProgram d.data d.gates d.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl).length ≤ d.time)
    (hBound : (evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl).length + d.time * pushMax M.tm.m ≤ d.cap)
    (φ : QState d.data) (reply : Qubits d.reports) :
    let A := M.toTM2ComputableAux
    let L := d.layout A
    let msg := evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl
    let direct : QState d.data := fun u => if desiredReport reports u = reply then runLayered c φ u else 0
    rawResponse (some (d.roundStep A)) msg (List.ofFn reply) (dataWithWorkspace (dataWire L) φ (fun _ => false)) =
      fun x => direct (x ∘ dataWire L) * d.branchWorkspace M msg reply x := by
  intro A L msg direct
  let e := dataWire L
  let W := d.compilerWires A
  let p := Padded.circuit A d.cap d.time
  let ws := List.ofFn (d.inputWire A)
  let mask := xmask ws (padEnc msg)
  let a := Padded.initialBasis A d.cap d.time msg
  let state := dataWithWorkspace e φ (fun _ => false)
  let ζ := dataWithWorkspace e φ mask
  let unitWorkspace := dataWithWorkspace e (fun _ => 1) mask
  have hMask (i : Fin d.data) : mask (e i) = false := by
    unfold mask ws
    rw [Padded.xmask_ofFn]
    apply Steane.replaceBits_outside
    rintro ⟨j,hj⟩
    exact W.offGate (Padded.inputWire A d.cap d.time j) (Fin.castLEEmb (by
      unfold NativeProgramCode.width NativeProgramInterpreter.width
      omega) i) hj
  have hLoad : loadX ws (padEnc msg) state = ζ := cvqcPrivate3_loaded_dataWorkspace e φ ws (padEnc msg) hMask
  have ready (v : QState d.data) : TagInterpreterReady W a (dataWithWorkspace e v mask) := by
    rw [← cvqcPrivate3_loaded_dataWorkspace e v ws (padEnc msg) hMask]
    apply d.loaded_ready A
    apply d.ready_of_outsideDataZero A
    intro x hx j hj
    by_contra h
    apply hx
    exact if_neg (fun he => h (he j hj))
  obtain ⟨b,hp,hOutput⟩ := Padded.circuit_padded_correct M msg d.time d.cap hTime hBound
  have hOut : b ∘ W.paddedOutput = paddedBank d.cap (rawEvalProgram d.data d.gates d.reports (fullEval c reports) le_rfl) :=
    hOutput.trans (congrArg (paddedBank d.cap) hDecoder)
  have hUnit (x : Qubits (d.width A)) (hx : x ∘ W.localBank ≠ a) : unitWorkspace x = 0 := by
    by_contra h
    exact hx ((ready (fun _ => 1) x h).1)
  have hSelected : (fun y => if desiredReport reports (y ∘ e) = reply then
      runLayered (Steane.embedCircuit e c) ζ y else 0) = dataWithWorkspace e direct mask := by
    rw [show runLayered (Steane.embedCircuit e c) ζ = dataWithWorkspace e (runLayered c φ) mask from cvqcPrivate3_embedded_dataWorkspace e φ mask c]
    funext y
    unfold dataWithWorkspace
    change (if desiredReport reports (y ∘ e) = reply then
      (if ∀ j ∉ Set.range e, y j = mask j then runLayered c φ (y ∘ e) else 0) else 0) =
      (if ∀ j ∉ Set.range e, y j = mask j then
        (if desiredReport reports (y ∘ e) = reply then runLayered c φ (y ∘ e) else 0) else 0)
    split <;> split <;> simp_all only
  have hProduct : dataWithWorkspace e direct mask = fun y => direct (y ∘ e) * unitWorkspace y := by
    funext y
    simp only [unitWorkspace,dataWithWorkspace]
    split <;> simp
  funext x
  change (if (List.ofFn (reportWire L)).map x = List.ofFn reply then
    runLayered (singletonLayers (W.circuit d.fits p)) (loadX ws (padEnc msg) state) x else 0) = _
  rw [List.map_ofFn,singletonLayers_run,hLoad]
  simp only [List.ofFn_injective.eq_iff]
  have h := W.circuit_selected_padded_state d.fits p a b hp c reports hGates hOut ζ (ready φ) reply x
  change (if x ∘ reportWire L = reply then runLayered (W.circuit d.fits p) ζ x else 0) = _ at h
  rw [h,hSelected,hProduct,W.preparation_data_mul d.fits p a b hp unitWorkspace hUnit direct,reportXorBasis_data]
  rfl

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineEvaluation


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeRoundSerializer NativeFixedTranscript BoundedStackExecution Turing NativeProgramEncoding E261Clock
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The current interval consists of fresh zero wires. The shared data and
all preceding workspace wires may carry an arbitrary joint quantum state. -/
def SharedPipelinePlacement.WorkspaceZero (R : SharedPipelinePlacement A) (ψ : QState R.ambient) : Prop :=
  ∀ x, ψ x ≠ 0 → ∀ j : Fin R.ambient,
    R.fresh ≤ j.val → j.val < R.fresh+(R.bounds.width A-R.bounds.data) → x j = false

/-- The basis assignment obtained by restoring the current private workspace
while retaining the shared core and all other physical coordinates. -/
def SharedPipelinePlacement.restoreWorkspace (R : SharedPipelinePlacement A) (x : Qubits R.ambient) : Qubits R.ambient :=
  let e := dataWire (R.bounds.layout A)
  Steane.replaceBits (R.wires A) x (Steane.replaceBits e (fun _ => false) (x ∘ R.core A))

private theorem cvqcPrivate4_restoreWorkspace_core (R : SharedPipelinePlacement A) (x : Qubits R.ambient) :
    R.restoreWorkspace A x ∘ R.core A = x ∘ R.core A := by
  funext i
  let e := dataWire (R.bounds.layout A)
  have hi : R.core A i = R.wires A (e i) := (congrFun (congrArg DFunLike.coe (R.dataWire_eq_core A)) i).symm
  change R.restoreWorkspace A x (R.core A i) = x (R.core A i)
  conv_lhs => rw [hi]
  unfold SharedPipelinePlacement.restoreWorkspace
  rw [Steane.replaceBits_inside,Steane.replaceBits_inside]
  rfl

private theorem cvqcPrivate4_replace_restoreWorkspace (R : SharedPipelinePlacement A) (x : Qubits R.ambient) (u : Qubits R.bounds.data) :
    Steane.replaceBits (R.core A) (R.restoreWorkspace A x) u =
      Steane.replaceBits (R.wires A) x (Steane.replaceBits (dataWire (R.bounds.layout A)) (fun _ => false) u) := by
  let e := dataWire (R.bounds.layout A)
  let f := R.wires A
  have hE : e.trans f = R.core A := R.dataWire_eq_core A
  funext j
  by_cases hOn : ∃ i, f i = j
  · obtain ⟨i,rfl⟩ := hOn
    rw [Steane.replaceBits_inside]
    by_cases hCore : ∃ k, e k = i
    · obtain ⟨k,rfl⟩ := hCore
      rw [← hE]
      exact (Steane.replaceBits_inside (e.trans f) _ _ k).trans (Steane.replaceBits_inside e _ _ k).symm
    · have hOutside : ¬∃ k, R.core A k = f i := by
        rw [← hE]
        rintro ⟨k,hk⟩
        exact hCore ⟨k,f.injective hk⟩
      rw [Steane.replaceBits_outside _ _ _ _ hOutside,Steane.replaceBits_outside _ _ _ _ hCore]
      unfold SharedPipelinePlacement.restoreWorkspace
      rw [Steane.replaceBits_inside,Steane.replaceBits_outside _ _ _ _ hCore]
  · have hOutside : ¬∃ k, R.core A k = j := by
      rw [← hE]
      rintro ⟨k,hk⟩
      exact hOn ⟨e k,hk⟩
    rw [Steane.replaceBits_outside _ _ _ _ hOutside,Steane.replaceBits_outside _ _ _ _ hOn]
    exact Steane.replaceBits_outside _ _ _ _ hOn

private theorem cvqcPrivate4_sharedWorkspace_fiber (R : SharedPipelinePlacement A) (ψ : QState R.ambient)
    (hReady : R.WorkspaceZero A ψ) (x : Qubits R.ambient) :
    let e := dataWire (R.bounds.layout A)
    let f := R.wires A
    let input (u : Qubits R.bounds.data) := ψ (Steane.replaceBits f x (Steane.replaceBits e (fun _ => false) u))
    (fun y => ψ (Steane.replaceBits f x y)) = dataWithWorkspace e input (fun _ => false) := by
  intro e f input
  funext y
  change ψ (Steane.replaceBits f x y) = (if ∀ j ∉ Set.range e, y j = false then input (y ∘ e) else 0)
  split
  · rename_i h
    have hY : Steane.replaceBits e (fun _ => false) (y ∘ e) = y := by
      funext j
      by_cases hj : ∃ i, e i = j
      · obtain ⟨i,rfl⟩ := hj
        exact Steane.replaceBits_inside _ _ _ _
      · rw [Steane.replaceBits_outside _ _ _ _ hj,h j hj]
    unfold input
    rw [hY]
  · rename_i h
    by_contra hn
    apply h
    intro j hj
    have hBounds := R.workspace_bounds A j hj
    exact (Steane.replaceBits_inside f x y j).symm.trans (hReady _ hn (f j) hBounds.1 hBounds.2)

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The actual embedded Eval branch applies the exact decoded Eval circuit to
its original shared wires. It preserves joint amplitudes with every
spectator outside the current workspace interval. The only extra factor is
fixed by the literal verifier program and the observed physical report. -/
theorem SharedPipelinePlacement.rawResponse_eval (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (hGates : c.flatten.length ≤ R.bounds.gates)
    (hDecoder : f (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl) =
      rawEvalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length ≤ R.bounds.time)
    (hBound : (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length +
      R.bounds.time*pushMax M.tm.m ≤ R.bounds.cap)
    (ψ : QState R.ambient) (hReady : R.WorkspaceZero M.toTM2ComputableAux ψ) (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let d := R.bounds
    let msg := evalProgram d.data d.gates d.reports (fullEval c reports) le_rfl
    rawResponse (some (R.step A)) msg (List.ofFn reply) ψ = fun x =>
      (if desiredReport reports (x ∘ R.core A) = reply then
        runLayered (Steane.embedCircuit (R.core A) c) ψ (R.restoreWorkspace A x) else 0) *
      d.branchWorkspace M msg reply (x ∘ R.wires A) := by
  intro A d msg
  let e := dataWire (d.layout A)
  let embed := R.wires A
  have he := R.dataWire_eq_core A
  change e.trans embed = R.core A at he
  funext x
  let input (u : Qubits d.data) := ψ (Steane.replaceBits embed x (Steane.replaceBits e (fun _ => false) u))
  have hFiber : (fun y => ψ (Steane.replaceBits embed x y)) = dataWithWorkspace e input (fun _ => false) :=
    cvqcPrivate4_sharedWorkspace_fiber A R ψ hReady x
  have hDirect : runLayered (Steane.embedCircuit (R.core A) c) ψ (R.restoreWorkspace A x) =
      runLayered c input (x ∘ R.core A) := by
    rw [Steane.runEmbedded_apply,cvqcPrivate4_restoreWorkspace_core]
    congr 1
    funext u
    rw [cvqcPrivate4_replace_restoreWorkspace]
  have h := rawResponse_remapStep_apply embed (d.roundStep A) msg (List.ofFn reply) ψ x
  change rawResponse (some (R.step A)) msg (List.ofFn reply) ψ x = _ at h
  rw [h,hFiber,hDirect]
  have hLocal := d.rawResponse_eval M c reports hGates hDecoder hTime hBound input reply
  have ha := congrFun hLocal (x ∘ embed)
  change _ = (if desiredReport reports (x ∘ e.trans embed) = reply then runLayered c input (x ∘ e.trans embed) else 0) *
    d.branchWorkspace M msg reply (x ∘ embed) at ha
  rw [he] at ha
  exact ha

private theorem cvqcPrivate4_rawResponse_remapStep_zero_outside {n m : ℕ} (e : Fin n ↪ Fin m) (s : RoundStep n)
    (msg raw : Str) (ψ : QState m) (j : Fin m) (hj : j ∉ Set.range e)
    (h : ∀ x, ψ x ≠ 0 → x j = false) (x : Qubits m) :
    rawResponse (some (remapStep e s)) msg raw ψ x ≠ 0 → x j = false := by
  intro hn
  by_contra hBad
  apply hn
  have hZero : (fun y => ψ (Steane.replaceBits e x y)) = 0 := by
    funext y
    by_contra hy
    exact hBad ((Steane.replaceBits_outside _ _ _ _ hj).symm.trans (h _ hy))
  rw [rawResponse_remapStep_apply,hZero]
  unfold rawResponse loadX
  change (if _ then runLayered s.circ (fun _ : Qubits n => 0) (x ∘ e) else 0) = 0
  rw [Steane.runLayered_zero]
  exact ite_self _

theorem rawResponse_widenPipelinePrefixStep {n m : ℕ} (h : n ≤ m) (s : RoundStep n)
    (msg raw : Str) (ψ : QState m) :
    rawResponse (some (widenPipelinePrefixStep h s)) msg raw ψ =
      rawResponse (some (remapStep (Fin.castLEEmb h) s)) msg raw ψ := by
  funext x
  let e := Fin.castLEEmb h
  change (if (s.outW.map e).map x = raw then runLayered (Steane.embedCircuit e s.circ)
    (loadX (s.inW.map e) (padEnc msg) ψ) x else 0) = _
  change _ = (if (s.outW.map e).map x = raw then runLayered (singletonLayers (Steane.embedCircuit e s.circ))
    (loadX (s.inW.map e) (padEnc msg) ψ) x else 0)
  rw [singletonLayers_run]

/-- A measured shared Eval round leaves every later private interval clean,
including when its incoming core is entangled with earlier report banks. -/
theorem sharedPipelineAt_preserves_later_workspace (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (i j : Fin rounds) (hij : i < j) (msg raw : Str)
    (ψ : QState (P.n+rounds*(d.width A-d.data))) :
    let first := sharedPipelineAt A P d hData rounds i
    let later := sharedPipelineAt A P d hData rounds j
    later.WorkspaceZero A ψ → later.WorkspaceZero A (rawResponse (some (first.step A)) msg raw ψ) := by
  intro first later hClean x hx l hlo hhi
  apply cvqcPrivate4_rawResponse_remapStep_zero_outside (first.wires A) (d.roundStep A) msg raw ψ l _
    (fun y hy => hClean y hy l hlo hhi) x hx
  rintro ⟨s,hs⟩
  by_cases h : s ∈ Set.range (dataWire (d.layout A))
  · obtain ⟨z,rfl⟩ := h
    have hv := congrArg Fin.val hs
    have hValue : z.val = l.val := (first.dataWire_val A z).symm.trans hv
    have hz := z.isLt
    change P.n+j.val*(d.width A-d.data) ≤ l.val at hlo
    omega
  · have hb := (first.workspace_bounds A s h).2
    rw [hs] at hb
    change l.val < P.n+i.val*(d.width A-d.data)+(d.width A-d.data) at hb
    change P.n+j.val*(d.width A-d.data) ≤ l.val at hlo
    have hj := Nat.mul_le_mul_right (d.width A-d.data) (Nat.succ_le_of_lt hij)
    rw [Nat.succ_mul] at hj
    omega

/-- Every earlier appended or original round preserves the workspace of
the scheduled Eval round, for every message and every raw reply. -/
theorem appendSharedPipeline_workspace_before (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (j : Fin rounds) (k : ℕ) (hk : k < P.steps.length+j.val) (msg raw : Str)
    (ψ : QState (P.n+rounds*(d.width A-d.data))) :
    let R := sharedPipelineAt A P d hData rounds j
    let Q := appendSharedPipeline A P d hData rounds
    R.WorkspaceZero A ψ → R.WorkspaceZero A (rawResponse Q.steps[k]? msg raw ψ) := by
  intro R Q hClean
  by_cases hOld : k < P.steps.length
  · let before := P.steps.map (widenPipelinePrefixStep (Nat.le_add_right P.n (rounds*(d.width A-d.data))))
    let after : List (RoundStep (P.n+rounds*(d.width A-d.data))) :=
      List.ofFn (fun i : Fin rounds => (sharedPipelineAt A P d hData rounds i).step A)
    let s := P.steps[k]'hOld
    have hAt : Q.steps[k]? = some (widenPipelinePrefixStep (Nat.le_add_right ..) s) := by
      have hBefore : k < before.length := by simpa only [before,List.length_map] using hOld
      change (before ++ after)[k]? = _
      rw [List.getElem?_append_left hBefore]
      unfold before
      rw [List.getElem?_map,List.getElem?_eq_getElem hOld]
      rfl
    erw [hAt,rawResponse_widenPipelinePrefixStep]
    intro x hx l hl hr
    apply cvqcPrivate4_rawResponse_remapStep_zero_outside _ s msg raw ψ l _ (fun y hy => hClean y hy l hl hr) x hx
    rintro ⟨i,hi⟩
    have hVal := congrArg Fin.val hi
    change i.val = l.val at hVal
    change P.n+j.val*(d.width A-d.data) ≤ l.val at hl
    have hh := i.isLt
    omega
  · let i : Fin rounds := ⟨k-P.steps.length,by have h := j.isLt; omega⟩
    have hIndex : k = P.steps.length+i.val := by dsimp only [i]; omega
    have hij : i < j := by change k-P.steps.length < j.val; omega
    have hAt : Q.steps[k]? = some ((sharedPipelineAt A P d hData rounds i).step A) :=
      hIndex.symm ▸ appendSharedPipeline_step_at A P d hData rounds i
    erw [hAt]
    exact sharedPipelineAt_preserves_later_workspace A P d hData rounds i j hij msg raw ψ hClean

/-- Every prefix ending by a scheduled Eval round leaves that round's
private interval zero when started from the actual initialized prover. -/
theorem appendSharedPipeline_workspace_after_prefix (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (j : Fin rounds) (next : Transcript → Str) (k : ℕ) (hBefore : k ≤ P.steps.length+j.val)
    (a : Path (appendSharedPipeline A P d hData rounds) 0 k) :
    let Q := appendSharedPipeline A P d hData rounds
    let R := sharedPipelineAt A P d hData rounds j
    R.WorkspaceZero A (adaptivePath Q next 0 k a [] (zeroState Q.n)).2 := by
  intro Q R
  have hRun (i k : ℕ) (hCut : i+k ≤ P.steps.length+j.val) (a : Path Q i k) (tr : Transcript) (ψ : QState Q.n)
      (hReady : R.WorkspaceZero A ψ) : R.WorkspaceZero A (adaptivePath Q next i k a tr ψ).2 := by
    induction k generalizing i tr ψ with
    | zero => exact hReady
    | succ k ih =>
      obtain ⟨q,rest⟩ := a
      let step := Q.steps[i]?
      let msg := next tr
      let raw := reply step q
      have hSupported := appendSharedPipeline_workspace_before A P d hData rounds j i (by omega) msg raw ψ hReady
      change R.WorkspaceZero A (rawResponse step msg raw ψ) at hSupported
      erw [rawResponse_reply step msg q ψ] at hSupported
      exact ih (i+1) (by omega) rest (tr++[(msg,raw)]) (response step msg ψ q) hSupported
  apply hRun 0 k (by omega) a [] (zeroState Q.n)
  intro y hy l hlo hhi
  by_contra hn
  apply hy
  exact if_neg (fun hz => hn (congrFun hz l))

/-- The scheduled workspace is still zero when its Eval round begins. -/
theorem appendSharedPipeline_workspace_on_path (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (j : Fin rounds) (next : Transcript → Str)
    (a : Path (appendSharedPipeline A P d hData rounds) 0 (P.steps.length+j.val)) :
    let Q := appendSharedPipeline A P d hData rounds
    let R := sharedPipelineAt A P d hData rounds j
    R.WorkspaceZero A (adaptivePath Q next 0 (P.steps.length+j.val) a [] (zeroState Q.n)).2 :=
  appendSharedPipeline_workspace_after_prefix A P d hData rounds j next _ le_rfl a

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineWorkspace


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeProgramEncoding BoundedStackExecution E261Clock
open NativeFixedTranscript NativeRoundSerializer Steane
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private def cvqcPrivate5_agreeOff {n m : ℕ} (e : Fin n ↪ Fin m) (x y : Qubits m) : Prop :=
  ∀ i ∉ Set.range e, x i = y i

private theorem cvqcPrivate5_dataWithWorkspace_one {n m : ℕ} (e : Fin n ↪ Fin m) (x y : Qubits m) :
    dataWithWorkspace e (fun _ => 1) y x = if cvqcPrivate5_agreeOff e x y then 1 else 0 := by
  unfold dataWithWorkspace cvqcPrivate5_agreeOff
  by_cases h : ∀ i ∉ Set.range e, x i = y i
  · simp only [if_pos h]
  · simp only [if_neg h]

private theorem cvqcPrivate5_agreeOff_iff_replace {n m : ℕ} (e : Fin n ↪ Fin m) (x y : Qubits m) :
    cvqcPrivate5_agreeOff e x y ↔ x = replaceBits e y (x ∘ e) := by
  constructor
  · intro h
    funext i
    by_cases hi : i ∈ Set.range e
    · obtain ⟨j,rfl⟩ := hi
      exact (replaceBits_inside e y (x ∘ e) j).symm
    · rw [replaceBits_outside _ _ _ _ hi,h i hi]
  · intro h i hi
    exact (congrFun h i).trans (replaceBits_outside _ _ _ _ hi)

private theorem cvqcPrivate5_agreeOff_commuting {n m : ℕ} (e : Fin n ↪ Fin m) (f : Qubits m ≃ Qubits m)
    (hComm : ∀ x u, f (replaceBits e x u) = replaceBits e (f x) u) (x y : Qubits m) :
    cvqcPrivate5_agreeOff e (f x) (f y) ↔ cvqcPrivate5_agreeOff e x y := by
  rw [cvqcPrivate5_agreeOff_iff_replace,cvqcPrivate5_agreeOff_iff_replace]
  constructor
  · intro h
    apply f.injective
    rw [hComm]
    have hData : f x ∘ e = x ∘ e := by
      have hSelf := (cvqcPrivate5_agreeOff_iff_replace e x x).mp (fun _ _ => rfl)
      conv_lhs => rw [hSelf,hComm]
      exact funext (replaceBits_inside _ _ _)
    rw [← hData]
    exact h
  · intro h
    have he := congrArg f h
    rw [hComm] at he
    have hData : f x ∘ e = x ∘ e := by
      funext i
      exact (congrFun he (e i)).trans (replaceBits_inside e (f y) (x ∘ e) i)
    rw [hData]
    exact he

private theorem cvqcPrivate5_agreeOff_before {m n gates reports : ℕ} {L : Layout m n gates reports}
    (loader : Loader m n gates reports) (hL : loader.eval = L) (x y : Qubits m) :
    cvqcPrivate5_agreeOff (dataWire L) (loader.before x) y ↔ cvqcPrivate5_agreeOff (dataWire L) x (loader.loaded y) := by
  subst L
  let f : Qubits m ≃ Qubits m :=
    ⟨loader.before,loader.loaded,loader.loaded_before,fun x => by
      unfold Loader.before Loader.loaded
      rw [NativeWireGather.gatherBasis_involution,NativeWireGather.gatherBasis_involution]⟩
  have h := cvqcPrivate5_agreeOff_commuting (dataWire loader.eval) f (fun x u =>
    HonestSourceEval.Loader.before_data loader (le_refl n) x u) x (loader.loaded y)
  change cvqcPrivate5_agreeOff (dataWire loader.eval) (loader.before x) (loader.before (loader.loaded y)) ↔ _ at h
  rw [show loader.before (loader.loaded y) = y from f.right_inv y] at h
  exact h

private theorem cvqcPrivate5_agreeOff_reportXor {m n gates reports : ℕ} (L : Layout m n gates reports)
    (a : Qubits reports) (x y : Qubits m) :
    cvqcPrivate5_agreeOff (dataWire L) (reportXorBasis L a x) y ↔
      cvqcPrivate5_agreeOff (dataWire L) x (reportXorBasis L a y) := by
  unfold cvqcPrivate5_agreeOff
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  by_cases hi : i ∈ Set.range (reportWire L)
  · obtain ⟨j,rfl⟩ := hi
    simp only [reportXorBasis,replaceBits_inside]
    cases x (reportWire L j) <;> cases y (reportWire L j) <;> cases a j <;> decide
  · simp only [reportXorBasis,replaceBits_outside _ _ _ _ hi]

private theorem cvqcPrivate5_agreeOff_compiler {m n gates reports cap width : ℕ} {L : Layout m n gates reports}
    (W : CompilerWires L width cap) (mask x : Qubits m) (b : Qubits width) :
    ((x ∘ W.localBank = b) ∧ cvqcPrivate5_agreeOff (dataWire L)
      (replaceBits W.localBank x (mask ∘ W.localBank)) mask) ↔
      cvqcPrivate5_agreeOff (dataWire L) x (replaceBits W.localBank mask b) := by
  constructor
  · rintro ⟨hB,hRest⟩ i hi
    by_cases hc : i ∈ Set.range W.localBank
    · obtain ⟨j,rfl⟩ := hc
      rw [replaceBits_inside]
      exact congrFun hB j
    · rw [replaceBits_outside _ _ _ _ hc]
      exact (replaceBits_outside _ _ _ _ hc).symm.trans (hRest i hi)
  · intro h
    constructor
    · funext j
      have hj : W.localBank j ∉ Set.range (dataWire L) := by
        rintro ⟨i,hi⟩
        exact W.offGate j _ hi.symm
      exact (h _ hj).trans (replaceBits_inside _ _ _ _)
    · intro i hi
      by_cases hc : i ∈ Set.range W.localBank
      · obtain ⟨j,rfl⟩ := hc
        exact replaceBits_inside _ _ _ _
      · rw [replaceBits_outside _ _ _ _ hc]
        exact (h _ hi).trans (replaceBits_outside _ _ _ _ hc)

private theorem CompilerWires.cvqcPrivate5_preparation_workspace {m n gates reports cap width : ℕ}
    {L : Layout m n gates reports} (W : CompilerWires L width cap)
    (hCap : gates * NativeProgramCode.recordWidth n+reports*n ≤ cap)
    (p : Layered width) (mask : Qubits m) (b : Qubits width)
    (hp : runLayered p (basisAmplitudes (mask ∘ W.localBank)) = basisAmplitudes b) :
    runLayered (W.preparation hCap p) (dataWithWorkspace (dataWire L) (fun _ => 1) mask) =
      dataWithWorkspace (dataWire L) (fun _ => 1)
        ((W.loader hCap).loaded (replaceBits W.localBank mask b)) := by
  let e := dataWire L
  let state := dataWithWorkspace e (fun _ => 1) mask
  have hSeed (x : Qubits m) (hx : x ∘ W.localBank ≠ mask ∘ W.localBank) : state x = 0 := by
    apply if_neg
    intro h
    apply hx
    funext i
    apply h
    rintro ⟨j,hj⟩
    exact W.offGate i _ hj.symm
  funext x
  let z := (W.loader hCap).before x
  rw [W.preparation_run hCap p (mask ∘ W.localBank) b hp _ hSeed]
  unfold state
  rw [cvqcPrivate5_dataWithWorkspace_one,cvqcPrivate5_dataWithWorkspace_one]
  change (if z ∘ W.localBank = b then
    (if cvqcPrivate5_agreeOff e (replaceBits W.localBank z (mask ∘ W.localBank)) mask then (1 : ℂ) else 0) else 0) =
    (if cvqcPrivate5_agreeOff e x ((W.loader hCap).loaded (replaceBits W.localBank mask b)) then 1 else 0)
  erw [← cvqcPrivate5_agreeOff_before (W.loader hCap) rfl,← cvqcPrivate5_agreeOff_compiler W mask z b]
  by_cases hb : z ∘ W.localBank = b
  · rw [if_pos hb]
    by_cases hr : cvqcPrivate5_agreeOff e (replaceBits W.localBank z (mask ∘ W.localBank)) mask
    · rw [if_pos hr,if_pos (And.intro hb hr)]
    · rw [if_neg hr,if_neg (fun h => hr h.2)]
  · rw [if_neg hb,if_neg (fun h => hb h.1)]

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The compiler and report scratch have a single classical basis assignment
for each literal message and report branch, independent of the shared state. -/
theorem PipelineBounds.branchWorkspace_basis (d : PipelineBounds) (msg : Str)
    (hTime : M.time.eval msg.length ≤ d.time)
    (hBound : msg.length+d.time*pushMax M.tm.m ≤ d.cap) (reply : Qubits d.reports) :
    let A := M.toTM2ComputableAux
    ∃ w : Qubits (d.width A), d.branchWorkspace M msg reply =
      dataWithWorkspace (dataWire (d.layout A)) (fun _ => 1) w := by
  intro A
  let L := d.layout A
  let W := d.compilerWires A
  let mask := xmask (List.ofFn (d.inputWire A)) (padEnc msg)
  let a := Padded.initialBasis A d.cap d.time msg
  have hMask : mask ∘ W.localBank = a := by
    funext i
    unfold mask
    rw [Padded.xmask_ofFn]
    change replaceBits ((Padded.inputWire A d.cap d.time).trans W.localBank)
      (fun _ => false) (paddedBank d.cap msg) (W.localBank i) =
      replaceBits (Padded.inputWire A d.cap d.time) (fun _ => false) (paddedBank d.cap msg) i
    by_cases hi : i ∈ Set.range (Padded.inputWire A d.cap d.time)
    · obtain ⟨j,rfl⟩ := hi
      rw [show W.localBank (Padded.inputWire A d.cap d.time j) =
        ((Padded.inputWire A d.cap d.time).trans W.localBank) j from rfl,
        replaceBits_inside,replaceBits_inside]
    · rw [replaceBits_outside _ _ _ _ (fun ⟨j,hj⟩ => hi ⟨j,W.localBank.injective hj⟩),
        replaceBits_outside _ _ _ _ hi]
  obtain ⟨b,hp,_⟩ := Padded.circuit_padded_correct M msg d.time d.cap hTime hBound
  have hp' : runLayered (Padded.circuit A d.cap d.time) (basisAmplitudes (mask ∘ W.localBank)) =
      basisAmplitudes b := by rw [hMask,hp]
  let w := (W.loader d.fits).loaded (replaceBits W.localBank mask b)
  refine ⟨reportXorBasis L reply w,?_⟩
  funext x
  change runLayered (W.preparation d.fits (Padded.circuit A d.cap d.time))
    (dataWithWorkspace (dataWire L) (fun _ => 1) mask) (reportXorBasis L reply x) = _
  rw [W.cvqcPrivate5_preparation_workspace d.fits (Padded.circuit A d.cap d.time) mask b hp',
    cvqcPrivate5_dataWithWorkspace_one,cvqcPrivate5_dataWithWorkspace_one]
  change (if cvqcPrivate5_agreeOff (dataWire L) (reportXorBasis L reply x) w then (1 : ℂ) else 0) =
    (if cvqcPrivate5_agreeOff (dataWire L) x (reportXorBasis L reply w) then 1 else 0)
  rw [cvqcPrivate5_agreeOff_reportXor]

/-- The exact direct projection records the padded ordered word and retains
the ambient post-measurement state as an unnormalized vector. -/
def SharedPipelinePlacement.evalBranch (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (ψ : QState R.ambient)
    (reply : Qubits R.bounds.reports) : QState R.ambient :=
  fun x => if desiredReport reports (x ∘ R.core M.toTM2ComputableAux) = reply then
    runLayered (embedCircuit (R.core M.toTM2ComputableAux) c) ψ x else 0

/-- Conditioning on the literal shared Eval report differs from direct native
evaluation by a fixed XOR mask supported in the current fresh interval. -/
theorem SharedPipelinePlacement.rawResponse_eval_xor (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (hGates : c.flatten.length ≤ R.bounds.gates)
    (hDecoder : f (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl) =
      rawEvalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length ≤ R.bounds.time)
    (hBound : (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length +
      R.bounds.time*pushMax M.tm.m ≤ R.bounds.cap) (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl
    ∃ mask : Qubits R.ambient,
      (∀ j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → mask j = false) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (fun j => xor (x j) (mask j)) =
          R.evalBranch M c reports ψ reply x := by
  intro A msg
  let e := dataWire (R.bounds.layout A)
  let g := R.wires A
  have hCore : e.trans g = R.core A := R.dataWire_eq_core A
  obtain ⟨w,hw⟩ := R.bounds.branchWorkspace_basis M msg hTime hBound reply
  let mask (j : Fin R.ambient) : Bool :=
    if h : ∃ i ∉ Set.range e, g i = j then w h.choose else false
  let toggle (x : Qubits R.ambient) : Qubits R.ambient := fun j => xor (x j) (mask j)
  have hMask (i : Fin (R.bounds.width A)) (hi : i ∉ Set.range e) : mask (g i) = w i := by
    let h : ∃ j ∉ Set.range e, g j = g i := ⟨i,hi,rfl⟩
    unfold mask
    rw [dif_pos h,g.injective h.choose_spec.2]
  have hOff (j : Fin R.ambient) (hj : ¬ ∃ i ∉ Set.range e, g i = j) : mask j = false := dif_neg hj
  have hCoreToggle (x : Qubits R.ambient) : toggle x ∘ R.core A = x ∘ R.core A := by
    rw [← hCore]
    funext j
    change xor (x (g (e j))) (mask (g (e j))) = x (g (e j))
    rw [hOff _ (fun ⟨i,hi,hj⟩ => hi ⟨j,(g.injective hj).symm⟩),Bool.xor_false]
  refine ⟨mask,?_ ,?_⟩
  · intro j hj
    apply hOff
    rintro ⟨i,hi,rfl⟩
    obtain ⟨hlo,hhi⟩ := R.workspace_bounds A i hi
    exact hj.elim (Nat.not_lt_of_ge hlo) (Nat.not_le_of_gt hhi)
  · intro ψ hReady x
    have hLaw := congrFun (R.rawResponse_eval M c reports hGates hDecoder hTime hBound ψ hReady reply) (toggle x)
    change rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (toggle x) = _ at hLaw
    change rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (toggle x) = _
    rw [hLaw,hCoreToggle,hw,cvqcPrivate5_dataWithWorkspace_one]
    have hWorkspace : cvqcPrivate5_agreeOff e (toggle x ∘ g) w ↔ cvqcPrivate5_agreeOff e (x ∘ g) (fun _ => false) := by
      unfold cvqcPrivate5_agreeOff
      apply forall_congr'
      intro i
      apply imp_congr_right
      intro hi
      change xor (x (g i)) (mask (g i)) = w i ↔ x (g i) = false
      rw [hMask i hi]
      cases x (g i) <;> cases w i <;> decide
    change ((if desiredReport reports (x ∘ R.core A) = reply then
      runLayered (embedCircuit (R.core A) c) ψ (R.restoreWorkspace A (toggle x)) else 0) *
      (if cvqcPrivate5_agreeOff e (toggle x ∘ g) w then (1 : ℂ) else 0)) = R.evalBranch M c reports ψ reply x
    change _ = if desiredReport reports (x ∘ R.core A) = reply then
      runLayered (embedCircuit (R.core A) c) ψ x else 0
    rw [hWorkspace]
    by_cases hClean : cvqcPrivate5_agreeOff e (x ∘ g) (fun _ => false)
    · have hRestore : R.restoreWorkspace A (toggle x) = x := by
        unfold SharedPipelinePlacement.restoreWorkspace
        change replaceBits g (toggle x) (replaceBits e (fun _ => false) (toggle x ∘ R.core A)) = x
        rw [hCoreToggle]
        funext j
        by_cases hj : j ∈ Set.range g
        · obtain ⟨i,rfl⟩ := hj
          rw [replaceBits_inside]
          by_cases hi : i ∈ Set.range e
          · obtain ⟨k,rfl⟩ := hi
            rw [replaceBits_inside,← hCore]
            rfl
          · rw [replaceBits_outside _ _ _ _ hi]
            exact (hClean i hi).symm
        · rw [replaceBits_outside _ _ _ _ hj]
          change xor (x j) (mask j) = x j
          rw [hOff _ (fun ⟨i,_,hi⟩ => hj ⟨i,hi⟩),Bool.xor_false]
      simp only [hClean,if_true,hRestore,mul_one]
    · have hRun : runLayered (embedCircuit (R.core A) c) ψ x = 0 := by
        rw [runEmbedded_apply]
        have hZero : (fun v => ψ (replaceBits (R.core A) x v)) = 0 := by
          funext v
          by_contra hn
          apply hClean
          intro i hi
          have hOffCore : g i ∉ Set.range (R.core A) := by
            rw [← hCore]
            rintro ⟨k,hk⟩
            exact hi ⟨k,g.injective hk⟩
          obtain ⟨hl,hr⟩ := R.workspace_bounds A i hi
          exact (replaceBits_outside _ _ _ _ hOffCore).symm.trans (hReady _ hn (g i) hl hr)
        rw [hZero]
        exact congrFun (runLayered_zero c) _
      simp only [hClean,if_false,mul_zero,hRun,ite_self]

/-- Pointwise XOR by a fixed classical mask gives a reversible basis permutation. -/
theorem xorMask_involutive {n : ℕ} (mask : Qubits n) :
    Function.Involutive (fun x : Qubits n => fun j => xor (x j) (mask j)) := by
  intro x
  funext j
  change xor (xor (x j) (mask j)) (mask j) = x j
  cases x j <;> cases mask j <;> rfl

/-- The corresponding basis permutation is independent of the incoming state
and fixes every wire outside the current private interval. -/
theorem SharedPipelinePlacement.rawResponse_eval_equiv (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (hGates : c.flatten.length ≤ R.bounds.gates)
    (hDecoder : f (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl) =
      rawEvalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length ≤ R.bounds.time)
    (hBound : (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length +
      R.bounds.time*pushMax M.tm.m ≤ R.bounds.cap) (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl
    ∃ flip : Equiv.Perm (Qubits R.ambient),
      (∀ x j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → flip x j = x j) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (flip x) =
          R.evalBranch M c reports ψ reply x := by
  intro A msg
  obtain ⟨mask,hMask,hLaw⟩ := R.rawResponse_eval_xor M c reports hGates hDecoder hTime hBound reply
  refine ⟨(xorMask_involutive mask).toPerm,?_ ,hLaw⟩
  intro x j hj
  change xor (x j) (mask j) = x j
  rw [hMask j hj,Bool.xor_false]

/-- The padded physical round has the exact Born weight of the corresponding
direct native projection, on every previous measured history. -/
theorem SharedPipelinePlacement.rawResponse_eval_weight (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (c : Layered R.bounds.data) (reports : List (Fin R.bounds.data)) (hGates : c.flatten.length ≤ R.bounds.gates)
    (hDecoder : f (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl) =
      rawEvalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl)
    (hTime : M.time.eval (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length ≤ R.bounds.time)
    (hBound : (evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl).length +
      R.bounds.time*pushMax M.tm.m ≤ R.bounds.cap)
    (ψ : QState R.ambient) (hReady : R.WorkspaceZero M.toTM2ComputableAux ψ) (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports (fullEval c reports) le_rfl
    bornWeight (rawResponse (some (R.step A)) msg (List.ofFn reply) ψ) =
      bornWeight (R.evalBranch M c reports ψ reply) := by
  intro A msg
  obtain ⟨flip,_,hFlip⟩ := R.rawResponse_eval_equiv M c reports hGates hDecoder hTime hBound reply
  unfold bornWeight
  exact (Fintype.sum_equiv flip _ _ fun x => by rw [hFlip ψ hReady x]).symm

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineLiteral


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeRoundSerializer
open Turing NativeProgramEncoding BoundedStackExecution Steane
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

private theorem cvqcPrivate6_flatten_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (embedCircuit e c).flatten = c.flatten.map (embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l rest ih =>
    change l.map (embedInstr e) ++ (embedCircuit e rest).flatten = (l ++ rest.flatten).map (embedInstr e)
    rw [ih,List.map_append]

private theorem cvqcPrivate6_embedCircuit_twice {k n m : ℕ} (e : Fin k ↪ Fin n) (g : Fin n ↪ Fin m) (c : Layered k) :
    embedCircuit g (embedCircuit e c) = embedCircuit (e.trans g) c := by
  simp only [embedCircuit,List.map_map]
  apply List.map_congr_left
  intro l _
  rw [Function.comp_apply,List.map_map]
  exact List.map_congr_left fun i _ => by cases i <;> rfl

private theorem cvqcPrivate6_embedSelf (n : ℕ) (i : Instr n) :
    embedInstr (Fin.castLEEmb (le_rfl : n ≤ n)) i = i := by
  cases i <;> rfl

private theorem cvqcPrivate6_paddedWord {n : ℕ} (E : EvalCircuit) (hFit : E.N ≤ n) :
    evalWord (fullEval (embedCircuit (Fin.castLEEmb hFit) E.circ) (E.outW.map (Fin.castLEEmb hFit))) le_rfl =
      evalWord E hFit := by
  change (embedCircuit (Fin.castLEEmb hFit) E.circ).flatten.map (embedInstr (Fin.castLEEmb le_rfl)) =
    E.circ.flatten.map (embedInstr (Fin.castLEEmb hFit))
  rw [cvqcPrivate6_flatten_embed]
  simp only [List.map_map,Function.comp_def,cvqcPrivate6_embedSelf]

private theorem cvqcPrivate6_paddedRead {n : ℕ} (E : EvalCircuit) (hFit : E.N ≤ n) :
    ((E.outW.map (Fin.castLEEmb hFit)).map (Fin.castLEEmb (le_rfl : n ≤ n))) = E.outW.map (Fin.castLEEmb hFit) := by
  rw [List.map_map]
  rfl

/-- Widening the circuit to the public data width preserves the literal
verifier packet and its exact decoded payload. -/
theorem evalProgram_widen {n : ℕ} (gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n) :
    let E' := fullEval (embedCircuit (Fin.castLEEmb hFit) E.circ) (E.outW.map (Fin.castLEEmb hFit))
    evalProgram n gates reports E' le_rfl = evalProgram n gates reports E hFit ∧
      rawEvalProgram n gates reports E' le_rfl = rawEvalProgram n gates reports E hFit := by
  intro E'
  exact ⟨by unfold evalProgram; rw [cvqcPrivate6_paddedWord,cvqcPrivate6_paddedRead],by unfold rawEvalProgram; rw [cvqcPrivate6_paddedWord,cvqcPrivate6_paddedRead]⟩

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- The direct circuit branch on the original ordered Eval wires, with the
fixed public report width used by the surrounding protocol. -/
def SharedPipelinePlacement.evalCircuitBranch (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (ψ : QState R.ambient)
    (reply : Qubits R.bounds.reports) : QState R.ambient :=
  let e := (Fin.castLEEmb hFit).trans (R.core M.toTM2ComputableAux)
  fun x => if desiredReport E.outW (x ∘ e) = reply then runLayered (embedCircuit e E.circ) ψ x else 0

private theorem cvqcPrivate6_evalBranch_widen (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (ψ : QState R.ambient) (reply : Qubits R.bounds.reports) :
    R.evalBranch M (embedCircuit (Fin.castLEEmb hFit) E.circ) (E.outW.map (Fin.castLEEmb hFit)) ψ reply =
      R.evalCircuitBranch M E hFit ψ reply := by
  funext x
  let e := Fin.castLEEmb hFit
  let g := R.core M.toTM2ComputableAux
  have hReport : desiredReport (reports := R.bounds.reports) (E.outW.map e) (x ∘ g) =
      desiredReport E.outW (x ∘ e.trans g) := by
    funext i
    simp only [desiredReport,List.getElem?_map,Option.map_map]
    rfl
  unfold SharedPipelinePlacement.evalBranch SharedPipelinePlacement.evalCircuitBranch
  rw [hReport,cvqcPrivate6_embedCircuit_twice]

theorem SharedPipelinePlacement.rawResponse_literal_eval_xor (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (hGates : E.circ.flatten.length ≤ R.bounds.gates)
    (hDecoder : ∀ (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n gates reports E hFit) = rawEvalProgram n gates reports E hFit)
    (hBounds : R.bounds = sharedEvalBounds M R.bounds.data R.bounds.gates R.bounds.reports)
    (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports E hFit
    ∃ mask : Qubits R.ambient,
      (∀ j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → mask j = false) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (fun j => xor (x j) (mask j)) =
          R.evalCircuitBranch M E hFit ψ reply x := by
  intro A msg
  let d := R.bounds
  let c := embedCircuit (Fin.castLEEmb hFit) E.circ
  let r := E.outW.map (Fin.castLEEmb hFit)
  let E' := fullEval c r
  have hGates' : c.flatten.length ≤ d.gates := by
    simpa only [c,cvqcPrivate6_flatten_embed,List.length_map] using hGates
  have hClock : M.time.eval (evalProgram d.data d.gates d.reports E' le_rfl).length ≤ d.time := by
    rw [show d.time = (sharedEvalBounds M d.data d.gates d.reports).time from congrArg PipelineBounds.time hBounds]
    exact (sharedEvalBounds_compiler_fits M d.data d.gates d.reports E' le_rfl).1
  have hCap : (evalProgram d.data d.gates d.reports E' le_rfl).length + d.time * E261Clock.pushMax M.tm.m ≤ d.cap := by
    rw [show d.time = (sharedEvalBounds M d.data d.gates d.reports).time from congrArg PipelineBounds.time hBounds,
      show d.cap = (sharedEvalBounds M d.data d.gates d.reports).cap from congrArg PipelineBounds.cap hBounds]
    exact (sharedEvalBounds_compiler_fits M d.data d.gates d.reports E' le_rfl).2
  obtain ⟨mask,hOutside,hFlip⟩ := R.rawResponse_eval_xor M c r hGates'
    (hDecoder d.data d.gates d.reports E' le_rfl) hClock hCap reply
  refine ⟨mask,hOutside,?_⟩
  intro ψ hReady x
  have h := hFlip ψ hReady x
  erw [(evalProgram_widen d.gates d.reports E hFit).1,cvqcPrivate6_evalBranch_widen] at h
  exact h

theorem SharedPipelinePlacement.rawResponse_literal_eval_equiv (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (hGates : E.circ.flatten.length ≤ R.bounds.gates)
    (hDecoder : ∀ (n gates reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n gates reports E hFit) = rawEvalProgram n gates reports E hFit)
    (hBounds : R.bounds = sharedEvalBounds M R.bounds.data R.bounds.gates R.bounds.reports)
    (reply : Qubits R.bounds.reports) :
    let A := M.toTM2ComputableAux
    let msg := evalProgram R.bounds.data R.bounds.gates R.bounds.reports E hFit
    ∃ flip : Equiv.Perm (Qubits R.ambient),
      (∀ x j, j.val < R.fresh ∨ R.fresh+(R.bounds.width A-R.bounds.data) ≤ j.val → flip x j = x j) ∧
      ∀ ψ, R.WorkspaceZero A ψ → ∀ x,
        rawResponse (some (R.step A)) msg (List.ofFn reply) ψ (flip x) =
          R.evalCircuitBranch M E hFit ψ reply x := by
  intro A msg
  obtain ⟨mask,hMask,hLaw⟩ := R.rawResponse_literal_eval_xor M E hFit hGates hDecoder hBounds reply
  refine ⟨(xorMask_involutive mask).toPerm,?_ ,hLaw⟩
  intro x j hj
  change xor (x j) (mask j) = x j
  rw [hMask j hj,Bool.xor_false]

/-- At a literal appended round, every preceding transcript branch starts
with a fresh interval. Its raw report weight is exactly the direct Eval
measurement weight on the original core. -/
theorem appendSharedEvalPipeline_literal_weight_on_path (P : Prover) (gates reports rounds : ℕ)
    (i : Fin rounds) (next : Transcript → Str)
    (a : Path (appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds)
      0 (P.steps.length+i.val))
    (E : EvalCircuit) (hFit : E.N ≤ P.n) (hGates : E.circ.flatten.length ≤ gates)
    (hDecoder : ∀ (n g r : ℕ) (F : EvalCircuit) (hF : F.N ≤ n),
      f (evalProgram n g r F hF) = rawEvalProgram n g r F hF)
    (reply : Qubits reports) :
    let A := M.toTM2ComputableAux
    let d := sharedEvalBounds M P.n gates reports
    let Q := appendSharedPipeline A P d rfl rounds
    let R := sharedPipelineAt A P d rfl rounds i
    let before := adaptivePath Q next 0 (P.steps.length+i.val) a [] (zeroState Q.n)
    next before.1 = evalProgram P.n gates reports E hFit →
      bornWeight (rawResponse Q.steps[P.steps.length+i.val]? (next before.1) (List.ofFn reply) before.2) =
      bornWeight (R.evalCircuitBranch M E hFit before.2 reply) := by
  intro A d Q R before hNext
  have hAt := appendSharedPipeline_step_at A P d rfl rounds i
  have hReady : R.WorkspaceZero A before.2 := appendSharedPipeline_workspace_on_path A P d rfl rounds i next a
  obtain ⟨flip,_,hFlip⟩ := R.rawResponse_literal_eval_equiv M E hFit hGates hDecoder rfl reply
  have hLaw := hFlip before.2 hReady
  erw [hAt,hNext]
  unfold bornWeight
  exact (Fintype.sum_equiv flip _ _ fun x => congrArg (fun z : ℂ => ‖z‖ ^ 2) (hLaw x).symm).symm

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineReplay


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing BoundedStackExecution NativeFixedTranscript
open NativeProgramEncoding Steane
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

noncomputable section

/-- The verifier program and sampled raw report of one scheduled Eval round. -/
structure SharedEvalRecord (core gates reports : ℕ) where
  circuit : EvalCircuit
  dataFits : circuit.N ≤ core
  gatesFit : circuit.circ.flatten.length ≤ gates
  reply : Qubits reports

def xorBits {n : ℕ} (mask x : Qubits n) : Qubits n := fun j => xor (x j) (mask j)

private theorem cvqcPrivate7_xorBits_replace {n m : ℕ} (e : Fin n ↪ Fin m) (mask x : Qubits m)
    (v : Qubits n) (hMask : ∀ j, mask (e j) = false) :
    xorBits mask (replaceBits e x v) = replaceBits e (xorBits mask x) v := by
  funext j
  by_cases hj : j ∈ Set.range e
  · obtain ⟨i,rfl⟩ := hj
    simp only [xorBits,replaceBits_inside,hMask,Bool.xor_false]
  · simp only [xorBits,replaceBits_outside _ _ _ _ hj]

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

private theorem cvqcPrivate7_evalCircuitBranch_xor (R : SharedPipelinePlacement M.toTM2ComputableAux)
    (E : EvalCircuit) (hFit : E.N ≤ R.bounds.data) (ψ : QState R.ambient)
    (reply : Qubits R.bounds.reports) (mask : Qubits R.ambient)
    (hMask : ∀ j, mask (R.core M.toTM2ComputableAux j) = false) :
    R.evalCircuitBranch M E hFit (ψ ∘ xorBits mask) reply =
      R.evalCircuitBranch M E hFit ψ reply ∘ xorBits mask := by
  let e := (Fin.castLEEmb hFit).trans (R.core M.toTM2ComputableAux)
  have hE (j : Fin E.N) : mask (e j) = false := hMask ((Fin.castLEEmb hFit) j)
  funext x
  have hCore : xorBits mask x ∘ e = x ∘ e := by
    funext j
    change xor (x (e j)) (mask (e j)) = x (e j)
    rw [hE,Bool.xor_false]
  change (if desiredReport E.outW (x ∘ e) = reply then runLayered (embedCircuit e E.circ) (ψ ∘ xorBits mask) x else 0) =
    (if desiredReport E.outW (xorBits mask x ∘ e) = reply then runLayered (embedCircuit e E.circ) ψ (xorBits mask x) else 0)
  rw [runEmbedded_apply,runEmbedded_apply,hCore]
  have hFiber : (fun v => (ψ ∘ xorBits mask) (replaceBits e x v)) =
      fun v => ψ (replaceBits e (xorBits mask x) v) := by
    funext v
    exact congrArg ψ (cvqcPrivate7_xorBits_replace e mask x v hE)
  rw [hFiber]

variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate7_replayBounds := sharedEvalBounds M P.n gates reports

abbrev sharedEvalPlacement (i : Fin rounds) :=
  sharedPipelineAt M.toTM2ComputableAux P (cvqcPrivate7_replayBounds M P gates reports) rfl rounds i

abbrev sharedEvalWidth := (appendSharedPipeline M.toTM2ComputableAux P
  (cvqcPrivate7_replayBounds M P gates reports) rfl rounds).n

/-- The actual appended prover operator at the round named by a recorded pair. -/
def sharedEvalReplayStep (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (r : Fin rounds × SharedEvalRecord P.n gates reports) : QState (sharedEvalWidth M P gates reports rounds) :=
  let R := sharedEvalPlacement M P gates reports rounds r.1
  let v := r.2
  rawResponse (some (R.step M.toTM2ComputableAux))
    (evalProgram P.n gates reports v.circuit v.dataFits) (List.ofFn v.reply) ψ

/-- The same report applied directly to the original quantum circuit. -/
def sharedEvalDirectStep (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (r : Fin rounds × SharedEvalRecord P.n gates reports) : QState (sharedEvalWidth M P gates reports rounds) :=
  (sharedEvalPlacement M P gates reports rounds r.1).evalCircuitBranch M r.2.circuit r.2.dataFits ψ r.2.reply

theorem sharedEvalReplayStep_literal (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (r : Fin rounds × SharedEvalRecord P.n gates reports) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (cvqcPrivate7_replayBounds M P gates reports) rfl rounds
    sharedEvalReplayStep M P gates reports rounds ψ r =
      rawResponse Q.steps[P.steps.length+r.1.val]? (evalProgram P.n gates reports r.2.circuit r.2.dataFits)
        (List.ofFn r.2.reply) ψ := by
  intro Q
  erw [appendSharedPipeline_step_at M.toTM2ComputableAux P (cvqcPrivate7_replayBounds M P gates reports) rfl rounds r.1]
  rfl

/-- A change of basis on the interpreter workspace commutes with every
chronological direct Eval step on the original core. -/
theorem sharedEvalDirect_fold_xor (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (ψ : QState (sharedEvalWidth M P gates reports rounds)) (mask : Qubits (sharedEvalWidth M P gates reports rounds))
    (hMask : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → mask j = false) :
    records.foldl (sharedEvalDirectStep M P gates reports rounds) (ψ ∘ xorBits mask) =
      records.foldl (sharedEvalDirectStep M P gates reports rounds) ψ ∘ xorBits mask := by
  induction records generalizing ψ with
  | nil => rfl
  | cons r rest ih =>
    have h := cvqcPrivate7_evalCircuitBranch_xor M (sharedEvalPlacement M P gates reports rounds r.1) r.2.circuit r.2.dataFits
      ψ r.2.reply mask (fun j => hMask _ j.isLt)
    change sharedEvalDirectStep M P gates reports rounds (ψ ∘ xorBits mask) r =
      sharedEvalDirectStep M P gates reports rounds ψ r ∘ xorBits mask at h
    rw [List.foldl_cons,List.foldl_cons,h,ih]

/-- Every chronological list of the literal shared Eval reports has the
same conditional state as the direct circuit list after fixed XORs on
private workspace. The XORs fix the entire original prover core. -/
theorem sharedEvalReplay_exact (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1)) (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux ψ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    ∃ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → mask j = false) ∧
      ∀ x, records.foldl (sharedEvalReplayStep M P gates reports rounds) ψ (xorBits mask x) =
        records.foldl (sharedEvalDirectStep M P gates reports rounds) ψ x := by
  induction records generalizing ψ with
  | nil =>
    refine ⟨fun _ => false,fun _ _ => rfl,fun x => ?_⟩
    exact congrArg ψ (funext fun _ => Bool.xor_false _)
  | cons r rest ih =>
    let A := M.toTM2ComputableAux
    let d := cvqcPrivate7_replayBounds M P gates reports
    let R := sharedEvalPlacement M P gates reports rounds r.1
    let real := sharedEvalReplayStep M P gates reports rounds ψ r
    let ideal := sharedEvalDirectStep M P gates reports rounds ψ r
    have hReady : R.WorkspaceZero A ψ := hClean r (List.mem_cons_self)
    obtain ⟨localMask,hMask,hStep⟩ := R.rawResponse_literal_eval_xor M r.2.circuit r.2.dataFits r.2.gatesFit
      hDecoder rfl r.2.reply
    let mask : Qubits (sharedEvalWidth M P gates reports rounds) := localMask
    have hStep' : ∀ x, real (xorBits mask x) = ideal x := hStep ψ hReady
    have hCore (j : Fin (sharedEvalWidth M P gates reports rounds)) (hj : j.val < P.n) : mask j = false :=
      hMask j (Or.inl (by
        change j.val < P.n+r.1.val*(d.width A-d.data)
        omega))
    have hReindex : real = ideal ∘ xorBits mask := by
      funext x
      have h := hStep' (xorBits mask x)
      change real (xorBits mask (xorBits mask x)) = _ at h
      rw [show xorBits mask (xorBits mask x) = x from xorMask_involutive mask x] at h
      exact h
    have hLater (s : Fin rounds × SharedEvalRecord P.n gates reports) (hs : s ∈ rest) :
        (sharedEvalPlacement M P gates reports rounds s.1).WorkspaceZero A real :=
      sharedPipelineAt_preserves_later_workspace A P d rfl rounds r.1 s.1
        ((List.pairwise_cons.mp hOrder).1 s hs) _ _ ψ (hClean s (List.mem_cons_of_mem _ hs))
    obtain ⟨later,hLaterCore,hReplay⟩ := ih (List.pairwise_cons.mp hOrder).2 real hLater
    refine ⟨fun j => xor (mask j) (later j),?_,?_⟩
    · intro j hj
      change xor (mask j) (later j) = false
      rw [hCore j hj,hLaterCore j hj]
      rfl
    intro x
    have hCompose : xorBits (fun j => xor (mask j) (later j)) x = xorBits later (xorBits mask x) := by
      funext j
      change xor (x j) (xor (mask j) (later j)) = xor (xor (x j) (mask j)) (later j)
      exact (Bool.xor_assoc _ _ _).symm
    change rest.foldl (sharedEvalReplayStep M P gates reports rounds) real
      (xorBits (fun j => xor (mask j) (later j)) x) =
        rest.foldl (sharedEvalDirectStep M P gates reports rounds) ideal x
    rw [hCompose,hReplay,hReindex,sharedEvalDirect_fold_xor M P gates reports rounds rest ideal mask hCore]
    change rest.foldl (sharedEvalDirectStep M P gates reports rounds) ideal (xorBits mask (xorBits mask x)) = _
    rw [show xorBits mask (xorBits mask x) = x from xorMask_involutive mask x]

/-- The literal and direct conditional trajectories have equal Born weight
for every fixed chronological report path. -/
theorem sharedEvalReplay_weight (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1)) (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux ψ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    bornWeight (records.foldl (sharedEvalReplayStep M P gates reports rounds) ψ) =
      bornWeight (records.foldl (sharedEvalDirectStep M P gates reports rounds) ψ) := by
  obtain ⟨mask,_,hLaw⟩ := sharedEvalReplay_exact M P gates reports rounds records hOrder ψ hClean hDecoder
  unfold bornWeight
  exact (Fintype.sum_equiv (xorMask_involutive mask).toPerm _ _ fun x =>
    congrArg (fun z : ℂ => ‖z‖ ^ 2) (hLaw x).symm).symm

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedAdaptiveOutput


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open scoped Classical

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate8_fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- An interpreted report record names the original scheduled prover step
and retains the exact verifier message and complete raw report. -/
def sharedEvalLiteralRecord (r : Fin rounds × SharedEvalRecord P.n gates reports) :
    RoundRecord (sharedEvalWidth M P gates reports rounds) :=
  let v := r.2
  ((cvqcPrivate8_fullProver M P gates reports rounds).steps[P.steps.length+r.1.val]?,
    evalProgram P.n gates reports v.circuit v.dataFits,List.ofFn v.reply)

theorem sharedEvalLiteralRecord_replay (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (ψ : QState (sharedEvalWidth M P gates reports rounds)) :
    (records.map (sharedEvalLiteralRecord M P gates reports rounds)).foldl replayRecord ψ =
      records.foldl (sharedEvalReplayStep M P gates reports rounds) ψ := by
  induction records generalizing ψ with
  | nil => rfl
  | cons r tail ih =>
    simp only [List.map_cons,List.foldl_cons,ih]
    have h := sharedEvalReplayStep_literal M P gates reports rounds ψ r
    exact congrArg (tail.foldl (sharedEvalReplayStep M P gates reports rounds)) h.symm

/-- A reachable adaptive branch and its direct physical Eval branch have
the same Born mass once their literal messages and raw reports agree. -/
theorem sharedEvalAdaptivePath_weight (next : Transcript → Str) (start count : ℕ)
    (path : Path (cvqcPrivate8_fullProver M P gates reports rounds) start count) (history : Transcript)
    (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hRecord : adaptiveRecords (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history =
      records.map (sharedEvalLiteralRecord M P gates reports rounds))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1))
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux ψ)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let leaf := adaptivePath (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history ψ
    leaf.1 = history ++ (records.map (sharedEvalLiteralRecord M P gates reports rounds)).map Prod.snd ∧
    bornWeight leaf.2 = bornWeight (records.foldl (sharedEvalDirectStep M P gates reports rounds) ψ) := by
  intro leaf
  have hPath := adaptivePath_eq_replay (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history ψ
  change leaf = (history ++ (adaptiveRecords (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history).map Prod.snd,
    (adaptiveRecords (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history).foldl replayRecord ψ) at hPath
  rw [hRecord,sharedEvalLiteralRecord_replay M P gates reports rounds] at hPath
  rw [hPath]
  exact ⟨rfl,sharedEvalReplay_weight M P gates reports rounds records hOrder ψ hClean hDecoder⟩

/-- The fixed-tape output probability is an exact sum of direct physical
circuit path weights. Only accepted paths require a valid Eval record
schedule. A rejected path contributes zero regardless of later commands. -/
theorem sharedEvalAdaptiveAcceptedOutput_eq (next : Transcript → Str) (decision : Transcript → Option Str)
    (output : Str) (start count : ℕ) (history : Transcript)
    (ψ : QState (sharedEvalWidth M P gates reports rounds))
    (records : Path (cvqcPrivate8_fullProver M P gates reports rounds) start count → List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hRecords : ∀ path : Path (cvqcPrivate8_fullProver M P gates reports rounds) start count,
      let leaf := adaptivePath (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history ψ
      decision leaf.1 = some output →
        adaptiveRecords (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history =
          (records path).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records path).Pairwise (fun a b => a.1 < b.1) ∧
        (∀ r ∈ records path, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux ψ))
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    runFrom (adaptiveParty next decision) (cvqcPrivate8_fullProver M P gates reports rounds) (some output) start count history ψ =
      ∑ path : Path (cvqcPrivate8_fullProver M P gates reports rounds) start count,
        let leaf := adaptivePath (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history ψ
        if decision leaf.1 = some output then bornWeight ((records path).foldl (sharedEvalDirectStep M P gates reports rounds) ψ) else 0 := by
  rw [runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro path _
  let leaf := adaptivePath (cvqcPrivate8_fullProver M P gates reports rounds) next start count path history ψ
  change (if decision leaf.1 = some output then bornWeight leaf.2 else 0) = _
  by_cases h : decision leaf.1 = some output
  · rw [if_pos h,if_pos h]
    obtain ⟨hRecord,hOrder,hClean⟩ := hRecords path h
    exact (sharedEvalAdaptivePath_weight M P gates reports rounds next start count path history ψ (records path)
      hRecord hOrder hClean hDecoder).2
  · rw [if_neg h,if_neg h]

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedAdaptiveRecords


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open scoped Classical

noncomputable section

/-- The direct circuit and sizing proofs for the original verifier
command, before its actual padded measurement word is recorded. -/
structure SharedEvalCommand (core gates : ℕ) where
  circuit : EvalCircuit
  dataFits : circuit.N ≤ core
  gatesFit : circuit.circ.flatten.length ≤ gates

def SharedEvalRecord.toCommand {core gates reports : ℕ} (r : SharedEvalRecord core gates reports) :
    SharedEvalCommand core gates := ⟨r.circuit,r.dataFits,r.gatesFit⟩

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate9_fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

private theorem cvqcPrivate9_placement_reportLength (R : SharedPipelinePlacement M.toTM2ComputableAux) :
    (R.step M.toTM2ComputableAux).outW.length = R.bounds.reports := by
  change (List.map _ (List.ofFn _)).length = _
  rw [List.length_map,List.length_ofFn]

private theorem cvqcPrivate9_literalStep_reportLength (i : Fin rounds) :
    (((cvqcPrivate9_fullProver M P gates reports rounds).steps[P.steps.length+i.val]?).map (fun s => s.outW.length)).getD 0 = reports := by
  rw [appendSharedPipeline_step_at M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds i]
  exact cvqcPrivate9_placement_reportLength M (sharedPipelineAt M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds i)

/-- Full padded replies and their original steps give certified Eval
records for every originally issued valid command in a chronological path. -/
theorem sharedEvalRecordsOfAdaptivePath_with (next : Transcript → Str) (first count : ℕ) (hFit : first+count ≤ rounds)
    (path : Path (cvqcPrivate9_fullProver M P gates reports rounds) (P.steps.length+first) count) (history : Transcript)
    (command : Fin count → SharedEvalCommand P.n gates)
    (hCommand : ∀ i,
      let row := (adaptiveRecords (cvqcPrivate9_fullProver M P gates reports rounds) next (P.steps.length+first) count path history)[i.val]'(by
        rw [adaptiveRecords_length]; exact i.isLt)
      row.2.1 = evalProgram P.n gates reports (command i).circuit (command i).dataFits)
    (certified : ℕ → SharedEvalCommand P.n gates → Prop) (hCert : ∀ i, certified (first+i.val) (command i)) :
    ∃ records : List (Fin rounds × SharedEvalRecord P.n gates reports),
      adaptiveRecords (cvqcPrivate9_fullProver M P gates reports rounds) next (P.steps.length+first) count path history =
        records.map (sharedEvalLiteralRecord M P gates reports rounds) ∧
      records.Pairwise (fun a b => a.1 < b.1) ∧ ∀ r ∈ records, certified r.1.val r.2.toCommand := by
  let Q := cvqcPrivate9_fullProver M P gates reports rounds
  let rows := adaptiveRecords Q next (P.steps.length+first) count path history
  have hLength : rows.length = count := adaptiveRecords_length Q next _ _ path history
  let row (i : Fin count) := rows[i.val]'(by rw [hLength]; exact i.isLt)
  let ordinal (i : Fin count) : Fin rounds := ⟨first+i.val,by have := i.isLt; omega⟩
  have hStep (i : Fin count) : (row i).1 = Q.steps[P.steps.length+(ordinal i).val]? ∧ (row i).2.2.length = reports := by
    have hRow : rows[i.val]? = some (row i) := List.getElem?_eq_getElem (by rw [hLength]; exact i.isLt)
    obtain ⟨hStep,_,hLen⟩ := adaptiveRecords_at Q next (P.steps.length+first) count path history i.val (row i) hRow
    have hEq : P.steps.length+first+i.val = P.steps.length+(ordinal i).val := by dsimp only [ordinal]; omega
    change (row i).1 = Q.steps[P.steps.length+first+i.val]? at hStep
    change (row i).2.2.length = ((row i).1.map fun s => s.outW.length).getD 0 at hLen
    rw [hEq] at hStep
    exact ⟨hStep,hLen.trans ((congrArg (fun r : Option (RoundStep Q.n) => (r.map fun s => s.outW.length).getD 0) hStep).trans
      (cvqcPrivate9_literalStep_reportLength M P gates reports rounds (ordinal i)))⟩
  let parsed (i : Fin count) (r : Fin reports) := (row i).2.2.getD r.val false
  let record (i : Fin count) : Fin rounds × SharedEvalRecord P.n gates reports :=
    (ordinal i,⟨(command i).circuit,(command i).dataFits,(command i).gatesFit,parsed i⟩)
  refine ⟨List.ofFn record,?_,?_,?_⟩
  · apply List.ext_getElem
    · rw [hLength,List.length_map,List.length_ofFn]
    · intro j hj hJ
      let i : Fin count := ⟨j,by rwa [hLength] at hj⟩
      have hRaw : List.ofFn (parsed i) = (row i).2.2 := by
        apply List.ext_getElem
        · rw [List.length_ofFn,(hStep i).2]
        · intro k hk hK
          rw [List.getElem_ofFn]
          change ((row i).2.2).getD k false = _
          rw [List.getD_eq_getElem _ _ hK]
      rw [List.getElem_map,List.getElem_ofFn]
      change row i = (Q.steps[P.steps.length+(ordinal i).val]?,
        evalProgram P.n gates reports (command i).circuit (command i).dataFits,List.ofFn (parsed i))
      rw [hRaw,← (hStep i).1,← hCommand i]
  · apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h
    simp only [List.getElem_ofFn]
    change first+i < first+j
    omega
  · intro r hr
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hr
    exact hCert i

theorem sharedEvalRecordsOfAdaptivePath (next : Transcript → Str) (first count : ℕ) (hFit : first+count ≤ rounds)
    (path : Path (cvqcPrivate9_fullProver M P gates reports rounds) (P.steps.length+first) count) (history : Transcript)
    (command : Fin count → SharedEvalCommand P.n gates)
    (hCommand : ∀ i,
      let row := (adaptiveRecords (cvqcPrivate9_fullProver M P gates reports rounds) next (P.steps.length+first) count path history)[i.val]'(by
        rw [adaptiveRecords_length]; exact i.isLt)
      row.2.1 = evalProgram P.n gates reports (command i).circuit (command i).dataFits) :
    ∃ records : List (Fin rounds × SharedEvalRecord P.n gates reports),
      adaptiveRecords (cvqcPrivate9_fullProver M P gates reports rounds) next (P.steps.length+first) count path history =
        records.map (sharedEvalLiteralRecord M P gates reports rounds) ∧
      records.Pairwise (fun a b => a.1 < b.1) := by
  obtain ⟨records,hRows,hOrder,_⟩ := sharedEvalRecordsOfAdaptivePath_with M P gates reports rounds next first count hFit
    path history command hCommand (fun _ _ => True) (fun _ => trivial)
  exact ⟨records,hRows,hOrder⟩

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedProtocolOutput


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 7000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open scoped Classical

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate10_fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

private abbrev cvqcPrivate10_commonNext (V : ClassicalVerifier) (x tape : Str) (tr : Transcript) : Str :=
  (V.next (V.view x tape tr)).take (V.msgBound x)

private abbrev cvqcPrivate10_commonDecision (V : ClassicalVerifier) (x tape : Str) (tr : Transcript) : Option Str :=
  V.output (V.view x tape tr)

/-- Each prefix of an actual accepting terminal history names the Eval
circuit run at that position. Preparation and disclosure precede this interval. -/
def ProtocolEvalCommandSpec (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (first core gates reports : ℕ) : Prop :=
  ∀ tape (tr : Transcript) k,
    let x := commonInput lam C
    tr.length = V.rounds x → first ≤ k → k < tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand core gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        evalProgram core gates reports cmd.circuit cmd.dataFits

/-- Retain the physical command certificate alongside its clipped bytes. -/
def ProtocolEvalCommandSpecWith (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (first core gates reports : ℕ) (certified : Str → Transcript → ℕ → SharedEvalCommand core gates → Prop) : Prop :=
  ∀ tape (tr : Transcript) k,
    let x := commonInput lam C
    tr.length = V.rounds x → first ≤ k → k < tr.length →
    (V.output (V.view x tape tr)).isSome = true →
    ∃ cmd : SharedEvalCommand core gates, cmd.circuit.outW.length ≤ reports ∧
      (V.next (V.view x tape (tr.take k))).take (V.msgBound x) =
        evalProgram core gates reports cmd.circuit cmd.dataFits ∧ certified tape tr k cmd

theorem ProtocolEvalCommandSpec.toWith {V : ClassicalVerifier} {lam : ℕ} {C : TargetCircuit}
    {first core gates reports : ℕ} (h : ProtocolEvalCommandSpec V lam C first core gates reports) :
    ProtocolEvalCommandSpecWith V lam C first core gates reports (fun _ _ _ _ => True) := by
  intro tape tr k _ hLen hStart hEnd hAccept
  obtain ⟨cmd,hCount,hMessage⟩ := h tape tr k hLen hStart hEnd hAccept
  exact ⟨cmd,hCount,hMessage,trivial⟩

private theorem cvqcPrivate10_adaptivePath_length (Q : Prover) (next : Transcript → Str) (i count : ℕ)
    (path : Path Q i count) (history : Transcript) (ψ : QState Q.n) :
    (adaptivePath Q next i count path history ψ).1.length = history.length+count := by
  have h := congrArg (fun z : Transcript × QState Q.n => z.1.length) (adaptivePath_eq_replay Q next i count path history ψ)
  rw [h,List.length_append,List.length_map,adaptiveRecords_length]

/-- Derive the per-path circuit premises from the final verifier's
command correctness on complete accepted transcripts. -/
theorem sharedEvalPhysicalCommands_of_terminalSpec (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpec V lam C P.steps.length P.n gates reports)
    (tape : Qubits (V.coinLen (commonInput lam C)))
    (a : Path (cvqcPrivate10_fullProver M P gates reports rounds) 0 P.steps.length)
    (b : Path (cvqcPrivate10_fullProver M P gates reports rounds) P.steps.length rounds) :
    let x := commonInput lam C
    let Q := cvqcPrivate10_fullProver M P gates reports rounds
    let next := cvqcPrivate10_commonNext V x (List.ofFn tape)
    let decide := cvqcPrivate10_commonDecision V x (List.ofFn tape)
    let initial := adaptivePath Q next 0 P.steps.length a [] (zeroState Q.n)
    let leaf := adaptivePath Q next P.steps.length rounds b initial.1 initial.2
    decide leaf.1 = some symbol →
    ∀ i : Fin rounds,
      let rows := adaptiveRecords Q next P.steps.length rounds b initial.1
      let prior := (initial.1 ++ rows.map Prod.snd).take (initial.1.length+i.val)
      ∃ cmd : SharedEvalCommand P.n gates,
        next prior = evalProgram P.n gates reports cmd.circuit cmd.dataFits := by
  intro x Q next decide initial leaf hOutput i rows prior
  have hInitial : initial.1.length = P.steps.length := by
    simpa only [List.length_nil,Nat.zero_add] using cvqcPrivate10_adaptivePath_length Q next 0 P.steps.length a [] (zeroState Q.n)
  have hLeaf : leaf.1 = initial.1 ++ rows.map Prod.snd :=
    congrArg Prod.fst (adaptivePath_eq_replay Q next P.steps.length rounds b initial.1 initial.2)
  have hLen : leaf.1.length = V.rounds x := by
    change V.rounds x = P.steps.length+rounds at hRounds
    rw [hLeaf,List.length_append,List.length_map,show rows.length = rounds from adaptiveRecords_length ..,hInitial,hRounds]
  have hOrdinal : P.steps.length+i.val < leaf.1.length := by
    rw [hLen,show V.rounds x = P.steps.length+rounds from hRounds]
    exact Nat.add_lt_add_left i.isLt _
  have hAccepted : (V.output (V.view x (List.ofFn tape) leaf.1)).isSome = true := by
    change (decide leaf.1).isSome = true
    rw [hOutput]
    rfl
  obtain ⟨cmd,_,hCmd⟩ := hSpec (List.ofFn tape) leaf.1 (P.steps.length+i.val) hLen (Nat.le_add_right ..) hOrdinal hAccepted
  refine ⟨cmd,?_⟩
  change next ((initial.1 ++ rows.map Prod.snd).take (initial.1.length+i.val)) = _
  rw [← hLeaf,hInitial]
  exact hCmd

/-- The measured preparation state enters the actual shared Eval suffix.
On every accepted path the witness command can be read at the original
transcript prefix, so the entire suffix can be evaluated by its native
physical circuits and complete padded reports. -/
theorem outDist_eq_sharedEvalPhysicalPaths (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (symbol : Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit)
    (hCommands : ∀ (tape : Qubits (V.coinLen (commonInput lam C)))
      (a : Path (cvqcPrivate10_fullProver M P gates reports rounds) 0 P.steps.length)
      (b : Path (cvqcPrivate10_fullProver M P gates reports rounds) P.steps.length rounds),
      let x := commonInput lam C
      let Q := cvqcPrivate10_fullProver M P gates reports rounds
      let next := cvqcPrivate10_commonNext V x (List.ofFn tape)
      let decide := cvqcPrivate10_commonDecision V x (List.ofFn tape)
      let initial := adaptivePath Q next 0 P.steps.length a [] (zeroState Q.n)
      let leaf := adaptivePath Q next P.steps.length rounds b initial.1 initial.2
      decide leaf.1 = some symbol →
      ∀ i : Fin rounds,
        let rows := adaptiveRecords Q next P.steps.length rounds b initial.1
        let prior := (initial.1 ++ rows.map Prod.snd).take (initial.1.length+i.val)
        ∃ cmd : SharedEvalCommand P.n gates,
          next prior = evalProgram P.n gates reports cmd.circuit cmd.dataFits) :
    let x := commonInput lam C
    let Q := cvqcPrivate10_fullProver M P gates reports rounds
    ∃ records : Qubits (V.coinLen x) → Path Q 0 P.steps.length → Path Q P.steps.length rounds →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      ((∀ tape a b,
        let next := cvqcPrivate10_commonNext V x (List.ofFn tape)
        let init := adaptivePath Q next 0 P.steps.length a [] (zeroState Q.n)
        let leaf := adaptivePath Q next P.steps.length rounds b init.1 init.2
        cvqcPrivate10_commonDecision V x (List.ofFn tape) leaf.1 = some symbol →
        adaptiveRecords Q next P.steps.length rounds b init.1 =
          (records tape a b).map (sharedEvalLiteralRecord M P gates reports rounds)) ∧
      outDist V Q lam C (some symbol) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x),
          ∑ a : Path Q 0 P.steps.length,
            let next := cvqcPrivate10_commonNext V x (List.ofFn tape)
            let init := adaptivePath Q next 0 P.steps.length a [] (zeroState Q.n)
            ∑ b : Path Q P.steps.length rounds,
              let leaf := adaptivePath Q next P.steps.length rounds b init.1 init.2
              if cvqcPrivate10_commonDecision V x (List.ofFn tape) leaf.1 = some symbol then
                bornWeight ((records tape a b).foldl (sharedEvalDirectStep M P gates reports rounds) init.2) else 0) := by
  intro x Q
  let next (tape : Qubits (V.coinLen x)) := cvqcPrivate10_commonNext V x (List.ofFn tape)
  let decision (tape : Qubits (V.coinLen x)) := cvqcPrivate10_commonDecision V x (List.ofFn tape)
  let initial (tape : Qubits (V.coinLen x)) (a : Path Q 0 P.steps.length) :=
    adaptivePath Q (next tape) 0 P.steps.length a [] (zeroState Q.n)
  let accepted (tape : Qubits (V.coinLen x)) (a : Path Q 0 P.steps.length) (b : Path Q P.steps.length rounds) :=
    decision tape (adaptivePath Q (next tape) P.steps.length rounds b (initial tape a).1 (initial tape a).2).1 = some symbol
  have hRecord (tape : Qubits (V.coinLen x)) (a : Path Q 0 P.steps.length) (b : Path Q P.steps.length rounds) :
      ∃ records : List (Fin rounds × SharedEvalRecord P.n gates reports), accepted tape a b →
        adaptiveRecords Q (next tape) P.steps.length rounds b (initial tape a).1 =
          records.map (sharedEvalLiteralRecord M P gates reports rounds) ∧ records.Pairwise (fun a b => a.1 < b.1) := by
    by_cases h : accepted tape a b
    · let init := initial tape a
      let rows := adaptiveRecords Q (next tape) P.steps.length rounds b init.1
      choose command hCommand using hCommands tape a b h
      have hCommand' (i : Fin rounds) :
          let row := rows[i.val]'(by rw [show rows.length = rounds from adaptiveRecords_length ..]; exact i.isLt)
          row.2.1 = evalProgram P.n gates reports (command i).circuit (command i).dataFits := by
        intro row
        have hIndex : i.val < rows.length := by rw [show rows.length = rounds from adaptiveRecords_length ..]; exact i.isLt
        have hRow : rows[i.val]? = some row := List.getElem?_eq_getElem hIndex
        exact (adaptiveRecords_at Q (next tape) P.steps.length rounds b init.1 i.val row hRow).2.1.trans (hCommand i)
      obtain ⟨rec,hRows,hOrder⟩ := sharedEvalRecordsOfAdaptivePath M P gates reports rounds (next tape) 0 rounds
        (by simp) b init.1 command hCommand'
      exact ⟨rec,fun _ => ⟨hRows,hOrder⟩⟩
    · exact ⟨[],fun ha => (h ha).elim⟩
  choose records hRecords using hRecord
  refine ⟨records,fun tape a b h => (hRecords tape a b h).1,?_⟩
  unfold outDist
  rw [hRounds]
  congr 1
  apply Finset.sum_congr rfl
  intro tape _
  change runFrom (adaptiveParty (next tape) (decision tape)) Q (some symbol) 0
    (P.steps.length+rounds) [] (zeroState Q.n) = _
  rw [runFrom_adaptive_splice]
  simp only [Nat.zero_add]
  apply Finset.sum_congr rfl
  intro a _
  let init := initial tape a
  exact sharedEvalAdaptiveAcceptedOutput_eq M P gates reports rounds (next tape) (decision tape) symbol
    P.steps.length rounds init.1 init.2 (records tape a) (fun b h => by
      obtain ⟨hRec,hOrder⟩ := hRecords tape a b h
      refine ⟨hRec,hOrder,fun r _ => ?_⟩
      exact appendSharedPipeline_workspace_after_prefix M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports)
        rfl rounds r.1 (next tape) P.steps.length (Nat.le_add_right ..) a) hDecoder

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeRelativeArena


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open NativeTapeTemplate

/-- Only the original steps within the verifier's actual remaining
horizon require workspace or copied reply cells. -/
def boundedRelativeProver (P : Prover) (start rounds : ℕ) : Prover :=
  ⟨P.n,(P.steps.drop start).take rounds⟩

theorem boundedRelativeProver_step (P : Prover) (start rounds i : ℕ) (hi : i < rounds) :
    (boundedRelativeProver P start rounds).steps[i]? = P.steps[start+i]? := by
  change ((P.steps.drop start).take rounds)[i]? = _
  rw [List.getElem?_take,if_pos hi,List.getElem?_drop]

theorem boundedRelativeProver_steps_le (P : Prover) (start rounds : ℕ) :
    (boundedRelativeProver P start rounds).steps.length ≤ rounds := by simp [boundedRelativeProver]

/-- Truncation does not change any remaining physical operation the
original verifier can actually reach. -/
theorem runFrom_boundedRelativeProver (A : ClassicalParty) (P : Prover) (z : Option Str)
    (start rounds i k : ℕ) (hi : i+k ≤ rounds) (history : Transcript) (ψ : QState P.n) :
    runFrom A (boundedRelativeProver P start rounds) z i k history ψ = runFrom A P z (start+i) k history ψ := by
  induction k generalizing i history ψ with
  | zero => rfl
  | succ k ih =>
    have hstep := boundedRelativeProver_step P start rounds i (by omega)
    simp only [runFrom,hstep]
    congr 1
    apply Finset.sum_congr rfl
    intro coins _
    have hRest : i+1+k ≤ rounds := by omega
    cases h : P.steps[start+i]? with
    | none => exact ih (i+1) hRest _ _
    | some s =>
      apply Finset.sum_congr rfl
      intro reply _
      exact ih (i+1) hRest _ _

namespace AdaptiveArena

/-- A contiguous bank for each literal round's ordered raw reports. -/
def replyPrefix (P : Prover) (i : ℕ) : ℕ := ((P.steps.take i).map fun s => s.outW.length).sum

theorem replyPrefix_mono (P : Prover) : Monotone (replyPrefix P) := by
  intro i j hij
  unfold replyPrefix
  have hp : (P.steps.take i).map (fun s => s.outW.length) <+: (P.steps.take j).map (fun s => s.outW.length) := by
    apply List.IsPrefix.map
    have h : (P.steps.take j).take i = P.steps.take i := by rw [List.take_take,Nat.min_eq_left hij]
    exact h ▸ List.take_prefix i (P.steps.take j)
  obtain ⟨suffix,hEq⟩ := hp
  rw [← hEq,List.sum_append]
  exact Nat.le_add_right ..

theorem replyPrefix_succ (P : Prover) (i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s) :
    replyPrefix P (i+1) = replyPrefix P i+s.outW.length := by
  obtain ⟨hs,heq⟩ := List.getElem?_eq_some_iff.mp hi
  unfold replyPrefix
  rw [List.take_succ_eq_append_getElem hs,heq,List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,Nat.add_zero]

/-- All original reply slots fit in the size of the bounded prover. -/
theorem replyPrefix_le_size (P : Prover) (i : ℕ) : replyPrefix P i ≤ P.size := by
  have hMon : replyPrefix P i ≤ replyPrefix P P.steps.length := by
    have hp : (P.steps.take i).map (fun s => s.outW.length) <+: P.steps.map (fun s => s.outW.length) := by
      apply List.IsPrefix.map
      exact List.take_prefix ..
    obtain ⟨suffix,hEq⟩ := hp
    unfold replyPrefix
    rw [List.take_length,← hEq,List.sum_append]
    exact Nat.le_add_right ..
  apply hMon.trans
  unfold replyPrefix Prover.size
  rw [List.take_length]
  apply Nat.le_trans _ (Nat.le_add_left ..)
  induction P.steps with
  | nil => simp
  | cons s steps ih =>
    simp only [List.map_cons,List.sum_cons]
    omega

/-- Space before any changing stack machine work includes only the
private initial label/Bell record and the ordered copied report banks. -/
def recordWidth (P : Prover) (header : ℕ) : ℕ := header + replyPrefix P P.steps.length

def tapeWidth (P : Prover) (header block : ℕ) : ℕ := recordWidth P header + (P.steps.length+1)*block

/-- Read-only report addresses start after the fixed header. -/
def reportTape (P : Prover) (header : ℕ) : AdaptiveRawTape P (recordWidth P header) where
  dst := fun i s hi => ⟨fun j => ⟨header+replyPrefix P i+j.val, by
      have hEnd : i+1 ≤ P.steps.length := (List.getElem?_eq_some_iff.mp hi).choose
      have hMon := replyPrefix_mono P hEnd
      rw [replyPrefix_succ P i s hi] at hMon
      unfold recordWidth
      omega⟩,fun j k eq => Fin.ext (by
      have he := congrArg Fin.val eq
      change header+replyPrefix P i+j.val = header+replyPrefix P i+k.val at he
      omega)⟩
  apart := by
    intro i j s t hi hj hDiff a b eq
    have he := congrArg Fin.val eq
    change header+replyPrefix P i+a.val = header+replyPrefix P j+b.val at he
    rcases Nat.lt_or_gt_of_ne hDiff with h | h
    · have hp := replyPrefix_mono P h
      rw [replyPrefix_succ P i s hi] at hp
      omega
    · have hp := replyPrefix_mono P h
      rw [replyPrefix_succ P j t hj] at hp
      omega

/-- Lift the record panel without changing the layout of its raw slots. -/
def liftTape {P : Prover} {n m : ℕ} (source : Fin n ↪ Fin m) (D : AdaptiveRawTape P n) : AdaptiveRawTape P m where
  dst i s hi := (D.dst i s hi).trans source
  apart i j s t hi hj hn p q he := D.apart i j s t hi hj hn p q (source.injective he)

/-- The immutable header and protected old reports occupy the first
interval. Further bounded-machine work sits strictly beyond it. -/
def recordSource (P : Prover) (header block : ℕ) : Fin (recordWidth P header) ↪ Fin (tapeWidth P header block) :=
  Fin.castLEEmb (Nat.le_add_right ..)

def fullReportTape (P : Prover) (header block : ℕ) : AdaptiveRawTape P (tapeWidth P header block) :=
  liftTape (recordSource P header block) (reportTape P header)

/-- One uniform block per present round, plus a terminal work block.
Omitted rounds need no working cells, even if the clock keeps advancing. -/
def stageBase (P : Prover) (header block i : ℕ) : ℕ :=
  recordWidth P header+(min i P.steps.length)*block

private theorem cvqcPrivate11_stageBase_ge_records (P : Prover) (header block i : ℕ) :
    recordWidth P header ≤ stageBase P header block i := Nat.le_add_right ..

def stageSlot (P : Prover) (header block i : ℕ) : Fin block ↪ Fin (tapeWidth P header block) where
  toFun j := ⟨stageBase P header block i+j.val,by
    have hMul := Nat.mul_le_mul_right block (Nat.min_le_right i P.steps.length)
    unfold stageBase tapeWidth
    rw [Nat.add_mul,one_mul]
    omega⟩
  inj' j k he := Fin.ext (by
    have hb := congrArg Fin.val he
    change stageBase P header block i+j.val=stageBase P header block i+k.val at hb
    omega)

/-- Each classical machine reads the protected record panel and writes
only its work interval within its own chronological block. -/
def stageLayout (P : Prover) (header work scratch i : ℕ) :
    ProgramLayout (tapeWidth P header (work+scratch)) (recordWidth P header) work where
  source := recordSource P header (work+scratch)
  work := (Fin.castAddEmb scratch).trans (stageSlot P header (work+scratch) i)
  disjoint := by
    intro j p h
    have he := congrArg Fin.val h
    change j.val = stageBase P header (work+scratch) i+p.val at he
    have hBase := cvqcPrivate11_stageBase_ge_records P header (work+scratch) i
    omega

def stageScratch (P : Prover) (header work scratch i slots : ℕ) (h : slots+4 ≤ scratch) :
    Fin (slots+4) ↪ Fin (tapeWidth P header (work+scratch)) :=
  ((Fin.castLEEmb h).trans (Fin.natAddEmb work)).trans (stageSlot P header (work+scratch) i)

/-- The next raw record and all later records and work blocks must still
be clean. Past work may retain a reversible machine's local history. -/
def blank (P : Prover) (header block i : ℕ) : Set (Fin (tapeWidth P header block)) :=
  {p | (header+replyPrefix P i ≤ p.val ∧ p.val < recordWidth P header) ∨ stageBase P header block i ≤ p.val}

theorem stageWork_blank (P : Prover) (header work scratch i : ℕ) (j : Fin work) :
    (stageLayout P header work scratch i).work j ∈ blank P header (work+scratch) i :=
  Or.inr (Nat.le_add_right ..)

theorem stageScratch_blank (P : Prover) (header work scratch i slots : ℕ) (h : slots+4 ≤ scratch) (j : Fin (slots+4)) :
    stageScratch P header work scratch i slots h j ∈ blank P header (work+scratch) i :=
  Or.inr (Nat.le_add_right ..)

theorem stageScratch_off_work (P : Prover) (header work scratch i slots : ℕ) (h : slots+4 ≤ scratch)
    (j : Fin (slots+4)) : stageScratch P header work scratch i slots h j ∉ Set.range (stageLayout P header work scratch i).work := by
  rintro ⟨k,hk⟩
  have hEq := congrArg Fin.val hk
  change stageBase P header (work+scratch) i+k.val = stageBase P header (work+scratch) i+(work+j.val) at hEq
  omega

theorem dst_lt_records (P : Prover) (header block i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (j : Fin s.outW.length) : ((fullReportTape P header block).dst i s hi j).val < recordWidth P header :=
  ((reportTape P header).dst i s hi j).isLt

theorem dst_off_work (P : Prover) (header work scratch i j : ℕ) (s : RoundStep P.n) (hj : P.steps[j]? = some s)
    (p : Fin s.outW.length) : (fullReportTape P header (work+scratch)).dst j s hj p ∉ Set.range (stageLayout P header work scratch i).work := by
  rintro ⟨q,hq⟩
  have he := congrArg Fin.val hq
  change stageBase P header (work+scratch) i+q.val = _ at he
  have hLt := dst_lt_records P header (work+scratch) j s hj p
  have hGe := cvqcPrivate11_stageBase_ge_records P header (work+scratch) i
  omega

theorem dst_blank (P : Prover) (header block i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (p : Fin s.outW.length) : (fullReportTape P header block).dst i s hi p ∈ blank P header block i :=
  Or.inl ⟨Nat.le_add_right ..,dst_lt_records P header block i s hi p⟩

theorem blank_future (P : Prover) (header work scratch i j : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (hij : i < j) (p : Fin (tapeWidth P header (work+scratch))) (hp : p ∈ blank P header (work+scratch) j) :
    p ∉ Set.range (stageLayout P header work scratch i).work ∧
    p ∉ Set.range ((fullReportTape P header (work+scratch)).dst i s hi) := by
  let B := work+scratch
  have hi' : i < P.steps.length := (List.getElem?_eq_some_iff.mp hi).choose
  have hBase : stageBase P header B i+B ≤ stageBase P header B j := by
    have hMono := Nat.mul_le_mul_right B (Nat.le_min.mpr ⟨show i+1 ≤ j from hij,show i+1 ≤ P.steps.length from hi'⟩)
    unfold stageBase
    rw [Nat.min_eq_left hi'.le]
    rw [Nat.add_mul,one_mul] at hMono
    omega
  have hRecord := replyPrefix_mono P (show i+1 ≤ j from hij)
  rw [replyPrefix_succ P i s hi] at hRecord
  have hBound := cvqcPrivate11_stageBase_ge_records P header B j
  constructor
  · rintro ⟨q,hq⟩
    have he := congrArg Fin.val hq
    change stageBase P header B i+q.val = _ at he
    have hRecordBase := cvqcPrivate11_stageBase_ge_records P header B i
    rcases hp with ⟨_,bp⟩ | bp
    · omega
    · change stageBase P header B j ≤ p.val at bp
      have hqB : q.val < B := Nat.lt_of_lt_of_le q.isLt (Nat.le_add_right ..)
      omega
  · rintro ⟨q,hq⟩
    have he := congrArg Fin.val hq
    change header+replyPrefix P i+q.val = _ at he
    have hRecordEnd := dst_lt_records P header B i s hi q
    have hp' : (fullReportTape P header B).dst i s hi q = p := hq
    rw [hp'] at hRecordEnd
    rcases hp with ⟨bp,_⟩ | bp
    · omega
    · change stageBase P header B j ≤ p.val at bp
      omega

/-- The protected header is outside every stage work box and raw reply
bank. The verifier's secret source key never needs a header slot. -/
theorem header_off_stage (P : Prover) (header work scratch i : ℕ) (s : RoundStep P.n) (hi : P.steps[i]? = some s)
    (p : Fin (tapeWidth P header (work+scratch))) (hp : p.val < header) :
    p ∉ Set.range (stageLayout P header work scratch i).work ∧
    p ∉ Set.range ((fullReportTape P header (work+scratch)).dst i s hi) := by
  have h1 : header ≤ recordWidth P header := Nat.le_add_right ..
  have h2 := cvqcPrivate11_stageBase_ge_records P header (work+scratch) i
  constructor
  · rintro ⟨q,hq⟩
    have he := congrArg Fin.val hq
    change stageBase P header (work+scratch) i+q.val = _ at he
    omega
  · rintro ⟨q,hq⟩
    have he := congrArg Fin.val hq
    change header+replyPrefix P i+q.val = _ at he
    omega

/-- The native terminal controller uses the final allocated work block,
including when some trailing original prover rounds were omitted. -/
def terminalLayout (P : Prover) (header block work : ℕ) (h : work ≤ block) :
    ProgramLayout (tapeWidth P header block) (recordWidth P header) work where
  source := recordSource P header block
  work := (Fin.castLEEmb h).trans (stageSlot P header block P.steps.length)
  disjoint := by
    intro i j he
    have hEq := congrArg Fin.val he
    change i.val = stageBase P header block P.steps.length+j.val at hEq
    have hGe := cvqcPrivate11_stageBase_ge_records P header block P.steps.length
    omega

theorem terminalWork_blank (P : Prover) (header block work rounds : ℕ) (h : work ≤ block)
    (hRounds : P.steps.length ≤ rounds) (j : Fin work) :
    (terminalLayout P header block work h).work j ∈ blank P header block rounds := by
  apply Or.inr
  change stageBase P header block rounds ≤ stageBase P header block P.steps.length+j.val
  unfold stageBase
  rw [Nat.min_eq_right hRounds,min_self]
  exact Nat.le_add_right ..

theorem terminalWork_off_records (P : Prover) (header block work : ℕ) (h : work ≤ block)
    (p : Fin (tapeWidth P header block)) (hp : p.val < recordWidth P header) :
    p ∉ Set.range (terminalLayout P header block work h).work := by
  rintro ⟨j,hj⟩
  have he := congrArg Fin.val hj
  change stageBase P header block P.steps.length+j.val = p.val at he
  have hGe := cvqcPrivate11_stageBase_ge_records P header block P.steps.length
  omega

end AdaptiveArena
end QSampVerif.NativeFixedTranscript

end


