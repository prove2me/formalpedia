-- Prove2me | Definitions.hex_47.hex_cb.Def_CVQC_Compiler_7bbbddfeba
-- name    : CVQC_Compiler_7bbbddfeba
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:07:41.739461+00:00
-- url     : https://prove2.me/theorems/47cbc18b-1b2b-5247-98c2-fbf2ce6ed3c5
-- title:
--   Marked Keep Compiler
-- statement:
--   - **Marked Keep Compiler.** The kept-call compiler is a physical gate word and stores both the G/B and reconstructed-label records outside the reused extraction chart.
--   - **Marked Keep Compiler Fiber.** Before extraction, a fixed spectator assignment has the ordinary prover state on the live coordinates and zeros on the rest of its chart.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeMarkedKeepCompiler](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedKeepCompiler.lean), [Lem_QSampVerif_NativeMarkedKeepCompilerFiber](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedKeepCompilerFiber.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMarkedKeepCompiler.lean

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

import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedKeepCompiler


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice

/-- The kept-call compiler is a physical gate word and stores both the
G/B and reconstructed-label records outside the reused extraction chart. -/
def nativeMarkedKeepCompiler {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m)
    (B : RoundStep n) (anchor : Fin 9) : Layered m :=
  singletonLayers (L.circuit B anchor defectDispatchSettings [] ++ C.circuit ++ R.circuit B anchor)

theorem nativeMarkedKeepCompiler_run {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m)
    (B : RoundStep n) (anchor : Fin 9) (ψ : QState m) :
    runLayered (nativeMarkedKeepCompiler L C R B anchor) ψ =
      runLayered (R.circuit B anchor) (runLayered C.circuit (runLayered (L.circuit B anchor defectDispatchSettings []) ψ)) := by
  unfold nativeMarkedKeepCompiler
  rw [singletonLayers_run]
  exact (List.foldl_append ..).trans (congrArg (runLayered (R.circuit B anchor)) (List.foldl_append ..))

theorem nativeMarkedKeepCompiler_valid {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) :
    ∀ l ∈ nativeMarkedKeepCompiler L C R B anchor, LayerOk l := singletonLayers_layerOk _

theorem nativeMarkedExtraction_size_le {n : ℕ} (B : RoundStep n) (anchor : Fin 9) :
    numInstr (nativeMarkedExtraction B anchor) ≤
      numInstr (flaggedPauliDilation B anchor) + parityFactorBudget B + 31 := by
  have h := nativeDephasingReadoutWord_size B anchor
    (Steane.embedCircuit (selectorWire (n + 1) regularTagCount) retainedDataTagCircuit) (2 : Fin 3) false
  have hChart : numInstr retainedDataTagCircuit = 27 := by decide
  rw [NativeRoutedLookup.embedCircuit_numInstr, hChart] at h
  change numInstr (nativeMarkedExtraction B anchor) ≤ _ at h
  omega

/-- Resources per kept call, with both fixed-width tables and the literal
inverse extractor counted, are linear in the extraction word size. -/
theorem nativeMarkedKeepCompiler_size_le {n m : ℕ} (L : MarkedKeepLayout n m)
    (C : MarkedContinuationLayout n m) (R : MarkedReentryLayout n m) (B : RoundStep n) (anchor : Fin 9) :
    numInstr (nativeMarkedKeepCompiler L C R B anchor) ≤
      8 * (numInstr (flaggedPauliDilation B anchor) + parityFactorBudget B + 31) +
      (5^9 * 2^9 * 96066 * (2 * (2 + 35 * (126 * 38 + 92)) + 75) + 158) + 2 +
      ((123 * 5^9 * 2^20 * 48888) * (2 * (2 + 35 * (126 * 55 + 92)) + 75)) + 18 := by
  have hAppend {k : ℕ} (u w : Layered k) : numInstr (u ++ w) = numInstr u + numInstr w := by simp [numInstr]
  have hMeasurement := markedMeasurementCircuit_numInstr_le L.defect L.outcome defectDispatchSettings
  rw [defectDispatchSettings_length] at hMeasurement
  have hContinue := C.circuit_size_le
  have hReentry := R.circuit_size_le B anchor
  have hExtract := nativeMarkedExtraction_size_le B anchor
  unfold nativeMarkedKeepCompiler
  rw [singletonLayers_numInstr]
  simp only [MarkedKeepLayout.circuit, hAppend, NativeRoutedLookup.embedCircuit_numInstr]
  have hRelease (i j : Fin m) (h : i ≠ j) : numInstr (releaseMarkedOutcome i j h) = 2 := rfl
  simp only [hRelease, show numInstr ([] : Layered (regularTagWidth n)) = 0 from rfl, Nat.add_zero]
  omega

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMarkedKeepCompilerFiber


set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6400

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- Before extraction, a fixed spectator assignment has the ordinary
prover state on the live coordinates and zeros on the rest of its chart. -/
theorem markedKeepInput_of_chartBlank {n m : ℕ} (chart : Fin (regularTagWidth n) ↪ Fin m) (ψ : QState m)
    (hBlank : ∀ j, j ∉ Set.range (regularTagInputWire n) → ∀ x, x (chart j) = true → ψ x = 0)
    (x : Qubits m) :
    let φ : QState n := fun v => ψ (Steane.replaceBits chart x
      (Steane.replaceBits (regularTagInputWire n) (fun _ => false) v))
    ∀ z, ψ (Steane.replaceBits chart x z) = Steane.onRegister (regularTagInputWire n) φ z := by
  intro φ z
  let input : QState (regularTagWidth n) := fun y => ψ (Steane.replaceBits chart x y)
  have hInput (y : Qubits (regularTagWidth n)) (hy : input y ≠ 0) : Steane.outsideZero (regularTagInputWire n) y := by
    intro j hj
    by_contra h
    have hp : y j = true := Bool.eq_true_of_not_eq_false h
    exact hy (hBlank j hj _ ((Steane.replaceBits_inside chart x y j).trans hp))
  exact (congrFun (Steane.onRegister_eq_of_blank (regularTagInputWire n) input hInput) z).symm

/-- The actual kept-call compiler carries the selected G/B branch
through its private continuation and copied answer into the inverse
extractor, with the whole older quantum history present. -/
theorem nativeMarkedKeepCompiler_fiber {n m : ℕ} (K : MarkedKeepLayout n m) (C : MarkedContinuationLayout n m)
    (R : MarkedReentryLayout n m) (hC : C.data = K.defect.data) (hR : R.data = K.defect.data)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (hDecodedMember : decoded ∈ defectDispatchSettings)
    (ψ : QState m) (hψ : ∀ y, K.defect.dirtySpace y → ψ y = 0)
    (hHistory : ∀ y, y K.history = true → ψ y = 0)
    (x : Qubits m) (hx : ¬K.defect.dirtySpace x) (hFresh : x K.history = false)
    (hDecoded : x (K.defect.record (.inl 0)) = true → ∀ j : (Fin 9 × Fin 3) ⊕ Fin 9,
      x (K.defect.record (.inr j)) = defectRecordBit decoded (.inr j))
    (φ : QState n) (hInput : ∀ z, ψ (Steane.replaceBits K.defect.data x z) = Steane.onRegister (regularTagInputWire n) φ z)
    (b : Bool) (selected : MarkedContinuationSetting) (label : Qubits 9)
    (z : Qubits (regularTagWidth n)) :
    let before := K.circuit B anchor defectDispatchSettings []
    let a := K.reportedBasis x b
    (∀ y, C.dirtySpace y → runLayered before ψ y = 0) →
    (∀ y, ¬C.dirtySpace (Steane.replaceBits K.defect.data a y)) →
    (∀ y, Steane.replaceBits K.defect.data a y ∘ C.record = selected.record) →
    (∀ y, (∃ j, y (R.answer j) = true) → runLayered (before ++ C.circuit) ψ y = 0) →
    a ∘ R.answer = (fun _ => false) →
    runLayered (nativeMarkedKeepCompiler K C R B anchor) ψ
      (Steane.replaceBits K.defect.data (Steane.replaceBits R.answer a label) z) =
      runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun y => if y ∘ (retainedLabelLayout n).report = (fun _ => false) then
          reportSlice (retainedLabelLayout n) label
            (runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x (K.defect.record (.inl 0))) b φ)) y
          else 0) z := by
  intro before a hClean hCont hSelected hAnswer hZero
  let continued := runLayered (before ++ C.circuit) ψ
  let chart := runLayered (selected.word n) (MarkedKeepLayout.signedBranch B anchor decoded (x (K.defect.record (.inl 0))) b φ)
  have hBlank : Steane.replaceBits R.answer a (fun _ => false) = a :=
    (congrArg (Steane.replaceBits R.answer a) hZero.symm).trans (Steane.replaceBits_restrict R.answer a)
  have hFiber (y : Qubits (regularTagWidth n)) :
      continued (Steane.replaceBits R.data (Steane.replaceBits R.answer a (fun _ => false)) y) = chart y := by
    rw [hBlank,hR]
    exact K.circuit_dispatch_fiber C hC B anchor defectDispatchSettings defectDispatchSettings_nodup decoded hDecodedMember
      ψ hψ hHistory x hx hFresh hDecoded φ hInput b selected y hClean (hCont y) (hSelected y)
  have hRun : runLayered (nativeMarkedKeepCompiler K C R B anchor) ψ = runLayered (R.circuit B anchor) continued := by
    rw [nativeMarkedKeepCompiler_run]
    exact congrArg (runLayered (R.circuit B anchor)) (List.foldl_append ..).symm
  rw [hRun,← hR]
  exact R.circuit_fiber B anchor continued hAnswer a chart hFiber label z

end QSampVerif.HNTest.NativeLabel

end


