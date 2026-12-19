-- Prove2me | Definitions.hex_1e.hex_90.Def_CVQC_StatePreparation_292ddfb37f
-- name    : CVQC_StatePreparation_292ddfb37f
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:47:42.068893+00:00
-- url     : https://prove2.me/theorems/1e9049c7-d0af-52a4-af8a-a3d78bc57930
-- title:
--   Source Marked Branch Placement
-- statement:
--   - **Source Marked Branch Placement.** Initializing a new extraction chart in the growing chronology leaves its earlier body coordinates at the fixed spectator assignment.
--   - **Source Arena Chart.** The embedding of the grown chart in the arena, with the two placements agreeing exactly on the shared original prover coordinates.
--   - **Source Real Window Replay.** The real labelled preparation is the original measured first response followed by the extraction isometry. Only the decoded label of the original raw record has a nonzero branch.
--   - **Source Arena Prefix Chart.** For replay of the entire recorded schedule, keep each elapsed attempt's chart. The real suffix can later remove any blank charts.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceMarkedBranchPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedBranchPlacement.lean), [Lem_QSampVerif_NativeSourceArenaChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceArenaChart.lean), [Lem_QSampVerif_NativeSourceRealWindowReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceRealWindowReplay.lean), [Lem_QSampVerif_NativeSourceArenaPrefixChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceArenaPrefixChart.lean), [Lem_QSampVerif_NativeSourcePathNormalization](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePathNormalization.lean), [Lem_QSampVerif_NativeSourceWindowCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceWindowCut.lean), [Lem_QSampVerif_NativeSourcePolarizedTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePolarizedTail.lean), [Lem_QSampVerif_NativeSourcePhaseDyads](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePhaseDyads.lean), [Lem_QSampVerif_NativeSourceRealWindowPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceRealWindowPaths.lean), [Lem_QSampVerif_NativeSourcePolarizationRelease](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePolarizationRelease.lean), [Lem_QSampVerif_NativeSourcePolarizedDispatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePolarizedDispatch.lean), [Lem_QSampVerif_RSPMarkedClippedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RSPMarkedClippedReplay.lean), [Lem_QSampVerif_NativeSourceAcceptedObservable](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceAcceptedObservable.lean), [Lem_QSampVerif_NativeSourcePolarizedReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePolarizedReplay.lean), [Lem_QSampVerif_NativeSourceGrowingCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceGrowingCircuit.lean), [Lem_QSampVerif_NativeSourceMarkedHistoryCurrent](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedHistoryCurrent.lean), [Lem_QSampVerif_NativeSourceResolvedPhaseRecord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceResolvedPhaseRecord.lean), [Lem_QSampVerif_NativeSourceGrowingCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceGrowingCut.lean), [Lem_QSampVerif_NativeSourcePhaseExtraction](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePhaseExtraction.lean), [Lem_QSampVerif_NativeSourceFixedPhase](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFixedPhase.lean), [Lem_QSampVerif_NativeSourceGrowingTape](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceGrowingTape.lean), [Lem_QSampVerif_NativeSourceTapeRecordPlacement](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeRecordPlacement.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedBranchPlacement.lean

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

import Definitions.hex_4e.hex_d2.Def_CVQC_StatePreparation_5313239582
import Definitions.hex_d5.hex_93.Def_CVQC_QuantumCircuits_c3b20a4a46
import Definitions.hex_16.hex_10.Def_CVQC_StatePreparation_0f7a6aa0cb
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Mathlib.Logic.Equiv.Fin.Rotate
import Definitions.hex_8f.hex_66.Def_CVQC_StatePreparation_92f6f44c01
import Definitions.hex_f6.hex_74.Def_CVQC_QuantumCircuits_f53b2eb1b3
import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Definitions.hex_2d.hex_51.Def_CVQC_QuantumCircuits_58b8138759
import Definitions.hex_6e.hex_5c.Def_CVQC_StatePreparation_1cf1d0a1de


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedBranchPlacement


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket
open scoped Classical Matrix

theorem retainedChartPlacement_cover {n m : ℕ} (e : Fin n ↪ Fin m)
    (j : Fin (regularTagWidth m)) : j ∈ Set.range (regularTagInputWire m) ∨ j ∈ Set.range (retainedChartPlacement e) := by
  rcases selector_body_clean_cover (m + 1) regularTagCount j with ⟨i,rfl⟩ | ⟨i,rfl⟩ | ⟨i,rfl⟩
  · exact Or.inr ⟨_,retainedChartPlacement_selector e i⟩
  · refine Fin.lastCases ?_ (fun k => ?_) i
    · exact Or.inr ⟨_,retainedChartPlacement_anchor e⟩
    · exact Or.inl ⟨k,rfl⟩
  · exact Or.inr ⟨_,retainedChartPlacement_clean e i⟩

theorem retainedChartPlacement_originalData_preimage {n m : ℕ} (e : Fin n ↪ Fin m)
    (j : Fin (regularTagWidth n)) :
    retainedChartPlacement e j ∈ Set.range (regularTagInputWire m) ↔ j ∈ Set.range (regularTagInputWire n) := by
  constructor
  · rintro ⟨i,hi⟩
    by_cases h : i ∈ Set.range e
    · obtain ⟨k,rfl⟩ := h
      exact ⟨k,(retainedChartPlacement e).injective ((retainedChartPlacement_originalData e k).trans hi)⟩
    · exact (retainedChartPlacement_off_originalData e i h ⟨j,hi.symm⟩).elim
  · rintro ⟨i,rfl⟩
    exact ⟨e i,(retainedChartPlacement_originalData e i).symm⟩

/-- Initializing a new extraction chart in the growing chronology
leaves its earlier body coordinates at the fixed spectator assignment. -/
theorem retainedChartPlacement_onRegister {n m : ℕ} (e : Fin n ↪ Fin m)
    (ψ : QState m) (x : Qubits (regularTagWidth m)) (y : Qubits (regularTagWidth n)) :
    Steane.onRegister (regularTagInputWire m) ψ (Steane.replaceBits (retainedChartPlacement e) x y) =
      Steane.onRegister (regularTagInputWire n) (fun v => ψ (Steane.replaceBits e (x ∘ regularTagInputWire m) v)) y := by
  let f := retainedChartPlacement e
  let F := regularTagInputWire m
  let g := regularTagInputWire n
  have hZero : Steane.outsideZero F (Steane.replaceBits f x y) ↔ Steane.outsideZero g y := by
    constructor
    · intro h j hj
      rw [← Steane.replaceBits_inside f x y j]
      exact h (f j) (fun hs => hj ((retainedChartPlacement_originalData_preimage e j).mp hs))
    · intro h j hj
      obtain ⟨k,rfl⟩ := (retainedChartPlacement_cover e j).resolve_left hj
      rw [Steane.replaceBits_inside]
      exact h k (fun hs => hj ((retainedChartPlacement_originalData_preimage e k).mpr hs))
  have hBody : Steane.replaceBits f x y ∘ F = Steane.replaceBits e (x ∘ F) (y ∘ g) := by
    funext j
    by_cases hj : j ∈ Set.range e
    · obtain ⟨k,rfl⟩ := hj
      change Steane.replaceBits f x y (F (e k)) = Steane.replaceBits e (x ∘ F) (y ∘ g) (e k)
      rw [← retainedChartPlacement_originalData e k,Steane.replaceBits_inside,Steane.replaceBits_inside]
      rfl
    · exact (Steane.replaceBits_outside f x y (F j) (retainedChartPlacement_off_originalData e j hj)).trans
        (Steane.replaceBits_outside e (x ∘ F) (y ∘ g) j hj).symm
  simp only [Steane.onRegister,hBody,hZero,f,F,g]

/-- For both sides of an active diagnosis and for the inactive branch,
the signed source Kraus amplitude is local to the actual active chart. -/
theorem nativeMarkedSignedBranch_place {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (active good : Bool)
    (ψ : QState m) (x : Qubits (regularTagWidth m)) (y : Qubits (regularTagWidth n)) :
    let f := retainedChartPlacement e
    let φ : QState n := fun v => ψ (Steane.replaceBits e (x ∘ regularTagInputWire m) v)
    MarkedKeepLayout.signedBranch (placeSourceRound e B) anchor decoded active good ψ (Steane.replaceBits f x y) =
      MarkedKeepLayout.signedBranch B anchor decoded active good φ y := by
  intro f φ
  let large := placeSourceRound e B
  let ζ : QState (regularTagWidth m) := retainedSignedDataChart m (sourceSignedDilation large anchor *ᵥ ψ)
  let ξ : QState (regularTagWidth n) := retainedSignedDataChart n (sourceSignedDilation B anchor *ᵥ φ)
  have hChart (z : Qubits (regularTagWidth n)) : ζ (Steane.replaceBits f x z) = ξ z := by
    let input := Steane.onRegister (regularTagInputWire m) ψ
    calc
      _ = runLayered (nativeMarkedExtraction large anchor) input (Steane.replaceBits f x z) :=
        (congrFun (nativeMarkedExtraction_apply large anchor ψ) (Steane.replaceBits f x z)).symm
      _ = runLayered (Steane.embedCircuit f (nativeMarkedExtraction B anchor)) input (Steane.replaceBits f x z) :=
        congrArg (fun c => runLayered c input (Steane.replaceBits f x z)) (nativeMarkedExtraction_place e he B anchor)
      _ = ξ z := nativeMarkedExtraction_fiber B anchor f input x φ (retainedChartPlacement_onRegister e ψ x) z
  have hProj := applySiteEffects_replaceFiber f (retainedDefectLayout n decoded.2).rotation
    (retainedDefectLayout m decoded.2).rotation (fun j => retainedChartPlacement_selector e _) (retainedChartPlacement_selector e 0)
    decoded.1 decoded.2 ζ (List.finRange 9) x y
  have hφ : (fun z => ζ (Steane.replaceBits f x z)) = ξ := funext hChart
  rw [hφ] at hProj
  have hWire : f (retainedDefectWire n) = retainedDefectWire m := retainedChartPlacement_clean e 1
  have hRead : Steane.replaceBits f x y (retainedDefectWire m) = y (retainedDefectWire n) := by
    rw [← hWire,Steane.replaceBits_inside]
  change (if Steane.replaceBits f x y (retainedDefectWire m) then 0 else if active then
      (if good then applySiteEffects (retainedDefectLayout m decoded.2).rotation decoded.1 decoded.2 ζ (List.finRange 9)
        else ζ - applySiteEffects (retainedDefectLayout m decoded.2).rotation decoded.1 decoded.2 ζ (List.finRange 9))
        (Steane.replaceBits f x y) else if good then 0 else ζ (Steane.replaceBits f x y)) = _
  cases active <;> cases good <;>
    simp only [Bool.false_eq_true,if_false,if_true,Pi.sub_apply,hRead,hChart,hProj,
      MarkedKeepLayout.signedBranch,ξ]

theorem nativeMarkedRoundBranch_eq_second {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (msg : Str)
    (label : Qubits 9) (raw : Qubits B.outW.length) (ψ : QState n) :
    nativeMarkedRoundBranch B anchor decoded active good t msg label raw ψ =
      nativeMarkedSecondLinear B anchor msg raw (resetMarkedReport (n := n) label
        (runLayered (t.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good ψ))) := by
  rw [nativeMarkedSecondLinear_apply]
  rfl

/-- The selected marked branch immediately after inverse extraction and
before its reserved original second reply. -/
noncomputable def nativeMarkedReentryBranch {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting)
    (label : Qubits 9) (ψ : QState n) : QState (regularTagWidth n) :=
  runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
    (resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good ψ)))

theorem nativeMarkedReentryBranch_zero {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (label : Qubits 9) :
    nativeMarkedReentryBranch B anchor decoded active good t label (0 : QState n) = 0 := by
  have hReport : resetMarkedReport label (0 : QState (regularTagWidth n)) = 0 := by
    funext z
    simp [resetMarkedReport,reportSlice]
  have hRun : runLayered (t.word n) (0 : QState (regularTagWidth n)) = 0 := Steane.runLayered_zero _
  rw [nativeMarkedReentryBranch,MarkedKeepLayout.signedBranch_zero,hRun,hReport]
  exact Steane.runLayered_zero _

theorem nativeMarkedRoundBranch_eq_reply {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (message : Str)
    (label : Qubits 9) (raw : Qubits B.outW.length) (ψ : QState n) :
    nativeMarkedRoundBranch B anchor decoded active good t message label raw ψ =
      nativeChartResponse (regularTagInputWire n) B message
        (nativeMarkedReentryBranch B anchor decoded active good t label ψ) raw := rfl

/-- The reentered branch at the current attempt has identical amplitudes
when it is placed in any strictly ordered earlier live history. -/
theorem nativeMarkedReentryBranch_place {n m : ℕ} (core : Fin n ↪ Fin m) (hCore : StrictMono core)
    (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting) (active good : Bool)
    (t : MarkedContinuationSetting) (label : Qubits 9) (ψ : QState m) (x : Qubits (regularTagWidth m)) :
    let φ : QState n := fun v => ψ (Steane.replaceBits core (x ∘ regularTagInputWire m) v)
    nativeMarkedReentryBranch (placeSourceRound core B) anchor decoded active good t label ψ x =
      nativeMarkedReentryBranch B anchor decoded active good t label φ (x ∘ retainedChartPlacement core) := by
  intro φ
  let e := retainedChartPlacement core
  let A := MarkedKeepLayout.signedBranch (placeSourceRound core B) anchor decoded active good ψ
  let D := MarkedKeepLayout.signedBranch B anchor decoded active good φ
  have hBranch : (fun y => A (Steane.replaceBits e x y)) = D :=
    funext (nativeMarkedSignedBranch_place core hCore B anchor decoded active good ψ x)
  have hReport : (fun y => resetMarkedReport label (runLayered (t.word m) A) (Steane.replaceBits e x y)) =
      resetMarkedReport label (runLayered (t.word n) D) :=
    (markedContinuationReport_fiber core t label A x).trans (congrArg (fun p => resetMarkedReport label (runLayered (t.word n) p)) hBranch)
  have hWord : inverseNativeCircuit (nativeMarkedExtraction (placeSourceRound core B) anchor) =
      Steane.embedCircuit e (inverseNativeCircuit (nativeMarkedExtraction B anchor)) := by
    rw [nativeMarkedExtraction_place core hCore B anchor,inverseNativeCircuit_embed]
  calc
    _ = runLayered (Steane.embedCircuit e (inverseNativeCircuit (nativeMarkedExtraction B anchor)))
        (resetMarkedReport label (runLayered (t.word m) A)) x :=
      congrArg (fun c => runLayered c (resetMarkedReport label (runLayered (t.word m) A)) x) hWord
    _ = runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor))
        (fun y => resetMarkedReport label (runLayered (t.word m) A) (Steane.replaceBits e x y)) (x ∘ e) :=
      Steane.runEmbedded_apply e _ _ x
    _ = _ := congrArg (fun p => runLayered (inverseNativeCircuit (nativeMarkedExtraction B anchor)) p (x ∘ e)) hReport

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceArenaChart


set_option autoImplicit false
set_option maxHeartbeats 1150000
set_option maxRecDepth 6800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- The embedding of the grown chart in the arena, with the two
placements agreeing exactly on the shared original prover coordinates. -/
structure NativeArenaChartExtension {n k m : ℕ} (core : Fin n ↪ Fin k) (live : Fin k ↪ Fin m)
    (chart : Fin (regularTagWidth n) ↪ Fin m) where
  ambient : Fin (regularTagWidth k) ↪ Fin m
  carried : (regularTagInputWire k).trans ambient = live
  selected : (retainedChartPlacement core).trans ambient = chart
  covers : ∀ j, j ∈ Set.range ambient ↔ j ∈ Set.range live ∨ j ∈ Set.range chart

noncomputable def nativeArenaChartExtension {n k m : ℕ} (core : Fin n ↪ Fin k) (live : Fin k ↪ Fin m)
    (chart : Fin (regularTagWidth n) ↪ Fin m) (hShared : (regularTagInputWire n).trans chart = core.trans live)
    (hFresh : ∀ u, u ∉ Set.range (regularTagInputWire n) → chart u ∉ Set.range live) :
    NativeArenaChartExtension core live chart := by
  classical
  let old := regularTagInputWire k
  let added := retainedChartPlacement core
  let eOld := Equiv.ofInjective old old.injective
  let eAdded := Equiv.ofInjective added added.injective
  let place (j : Fin (regularTagWidth k)) : Fin m :=
    if h : j ∈ Set.range old then live (eOld.symm ⟨j,h⟩)
    else chart (eAdded.symm ⟨j,(retainedChartPlacement_cover core j).resolve_left h⟩)
  have hOld (j : Fin k) : place (old j) = live j := by
    change (if h : old j ∈ Set.range old then _ else _) = _
    rw [dif_pos (show old j ∈ Set.range old from ⟨j,rfl⟩)]
    exact congrArg live (eOld.symm_apply_apply j)
  have hAdded (u : Fin (regularTagWidth n)) : place (added u) = chart u := by
    by_cases h : added u ∈ Set.range old
    · obtain ⟨j,rfl⟩ := (retainedChartPlacement_originalData_preimage core u).mp h
      change place (retainedChartPlacement core (regularTagInputWire n j)) = _
      rw [retainedChartPlacement_originalData,hOld]
      exact (congrArg (fun e : Fin n ↪ Fin m => e j) hShared).symm
    · change (if h : added u ∈ Set.range old then _ else _) = _
      rw [dif_neg h]
      exact congrArg chart (eAdded.symm_apply_apply u)
  have hInj : Function.Injective place := by
    intro a b hEq
    by_cases ha : a ∈ Set.range old
    · obtain ⟨a,rfl⟩ := ha
      by_cases hb : b ∈ Set.range old
      · obtain ⟨b,rfl⟩ := hb
        rw [hOld,hOld] at hEq
        exact congrArg old (live.injective hEq)
      · obtain ⟨u,rfl⟩ := (retainedChartPlacement_cover core b).resolve_left hb
        rw [hOld,hAdded] at hEq
        exact (hFresh u (fun h => hb ((retainedChartPlacement_originalData_preimage core u).mpr h)) ⟨a,hEq⟩).elim
    · obtain ⟨u,rfl⟩ := (retainedChartPlacement_cover core a).resolve_left ha
      by_cases hb : b ∈ Set.range old
      · obtain ⟨b,rfl⟩ := hb
        rw [hAdded,hOld] at hEq
        exact (hFresh u (fun h => ha ((retainedChartPlacement_originalData_preimage core u).mpr h)) ⟨b,hEq.symm⟩).elim
      · obtain ⟨v,rfl⟩ := (retainedChartPlacement_cover core b).resolve_left hb
        rw [hAdded,hAdded] at hEq
        exact congrArg added (chart.injective hEq)
  let ambient : Fin (regularTagWidth k) ↪ Fin m := ⟨place,hInj⟩
  refine ⟨ambient,Function.Embedding.ext hOld,Function.Embedding.ext hAdded,fun j => ?_⟩
  constructor
  · rintro ⟨u,rfl⟩
    rcases retainedChartPlacement_cover core u with ⟨v,rfl⟩ | ⟨v,rfl⟩
    · exact Or.inl ⟨v,(hOld v).symm⟩
    · exact Or.inr ⟨v,(hAdded v).symm⟩
  · rintro (⟨u,hu⟩ | ⟨u,hu⟩)
    · exact ⟨old u,(hOld u).trans hu⟩
    · exact ⟨added u,(hAdded u).trans hu⟩

/-- The live history in the arena is made up of the shared prover core
and the charts of the specific earlier retained attempts. -/
def nativeArenaChartSupport {n rounds extra k : ℕ} (live : Fin k ↪ Fin (arenaWidth n rounds extra))
    (used : Set (Fin rounds)) : Prop :=
  ∀ j, j ∈ Set.range live ↔ j ∈ Set.range (arenaCore n rounds extra) ∨
    ∃ i ∈ used, j ∈ Set.range ((defect n).data.trans (attemptPlacement n rounds extra i))

theorem nativeArenaChartSupport_core (n rounds extra : ℕ) :
    nativeArenaChartSupport (arenaCore n rounds extra) (∅ : Set (Fin rounds)) := by
  intro j
  simp

theorem nativeArenaChartSupport_tail {n rounds extra k : ℕ} {live : Fin k ↪ Fin (arenaWidth n rounds extra)}
    {used : Set (Fin rounds)} (h : nativeArenaChartSupport live used) (j : Fin extra) :
    arenaTail n rounds extra j ∉ Set.range live := by
  rw [h]
  rintro (⟨u,hu⟩ | ⟨i,_,u,hu⟩)
  · have hv : u.val = n+326*rounds+j.val := congrArg Fin.val hu
    omega
  · exact arenaTail_off_attempt n rounds extra i j ⟨(defect n).data u,hu⟩

theorem nativeArenaChartSupport_record {n rounds extra k : ℕ} {live : Fin k ↪ Fin (arenaWidth n rounds extra)}
    {used : Set (Fin rounds)} (h : nativeArenaChartSupport live used) (i : Fin rounds) (w : Fin (width n))
    (hw : w ∉ Set.range (defect n).data) : attemptPlacement n rounds extra i w ∉ Set.range live := by
  rw [h]
  have hCore : w ∉ Set.range (proverCore n) := fun ⟨u,hu⟩ => hw ⟨regularTagInputWire n u,hu⟩
  rintro (⟨u,hu⟩ | ⟨j,_,v,hv⟩)
  · exact hCore ⟨u,(attemptPlacement n rounds extra i).injective ((attemptPlacement_core n rounds extra i u).trans hu)⟩
  · by_cases hi : j = i
    · subst j
      exact hw ⟨v,(attemptPlacement n rounds extra i).injective hv⟩
    · have hAux : (defect n).data v ∉ Set.range (proverCore n) := by
        rintro ⟨u,hu⟩
        have he := (congrArg (attemptPlacement n rounds extra j) hu).trans hv
        exact hCore ⟨u,(attemptPlacement n rounds extra i).injective
          ((attemptPlacement_core n rounds extra i u).trans ((attemptPlacement_core n rounds extra j u).symm.trans he))⟩
      exact attemptPlacement_disjoint_ancillas n rounds extra j i hi _ _ hAux hCore hv

theorem nativeArenaChartSupport_fresh {n rounds extra k : ℕ} {live : Fin k ↪ Fin (arenaWidth n rounds extra)}
    {used : Set (Fin rounds)} (h : nativeArenaChartSupport live used) (i : Fin rounds) (hi : i ∉ used)
    (v : Fin (regularTagWidth n)) (hv : v ∉ Set.range (regularTagInputWire n)) :
    attemptPlacement n rounds extra i ((defect n).data v) ∉ Set.range live := by
  rw [h]
  have hAux : (defect n).data v ∉ Set.range (proverCore n) :=
    fun ⟨u,hu⟩ => hv ⟨u,(defect n).data.injective hu⟩
  rintro (⟨u,hu⟩ | ⟨j,hj,u,hu⟩)
  · exact hAux ⟨u,(attemptPlacement n rounds extra i).injective ((attemptPlacement_core n rounds extra i u).trans hu)⟩
  · by_cases huCore : u ∈ Set.range (regularTagInputWire n)
    · obtain ⟨q,rfl⟩ := huCore
      change attemptPlacement n rounds extra j (proverCore n q) = _ at hu
      exact hAux ⟨q,(attemptPlacement n rounds extra i).injective
        ((attemptPlacement_core n rounds extra i q).trans ((attemptPlacement_core n rounds extra j q).symm.trans hu))⟩
    · have hjAux : (defect n).data u ∉ Set.range (proverCore n) :=
        fun ⟨q,hq⟩ => huCore ⟨q,(defect n).data.injective hq⟩
      exact attemptPlacement_disjoint_ancillas n rounds extra j i (fun he => hi (he ▸ hj)) _ _ hjAux hAux hu

/-- Select the current chart in the literal arena while retaining
all earlier live coordinates. -/
noncomputable def nativeArenaChartExtension_attempt {n rounds extra k : ℕ} (core : Fin n ↪ Fin k)
    (live : Fin k ↪ Fin (arenaWidth n rounds extra)) (used : Set (Fin rounds))
    (hLive : nativeArenaChartSupport live used) (hCore : core.trans live = arenaCore n rounds extra)
    (i : Fin rounds) (hi : i ∉ used) :
    NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i)) :=
  nativeArenaChartExtension core live _
    (Function.Embedding.ext (fun j => (attemptPlacement_core n rounds extra i j).trans
      (congrArg (fun e : Fin n ↪ Fin (arenaWidth n rounds extra) => e j) hCore).symm))
    (nativeArenaChartSupport_fresh hLive i hi)

theorem NativeArenaChartExtension.support {n rounds extra k : ℕ} {core : Fin n ↪ Fin k}
    {live : Fin k ↪ Fin (arenaWidth n rounds extra)} {used : Set (Fin rounds)} (hLive : nativeArenaChartSupport live used)
    {i : Fin rounds} (E : NativeArenaChartExtension core live ((defect n).data.trans (attemptPlacement n rounds extra i))) :
    nativeArenaChartSupport E.ambient (insert i used) := by
  intro j
  rw [E.covers,hLive]
  constructor
  · rintro ((hc | ⟨u,hu,h⟩) | hi)
    · exact Or.inl hc
    · exact Or.inr ⟨u,Set.mem_insert_of_mem i hu,h⟩
    · exact Or.inr ⟨i,Set.mem_insert i used,hi⟩
  · rintro (hc | ⟨u,hu,h⟩)
    · exact Or.inl (Or.inl hc)
    · rcases Set.mem_insert_iff.mp hu with rfl | hu
      · exact Or.inr h
      · exact Or.inl (Or.inr ⟨u,hu,h⟩)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceRealWindowReplay


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- The real labelled preparation is the original measured first
response followed by the extraction isometry. Only the decoded label
of the original raw record has a nonzero branch. -/
theorem nativeCompleteSourceCall_real_mulVec {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first) (v : Qubits 9) (ψ : QState n) :
    (nativeCompleteSourceCall S κ L first next ⟨false,anchor,axes,reference,decode⟩).op (v,.inl r) *ᵥ ψ =
      if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ
          compiledCHSHFirstState S κ L (Question.frameWidth 9) first ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) ψ r)
      else 0 := by
  change ((nativeRealBranchOperator S κ L first next anchor axes decode v r).submatrix (retainedLayoutBasis n) id) *ᵥ ψ = _
  have hMatrix (K : Matrix (RetainedBasis n) (Qubits n) ℂ) :
      (K.submatrix (retainedLayoutBasis n) id) *ᵥ ψ = (K *ᵥ ψ) ∘ retainedLayoutBasis n := by
    funext x
    rfl
  rw [hMatrix,nativeRealBranchOperator]
  split
  · rw [retainedRecordOperator_mulVec]
    funext x
    simp only [Function.comp_apply,retainedLayoutState,LinearMap.coe_mk,AddHom.coe_mk,Equiv.symm_apply_apply]
  · rw [Matrix.zero_mulVec]
    rfl

private theorem cvqcPrivate3_nativeCompleteSourceCall_real_zero_of_reference {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (reference : Question 9)
    (decode : RSPFirstDecoder) (r : IdealTwirlCoins × SourceRecord S κ L first) (v : Qubits 9) :
    (nativeCompleteSourceCall S κ L first next ⟨false,anchor,axes,reference,decode⟩).op (v,.inr r) = 0 := by
  ext x y
  rfl

private theorem cvqcPrivate3_nativeOriginalBranchDyad {A B : Type*} [Fintype A] (K : Matrix B A ℂ) (ψ : A → ℂ) :
    K * Matrix.vecMulVec ψ (star ψ) * Kᴴ = Matrix.vecMulVec (K *ᵥ ψ) (star (K *ᵥ ψ)) := by
  rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]

/-- The whole real retained attempt on a fixed branch is precisely the
original encrypted first reply, the reserved empty-message second reply,
and the original decoded label. Extraction and reentry cancel on every
nonzero branch, including with arbitrary entangled incoming data. -/
theorem nativeSourceRealWindow_step {n : ℕ} (S : QFHEScheme) (κ L k : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : (i : ℕ) → List NativeSourcePublicRecord → SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    let firstRaw := first k
    let secondRaw := next k
    let choose := nativeWindowChoice reference decode anchor axes
    let q := preparationQuestion 9 (axes k history)
    nativeRetainedSecondTransform k secondRaw (anchor k)
      (nativeSourcePublicTransform S κ L first next choose k (Finsupp.single history (Matrix.vecMulVec ψ (star ψ)))) =
      ∑ r : SourceRecord S κ L firstRaw, ∑ a : Qubits secondRaw.outW.length,
        let f := compiledCHSHFirstState S κ L (Question.frameWidth 9) firstRaw (q.fixedCode (Question.frameWidth 9)) ψ r
        let y := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k)) (response (some secondRaw) [] f a)
        let p := nativeSourceOriginalPacket S κ L firstRaw q r
        let v := preparationBits (oldSourceLabel S κ L firstRaw (axes k history) decode r)
        Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v)]) (Matrix.vecMulVec y (star y)) := by
  intro firstRaw secondRaw choose q
  change _ = ∑ r : SourceRecord S κ L firstRaw, ∑ a : Qubits secondRaw.outW.length,
    let f := compiledCHSHFirstState S κ L (Question.frameWidth 9) firstRaw (q.fixedCode (Question.frameWidth 9)) ψ r
    let y := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
      (project secondRaw.outW a (runLayered secondRaw.circ (loadX secondRaw.inW (padEnc []) f)))
    let p := nativeSourceOriginalPacket S κ L firstRaw q r
    let v := preparationBits (oldSourceLabel S κ L firstRaw (axes k history) decode r)
    Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v)]) (Matrix.vecMulVec y (star y))
  rw [nativeSourcePublicTransform_single,map_sum,Fintype.sum_prod_type]
  simp_rw [Fintype.sum_sum_type]
  have hZero (v : Qubits 9) (r : IdealTwirlCoins × SourceRecord S κ L firstRaw) :
      (nativeCompleteSourceCall S κ L firstRaw secondRaw (choose k history)).op (v, .inr r) = 0 :=
    cvqcPrivate3_nativeCompleteSourceCall_real_zero_of_reference S κ L firstRaw secondRaw (anchor k) (axes k history) reference decode r v
  simp only [firstRaw,secondRaw] at hZero
  simp only [hZero, Matrix.zero_mul,Finsupp.single_zero,map_zero,Finset.sum_const_zero,add_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  let v₀ := preparationBits (oldSourceLabel S κ L firstRaw (axes k history) decode r)
  let p := nativeSourceOriginalPacket S κ L firstRaw q r
  have hRecord (v : Qubits 9) : nativeSourcePublicRecord S κ L firstRaw (choose k history) (v, .inl r) = (p.1,p.2,v) := rfl
  simp only [firstRaw] at hRecord
  simp only [hRecord,cvqcPrivate3_nativeOriginalBranchDyad]
  have hVec (v : Qubits 9) :
      (nativeCompleteSourceCall S κ L firstRaw secondRaw (choose k history)).op (v, .inl r) *ᵥ ψ =
      if v = v₀ then retainedSignedDataChart (nativeSourceWidth n k) (sourceSignedDilation secondRaw (anchor k) *ᵥ
        compiledCHSHFirstState S κ L (Question.frameWidth 9) firstRaw (q.fixedCode (Question.frameWidth 9)) ψ r) else 0 :=
    nativeCompleteSourceCall_real_mulVec S κ L firstRaw secondRaw (anchor k) (axes k history) reference decode r v ψ
  simp only [firstRaw,secondRaw] at hVec
  simp only [hVec]
  rw [Finset.sum_eq_single v₀]
  · simp only [if_true]
    rw [nativeRetainedSecondTransform_single]
    apply Finset.sum_congr rfl
    intro a _
    let φ := compiledCHSHFirstState S κ L (Question.frameWidth 9) firstRaw (q.fixedCode (Question.frameWidth 9)) ψ r
    let γ := retainedSignedDataChart (nativeSourceWidth n k) (sourceSignedDilation secondRaw (anchor k) *ᵥ φ)
    let T := (nativeMarkedSecondLinear secondRaw (anchor k) [] a).toMatrix'
    let y := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
      (response (some secondRaw) [] φ (show Outcome (some secondRaw) from a))
    change Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v₀)]) (T * Matrix.vecMulVec γ (star γ) * Tᴴ) =
      Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v₀)]) (Matrix.vecMulVec y (star y))
    have hLocal : T *ᵥ γ = y := by
      unfold T γ y
      rw [LinearMap.toMatrix'_mulVec,nativeMarkedSecondLinear_real]
    exact congrArg (Finsupp.single (history ++ [(p.1,tup [p.2,List.ofFn a],v₀)]))
      ((cvqcPrivate3_nativeOriginalBranchDyad T γ).trans (congrArg (fun z => Matrix.vecMulVec z (star z)) hLocal))
  · intro v _ hv
    simp only [if_neg hv,Matrix.zero_vecMulVec,Finsupp.single_zero,map_zero]
  · simp

/-- On each test or surplus attempt, the literal two reply branches
give the density and the recorded verdict of the original interaction. -/
theorem nativeSourceRealWindow_unretained {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (history : List NativeSourcePublicRecord)
    (ψ : QState (nativeSourceWidth n k)) :
    nativeUnretainedPublicTransform k S κ L first next decode request (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
      ∑ r : NativeUnretainedAttemptRecord S κ L first next,
        let A := request history
        let firstState := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
          (A.first.fixedCode (Question.frameWidth 9)) ψ r.1
        let ψ' := response (some next) A.secondMessage firstState (show Outcome (some next) from r.2)
        Finsupp.single (history ++ [nativeUnretainedPublicRecord S κ L first next decode A r])
          (Matrix.vecMulVec ψ' (star ψ')) := by
  rw [nativeUnretainedPublicTransform_single]
  apply Finset.sum_congr rfl
  intro r _
  let A := request history
  let op := (nativeUnretainedAttempt S κ L first next A).op r
  let outcome := nativeUnretainedPublicRecord S κ L first next decode A r
  let φ := response (some next) A.secondMessage
    (compiledCHSHFirstState S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) ψ r.1)
    (show Outcome (some next) from r.2)
  change Finsupp.single (history ++ [outcome]) (op * Matrix.vecMulVec ψ (star ψ) * opᴴ) =
    Finsupp.single (history ++ [outcome]) (Matrix.vecMulVec φ (star φ))
  have hAction : op *ᵥ ψ = φ := nativeUnretainedAttempt_mulVec S κ L first next A r ψ
  exact congrArg (Finsupp.single (history ++ [outcome]))
    ((cvqcPrivate3_nativeOriginalBranchDyad op ψ).trans (congrArg (fun z => Matrix.vecMulVec z (star z)) hAction))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceArenaPrefixChart


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1150000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMarkedKeepLayout

/-- For replay of the entire recorded schedule, keep each elapsed
attempt's chart. The real suffix can later remove any blank charts. -/
structure NativeArenaPrefixChart (n rounds extra t : ℕ) where
  live : Fin (nativeSourceWidth n t) ↪ Fin (arenaWidth n rounds extra)
  core : (nativeSourceLiveCore n t).trans live = arenaCore n rounds extra
  support : nativeArenaChartSupport live {i : Fin rounds | i.val < t}

noncomputable def nativeArenaPrefixChart (n rounds extra : ℕ) : (t : ℕ) → t ≤ rounds → NativeArenaPrefixChart n rounds extra t
  | 0, _ => ⟨arenaCore n rounds extra, rfl, by
      intro j
      simp⟩
  | t+1, ht => by
      let prev := nativeArenaPrefixChart n rounds extra t (Nat.le_of_succ_le ht)
      let i : Fin rounds := ⟨t,ht⟩
      let E := nativeArenaChartExtension_attempt (nativeSourceLiveCore n t) prev.live _ prev.support prev.core i (Nat.lt_irrefl _)
      refine ⟨E.ambient, ?_, ?_⟩
      · change ((nativeSourceLiveCore n t).trans (regularTagInputWire (nativeSourceWidth n t))).trans E.ambient = _
        exact (congrArg (fun g => (nativeSourceLiveCore n t).trans g) E.carried).trans prev.core
      · have hUsed : insert i {j : Fin rounds | j.val < t} = {j : Fin rounds | j.val < t+1} := by
          ext j
          change (j = i ∨ j.val < t) ↔ j.val < t+1
          rw [Fin.ext_iff]
          change (j.val = t ∨ j.val < t) ↔ j.val < t+1
          omega
        exact hUsed ▸ E.support prev.support

theorem nativeArenaPrefixChart_extend (n rounds extra : ℕ) (i : Fin rounds) :
    let prev := nativeArenaPrefixChart n rounds extra i.val i.isLt.le
    let next := nativeArenaPrefixChart n rounds extra (i.val+1) i.isLt
    let E := nativeArenaChartExtension_attempt (nativeSourceLiveCore n i.val) prev.live _ prev.support prev.core i (Nat.lt_irrefl _)
    E.ambient = next.live := rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePathNormalization


set_option autoImplicit false
set_option maxRecDepth 4500
set_option maxHeartbeats 450000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity HNTest
open scoped Matrix BigOperators

private theorem cvqcPrivate5_response_scalar {n : ℕ} (step : Option (RoundStep n)) (msg : Str)
    (r : Outcome step) (c : ℂ) (ψ : QState n) :
    response step msg (c • ψ) r = c • response step msg ψ r := by
  cases step with
  | none => rfl
  | some s =>
    change project s.outW r (runLayered s.circ (loadX s.inW (padEnc msg) (c • ψ))) =
      c • project s.outW r (runLayered s.circ (loadX s.inW (padEnc msg) ψ))
    have hLoad : loadX s.inW (padEnc msg) (c • ψ) = c • loadX s.inW (padEnc msg) ψ := rfl
    rw [hLoad, Steane.runLayered_smul]
    funext x
    simp [project]

/-- Record the fair private seed amplitude when it is sampled, without
altering the original prover report or its normalization afterwards. -/
noncomputable def weightedPathState (P : Prover) (message : ℕ → Str) (weight : ℕ → ℂ) :
    (i k : ℕ) → Path P i k → QState P.n → QState P.n
  | _, 0, _, ψ => ψ
  | i, k+1, (a,tail), ψ =>
    weightedPathState P message weight (i+1) k tail (weight i • response P.steps[i]? (message i) ψ a)

private theorem cvqcPrivate5_pathState_scalar (P : Prover) (message : ℕ → Str) (i k : ℕ)
    (a : Path P i k) (c : ℂ) (ψ : QState P.n) :
    pathState P message i k a (c • ψ) = c • pathState P message i k a ψ := by
  induction k generalizing i ψ with
  | zero => rfl
  | succ k ih =>
    obtain ⟨r,tail⟩ := a
    simpa only [pathState,cvqcPrivate5_response_scalar] using
      ih (i+1) tail (response P.steps[i]? (message i) ψ r)

theorem weightedPathState_eq (P : Prover) (message : ℕ → Str) (weight : ℕ → ℂ) (i k : ℕ)
    (a : Path P i k) (ψ : QState P.n) :
    weightedPathState P message weight i k a ψ =
      (∏ j ∈ Finset.range k, weight (i+j)) • pathState P message i k a ψ := by
  induction k generalizing i ψ with
  | zero => simp [weightedPathState,pathState]
  | succ k ih =>
    obtain ⟨r,tail⟩ := a
    simp only [weightedPathState,pathState,ih,cvqcPrivate5_pathState_scalar,smul_smul]
    congr 1
    rw [Finset.prod_range_succ']
    simp only [Nat.add_zero]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    congr 1
    omega

/-- A first/second pair contributes the original key and encryption seed
factor once, with unit factor for the second response. -/
noncomputable def sourceCipherAmplitude (S : QFHEScheme) (κ L : ℕ) (j : ℕ) : ℂ :=
  if j % 2 = 0 then Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ *
    ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹) else 1

theorem sourceCipherAmplitude_two (S : QFHEScheme) (κ L i : ℕ) :
    sourceCipherAmplitude S κ L (2*i) * sourceCipherAmplitude S κ L (2*i+1) =
      (Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹) : ℂ) := by
  simp only [sourceCipherAmplitude, show 2*i % 2 = 0 by omega, show (2*i+1) % 2 = 1 by omega,
    if_true, Nat.one_ne_zero, if_false, mul_one]

theorem sourceCipherAmplitude_prod (S : QFHEScheme) (κ L i N : ℕ) :
    (∏ j ∈ Finset.range (2*N), sourceCipherAmplitude S κ L (2*i+j)) =
      (Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹) : ℂ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show 2*(N+1) = (2*N+1)+1 by omega,Finset.prod_range_succ,Finset.prod_range_succ,ih,pow_succ,mul_assoc]
    rw [show 2*i+2*N = 2*(i+N) by omega,show 2*i+(2*N+1) = 2*(i+N)+1 by omega,sourceCipherAmplitude_two]

/-- The chronological fair amplitudes give exactly the fixed-tape
cryptographic weight on the corresponding original path density. -/
theorem sourceCipherWeightedPath_density (S : QFHEScheme) (κ L i N : ℕ)
    (P : Prover) (msg : ℕ → Str) (a : Path P (2*i) (2*N)) (ψ : QState P.n) :
    let weighted := weightedPathState P msg (sourceCipherAmplitude S κ L) (2*i) (2*N) a ψ
    let original := pathState P msg (2*i) (2*N) a ψ
    Matrix.vecMulVec weighted (star weighted) =
      (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)^N •
        Matrix.vecMulVec original (star original) := by
  let c : ℝ := ((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹
  have hc : 0 ≤ c := by positivity
  intro weighted original
  have h : weighted = ((Real.sqrt c : ℂ)^N) • original := by
    dsimp only [weighted,original]
    rw [weightedPathState_eq,sourceCipherAmplitude_prod]
  rw [h]
  ext x y
  simp only [Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, Pi.star_apply, star_mul', map_pow,
    Complex.star_def, Complex.conj_ofReal, Complex.real_smul]
  have hCoeff : (Real.sqrt c : ℂ)^N * (Real.sqrt c : ℂ)^N = (c^N : ℝ) := by
    rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, Complex.ofReal_pow]
  change ((Real.sqrt c : ℂ)^N * original x) * ((Real.sqrt c : ℂ)^N * star (original y)) =
    (c^N : ℝ) * (original x * star (original y))
  rw [← hCoeff]
  ring

/-- Reindex the original source tape with its exact normalization so that
the cryptographic factor can be carried in the projected path density. -/
theorem sourceCipherWeightedTapeExpectation (S : QFHEScheme) (κ L bits N : ℕ)
    (f : (Fin N → RSPAttemptSetupCoins bits) → (Fin N → RSPAttemptCipherCoins S κ L) → ℝ) :
    let setupWidth := bits + (bits+120) + tagSampleBits bits + 2
    let weight := (((2 : ℝ)^S.genCoins κ L)⁻¹ *
      ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)^N
    rspFairAverage (fun tape => f (rspCoinTapeSections S κ L bits N tape).1
        (rspCoinTapeSections S κ L bits N tape).2) =
      ((2 : ℝ)^(N*setupWidth))⁻¹ *
        ∑ setup : Fin N → RSPAttemptSetupCoins bits, ∑ cipher : Fin N → RSPAttemptCipherCoins S κ L,
          weight * f setup cipher := by
  intro setupWidth weight
  rw [rspFairAverage_tapeSections]
  simp_rw [← Finset.mul_sum]
  rw [← mul_assoc]
  congr 1
  have hWidth : rspAttemptCoinWidth S κ L bits =
      setupWidth + S.genCoins κ L + S.encCoins κ (Question.frameWidth 9) := rfl
  rw [hWidth,Nat.mul_add,Nat.mul_add,pow_add,pow_add,mul_inv_rev,mul_inv_rev]
  simp only [weight,mul_pow,inv_pow, ← pow_mul]
  rw [Nat.mul_comm (S.genCoins κ L) N, Nat.mul_comm (S.encCoins κ (Question.frameWidth 9)) N]
  ring

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceWindowCut


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

section OrderedComposition

variable (V : ℕ → Type*) [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]

/-- An entire typed continuation is linear in the incoming source
operator, with the original chronological width change at every slot. -/
noncomputable def chronologicalLinear (start : ℕ) :
    ∀ k, (∀ i : Fin k, V (start+i.val) →ₗ[ℝ] V (start+i.val+1)) → V start →ₗ[ℝ] V (start+k)
  | 0, _ => LinearMap.id
  | k+1, K => (K (Fin.last k)).comp (chronologicalLinear start k (fun i => K i.castSucc))

theorem chronologicalLinear_apply (start k : ℕ) (K : ∀ i : Fin k, V (start+i.val) →ₗ[ℝ] V (start+i.val+1))
    (x : V start) :
    chronologicalLinear V start k K x = dependentChronologicalApply (fun i => V (start+i)) x k K := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dependentChronologicalApply_succ]
    change K (Fin.last k) (chronologicalLinear V start k (fun i => K i.castSucc) x) = _
    rw [ih]

/-- Cut a finite chronological composition at any chosen source slot. -/
theorem dependentChronologicalApply_cut (x : V 0) (pre post : ℕ)
    (K : ∀ i : Fin (pre+post), V i.val →ₗ[ℝ] V (i.val+1)) :
    dependentChronologicalApply V x (pre+post) K = chronologicalLinear V pre post
      (fun i => K ⟨pre+i.val,by omega⟩)
      (dependentChronologicalApply V x pre (fun i => K ⟨i.val,by omega⟩)) := by
  induction post with
  | zero => rfl
  | succ post ih =>
    change dependentChronologicalApply V x (pre+post+1) K = _
    rw [dependentChronologicalApply_succ]
    change K (Fin.last (pre+post)) (dependentChronologicalApply V x (pre+post) (fun i => K i.castSucc)) =
      K (Fin.last (pre+post)) (chronologicalLinear V pre post (fun i => K ⟨pre+i.val,by omega⟩)
        (dependentChronologicalApply V x pre (fun i => K ⟨i.val,by omega⟩)))
    exact congrArg (K (Fin.last (pre+post))) (ih (fun i => K i.castSucc))

private theorem cvqcPrivate6_dependentChronologicalApply_cast (x : V 0) {a b : ℕ} (h : a = b)
    (K : ∀ i : Fin b, V i.val →ₗ[ℝ] V (i.val+1)) :
    dependentChronologicalApply V x b K =
      (h ▸ (LinearMap.id : V a →ₗ[ℝ] V a) : V a →ₗ[ℝ] V b)
        (dependentChronologicalApply V x a (fun i => K (Fin.cast h i))) := by
  cases h
  rfl

/-- The selected map appears exactly once, between the preceding
state and the remaining linear chronological continuation. -/
theorem dependentChronologicalApply_selected (x : V 0) {N : ℕ}
    (K : ∀ i : Fin N, V i.val →ₗ[ℝ] V (i.val+1)) (j : Fin N) :
    ∃ before : V j.val, ∃ after : V (j.val+1) →ₗ[ℝ] V N,
      ∀ op : V j.val →ₗ[ℝ] V (j.val+1),
        dependentChronologicalApply V x N (Function.update K j op) = after (op before) := by
  let pre := j.val
  let post := N-(pre+1)
  have hN : pre+1+post = N := by have h := j.isLt; omega
  let before : V pre := dependentChronologicalApply V x pre (fun i => K ⟨i.val,by have h := i.isLt; have h' := j.isLt; omega⟩)
  let after := chronologicalLinear V (pre+1) post (fun i => K ⟨pre+1+i.val,by omega⟩)
  let cast : V (pre+1+post) →ₗ[ℝ] V N := hN ▸ LinearMap.id
  refine ⟨before,cast.comp after,?_⟩
  intro op
  let changed := Function.update K j op
  let ops (i : Fin (pre+1+post)) : V i.val →ₗ[ℝ] V (i.val+1) := changed (Fin.cast hN i)
  let prefixOps (i : Fin (pre+1)) : V i.val →ₗ[ℝ] V (i.val+1) := ops ⟨i.val,by omega⟩
  let suffixOps (i : Fin post) : V (pre+1+i.val) →ₗ[ℝ] V (pre+1+i.val+1) := ops ⟨pre+1+i.val,by omega⟩
  have hPrior : dependentChronologicalApply V x pre (fun i => prefixOps i.castSucc) = before := by
    apply congrArg (dependentChronologicalApply V x pre)
    funext i
    have hi : (⟨i.val,by have h := i.isLt; have h' := j.isLt; omega⟩ : Fin N) ≠ j := by
      intro he
      exact (ne_of_lt i.isLt) (congrArg Fin.val he)
    exact Function.update_of_ne hi op K
  have hLast : prefixOps (Fin.last pre) = op := Function.update_self j op K
  have hPrefixEval : dependentChronologicalApply V x (pre+1) prefixOps = op before := by
    rw [dependentChronologicalApply_succ,hLast,hPrior]
  have hSuffixEq : chronologicalLinear V (pre+1) post suffixOps = after := by
    apply congrArg (chronologicalLinear V (pre+1) post)
    funext i
    have hi : (⟨pre+1+i.val,by omega⟩ : Fin N) ≠ j := by
      intro he
      have he := congrArg Fin.val he
      change pre+1+i.val = pre at he
      omega
    exact Function.update_of_ne hi op K
  change dependentChronologicalApply V x N changed = cast (after (op before))
  calc
    _ = cast (dependentChronologicalApply V x (pre+1+post) ops) := cvqcPrivate6_dependentChronologicalApply_cast V x hN changed
    _ = cast (chronologicalLinear V (pre+1) post suffixOps (dependentChronologicalApply V x (pre+1) prefixOps)) :=
      congrArg cast (dependentChronologicalApply_cut V x (pre+1) post ops)
    _ = _ := congrArg cast (congrArg₂ (fun (f : V (pre+1) →ₗ[ℝ] V (pre+1+post)) y => f y) hSuffixEq hPrefixEval)

end OrderedComposition

/-- The exact selected retained call is the only variable operation at
its cut of the original chronological source experiment. Its input
contains every preceding test, and its output still passes through its
original second response, all later tests and the native suffix. -/
theorem nativeSourceOriginalWindows_selected_cut
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (j : Fin windows.before.length) :
    ∃ input : NativeSourcePublicState P.n j.val,
      ∃ output : NativeSourcePublicState P.n (j.val+1) →ₗ[ℝ] NativeSourcePublicState P.n windows.before.length,
        ∀ op : NativeSourcePublicState P.n j.val →ₗ[ℝ] NativeSourcePublicState P.n (j.val+1),
          nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (Function.update retained j op) = output (op input) := by
  let V k := NativeSourcePublicState P.n k
  let N := windows.before.length
  let fixed k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let before (i : Fin N) := nativeAttemptWindow (fixed i.val) (windows.before.get i).1
  let after (i : Fin N) := nativeRetainedSecondTransform i.val (nativeOriginalRetainedStep P windows true i.val) (anchor i.val)
  let original (i : Fin N) := ((after i).comp (retained i)).comp (before i)
  let start : V 0 := Finsupp.single [] ρ
  let last := nativeAttemptWindow (fixed N) windows.after
  obtain ⟨x,tail,hCut⟩ := dependentChronologicalApply_selected V start original j
  refine ⟨before j x,last.comp (tail.comp (after j)),?_⟩
  intro op
  rw [nativeSourceOriginalWindows_apply]
  let K (i : Fin N) := ((after i).comp (Function.update retained j op i)).comp (before i)
  let chosen := ((after j).comp op).comp (before j)
  have hMore : K = Function.update original j chosen := by
    funext i
    by_cases h : i = j
    · subst i
      simp only [K,Function.update_self,chosen]
    · simp only [K,original,Function.update_of_ne h]
  change last (dependentChronologicalApply V start N K) = last (tail (after j (op (before j x))))
  exact congrArg last ((congrArg (dependentChronologicalApply V start N) hMore).trans (hCut chosen))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePolarizedTail


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- Reading a fixed reconstructed answer is insensitive to dephasing
the answer bank. The read may be deferred provided that subsequent
operations preserve this classical record. -/
theorem measureRetainedLabel_eq_recorded {n : ℕ} (axes : SourceAxisRequest)
    (ρ : RetainedDensity n) (v : Qubits 9) :
    measureRetainedLabel n axes ρ v =
      retainedAnswerBlock v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) := by
  have hSame : retainedReportDensity v (classicalReconstruction axes ρ) =
      retainedReportDensity v (nativeWordChannel (reconstructionCircuit (retainedLabelLayout n) axes) ρ) := by
    ext p q
    simp only [retainedReportDensity, Matrix.submatrix_apply, classicalReconstruction_apply]
    have he (x : Qubits (regularTagWidth n)) :
        Steane.replaceBits (retainedLabelLayout n).report x v ∘ (retainedLabelLayout n).report = v := by
      funext j
      exact Steane.replaceBits_inside _ _ _ j
    simp only [he, if_true]
  change retainedAnswerBlock v (classicalReconstruction axes ρ) = _
  unfold retainedAnswerBlock
  rw [hSame]

/-- The physical twirl choice is followed by the ordinary reconstruction
circuit, with exactly the original answer bank read. -/
def defectRecordedTail (n : ℕ) (axes : SourceAxisRequest) (i : Fin 19) (b : Bool)
    (coins : Qubits i.val) : Layered (regularTagWidth n) :=
  nativeTwirlOuterWord n i b coins ++ reconstructionCircuit (retainedLabelLayout n) axes

/-- The forced-family continuation is the fair average of its fixed
native coin words, preserving the particular reconstructed answer. -/
theorem defectOuterMap_recorded (n : ℕ) (axes : SourceAxisRequest) (i : Fin 19) (b : Bool)
    (ρ : RetainedDensity n) (v : Qubits 9) :
    defectOuterMap n axes i b ρ v = ((1 / 2 : ℝ)^i.val) •
      ∑ coins : Qubits i.val, retainedAnswerBlock v (nativeWordChannel (defectRecordedTail n axes i b coins) ρ) := by
  have h :
      defectOuterMap n axes i b ρ = ((1 / 2 : ℝ)^i.val) •
        ∑ coins : Qubits i.val, measureRetainedLabel n axes (nativeWordChannel (nativeTwirlOuterWord n i b coins) ρ) := by
    simp only [defectOuterMap,LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum]
  calc
    _ = (((1 / 2 : ℝ)^i.val) •
        ∑ coins : Qubits i.val, measureRetainedLabel n axes (nativeWordChannel (nativeTwirlOuterWord n i b coins) ρ)) v :=
      congrFun h v
    _ = _ := by
      simp only [Pi.smul_apply,Finset.sum_apply,measureRetainedLabel_eq_recorded,defectRecordedTail,
        nativeWordChannel_append,LinearMap.comp_apply]

open scoped ComplexOrder

private theorem cvqcPrivate7_nativeRecord_positive {n : ℕ} (L : Layered (regularTagWidth n)) (v : Qubits 9)
    (ρ : RetainedDensity n) (hρ : ρ.PosSemidef) :
    (retainedAnswerBlock v (nativeWordChannel L ρ)).PosSemidef :=
  retainedAnswerBlock_posSemidef v _ (hρ.mul_mul_conjTranspose_same _)

/-- Every local phase experiment induces a positive conditional density
on each literal retained label, for arbitrary positive incoming state. -/
theorem nativeSourceFilteredPolarizedFamily_pos {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (hρ : ρ.PosSemidef) (f : SourceDefectFamily) (z : Fin 4) (v : Qubits 9) :
    (nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select ρ f z v).PosSemidef := by
  have hForget (blocks : RetainedLabelBlocks n) (h : ∀ u, (blocks u).PosSemidef) :
      (forgetRetainedLabel n blocks).PosSemidef := by
    change ((∑ u, blocks u).submatrix (retainedLayoutBasis n) (retainedLayoutBasis n)).PosSemidef
    exact (Matrix.posSemidef_sum Finset.univ (fun u _ => h u)).submatrix _
  rcases f with ⟨⟨i,b⟩,j⟩
  cases i with
  | none =>
    cases b
    · exact nativeFilteredPolarizedPair_pos S κ L first next anchor axes decode _ j z ρ hρ v
    · simp only [nativeSourceFilteredPolarizedFamily, if_true]
      rw [measureRetainedLabel_eq_recorded]
      exact cvqcPrivate7_nativeRecord_positive _ _ _ (hForget _ (fun v' => nativeFilteredPolarizedPair_pos S κ L first next anchor axes decode _ j z ρ hρ v'))
  | some i =>
    simp only [nativeSourceFilteredPolarizedFamily]
    rw [defectOuterMap_recorded]
    apply Matrix.PosSemidef.smul _ (by positivity : (0 : ℝ) ≤ (1/2)^i.val)
    apply Matrix.posSemidef_sum
    intro bits _
    apply cvqcPrivate7_nativeRecord_positive
    unfold sourceAxisMean
    apply Matrix.PosSemidef.smul _ (by positivity : (0 : ℝ) ≤ (Fintype.card SourceAxisRequest : ℝ)⁻¹)
    exact Matrix.posSemidef_sum Finset.univ (fun W _ => hForget _
      (fun v' => nativeFilteredPolarizedPair_pos S κ L first next anchor (forcedSourceAxes i W) decode _ j z ρ hρ v'))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePhaseDyads


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The accepted local phase amplitude on one literal ciphertext and
raw reply. Both defect arms use this same record. -/
noncomputable def nativeSourcePhaseBranchKet {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (pair : Fin 3) (z : Fin 4) (r : SourceRecord S κ L first) (ψ : QState n) : RetainedBasis n → ℂ :=
  sourcePolarizedBranch
    (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
    (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z *ᵥ ψ

private theorem cvqcPrivate8_filteredPolarizedPair_dyads {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4) (ψ φ : QState n) (v : Qubits 9) :
    nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z (Matrix.vecMulVec ψ (star φ)) v =
      ∑ r ∈ records, if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        Matrix.vecMulVec (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ)
          (star (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r φ)) else 0 := by
  unfold nativeFilteredPolarizedPair nativeSourcePhaseBranchKet
  apply Finset.sum_congr rfl
  intro r _
  split
  · dsimp only
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec]
  · rfl

private theorem cvqcPrivate8_forgetFilteredPolarizedPair_dyads {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (records : Finset (SourceRecord S κ L first)) (pair : Fin 3) (z : Fin 4) (ψ φ : QState n) :
    forgetRetainedLabel n (nativeFilteredPolarizedPair S κ L first next anchor axes decode records pair z
      (Matrix.vecMulVec ψ (star φ))) =
      ∑ r ∈ records, Matrix.vecMulVec
        (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)
        (star (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r φ ∘ retainedLayoutBasis n)) := by
  ext x y
  simp only [forgetRetainedLabel,LinearMap.coe_mk,AddHom.coe_mk,Matrix.submatrix_apply,Matrix.sum_apply,
    cvqcPrivate8_filteredPolarizedPair_dyads,Matrix.vecMulVec_apply,Pi.star_apply,Function.comp_apply]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  have hIf (v : Qubits 9) :
      (if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        Matrix.vecMulVec (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ)
          (star (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r φ)) else 0)
        (retainedLayoutBasis n x) (retainedLayoutBasis n y) =
      if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
        nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ (retainedLayoutBasis n x) *
          star (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r φ (retainedLayoutBasis n y))
      else 0 := by split <;> rfl
  simp only [hIf,Finset.sum_ite_eq',Finset.mem_univ,if_true]

/-- The complete local phase term is a sum of exact native ket dyads
with the same literal record. Forced-axis and twirl choices have their
original normalized weights and the reconstructed answer is copied. -/
theorem nativeSourceFilteredPolarizedFamily_dyads {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (select : Question 9 → Finset (SourceRecord S κ L first)) (ψ φ : QState n)
    (f : SourceDefectFamily) (z : Fin 4) (v : Qubits 9) :
    let C := reconstructionCircuit (retainedLabelLayout n) axes
    let phase (W : SourceAxisRequest) (r : SourceRecord S κ L first) :=
      nativeSourcePhaseBranchKet S κ L first next anchor W decode f.2 z r
    let recorded (W : SourceAxisRequest) (tail : Layered (regularTagWidth n)) (r : SourceRecord S κ L first) :=
      Matrix.vecMulVec (retainedRecordedKet v (runLayered tail (phase W r ψ ∘ retainedLayoutBasis n)))
        (star (retainedRecordedKet v (runLayered tail (phase W r φ ∘ retainedLayoutBasis n))))
    nativeSourceFilteredPolarizedFamily S κ L first next anchor axes decode select (Matrix.vecMulVec ψ (star φ)) f z v =
      match f.1.1 with
      | none => if f.1.2 then ∑ r ∈ select (preparationQuestion 9 axes), recorded axes C r
        else ∑ r ∈ select (preparationQuestion 9 axes),
          if v = preparationBits (oldSourceLabel S κ L first axes decode r) then
            Matrix.vecMulVec (phase axes r ψ) (star (phase axes r φ)) else 0
      | some i => ((1 / 2 : ℝ)^i.val) • ∑ coins : Qubits i.val,
          (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ W : SourceAxisRequest, ∑ r ∈ select (forcedSourceQuestion i W),
            recorded (forcedSourceAxes i W) (defectRecordedTail n axes i f.1.2 coins) r := by
  intro C phase recorded
  have hRead (T : Layered (regularTagWidth n)) (u w : QState (regularTagWidth n)) :
      measureRetainedLabel n axes (nativeWordChannel T (Matrix.vecMulVec u (star w))) v =
        Matrix.vecMulVec (retainedRecordedKet v (runLayered (T++C) u))
          (star (retainedRecordedKet v (runLayered (T++C) w))) := by
    rw [measureRetainedLabel_eq_recorded,← LinearMap.comp_apply,← nativeWordChannel_append,
      nativeWordChannel_dyad,retainedAnswerBlock_vecMulVec]
  rcases f with ⟨⟨i,b⟩,pair⟩
  cases i with
  | none =>
    cases b
    · exact cvqcPrivate8_filteredPolarizedPair_dyads S κ L first next anchor axes decode _ pair z ψ φ v
    · simp only [nativeSourceFilteredPolarizedFamily,if_true,cvqcPrivate8_forgetFilteredPolarizedPair_dyads,map_sum,Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro r _
      rw [measureRetainedLabel_eq_recorded,nativeWordChannel_dyad,retainedAnswerBlock_vecMulVec]
  | some i =>
    simp only [nativeSourceFilteredPolarizedFamily,defectOuterMap,sourceAxisMean,cvqcPrivate8_forgetFilteredPolarizedPair_dyads,
      LinearMap.comp_apply,LinearMap.smul_apply,LinearMap.sum_apply,map_smul,map_sum,Pi.smul_apply,Finset.sum_apply,
      hRead,recorded,phase,defectRecordedTail,C]
    let T (W : SourceAxisRequest) (r : SourceRecord S κ L first) (coins : Qubits i.val) :=
      recorded (forcedSourceAxes i W) (defectRecordedTail n axes i b coins) r
    let a := (Fintype.card SourceAxisRequest : ℝ)⁻¹
    let t := (1 / 2 : ℝ)^i.val
    change a • (∑ W : SourceAxisRequest, ∑ r ∈ select (forcedSourceQuestion i W), t • ∑ coins : Qubits i.val, T W r coins) =
      t • (∑ coins : Qubits i.val, a • ∑ W : SourceAxisRequest, ∑ r ∈ select (forcedSourceQuestion i W), T W r coins)
    simp only [← Finset.smul_sum]
    rw [smul_comm a t]
    apply congrArg (fun σ : Matrix (RetainedBasis n) (RetainedBasis n) ℂ => t • (a • σ))
    calc
      _ = ∑ W : SourceAxisRequest, ∑ coins : Qubits i.val, ∑ r ∈ select (forcedSourceQuestion i W), T W r coins :=
        Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceRealWindowPaths


set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Matrix Classical

/-- Each refined path carries its actual unnormalized state and the
public records that select every subsequent operation. -/
abbrev NativeSourceKetHistory (n k : ℕ) :=
  (List NativeSourcePublicRecord × QState (nativeSourceWidth n k)) →₀ ℝ

/-- Sum the exact outer products of the recorded native paths. -/
noncomputable def nativeSourceKetDensity (n k : ℕ) : NativeSourceKetHistory n k →ₗ[ℝ] NativeSourcePublicState n k :=
  Finsupp.linearCombination ℝ fun r => Finsupp.single r.1 (Matrix.vecMulVec r.2 (star r.2))

/-- Replay both raw responses of a literal test or surplus attempt. -/
noncomputable def nativeUnretainedKetStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) : NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n k :=
  Finsupp.linearCombination ℝ fun p => ∑ r : NativeUnretainedAttemptRecord S κ L first next,
    let A := request p.1
    let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (A.first.fixedCode (Question.frameWidth 9)) p.2 r.1
    let ψ' := response (some next) A.secondMessage ψ (show Outcome (some next) from r.2)
    Finsupp.single (p.1 ++ [nativeUnretainedPublicRecord S κ L first next decode A r],ψ') 1

/-- On the real retained path the native extraction/reentry pair gives
the literal second response on the original prover coordinates. -/
noncomputable def nativeRetainedKetStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (axes : List NativeSourcePublicRecord → SourceAxisRequest)
    (decode : RSPFirstDecoder) : NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  Finsupp.linearCombination ℝ fun p => ∑ r : SourceRecord S κ L first, ∑ a : Qubits next.outW.length,
    let q := preparationQuestion 9 (axes p.1)
    let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) p.2 r
    let ψ' := Steane.onRegister (regularTagInputWire (nativeSourceWidth n k))
      (response (some next) [] ψ (show Outcome (some next) from a))
    let packet := nativeSourceOriginalPacket S κ L first q r
    let label := preparationBits (oldSourceLabel S κ L first (axes p.1) decode r)
    Finsupp.single (p.1 ++ [(packet.1,tup [packet.2,List.ofFn a],label)],ψ') 1

theorem nativeSourceKetDensity_unretained {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : List NativeSourcePublicRecord → RSPAttemptRequest) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n k (nativeUnretainedKetStep k S κ L first next decode request x) =
      nativeUnretainedPublicTransform k S κ L first next decode request (nativeSourceKetDensity n k x) := by
  unfold nativeUnretainedKetStep nativeSourceKetDensity
  rw [Finsupp.linearCombination_linearCombination]
  have hStep (p : List NativeSourcePublicRecord × QState (nativeSourceWidth n k)) :
      (Finsupp.linearCombination ℝ (fun r : List NativeSourcePublicRecord × QState (nativeSourceWidth n k) =>
        Finsupp.single r.1 (Matrix.vecMulVec r.2 (star r.2))))
        (∑ r : NativeUnretainedAttemptRecord S κ L first next,
          let A := request p.1
          let ψ := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
            (A.first.fixedCode (Question.frameWidth 9)) p.2 r.1
          let ψ' := response (some next) A.secondMessage ψ (show Outcome (some next) from r.2)
          Finsupp.single (p.1 ++ [nativeUnretainedPublicRecord S κ L first next decode A r],ψ') 1) =
        nativeUnretainedPublicTransform k S κ L first next decode request
          (Finsupp.single p.1 (Matrix.vecMulVec p.2 (star p.2))) := by
    rw [nativeSourceRealWindow_unretained]
    simp only [map_sum,Finsupp.linearCombination_single,one_smul]
  simp only [hStep,Finsupp.linearCombination_apply]
  simp only [Finsupp.sum,map_sum,map_smul]

theorem nativeSourceKetDensity_retained {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (anchor : ℕ → Fin 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (reference : Question 9) (decode : RSPFirstDecoder) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeRetainedKetStep k S κ L (first k) (next k) (axes k) decode x) =
      nativeRetainedSecondTransform k (next k) (anchor k)
        (nativeSourcePublicTransform S κ L first next (nativeWindowChoice reference decode anchor axes) k (nativeSourceKetDensity n k x)) := by
  let target := nativeSourceKetDensity n (k+1)
  let step := nativeRetainedKetStep k S κ L (first k) (next k) (axes k) decode
  let post := (nativeRetainedSecondTransform k (next k) (anchor k)).comp
    (nativeSourcePublicTransform S κ L first next (nativeWindowChoice reference decode anchor axes) k)
  change target (step x) = post (nativeSourceKetDensity n k x)
  unfold step nativeRetainedKetStep
  rw [show target = Finsupp.linearCombination ℝ (fun r => Finsupp.single r.1 (Matrix.vecMulVec r.2 (star r.2))) from rfl,
    Finsupp.linearCombination_linearCombination]
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add f g hf hg => simp only [map_add,hf,hg]
  | single p c =>
    simp only [nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    congr 1
    rw [LinearMap.comp_apply,nativeSourceRealWindow_step]
    simp only [map_sum,Finsupp.linearCombination_single,one_smul]

theorem nativeSourceKetDensity_window {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : ℕ → RoundStep (nativeSourceWidth n k)) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (window : List ℕ)
    (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n k (nativeAttemptWindow (fun i =>
      nativeUnretainedKetStep k S κ L (first i) (next i) decode (request i)) window x) =
      nativeAttemptWindow (fun i =>
        nativeUnretainedPublicTransform k S κ L (first i) (next i) decode (request i))
        window (nativeSourceKetDensity n k x) := by
  simp only [nativeAttemptWindow_apply]
  induction window generalizing x with
  | nil => rfl
  | cons i tail ih =>
    simp only [List.foldl_cons,ih,nativeSourceKetDensity_unretained]

/-- Replay the original finite source prefix, including every literal
test and surplus attempt before, between, and after the retained calls. -/
noncomputable def nativeSourceRealWindowPaths (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest) (ψ : QState P.n) :
    NativeSourceKetHistory P.n windows.before.length :=
  let fixed k i := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let first := nativeOriginalRetainedStep P windows false
  let next := nativeOriginalRetainedStep P windows true
  let start : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  nativeAttemptWindow (fixed windows.before.length) windows.after
    (dependentChronologicalApply (NativeSourceKetHistory P.n) start windows.before.length
      (fun i => (nativeRetainedKetStep i.val S κ L (first i.val) (next i.val) (axes i.val) decode).comp
        (nativeAttemptWindow (fixed i.val) (windows.before.get i).1)))

theorem dependentChronologicalApply_map {V W : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℝ (W i)]
    (F : ∀ i, V i →ₗ[ℝ] W i) (initial : V 0) (k : ℕ)
    (K : ∀ i : Fin k, V i.val →ₗ[ℝ] V (i.val+1))
    (L : ∀ i : Fin k, W i.val →ₗ[ℝ] W (i.val+1))
    (h : ∀ i x, F (i.val+1) (K i x) = L i (F i.val x)) :
    F k (dependentChronologicalApply V initial k K) =
      dependentChronologicalApply W (F 0 initial) k L := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [dependentChronologicalApply_succ,dependentChronologicalApply_succ]
    refine (h (Fin.last k) _).trans ?_
    exact congrArg (fun y => L (Fin.last k) y)
      (ih (fun i => K i.castSucc) (fun i => L i.castSucc) (fun i => h i.castSucc))

/-- The all-real source argument of the exact stopped expansion is the
density of the original native reply paths, with the real label and the
true public ciphertext recorded at their literal positions. -/
theorem nativeSourceRealWindowPaths_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → List NativeSourcePublicRecord → SourceAxisRequest)
    (ψ : QState P.n) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor axes
    nativeSourceKetDensity P.n windows.before.length
      (nativeSourceRealWindowPaths P S κ L windows decode request axes ψ) =
    nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
      (fun i => nativeSourcePublicTransform S κ L first next choose i.val) := by
  intro first next choose
  let B := windows.before.length
  let constantKet k i := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let constantDensity k i := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k i false)
    (nativeOriginalSourceStep P k i true) decode (request i)
  let K (i : Fin B) := (nativeRetainedKetStep i.val S κ L (first i.val) (next i.val) (axes i.val) decode).comp
    (nativeAttemptWindow (constantKet i.val) (windows.before.get i).1)
  let D (i : Fin B) := ((nativeRetainedSecondTransform i.val (next i.val) (anchor i.val)).comp
    (nativeSourcePublicTransform S κ L first next choose i.val)).comp
      (nativeAttemptWindow (constantDensity i.val) (windows.before.get i).1)
  let initial : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  have hInitial : nativeSourceKetDensity P.n 0 initial = Finsupp.single [] (Matrix.vecMulVec ψ (star ψ)) := by
    simp only [nativeSourceKetDensity,initial,Finsupp.linearCombination_single,one_smul]
  change nativeSourceKetDensity P.n B
      (nativeAttemptWindow (constantKet B) windows.after
        (dependentChronologicalApply (NativeSourceKetHistory P.n) initial B K)) =
    nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
      (fun i => nativeSourcePublicTransform S κ L first next choose i.val)
  have hWindow := nativeSourceKetDensity_window B S κ L
    (fun i => nativeOriginalSourceStep P B i false) (fun i => nativeOriginalSourceStep P B i true) decode request
    windows.after (dependentChronologicalApply (NativeSourceKetHistory P.n) initial B K)
  rw [hWindow]
  rw [nativeSourceOriginalWindows_apply P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request]
  change nativeAttemptWindow (constantDensity B) windows.after
      (nativeSourceKetDensity P.n B (dependentChronologicalApply (NativeSourceKetHistory P.n) initial B K)) =
    nativeAttemptWindow (constantDensity B) windows.after
      (dependentChronologicalApply (NativeSourcePublicState P.n)
        (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) B D)
  apply congrArg (nativeAttemptWindow (constantDensity B) windows.after)
  rw [← hInitial]
  apply dependentChronologicalApply_map (nativeSourceKetDensity P.n) initial B K D
  intro i x
  simp only [K,D,LinearMap.comp_apply]
  rw [nativeSourceKetDensity_retained i.val S κ L first next anchor axes reference decode]
  rw [nativeSourceKetDensity_window]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePolarizationRelease


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativePacket HNTest.NativeLabel
open scoped Classical

/-- The original live wires inside one local phase circuit. -/
def sourcePolarizationData (n : ℕ) : Fin n ↪ Fin (n+1+1) :=
  (afterControl n).trans (coreWire (n+1) 1)

/-- The scratch wire starts in zero, then stores the accepted marker. -/
def sourcePolarizationHistory (n : ℕ) : Fin (n+1+1) :=
  packetWire (n+1) 1 0

private theorem cvqcPrivate10_polarizationMarker_ne_history {n : ℕ} (marker : Fin n) :
    sourcePolarizationData n marker ≠ sourcePolarizationHistory n := by
  intro h
  have hm := marker.isLt
  have he := congrArg Fin.val h
  change marker.val + 1 = n+1+0 at he
  omega

private def cvqcPrivate10_oneMarker {n : ℕ} (marker : Fin n) : Fin 1 ↪ Fin n :=
  ⟨fun _ => marker,fun i j _ => Subsingleton.elim i j⟩

private theorem cvqcPrivate10_oneMarker_replace {n : ℕ} (marker : Fin n) (x : Qubits n) (b : Bool) :
    Steane.replaceBits (cvqcPrivate10_oneMarker marker) x (fun _ => b) = Function.update x marker b := by
  funext i
  by_cases h : i = marker
  · subst i
    exact (Steane.replaceBits_inside (cvqcPrivate10_oneMarker marker) x (fun _ => b) (0 : Fin 1)).trans
      (Function.update_self marker b x).symm
  · exact (Steane.replaceBits_outside _ _ _ _ (fun ⟨j,he⟩ => h he.symm)).trans
      (Function.update_of_ne h b x).symm

/-- Execute a phase experiment, place its selected marker into the
now-clean scratch history cell, and run the continuation on the live
coordinates with the original marker restored to zero. -/
def sourcePolarizationRecorded {n : ℕ} (a b tail : Layered n) (marker : Fin n)
    (left right : Bool) (z : Fin 4) : Layered (n+1+1) :=
  (nativeSourcePolarizationCircuit (a++sourceAlignAcceptedFlags (cvqcPrivate10_oneMarker marker) (fun _ => left))
      (b++sourceAlignAcceptedFlags (cvqcPrivate10_oneMarker marker) (fun _ => right)) z ++
    releaseMarkedOutcome (sourcePolarizationData n marker) (sourcePolarizationHistory n) (cvqcPrivate10_polarizationMarker_ne_history marker)) ++
  Steane.embedCircuit (sourcePolarizationData n) tail

private theorem cvqcPrivate10_run_releaseMarkedOutcome {m : ℕ} (marker history : Fin m) (h : marker ≠ history)
    (ψ : QState m) (x : Qubits m) :
    runLayered (releaseMarkedOutcome marker history h) ψ x =
      ψ (Function.update (Function.update x marker (xor (x marker) (x history))) history (x marker)) := by
  change ψ (Function.update
    (Function.update x marker (xor (x marker) (x history))) history
    (xor ((Function.update x marker (xor (x marker) (x history))) history)
      ((Function.update x marker (xor (x marker) (x history))) marker))) = _
  simp only [Function.update_self, Function.update_of_ne h.symm]
  rw [Bool.xor_comm (x marker), ← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

private theorem cvqcPrivate10_recorded_coordinates {n : ℕ} (x : Qubits (n+1+1))
    (h : x (sourcePolarizationControl n) = false) :
    x ∘ coreWire (n+1) 1 = controlCons false (x ∘ sourcePolarizationData n) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · exact h
  · rfl

private theorem cvqcPrivate10_recorded_update_core {n : ℕ} (marker : Fin n) (x : Qubits (n+1+1)) (b c : Bool) :
    Function.update (Function.update x (sourcePolarizationData n marker) b) (sourcePolarizationHistory n) c ∘
        sourcePolarizationData n =
      Function.update (x ∘ sourcePolarizationData n) marker b := by
  funext i
  have hh : sourcePolarizationData n i ≠ sourcePolarizationHistory n := cvqcPrivate10_polarizationMarker_ne_history i
  by_cases h : i = marker
  · subst i
    simp only [Function.comp_apply,Function.update_of_ne hh,Function.update_self]
  · simp only [Function.comp_apply,Function.update_of_ne hh,Function.update_of_ne ((sourcePolarizationData n).injective.ne h),
      Function.update_of_ne h]

private theorem cvqcPrivate10_recorded_update_control {n : ℕ} (marker : Fin n) (x : Qubits (n+1+1)) (b c : Bool) :
    Function.update (Function.update x (sourcePolarizationData n marker) b) (sourcePolarizationHistory n) c
        (sourcePolarizationControl n) = x (sourcePolarizationControl n) := by
  have hh : sourcePolarizationControl n ≠ sourcePolarizationHistory n := by
    intro h
    have he := congrArg Fin.val h
    change 0 = n+1+0 at he
    omega
  have hm : sourcePolarizationControl n ≠ sourcePolarizationData n marker := by
    intro h
    have he := congrArg Fin.val h
    change 0 = marker.val+1 at he
    omega
  simp only [Function.update_of_ne hh,Function.update_of_ne hm]

private theorem cvqcPrivate10_choiceFresh_at {n : ℕ} (φ : QState (n+1)) (x : Qubits (n+1+1)) :
    choiceFresh φ x = if x (sourcePolarizationHistory n) then 0 else φ (x ∘ coreWire (n+1) 1) := by
  have hOne : (x ∘ packetWire (n+1) 1 = fun _ => false) ↔ x (sourcePolarizationHistory n) = false := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext j
      have hj : j = (0 : Fin 1) := Subsingleton.elim _ _
      exact (congrArg (fun t => x (packetWire (n+1) 1 t)) hj).trans h
  simp only [choiceFresh,withPacket,hOne]
  cases x (sourcePolarizationHistory n) <;> simp

/-- The postselected recorded slice is the exact physical local phase
state passed to an arbitrary native continuation, on every live
coordinate. The returned amplitude includes the success factor. -/
theorem sourcePolarizationRecorded_run {n : ℕ} (a b tail : Layered n) (marker : Fin n)
    (left right : Bool) (z : Fin 4) (ψ : QState n)
    (x : Qubits (n+1+1)) (hc : x (sourcePolarizationControl n) = false)
    (hh : x (sourcePolarizationHistory n) = true) :
    runLayered (sourcePolarizationRecorded a b tail marker left right z)
      (choiceFresh (zeroControlInput ψ)) x =
      runLayered tail (fun y => if y marker then 0 else
        (2⁻¹ : ℂ)*(runLayered a ψ (Function.update y marker left)+
          zPhase z*runLayered b ψ (Function.update y marker right))) (x ∘ sourcePolarizationData n) := by
  obtain ⟨_,φ,hRun,hEval⟩ := nativeSourcePolarization_alignedFlags a b (cvqcPrivate10_oneMarker marker) (fun _ => left) (fun _ => right) z ψ
  have hAppend {m : ℕ} (u v : Layered m) (χ : QState m) : runLayered (u++v) χ = runLayered v (runLayered u χ) := List.foldl_append ..
  unfold sourcePolarizationRecorded
  rw [hAppend,hAppend,hRun,Steane.runEmbedded_apply]
  congr 1
  funext y
  let q := Steane.replaceBits (sourcePolarizationData n) x y
  have hData : q ∘ sourcePolarizationData n = y := funext (Steane.replaceBits_inside _ _ _)
  have hMarker : q (sourcePolarizationData n marker) = y marker := congrFun hData marker
  have hControl : q (sourcePolarizationControl n) = false := by
    rw [show q (sourcePolarizationControl n) = x (sourcePolarizationControl n) from
      Steane.replaceBits_outside _ _ _ _ (by rintro ⟨i,hi⟩; have he := congrArg Fin.val hi; change i.val+1 = 0 at he; omega)]
    exact hc
  have hHistory : q (sourcePolarizationHistory n) = true :=
    (Steane.replaceBits_outside _ _ _ _ (fun ⟨i,hi⟩ => cvqcPrivate10_polarizationMarker_ne_history i hi)).trans hh
  change runLayered (releaseMarkedOutcome _ _ (cvqcPrivate10_polarizationMarker_ne_history marker)) (choiceFresh φ) q = _
  rw [cvqcPrivate10_run_releaseMarkedOutcome,hMarker,hHistory,cvqcPrivate10_choiceFresh_at,Function.update_self]
  cases hy : y marker
  · rw [if_neg Bool.false_ne_true,if_neg Bool.false_ne_true]
    let p := Function.update (Function.update q (sourcePolarizationData n marker) (xor false true))
      (sourcePolarizationHistory n) false
    have hpC : p (sourcePolarizationControl n) = false := (cvqcPrivate10_recorded_update_control _ _ _ _).trans hControl
    have hpD : p ∘ sourcePolarizationData n = Function.update y marker true := by
      rw [cvqcPrivate10_recorded_update_core,hData,Bool.false_xor]
    change φ (p ∘ coreWire (n+1) 1) = _
    rw [cvqcPrivate10_recorded_coordinates p hpC,hpD,hEval (Function.update y marker true) (fun _ => Function.update_self _ _ _),
      cvqcPrivate10_oneMarker_replace,cvqcPrivate10_oneMarker_replace,Function.update_idem,Function.update_idem]
  · simp only [if_true]

theorem sourcePolarizationRecorded_size {n : ℕ} (a b tail : Layered n) (marker : Fin n)
    (left right : Bool) (z : Fin 4) :
    numInstr (sourcePolarizationRecorded a b tail marker left right z) ≤
      75*(numInstr a+numInstr b+2)+9+numInstr tail := by
  obtain ⟨h,_,_,_⟩ := nativeSourcePolarization_alignedFlags a b (cvqcPrivate10_oneMarker marker) (fun _ => left) (fun _ => right) z (0 : QState n)
  have hApp {m : ℕ} (u v : Layered m) : numInstr (u++v) = numInstr u+numInstr v := by simp [numInstr]
  simp only [sourcePolarizationRecorded,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  have hRelease : numInstr (releaseMarkedOutcome (sourcePolarizationData n marker) (sourcePolarizationHistory n)
      (cvqcPrivate10_polarizationMarker_ne_history marker)) = 2 := rfl
  rw [hRelease]
  omega

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePolarizedDispatch


set_option autoImplicit false
set_option maxHeartbeats 1530000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch
open scoped Classical

/-- The original controlled source marker for one axes/decoded-answer
row, with the chosen phase and the same retained outcome on both arms. -/
def polarizedDefectWord (n : ℕ) (pair : Fin 3) (z : Fin 4) (row : DefectSetting) : Layered (regularTagWidth n+1+1) :=
  let flag : Fin 1 ↪ Fin (regularTagWidth n) := ⟨fun _ => retainedDefectWire n,fun i j _ => Subsingleton.elim i j⟩
  let C := defectCircuit (retainedDefectLayout n row.2) row.1
  nativeSourcePolarizationCircuit (C++sourceAlignAcceptedFlags flag (fun _ => (sourceDefectPair pair).1))
    (C++sourceAlignAcceptedFlags flag (fun _ => (sourceDefectPair pair).2)) z

/-- Execute the physical polarization coherently on the literal
classical decoded label record, which remains readable downstream. -/
def polarizedDefectDispatch {n m : ℕ} (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4) : Layered m :=
  NativeWordDispatch.circuit L settings (fun row => (polarizedDefectWord n pair z row).flatten)

theorem polarizedDefectDispatch_valid {n m : ℕ} (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4) :
    ∀ l ∈ polarizedDefectDispatch L settings pair z, LayerOk l := NativeWordDispatch.circuit_valid _ _ _

private theorem cvqcPrivate11_nativePolarizedDispatch_embed_flatten {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [Steane.embedCircuit,List.flatten_cons,List.map_append]

/-- Each actual stored question and decoded answer fiber acts as its
exact local phase circuit on the common quantum payload. -/
theorem polarizedDefectDispatch_apply {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup) (pair : Fin 3) (z : Fin 4)
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (L.branch a) x ∨ x (L.branch a).target = true)
    (ψ : QState m) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (chosen : Option DefectSetting) (hPresent : ∀ a, chosen = some a → a ∈ settings)
    (hMatch : ∀ a ∈ settings, patternMatches (L.branch a) x = decide (chosen = some a)) :
    runLayered (polarizedDefectDispatch L settings pair z) ψ x =
      match chosen with
      | none => ψ x
      | some a => runLayered (Steane.embedCircuit L.data (polarizedDefectWord n pair z a)) ψ x := by
  rw [polarizedDefectDispatch,NativeWordDispatch.circuit_apply L settings hDistinct _ dirtySpace hSpace ψ hψ x hx chosen hMatch]
  cases chosen with
  | none => rfl
  | some a =>
    simp only
    rw [if_pos (hPresent a rfl),runLayered_eq_runLayer_flatten,cvqcPrivate11_nativePolarizedDispatch_embed_flatten]

/-- The protected decoded-label selector has polynomial gate cost in
its fixed table and the original retained marking word. -/
theorem polarizedDefectDispatch_size {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4) (markerBound recordBound : ℕ)
    (hMarker : ∀ row ∈ settings, numInstr (defectCircuit (retainedDefectLayout n row.2) row.1) ≤ markerBound)
    (hRecord : ∀ row ∈ settings, (L.branch row).pattern.length ≤ recordBound) :
    numInstr (polarizedDefectDispatch L settings pair z) ≤
      settings.length*(75*(2*markerBound+2)+7)*(2*(2+35*(126*(recordBound+1)+92))+75) := by
  apply NativeWordDispatch.circuit_numInstr_le L settings _ _ recordBound _ hRecord
  intro row hRow
  let flag : Fin 1 ↪ Fin (regularTagWidth n) := ⟨fun _ => retainedDefectWire n,fun i j _ => Subsingleton.elim i j⟩
  let G := defectCircuit (retainedDefectLayout n row.2) row.1
  let left := (sourceDefectPair pair).1
  let right := (sourceDefectPair pair).2
  have h := (nativeSourcePolarization_alignedFlags G G flag (fun _ => left) (fun _ => right) z (0 : QState (regularTagWidth n))).1
  change numInstr (polarizedDefectWord n pair z row) ≤ _ at h
  have hLen : (polarizedDefectWord n pair z row).flatten.length = numInstr (polarizedDefectWord n pair z row) := by
    simp only [numInstr,List.length_flatten]
  rw [hLen]
  exact h.trans (by have hm := hMarker row hRow; change numInstr G ≤ markerBound at hm; omega)

private def cvqcPrivate11_embedLiteralLayout {n m : ℕ} (e : Fin n ↪ Fin m) (L : NativeLiteralMatch.Layout n) : NativeLiteralMatch.Layout m :=
  let map (p : Fin n × Bool) := (e p.1,p.2)
  let new := L.pattern.map map
  let f : Fin ((new++[(e L.target,true)]).length+1) ↪ Fin ((L.pattern++[(L.target,true)]).length+1) :=
    Fin.castLEEmb (by simp only [new,List.length_append,List.length_singleton,List.length_map,le_refl])
  let flags := (f.trans L.flags).trans e
  have hAppend : new++[(e L.target,true)] = (L.pattern++[(L.target,true)]).map map := by rw [List.map_append]; rfl
  { pattern := new
    target := e L.target
    zero := e L.zero
    borrow := e L.borrow
    flags := flags
    zero_ne_borrow := fun h => L.zero_ne_borrow (e.injective h)
    flags_ne_zero := fun j h => L.flags_ne_zero (f j) (e.injective h)
    flags_ne_borrow := fun j h => L.flags_ne_borrow (f j) (e.injective h)
    data_ne_zero := by
      intro p hp h
      rw [hAppend] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact L.data_ne_zero q hq (e.injective h)
    data_ne_borrow := by
      intro p hp h
      rw [hAppend] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact L.data_ne_borrow q hq (e.injective h)
    data_ne_flags := by
      intro p hp j h
      rw [hAppend] at hp
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact L.data_ne_flags q hq (f j) (e.injective h)
    pattern_ne_target := by
      intro p hp h
      obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
      exact L.pattern_ne_target q hq (e.injective h) }

private def cvqcPrivate11_appendDispatchData {n m : ℕ} (e : Fin n ↪ Fin m) : Fin (n+2) ↪ Fin (m+2) :=
  finSumFinEquiv.symm.toEmbedding.trans ⟨Sum.elim (fun i => NativePacket.coreWire m 2 (e i)) (NativePacket.packetWire m 2),by
    intro x y h
    cases x with
    | inl x =>
      cases y with
      | inl y => exact congrArg Sum.inl (e.injective ((NativePacket.coreWire m 2).injective h))
      | inr y =>
        have hv : (e x).val = m+y.val := congrArg Fin.val h
        have hlt := (e x).isLt
        omega
    | inr x =>
      cases y with
      | inl y =>
        have hv : m+x.val = (e y).val := congrArg Fin.val h
        have hlt := (e y).isLt
        omega
      | inr y => exact congrArg Sum.inr ((NativePacket.packetWire m 2).injective h)⟩

private theorem cvqcPrivate11_appendDispatchData_old_off {n m : ℕ} (e : Fin n ↪ Fin m) (p : Fin m)
    (hp : p ∉ Set.range e) : NativePacket.coreWire m 2 p ∉ Set.range (cvqcPrivate11_appendDispatchData e) := by
  rintro ⟨x,hx⟩
  unfold cvqcPrivate11_appendDispatchData at hx
  simp only [Function.Embedding.trans_apply,Equiv.toEmbedding_apply] at hx
  cases h : finSumFinEquiv.symm x with
  | inl i =>
    rw [h] at hx
    change NativePacket.coreWire m 2 (e i) = NativePacket.coreWire m 2 p at hx
    exact hp ⟨i,(NativePacket.coreWire m 2).injective hx⟩
  | inr j =>
    rw [h] at hx
    change NativePacket.packetWire m 2 j = NativePacket.coreWire m 2 p at hx
    have hv : m+j.val = p.val := congrArg Fin.val hx
    have hlt := p.isLt
    omega

private def cvqcPrivate11_phaseWireOrder (n : ℕ) : Fin (n+1+1) ≃ Fin (n+2) :=
  (finSumFinEquiv.symm : Fin (n+1+1) ≃ Fin (n+1) ⊕ Fin 1).trans
    ((Equiv.sumCongr (finRotate (n+1)).symm (Equiv.refl (Fin 1))).trans finSumFinEquiv)

private theorem cvqcPrivate11_phaseWireOrder_core (n : ℕ) (j : Fin (n+1)) :
    cvqcPrivate11_phaseWireOrder n (NativePacket.coreWire (n+1) 1 j) =
      NativePacket.coreWire (n+1) 1 ((finRotate (n+1)).symm j) := by
  simp only [cvqcPrivate11_phaseWireOrder,Equiv.trans_apply,NativePacket.coreWire,Fin.castAddEmb_apply,
    finSumFinEquiv_symm_apply_castAdd,Equiv.sumCongr_apply,Sum.map_inl,finSumFinEquiv_apply_left]

private theorem cvqcPrivate11_phaseWireOrder_history (n : ℕ) :
    cvqcPrivate11_phaseWireOrder n (NativePacket.packetWire (n+1) 1 0) = NativePacket.packetWire n 2 1 := by
  simp only [cvqcPrivate11_phaseWireOrder,Equiv.trans_apply,NativePacket.packetWire,Fin.natAddEmb_apply,
    finSumFinEquiv_symm_apply_natAdd,Equiv.sumCongr_apply,Sum.map_inr,Equiv.refl_apply,finSumFinEquiv_apply_right]
  rfl

private theorem cvqcPrivate11_appendDispatchData_core {n m : ℕ} (e : Fin n ↪ Fin m) (j : Fin n) :
    cvqcPrivate11_appendDispatchData e (NativePacket.coreWire n 2 j) = NativePacket.coreWire m 2 (e j) := by
  simp only [cvqcPrivate11_appendDispatchData,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,NativePacket.coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

private theorem cvqcPrivate11_appendDispatchData_packet {n m : ℕ} (e : Fin n ↪ Fin m) (j : Fin 2) :
    cvqcPrivate11_appendDispatchData e (NativePacket.packetWire n 2 j) = NativePacket.packetWire m 2 j := by
  simp only [cvqcPrivate11_appendDispatchData,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,NativePacket.packetWire,
    Fin.natAddEmb_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

/-- Extend an existing decoded-label dispatcher by two clean trailing
wires for its local phase control and auxiliary bit. All prior record
addresses and selector workspace retain their physical placement. -/
def extendPolarizedDefectLayout {n m : ℕ} (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m) :
    NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) (m+1+1) where
  data := (cvqcPrivate11_phaseWireOrder (regularTagWidth n)).toEmbedding.trans (cvqcPrivate11_appendDispatchData L.data)
  branch := fun s => cvqcPrivate11_embedLiteralLayout (NativePacket.coreWire m 2) (L.branch s)
  targetOff := fun s ⟨i,hi⟩ => cvqcPrivate11_appendDispatchData_old_off L.data _ (L.targetOff s) ⟨cvqcPrivate11_phaseWireOrder _ i,hi⟩
  zeroOff := fun s ⟨i,hi⟩ => cvqcPrivate11_appendDispatchData_old_off L.data _ (L.zeroOff s) ⟨cvqcPrivate11_phaseWireOrder _ i,hi⟩
  flagsOff := fun s j ⟨i,hi⟩ => cvqcPrivate11_appendDispatchData_old_off L.data _ (L.flagsOff s _) ⟨cvqcPrivate11_phaseWireOrder _ i,hi⟩
  patternOff := by
    intro s p hp
    change p ∈ (L.branch s).pattern.map (fun q => (NativePacket.coreWire m 2 q.1,q.2)) at hp
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    rintro ⟨i,hi⟩
    exact cvqcPrivate11_appendDispatchData_old_off L.data _ (L.patternOff s q hq) ⟨cvqcPrivate11_phaseWireOrder _ i,hi⟩

/-- Every original live data wire remains at the same physical
coordinate. The two appended wires hold the control and saved outcome. -/
theorem extendPolarizedDefectLayout_data {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m) (j : Fin (regularTagWidth n)) :
    (extendPolarizedDefectLayout L).data (NativePacket.coreWire (regularTagWidth n+1) 1 j.succ) =
      NativePacket.coreWire m 2 (L.data j) := by
  change cvqcPrivate11_appendDispatchData L.data (cvqcPrivate11_phaseWireOrder _ (NativePacket.coreWire _ 1 j.succ)) = _
  rw [cvqcPrivate11_phaseWireOrder_core]
  have hj : (finRotate (regularTagWidth n+1)).symm j.succ = Fin.castSucc j := by
    apply (finRotate (regularTagWidth n+1)).injective
    rw [Equiv.apply_symm_apply]
    exact (finRotate_of_lt j.isLt).symm
  rw [hj]
  exact cvqcPrivate11_appendDispatchData_core L.data j

theorem extendPolarizedDefectLayout_control {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m) :
    (extendPolarizedDefectLayout L).data (sourcePolarizationControl (regularTagWidth n)) =
      NativePacket.packetWire m 2 0 := by
  change cvqcPrivate11_appendDispatchData L.data (cvqcPrivate11_phaseWireOrder _ (NativePacket.coreWire _ 1 0)) = _
  rw [cvqcPrivate11_phaseWireOrder_core]
  have h : (finRotate (regularTagWidth n+1)).symm 0 = Fin.last _ := by
    rw [← finRotate_last,Equiv.symm_apply_apply]
  rw [h]
  exact cvqcPrivate11_appendDispatchData_packet L.data 0

theorem extendPolarizedDefectLayout_history {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m) :
    (extendPolarizedDefectLayout L).data (NativePacket.packetWire (regularTagWidth n+1) 1 0) =
      NativePacket.packetWire m 2 1 := by
  change cvqcPrivate11_appendDispatchData L.data (cvqcPrivate11_phaseWireOrder _ (NativePacket.packetWire _ 1 0)) = _
  rw [cvqcPrivate11_phaseWireOrder_history,cvqcPrivate11_appendDispatchData_packet]


/-- Every original spectator lies outside the data, control and outcome
register of the placed phase word. -/
theorem extendPolarizedDefectLayout_old_off {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m) (i : Fin m)
    (hi : i ∉ Set.range L.data) :
    NativePacket.coreWire m 2 i ∉ Set.range (extendPolarizedDefectLayout L).data := by
  rintro ⟨j,hj⟩
  exact cvqcPrivate11_appendDispatchData_old_off L.data i hi ⟨cvqcPrivate11_phaseWireOrder _ j,hj⟩


theorem extendPolarizedDefectLayout_pattern {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (s : DefectSetting) (x : Qubits (m+1+1)) :
    patternMatches ((extendPolarizedDefectLayout L).branch s) x =
      patternMatches (L.branch s) (x ∘ NativePacket.coreWire m 2) := by
  simp only [patternMatches,extendPolarizedDefectLayout,cvqcPrivate11_embedLiteralLayout,List.all_map,Function.comp_def]

/-- Extending the phase layout leaves the old selector's workspace and
case-control registers in exactly the same clean subspace. -/
theorem extendPolarizedDefectLayout_dirty {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (s : DefectSetting) (x : Qubits (m+1+1)) :
    (dirty ((extendPolarizedDefectLayout L).branch s) x ∨ x ((extendPolarizedDefectLayout L).branch s).target = true) ↔
      (dirty (L.branch s) (x ∘ NativePacket.coreWire m 2) ∨
        (x ∘ NativePacket.coreWire m 2) (L.branch s).target = true) := by
  let B := L.branch s
  let e := NativePacket.coreWire m 2
  let E := (cvqcPrivate11_embedLiteralLayout e B)
  let map (p : Fin m × Bool) := (e p.1,p.2)
  let old := ((B.pattern++[(B.target,true)]).length+1)
  let new := (((B.pattern.map map)++[(e B.target,true)]).length+1)
  have hLen : new = old := by simp only [new,old,List.length_append,List.length_map,List.length_singleton]
  let f : Fin new ↪ Fin old := Fin.castLEEmb (by omega)
  have hf : Function.Surjective f := by
    intro i
    refine ⟨Fin.cast hLen.symm i,?_⟩
    apply Fin.ext
    rfl
  change (dirty E x ∨ x E.target = true) ↔ (dirty B (x ∘ e) ∨ (x ∘ e) B.target = true)
  have hFlags : (∃ j : Fin new, x (E.flags j) = true) ↔ (∃ j : Fin old, (x ∘ e) (B.flags j) = true) := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨f i,hi⟩
    · rintro ⟨j,hj⟩
      obtain ⟨i,he⟩ := hf j
      exact ⟨i,by change (x ∘ e) (B.flags (f i)) = true; rw [he]; exact hj⟩
  change ((x (e B.zero) = true ∨ ∃ j : Fin new, x (E.flags j) = true) ∨ x (e B.target) = true) ↔
    (((x ∘ e) B.zero = true ∨ ∃ j : Fin old, (x ∘ e) (B.flags j) = true) ∨ (x ∘ e) B.target = true)
  rw [hFlags]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RSPMarkedClippedReplay


set_option autoImplicit false
set_option maxRecDepth 5000
set_option maxHeartbeats 700000

namespace QSampVerif.HNTest

open QAlgorithms QAlgorithms.Complexity NativeLabel HonestSourceEval

/-- The verifier's outer cap preserves exactly the ciphertext prefix used
by the source decoder, while the raw measured Kraus index stays intact. -/
theorem sourceFirstDecoder_take {S : QFHEScheme} (cap : ℕ) (sk code plaintext msg raw : Str)
    (hFit : (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap) :
    sourceFirstDecoder code S sk plaintext msg (raw.take cap) = sourceFirstDecoder code S sk plaintext msg raw := by
  unfold sourceFirstDecoder decodeFirstReply decodeFirstReport firstCiphertext
  rw [List.take_take, Nat.min_eq_left hFit]

theorem Trial.acceptsReport_second_take {n : ℕ} (t : Trial n) (cap : ℕ) (first second : Str)
    (hFit : t.second.answerBits ≤ cap) : t.acceptsReport first (second.take cap) = t.acceptsReport first second := by
  unfold Trial.acceptsReport
  rw [List.take_take, Nat.min_eq_left hFit]

def RSPMarkedAttemptRecord.clip {S : QFHEScheme} {κ L bits : ℕ} (row : RSPMarkedAttemptRecord S κ L bits) (cap : ℕ) :
    RSPMarkedAttemptRecord S κ L bits :=
  { row with raw := (row.raw.1.take cap, row.raw.2.take cap) }

/-- Clipping the public reports in their real verifier view preserves the
entire marked log when the cap covers the actual consumed answer fields. -/
theorem rspReplayMarkedAttempt_clip {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d cap : ℕ) (modes : List RSPComputationMode) (reference : Question 9)
    (code : Str) (log : RSPAttemptLog) (row : RSPMarkedAttemptRecord S κ L bits)
    (hFirst : let req := rspAttemptRequest C₀ d modes log row.coins
      let msg := rspMarkedFirstPacket req reference row.policy row.coins
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap)
    (hSecond : match rspAttemptRequest C₀ d modes log row.coins with
      | .test trial => trial.second.answerBits ≤ cap
      | .prepare _ => True) :
    rspReplayMarkedAttempt (sourceFirstDecoder code) C₀ d modes reference log (row.clip cap) =
      rspReplayMarkedAttempt (sourceFirstDecoder code) C₀ d modes reference log row := by
  let req := rspAttemptRequest C₀ d modes log row.coins
  change rspReplayMarkedAttempt (sourceFirstDecoder code) C₀ d modes reference log (row.clip cap) = _
  simp only [rspReplayMarkedAttempt, RSPMarkedAttemptRecord.clip]
  change rspRecordAttempt modes.length log req (match req with
    | .test _ => rspAttemptDecode (sourceFirstDecoder code) req row.coins (row.raw.1.take cap)
    | .prepare _ => rspMarkedFinalLabelCode row.policy
        (rspMarkedFirstLabel (sourceFirstDecoder code) req reference row.policy row.coins (row.raw.1.take cap)) row.reconstructed)
    (row.raw.2.take cap) = _
  cases hReq : req with
  | test trial =>
    have h₁ : rspAttemptDecode (sourceFirstDecoder code) (.test trial) row.coins (row.raw.1.take cap) =
        rspAttemptDecode (sourceFirstDecoder code) (.test trial) row.coins row.raw.1 := by
      have hBound := hFirst
      change (S.eval (packetEvaluationKey (rspMarkedFirstPacket req reference row.policy row.coins)) code
        (packetCiphertext (rspMarkedFirstPacket req reference row.policy row.coins))).outW.length ≤ cap at hBound
      rw [hReq] at hBound
      exact sourceFirstDecoder_take cap _ _ [] _ _ hBound
    have h₂ : trial.second.answerBits ≤ cap := by simpa only [req, hReq] using hSecond
    have hCase : rspAttemptRequest C₀ d modes log row.coins = .test trial := hReq
    simp only [hCase, h₁, rspRecordAttempt, Trial.acceptsReport_second_take trial cap _ _ h₂]
  | prepare axes =>
    have h₁ : rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference row.policy row.coins (row.raw.1.take cap) =
        rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference row.policy row.coins row.raw.1 := by
      have hBound := hFirst
      change (S.eval (packetEvaluationKey (rspMarkedFirstPacket req reference row.policy row.coins)) code
        (packetCiphertext (rspMarkedFirstPacket req reference row.policy row.coins))).outW.length ≤ cap at hBound
      rw [hReq] at hBound
      exact sourceFirstDecoder_take cap _ _ [] _ _ hBound
    have hCase : rspAttemptRequest C₀ d modes log row.coins = .prepare axes := hReq
    simp only [hCase, h₁, rspRecordAttempt]

/-- The original clipping convention preserves the chronological marked log
when the physical cap covers every consumed field at every attempt. -/
theorem rspReplayMarkedAttempts_clip {S : QFHEScheme} {κ L bits : ℕ}
    (C₀ d cap : ℕ) (modes : List RSPComputationMode) (reference : Question 9) (code : Str)
    (log : RSPAttemptLog) (rows : List (RSPMarkedAttemptRecord S κ L bits))
    (hFirst : ∀ row ∈ rows, ∀ prior : RSPAttemptLog,
      let req := rspAttemptRequest C₀ d modes prior row.coins
      let msg := rspMarkedFirstPacket req reference row.policy row.coins
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap)
    (hSecond : ∀ row ∈ rows, ∀ prior : RSPAttemptLog,
      match rspAttemptRequest C₀ d modes prior row.coins with
      | .test trial => trial.second.answerBits ≤ cap
      | .prepare _ => True) :
    rspReplayMarkedAttempts (sourceFirstDecoder code) C₀ d modes reference log (rows.map (fun row => row.clip cap)) =
      rspReplayMarkedAttempts (sourceFirstDecoder code) C₀ d modes reference log rows := by
  induction rows generalizing log with
  | nil => rfl
  | cons row rows ih =>
    simp only [List.map_cons, rspReplayMarkedAttempts, List.foldl_cons]
    rw [rspReplayMarkedAttempt_clip C₀ d cap modes reference code log row
      (hFirst row List.mem_cons_self log) (hSecond row List.mem_cons_self log)]
    exact ih _ (fun r hr log' => hFirst r (List.mem_cons_of_mem _ hr) log')
      (fun r hr log' => hSecond r (List.mem_cons_of_mem _ hr) log')

/-- The decoded label supplied to the physical G/B selector on a clipped
forced-family reply is exactly the label of its unmodified Kraus record. -/
theorem rspMarkedFirstLabel_clip_sourceRecord {S : QFHEScheme} {κ L bits n : ℕ}
    (first : RoundStep n) (axes : Fin 9 → Axis) (family : SourceDefectFamily) (reference : Question 9)
    (code : Str) (seed : RSPAttemptCoins S κ L bits) (raw : Qubits first.outW.length) (cap : ℕ)
    (hFit : let msg := rspMarkedFirstPacket (.prepare axes) reference (.paired family) seed
      (S.eval (packetEvaluationKey msg) code (packetCiphertext msg)).outW.length ≤ cap) :
    let measured := markedPreparationAxes (markedPreparationChoice (.paired family)) axes
    markedDefectLabels (rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference (.paired family) seed
      ((List.ofFn raw).take cap)) =
      preparationBits (oldSourceLabel S κ L first measured (sourceFirstDecoder code) (seed.keygen, seed.encrypt, raw)) := by
  have hSame : rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference (.paired family) seed
      ((List.ofFn raw).take cap) = rspMarkedFirstLabel (sourceFirstDecoder code) (.prepare axes) reference (.paired family) seed (List.ofFn raw) :=
    sourceFirstDecoder_take cap _ _ [] _ _ hFit
  rw [hSame]
  exact congrArg markedDefectLabels (rspMarkedFirstLabel_eq_sourceRecord first axes family reference (sourceFirstDecoder code) seed raw)

end QSampVerif.HNTest

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceAcceptedObservable


set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 660000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Matrix BigOperators Classical

/-- The reference marginal of an initialized live-core branch is the
exact original density, including its unnormalized amplitude scale. -/
theorem referenceMarginal_onRegister_vecMulVec {n m : ℕ} (e : Fin n ↪ Fin m) (ψ φ : QState n) :
    referenceMarginal e (Matrix.vecMulVec (Steane.onRegister e ψ) (star (Steane.onRegister e φ))) =
      Matrix.vecMulVec ψ (star φ) := by
  let q := wireSubsetBasisEquiv e
  let W := {j : Fin m // j ∉ Set.range e} → Bool
  let zero : W := fun _ => false
  have hOn (u : Qubits n) (s : W) (v : QState n) :
      Steane.onRegister e v (q.symm (u,s)) = if s = zero then v u else 0 := by
    have hu : q.symm (u,s) ∘ e = u := congrArg Prod.fst (q.apply_symm_apply (u,s))
    have hs : (fun j : {j : Fin m // j ∉ Set.range e} => q.symm (u,s) j.val) = s :=
      congrArg Prod.snd (q.apply_symm_apply (u,s))
    have he : Steane.outsideZero e (q.symm (u,s)) ↔ s = zero := by
      constructor
      · intro h
        funext j
        exact (congrFun hs j).symm.trans (h j.val j.property)
      · intro h j hj
        exact (congrFun hs ⟨j,hj⟩).trans (congrFun h ⟨j,hj⟩)
    simp only [Steane.onRegister,he,hu]
  ext u v
  change (∑ s : W, Steane.onRegister e ψ (q.symm (u,s)) * star (Steane.onRegister e φ (q.symm (v,s)))) =
    ψ u * star (φ v)
  simp only [hOn]
  rw [Finset.sum_eq_single zero]
  · simp only [if_true]
  · intro s _ hs
    simp only [if_neg hs,zero_mul]
  · simp

/-- Apply the actual adaptive effect independently in each observable
source-history sector. The extra retained workspace is traced out
against the ordered live prover wires. -/
noncomputable def nativeSourceHistoryObservable (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ) :
    NativeSourcePublicState n k →ₗ[ℝ] ℝ :=
  Finsupp.lsum ℝ fun history =>
    { toFun := fun ρ => (effect history * referenceMarginal (nativeSourceLiveCore n k) ρ).trace.re
      map_add' := by
        intro a b
        have h : referenceMarginal (nativeSourceLiveCore n k) (a+b) =
            referenceMarginal (nativeSourceLiveCore n k) a + referenceMarginal (nativeSourceLiveCore n k) b := by
          ext u v
          simp only [referenceMarginal,Matrix.of_apply,Matrix.add_apply,Finset.sum_add_distrib]
        rw [h,Matrix.mul_add,Matrix.trace_add,Complex.add_re]
      map_smul' := by
        intro r a
        have h : referenceMarginal (nativeSourceLiveCore n k) (r • a) =
            r • referenceMarginal (nativeSourceLiveCore n k) a := by
          ext u v
          simp only [referenceMarginal,Matrix.of_apply,Matrix.smul_apply,Finset.smul_sum]
        rw [h,Matrix.mul_smul,Matrix.trace_smul]
        simp only [RingHom.id_apply,Complex.real_smul,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,
          zero_mul,sub_zero,smul_eq_mul] }

theorem nativeSourceHistoryObservable_branch (n k : ℕ)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (history : List NativeSourcePublicRecord) (ψ : QState n) :
    let u := Steane.onRegister (nativeSourceLiveCore n k) ψ
    nativeSourceHistoryObservable n k effect (Finsupp.single history (Matrix.vecMulVec u (star u))) =
      (effect history * Matrix.vecMulVec ψ (star ψ)).trace.re := by
  intro u
  rw [nativeSourceHistoryObservable,Finsupp.lsum_single]
  change (effect history * referenceMarginal (nativeSourceLiveCore n k) (Matrix.vecMulVec u (star u))).trace.re = _
  rw [referenceMarginal_onRegister_vecMulVec]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePolarizedReplay


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch
open scoped Classical Matrix

/-- The native signed marker leaves its success outcome in two fixed
postselection wires while the continuation reuses the retained chart. -/
def polarizedRetainedWord (n : ℕ) (pair : Fin 3) (z : Fin 4) (row : DefectSetting)
    (tail : Layered (regularTagWidth n)) : Layered (regularTagWidth n+1+1) :=
  let C := defectCircuit (retainedDefectLayout n row.2) row.1
  sourcePolarizationRecorded C C tail (retainedDefectWire n) (sourceDefectPair pair).1 (sourceDefectPair pair).2 z

/-- Dispatch from the actual recorded inner axes and decoded label. The
retained chart, phase control and saved outcome form the common payload. -/
def polarizedRetainedDispatch {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) : Layered m :=
  NativeWordDispatch.circuit L settings (fun row => (polarizedRetainedWord n pair z row tail).flatten)

theorem polarizedRetainedDispatch_valid {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) :
    ∀ l ∈ polarizedRetainedDispatch L settings pair z tail, LayerOk l := NativeWordDispatch.circuit_valid _ _ _

private theorem cvqcPrivate14_polarizedRetained_embed_flatten {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
  induction c with
  | nil => rfl
  | cons l ls ih => simp [Steane.embedCircuit,List.flatten_cons,List.map_append]

/-- The recorded local phase and its physical continuation agree on
each raw input fiber with the corresponding paired branch operator. -/
theorem polarizedRetainedWord_recorded {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (r : SourceRecord S κ L first) (input : QState n) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (x : Qubits (regularTagWidth n+1+1))
    (hc : x (sourcePolarizationControl (regularTagWidth n)) = false)
    (hh : x (sourcePolarizationHistory (regularTagWidth n)) = true) :
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r)
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    runLayered (polarizedRetainedWord n pair z row tail) (choiceFresh (zeroControlInput ψ)) x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n) (x ∘ sourcePolarizationData (regularTagWidth n)) := by
  intro row q ψ H
  unfold polarizedRetainedWord
  rw [sourcePolarizationRecorded_run _ _ _ _ _ _ _ _ x hc hh]
  congr 1
  funext y
  let v := retainedLayoutBasis n y
  let marker := retainedDefectWire n
  let C := defectCircuit (retainedDefectLayout n row.2) row.1
  let l := (sourceDefectPair pair).1
  let w := (sourceDefectPair pair).2
  have hA := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode l r input) v
  have hB := congrFun (nativeDefectSideOperator_physical S κ L first next anchor axes decode w r input) v
  change (if (retainedLayoutBasis n).symm v marker then 0
    else runLayered C ψ (Function.update ((retainedLayoutBasis n).symm v) marker l)) = _ at hA
  change (if (retainedLayoutBasis n).symm v marker then 0
    else runLayered C ψ (Function.update ((retainedLayoutBasis n).symm v) marker w)) = _ at hB
  simp only [v,Equiv.symm_apply_apply] at hA hB
  simp only [H,sourcePolarizedBranch,Matrix.smul_mulVec,Matrix.add_mulVec,Pi.smul_apply,Pi.add_apply,smul_eq_mul,
    Function.comp_apply]
  change (if y marker then 0 else (2⁻¹ : ℂ)*(runLayered C ψ (Function.update y marker l) +
    zPhase z * runLayered C ψ (Function.update y marker w))) =
    (2⁻¹ : ℂ)*((nativeDefectSideOperator S κ L first next anchor axes decode l r *ᵥ input) (retainedLayoutBasis n y)+
      zPhase z * (nativeDefectSideOperator S κ L first next anchor axes decode w r *ᵥ input) (retainedLayoutBasis n y))
  rw [← hA,← hB]
  cases y marker <;> simp

/-- Agreement holds simultaneously on all recorded original raw
histories, including arbitrary amplitudes on the untouched live wires. -/
theorem polarizedRetainedDispatch_recorded {n m : ℕ}
    (layout : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (hDistinct : settings.Nodup)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (input : QState n) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (dirtySpace : Qubits m → Prop)
    (hSpace : ∀ a ∈ settings, ∀ x, dirtySpace x ↔ dirty (layout.branch a) x ∨ x (layout.branch a).target = true)
    (initial : QState m) (hInit : ∀ x, dirtySpace x → initial x = 0) (x : Qubits m) (hx : ¬dirtySpace x)
    (hc : x (layout.data (sourcePolarizationControl (regularTagWidth n))) = false)
    (hh : x (layout.data (sourcePolarizationHistory (regularTagWidth n))) = true) :
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r)
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    row ∈ settings →
    (∀ a ∈ settings, patternMatches (layout.branch a) x = decide (row = a)) →
    (∀ y, initial (Steane.replaceBits layout.data x y) = choiceFresh (zeroControlInput ψ) y) →
    runLayered (polarizedRetainedDispatch layout settings pair z tail) initial x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n)
        ((x ∘ layout.data) ∘ sourcePolarizationData (regularTagWidth n)) := by
  intro row q ψ H hRow hMatch hInput
  have hm : ∀ a ∈ settings, patternMatches (layout.branch a) x = decide (some row = some a) := by
    intro a ha
    simpa only [Option.some.injEq] using hMatch a ha
  rw [polarizedRetainedDispatch,NativeWordDispatch.circuit_apply layout settings hDistinct _ dirtySpace hSpace initial hInit x hx
    (some row) hm]
  simp only [if_pos hRow]
  rw [← cvqcPrivate14_polarizedRetained_embed_flatten,← runLayered_eq_runLayer_flatten,Steane.runEmbedded_apply,funext hInput]
  exact polarizedRetainedWord_recorded S κ L first next anchor axes decode r input pair z tail (x ∘ layout.data) hc hh

/-- The dispatch table is over the fixed inner axes and nine-bit label.
Its runtime size depends polynomially on the chosen tail and record. -/
theorem polarizedRetainedDispatch_size {n m : ℕ}
    (L : NativeWordDispatch.Layout DefectSetting (regularTagWidth n+1+1) m)
    (settings : List DefectSetting) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (markerBound recordBound : ℕ)
    (hMarker : ∀ row ∈ settings, numInstr (defectCircuit (retainedDefectLayout n row.2) row.1) ≤ markerBound)
    (hRecord : ∀ row ∈ settings, (L.branch row).pattern.length ≤ recordBound) :
    numInstr (polarizedRetainedDispatch L settings pair z tail) ≤
      settings.length*(75*(2*markerBound+2)+9+numInstr tail)*(2*(2+35*(126*(recordBound+1)+92))+75) := by
  apply NativeWordDispatch.circuit_numInstr_le L settings _ _ recordBound _ hRecord
  intro row hRow
  let C := defectCircuit (retainedDefectLayout n row.2) row.1
  have h := sourcePolarizationRecorded_size C C tail (retainedDefectWire n) (sourceDefectPair pair).1 (sourceDefectPair pair).2 z
  change numInstr (polarizedRetainedWord n pair z row tail) ≤ _ at h
  rw [show (polarizedRetainedWord n pair z row tail).flatten.length = numInstr (polarizedRetainedWord n pair z row tail) from
    by simp only [numInstr,List.length_flatten]]
  exact h.trans (by have hm := hMarker row hRow; change numInstr C ≤ markerBound at hm; omega)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceGrowingCircuit


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The prover's complete live state at the selected source cut occupies
this fixed register inside the eventual source circuit. -/
def nativeSourceFuturePlacement (n k : ℕ) : (extra : ℕ) →
    Fin (nativeSourceWidth n k) ↪ Fin (nativeSourceWidth n (k+extra))
  | 0 => Function.Embedding.refl _
  | extra+1 => (nativeSourceFuturePlacement n k extra).trans (regularTagInputWire (nativeSourceWidth n (k+extra)))

theorem nativeSourceLiveCore_trans_future (n k extra : ℕ) :
    (nativeSourceLiveCore n k).trans (nativeSourceFuturePlacement n k extra) =
      nativeSourceLiveCore n (k+extra) := by
  induction extra with
  | zero => rfl
  | succ extra ih =>
    change ((nativeSourceLiveCore n k).trans (nativeSourceFuturePlacement n k extra)).trans
      (regularTagInputWire (nativeSourceWidth n (k+extra))) = _
    rw [ih]
    rfl

/-- Each native stage acts on the exact live coordinates and the single
next fresh extraction chart. Compile these growing stages into one
fixed-width circuit by assigning their actual retained coordinates. -/
def nativeSourceGrowingCircuit (n : ℕ) : (K : ℕ) →
    (∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1))) → Layered (nativeSourceWidth n K)
  | 0, _ => []
  | K+1, C =>
    let older : Layered (nativeSourceWidth n (K+1)) := Steane.embedCircuit (regularTagInputWire (nativeSourceWidth n K))
      (nativeSourceGrowingCircuit n K (fun j => C j.castSucc))
    let last : Layered (nativeSourceWidth n (K+1)) := C (Fin.last K)
    older ++ last

noncomputable def nativeSourceGrowingState (n : ℕ) (ψ : QState n) : (K : ℕ) →
    (∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1))) → QState (nativeSourceWidth n K)
  | 0, _ => ψ
  | K+1, C => runLayered (C (Fin.last K)) (Steane.onRegister (regularTagInputWire (nativeSourceWidth n K))
      (nativeSourceGrowingState n ψ K (fun j => C j.castSucc)))

/-- Every padded chart is zero exactly when introduced, so embedding
the batch leaves each earlier response on the same chronological state. -/
theorem nativeSourceGrowingCircuit_run (n K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1))) (ψ : QState n) :
    runLayered (nativeSourceGrowingCircuit n K C) (Steane.onRegister (nativeSourceLiveCore n K) ψ) =
      nativeSourceGrowingState n ψ K C := by
  induction K with
  | zero =>
    change Steane.onRegister (Function.Embedding.refl (Fin n)) ψ = ψ
    funext x
    unfold Steane.onRegister
    have h : Steane.outsideZero (Function.Embedding.refl (Fin n)) x := by
      intro j hj
      exact (hj ⟨j,rfl⟩).elim
    rw [if_pos h]
    rfl
  | succ K ih =>
    let e := regularTagInputWire (nativeSourceWidth n K)
    let a : Layered (nativeSourceWidth n (K+1)) := C (Fin.last K)
    let b : Layered (nativeSourceWidth n (K+1)) := Steane.embedCircuit e (nativeSourceGrowingCircuit n K (fun j => C j.castSucc))
    change runLayered (b ++ a)
      (Steane.onRegister ((nativeSourceLiveCore n K).trans e) ψ) = _
    rw [← Steane.onRegister_comp,show ∀ a b : Layered (nativeSourceWidth n (K+1)), ∀ u : QState (nativeSourceWidth n (K+1)),
      runLayered (a++b) u = runLayered b (runLayered a u) from fun _ _ _ => List.foldl_append ..]
    unfold b
    rw [Steane.run_onRegister,ih]
    rfl

theorem nativeSourceGrowingCircuit_valid (n K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)))
    (hC : ∀ i l, l ∈ C i → LayerOk l) :
    ∀ l ∈ nativeSourceGrowingCircuit n K C, LayerOk l := by
  induction K with
  | zero => simp [nativeSourceGrowingCircuit]
  | succ K ih =>
    intro l hl
    rw [nativeSourceGrowingCircuit] at hl
    rcases List.mem_append.mp hl with h | h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (ih _ (fun j => hC j.castSucc)) _ h
    · exact hC (Fin.last K) l h

/-- Growing the source chart spends exactly the sum of the stage gate
counts. Fresh wire allocation contributes no hidden gates. -/
theorem nativeSourceGrowingCircuit_size (n K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1))) :
    numInstr (nativeSourceGrowingCircuit n K C) = ∑ j : Fin K, numInstr (C j) := by
  induction K with
  | zero => simp [nativeSourceGrowingCircuit,numInstr]
  | succ K ih =>
    have hApp {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    rw [nativeSourceGrowingCircuit,hApp,NativeRoutedLookup.embedCircuit_numInstr,ih,Fin.sum_univ_castSucc]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedHistoryCurrent


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativeIndependentPrefixes NativeMeasurement
open scoped Matrix Classical

private theorem cvqcPrivate16_sourceEffectValue_embed_trace {k n : ℕ} (e : Fin k ↪ Fin n)
    (E : Matrix (Qubits k) (Qubits k) ℂ) (ψ : QState n) :
    sourceEffectValue (embedOp E e) ψ =
      (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [sourceEffectValue_embed]
  have h := congrArg Complex.re (referenceMarginal_quad_trace e E ψ)
  rw [Complex.re_sum] at h
  exact (Finset.sum_congr rfl fun _ _ => sourceEffectValue_quadratic _ _).trans h

/-- A current effect observes the full incoming chronological ensemble
through its actual ordered prover core. The earlier private records select
the effect without renormalizing any of their carried amplitudes. -/
theorem nativeSourceHistoryObservable_ketSum {n k : ℕ}
    (E : List NativeSourcePublicRecord → Matrix (Qubits n) (Qubits n) ℂ)
    (x : NativeSourceKetHistory n k) :
    nativeSourceHistoryObservable n k E (nativeSourceKetDensity n k x) =
      x.sum fun p w => w * sourceEffectValue (embedOp (E p.1) (nativeSourceLiveCore n k)) p.2 := by
  simp only [nativeSourceKetDensity,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul,smul_eq_mul]
  apply Finset.sum_congr rfl
  intro p _
  rw [cvqcPrivate16_sourceEffectValue_embed_trace,nativeSourceHistoryObservable,Finsupp.lsum_single]
  rfl

theorem nativeMarkedPlacedTestWinMass_eq_effect {k n : ℕ} (e : Fin k ↪ Fin n) (S : QFHEScheme)
    (κ L bits : ℕ) (first second : RoundStep k) (decode : RSPFirstDecoder) (v : QState n) :
    ((2 : ℝ)^bits)⁻¹ * ∑ coin : Qubits bits,
        nativeMarkedTestWinMass S κ L (placeSourceRound e first) (placeSourceRound e second) decode
          (sourceTrial (sampleSourceCoins bits coin)) v =
      sourceEffectValue (embedOp (sampledSourceWinEffect S κ L bits first second decode) e) v := by
  rw [← sampledSourceWinEffect_place, sampledSourceWinEffect_value]
  have hFit (coin : Qubits bits) : (sourceTrial (sampleSourceCoins bits coin)).first.jointSize ≤ 3 :=
    (cliffordTrial_withinFrame (sampleSourceCoins bits coin)).1
  simp only [sampledCliffordScore,nativeMarkedTestWinMass_eq_score _ _ _ _ _ _ _ (hFit _)]

/-- Conditional on any carried native history block, fresh test coins
compute the exact next test-win mass on the original two prover rounds. -/
theorem nativeSourceMarkedHistory_testWin (P : Prover) (S : QFHEScheme) (κ L bits k i : ℕ)
    (decode : RSPFirstDecoder) (x : NativeSourceKetHistory P.n k) :
    let first := markedOriginalStep P (2*i)
    let second := markedOriginalStep P (2*i+1)
    (x.sum fun p w => w * (((2 : ℝ)^bits)⁻¹ * ∑ coin : Qubits bits,
        nativeMarkedTestWinMass S κ L (nativeOriginalSourceStep P k i false) (nativeOriginalSourceStep P k i true)
          decode (sourceTrial (sampleSourceCoins bits coin)) p.2)) =
      nativeSourceHistoryObservable P.n k (fun _ => sampledSourceWinEffect S κ L bits first second decode)
        (nativeSourceKetDensity P.n k x) := by
  intro first second
  rw [nativeSourceHistoryObservable_ketSum]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun y => x p * y) (nativeMarkedPlacedTestWinMass_eq_effect (nativeSourceLiveCore P.n k) S κ L
    bits first second decode p.2)

private theorem cvqcPrivate16_nativeMarkedPlacedBadMass_eq_effect {k n : ℕ} (e : Fin k ↪ Fin n) (S : QFHEScheme)
    (κ L : ℕ) (first second : RoundStep k) (anchor : Fin 9) (axes : Fin 9 → Axis) (decode : RSPFirstDecoder)
    (selected : SourceRecord S κ L (placeSourceRound e first) → MarkedContinuationSetting)
    (message : SourceRecord S κ L (placeSourceRound e first) → Str) (v : QState n) :
    nativeMarkedBadMass S κ L (placeSourceRound e first) (placeSourceRound e second) anchor axes decode selected message v =
      sourceEffectValue (embedOp (physicalSourceBadEffect S κ L first second decode anchor axes) e) v := by
  rw [nativeMarkedBadMass_eq_effect,physicalSourceBadEffect_value,physicalSourceFailure_place,
    sourceEffectValue_embed]
  simp only [physicalSourceBadEffect_value]

/-- The observable bad outcome of an active marked call is exact for
arbitrary prior source history and arbitrary recorded continuation ports.
All raw first and second replies remain in the measured bad mass. -/
theorem nativeSourceMarkedHistory_badMass (P : Prover) (S : QFHEScheme) (κ L k i : ℕ)
    (decode : RSPFirstDecoder) (anchor : List NativeSourcePublicRecord → Fin 9)
    (axes : List NativeSourcePublicRecord → SourceAxisRequest)
    (selected : List NativeSourcePublicRecord → SourceRecord S κ L (nativeOriginalSourceStep P k i false) → MarkedContinuationSetting)
    (message : List NativeSourcePublicRecord → SourceRecord S κ L (nativeOriginalSourceStep P k i false) → Str)
    (x : NativeSourceKetHistory P.n k) :
    let first := markedOriginalStep P (2*i)
    let second := markedOriginalStep P (2*i+1)
    (x.sum fun p w => w * nativeMarkedBadMass S κ L (nativeOriginalSourceStep P k i false)
        (nativeOriginalSourceStep P k i true) (anchor p.1) (axes p.1) decode (selected p.1) (message p.1) p.2) =
      nativeSourceHistoryObservable P.n k (fun h => physicalSourceBadEffect S κ L first second decode (anchor h) (axes h))
        (nativeSourceKetDensity P.n k x) := by
  intro first second
  rw [nativeSourceHistoryObservable_ketSum]
  unfold Finsupp.sum
  apply Finset.sum_congr rfl
  intro p _
  exact congrArg (fun y => x p * y) (cvqcPrivate16_nativeMarkedPlacedBadMass_eq_effect (nativeSourceLiveCore P.n k) S κ L
    first second (anchor p.1) (axes p.1) decode (selected p.1) (message p.1) p.2)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceResolvedPhaseRecord


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeLiteralMatch
open scoped Classical Matrix

/-- Install a local phase comparison on the actual fixed-size source
formatter record. Its extra two wires store the postselection and
phase outcome without disturbing the immutable axes and raw labels. -/
def DefectRecordLayout.phaseCircuit {n m : ℕ} (D : DefectRecordLayout n m) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) : Layered (m+1+1) :=
  polarizedRetainedDispatch (extendPolarizedDefectLayout D.dispatchLayout) defectDispatchSettings pair z tail

theorem DefectRecordLayout.phaseCircuit_valid {n m : ℕ} (D : DefectRecordLayout n m) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) :
    ∀ l ∈ D.phaseCircuit pair z tail, LayerOk l := polarizedRetainedDispatch_valid _ _ _ _ _

/-- The real formatter routing chooses the unique row of the exact
phase instrument after a literal first response, for arbitrary
spectator amplitudes and unchanged original raw records. -/
theorem DefectRecordLayout.phaseCircuit_recorded {n m : ℕ} (D : DefectRecordLayout n m)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (input : QState n) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (initial : QState (m+1+1))
    (hInit : ∀ x, D.dirtySpace (x ∘ NativePacket.coreWire m 2) → initial x = 0)
    (x : Qubits (m+1+1)) (hx : ¬D.dirtySpace (x ∘ NativePacket.coreWire m 2)) :
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r)
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    let layout := extendPolarizedDefectLayout D.dispatchLayout
    x (NativePacket.coreWire m 2 (D.record (.inl 0))) = true →
    (∀ i : (Fin 9 × Fin 3) ⊕ Fin 9, x (NativePacket.coreWire m 2 (D.record (.inr i))) = defectRecordBit row (.inr i)) →
    x (layout.data (sourcePolarizationControl (regularTagWidth n))) = false →
    x (layout.data (sourcePolarizationHistory (regularTagWidth n))) = true →
    (∀ y, initial (Steane.replaceBits layout.data x y) = choiceFresh (zeroControlInput ψ) y) →
    runLayered (D.phaseCircuit pair z tail) initial x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n)
        ((x ∘ layout.data) ∘ sourcePolarizationData (regularTagWidth n)) := by
  intro row q ψ H layout hActive hDecoded hc hh hInput
  have hSpace (a : DefectSetting) (_ : a ∈ defectDispatchSettings) (y : Qubits (m+1+1)) :
      D.dirtySpace (y ∘ NativePacket.coreWire m 2) ↔ dirty (layout.branch a) y ∨ y (layout.branch a).target = true :=
    (D.dirtySpace_case a _).trans (extendPolarizedDefectLayout_dirty D.dispatchLayout a y).symm
  have hMatch (a : DefectSetting) (_ : a ∈ defectDispatchSettings) :
      patternMatches (layout.branch a) x = decide (row = a) := by
    rw [extendPolarizedDefectLayout_pattern]
    change patternMatches (D.caseLayout a) (x ∘ NativePacket.coreWire m 2) = _
    have h := D.matches_selected a row (x ∘ NativePacket.coreWire m 2) (fun _ => hDecoded)
    change _ = decide ((if x (NativePacket.coreWire m 2 (D.record (.inl 0))) then some row else none) = some a) at h
    simpa only [hActive,if_true,Option.some.injEq] using h
  exact polarizedRetainedDispatch_recorded layout defectDispatchSettings defectDispatchSettings_nodup S κ L first next anchor
    axes decode r input pair z tail (fun y => D.dirtySpace (y ∘ NativePacket.coreWire m 2)) hSpace initial hInit x hx hc hh
    (defectDispatchSettings_complete row) hMatch hInput

/-- The concrete table introduces only a fixed overhead for the nine
axes and label and the selected native continuation. -/
theorem DefectRecordLayout.phaseCircuit_size {n m : ℕ} (D : DefectRecordLayout n m) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) :
    numInstr (D.phaseCircuit pair z tail) ≤
      (5^9*2^9)*(75*(2*96066+2)+9+numInstr tail)*(2*(2+35*(126*38+92))+75) := by
  have h := polarizedRetainedDispatch_size (extendPolarizedDefectLayout D.dispatchLayout) defectDispatchSettings pair z tail
    96066 37 (fun row _ => retainedDefectCircuit_numInstr_le n row.1 row.2) (fun row _ => by
      change ((D.caseLayout row).pattern.map _).length ≤ 37
      rw [List.length_map, D.caseLayout_pattern_length])
  rw [defectDispatchSettings_length] at h
  exact h

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceGrowingCut


set_option autoImplicit false
set_option maxHeartbeats 2300000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- Compile the post-challenge stages at their fixed eventual wire
width, starting at the actual selected chart index. -/
def nativeSourceGrowingFrom (n k : ℕ) (preparation : Layered (nativeSourceWidth n k)) :
    (extra : ℕ) → (∀ j : Fin extra, Layered (nativeSourceWidth n (k+j.val+1))) → Layered (nativeSourceWidth n (k+extra))
  | 0, _ => preparation
  | extra+1, C =>
    let earlier : Layered (nativeSourceWidth n (k+(extra+1))) :=
      Steane.embedCircuit (regularTagInputWire (nativeSourceWidth n (k+extra)))
        (nativeSourceGrowingFrom n k preparation extra (fun j => C j.castSucc))
    let last : Layered (nativeSourceWidth n (k+(extra+1))) := C (Fin.last extra)
    earlier ++ last

private theorem cvqcPrivate18_embedSourceCircuit_append {n m : ℕ} (e : Fin n ↪ Fin m) (a b : Layered n) :
    Steane.embedCircuit e (a++b) = Steane.embedCircuit e a ++ Steane.embedCircuit e b :=
  List.map_append

private theorem cvqcPrivate18_embedSourceCircuit_trans {n m p : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin p)
    (c : Layered n) :
    Steane.embedCircuit f (Steane.embedCircuit e c) = Steane.embedCircuit (e.trans f) c := by
  have hi (i : Instr n) : Steane.embedInstr f (Steane.embedInstr e i) = Steane.embedInstr (e.trans f) i := by cases i <;> rfl
  induction c with
  | nil => rfl
  | cons l ls ih =>
    change (List.map (Steane.embedInstr f) (List.map (Steane.embedInstr e) l)) ::
      Steane.embedCircuit f (Steane.embedCircuit e ls) =
      List.map (Steane.embedInstr (e.trans f)) l :: Steane.embedCircuit (e.trans f) ls
    rw [ih,List.map_map]
    exact congrArg (fun h => List.map h l :: Steane.embedCircuit (e.trans f) ls) (funext hi)

/-- A single physical source word splits exactly into the preparation
and a suffix. No later circuit alters the placement of the preparation or
moves the opaque challenged packet to an earlier stage. -/
theorem nativeSourceGrowingFrom_cut (n k extra : ℕ)
    (preparation : Layered (nativeSourceWidth n k))
    (C : ∀ j : Fin extra, Layered (nativeSourceWidth n (k+j.val+1))) :
    nativeSourceGrowingFrom n k preparation extra C =
      Steane.embedCircuit (nativeSourceFuturePlacement n k extra) preparation ++ nativeSourceGrowingFrom n k [] extra C := by
  induction extra with
  | zero =>
    have h : Steane.embedCircuit (Function.Embedding.refl (Fin (nativeSourceWidth n k))) preparation = preparation := by
      have hi (a : Instr (nativeSourceWidth n k)) : Steane.embedInstr (Function.Embedding.refl _) a = a := by
        cases a <;> rfl
      induction preparation with
      | nil => rfl
      | cons l ls ih =>
        change List.map _ l :: Steane.embedCircuit (Function.Embedding.refl _) ls = l::ls
        have he : Steane.embedInstr (Function.Embedding.refl (Fin (nativeSourceWidth n k))) = id := funext hi
        rw [ih,he,List.map_id]
    simp only [nativeSourceGrowingFrom,nativeSourceFuturePlacement,h,List.append_nil]
  | succ extra ih =>
    simp only [nativeSourceGrowingFrom,nativeSourceFuturePlacement,ih,cvqcPrivate18_embedSourceCircuit_append,cvqcPrivate18_embedSourceCircuit_trans,List.append_assoc]

/-- On the fixed output register, running the physically placed partial
preparation matches the exact live state, with future chart
wires still untouched and in their initial zero state. -/
theorem nativeSourceGrowingCut_prepared (n k extra : ℕ)
    (C : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1))) (ψ : QState n) :
    runLayered (Steane.embedCircuit (nativeSourceFuturePlacement n k extra) (nativeSourceGrowingCircuit n k C))
      (Steane.onRegister (nativeSourceLiveCore n (k+extra)) ψ) =
    Steane.onRegister (nativeSourceFuturePlacement n k extra) (nativeSourceGrowingState n ψ k C) := by
  rw [← nativeSourceLiveCore_trans_future,← Steane.onRegister_comp,Steane.run_onRegister,nativeSourceGrowingCircuit_run]

/-- Place the original challenged response between the prepared and
remaining source words. Its address lists retain their order and
multiplicities, as required for repeated original prover inputs. -/
def nativeSourceGrowingChallenge (n k extra : ℕ)
    (preparation : Layered (nativeSourceWidth n k)) (first : RoundStep (nativeSourceWidth n k))
    (tail : Layered (nativeSourceWidth n (k+extra))) (answer : Fin (nativeSourceWidth n (k+extra))) :
    NativePacket.FixedPacketTest (nativeSourceWidth n (k+extra)) :=
  ⟨Steane.embedCircuit (nativeSourceFuturePlacement n k extra) preparation,
    placeSourceRound (nativeSourceFuturePlacement n k extra) first,tail,answer⟩

/-- On every actual encoded challenge string the fixed larger preparation
and the challenged first step return the expected live state,
independently of how the later stages will use the fresh workspace. -/
theorem nativeSourceGrowingChallenge_first (n k extra : ℕ)
    (C : ∀ i : Fin k, Layered (nativeSourceWidth n (i.val+1))) (first : RoundStep (nativeSourceWidth n k))
    (tail : Layered (nativeSourceWidth n (k+extra))) (answer : Fin (nativeSourceWidth n (k+extra))) (msg : Str)
    (ψ : QState n) :
    let T := nativeSourceGrowingChallenge n k extra (nativeSourceGrowingCircuit n k C) first tail answer
    runLayered T.first.circ (loadX T.first.inW msg
      (runLayered T.prepare (Steane.onRegister (nativeSourceLiveCore n (k+extra)) ψ))) =
    Steane.onRegister (nativeSourceFuturePlacement n k extra)
      (runLayered first.circ (loadX first.inW msg (nativeSourceGrowingState n ψ k C))) := by
  intro T
  let e := nativeSourceFuturePlacement n k extra
  change runLayered (Steane.embedCircuit e first.circ) (loadX (first.inW.map e) msg
    (runLayered (Steane.embedCircuit e (nativeSourceGrowingCircuit n k C))
      (Steane.onRegister (nativeSourceLiveCore n (k+extra)) ψ))) = _
  rw [nativeSourceGrowingCut_prepared,Steane.onRegister_loadX,Steane.run_onRegister]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePhaseExtraction


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeLiteralMatch
open scoped Classical Matrix

/-- Appending zero phase wires to the actual source arena creates the
correct zero-control input on every old live chart fiber. -/
theorem extendPolarizedDefectLayout_fiber {n m : ℕ}
    (D : NativeWordDispatch.Layout DefectSetting (regularTagWidth n) m)
    (ψ : QState m) (x : Qubits (m+1+1)) (t : Qubits (regularTagWidth n+1+1)) :
    let L := extendPolarizedDefectLayout D
    withPacket ψ (fun _ : Fin 2 => false) (Steane.replaceBits L.data x t) =
      choiceFresh (zeroControlInput (fun y => ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) y))) t := by
  intro L
  let r := regularTagWidth n
  let y := Steane.replaceBits L.data x t
  have hCore : (y ∘ coreWire m 2) = Steane.replaceBits D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r) := by
    funext j
    by_cases h : j ∈ Set.range D.data
    · obtain ⟨i,rfl⟩ := h
      change y (coreWire m 2 (D.data i)) =
        Steane.replaceBits D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r) (D.data i)
      unfold y
      rw [← extendPolarizedDefectLayout_data D i,Steane.replaceBits_inside,Steane.replaceBits_inside]
      rfl
    · exact (Steane.replaceBits_outside L.data x t (coreWire m 2 j) (extendPolarizedDefectLayout_old_off D j h)).trans
        (Steane.replaceBits_outside D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r) j h).symm
  have h0 : y (packetWire m 2 0) = t (sourcePolarizationControl r) := by
    unfold y
    rw [← extendPolarizedDefectLayout_control D,Steane.replaceBits_inside]
  have h1 : y (packetWire m 2 1) = t (sourcePolarizationHistory r) := by
    change y (packetWire m 2 1) = t (packetWire (r+1) 1 0)
    unfold y
    rw [← extendPolarizedDefectLayout_history D,Steane.replaceBits_inside]
  have hBoth : (y ∘ packetWire m 2 = (fun _ => false)) ↔
      t (sourcePolarizationControl r) = false ∧ t (sourcePolarizationHistory r) = false := by
    constructor
    · intro h
      exact ⟨h0.symm.trans (congrFun h 0),h1.symm.trans (congrFun h 1)⟩
    · rintro ⟨hc,hh⟩
      funext i
      fin_cases i
      · exact h0.trans hc
      · exact h1.trans hh
  have hFresh : (t ∘ packetWire (regularTagWidth n+1) 1 = (fun _ => false)) ↔ t (sourcePolarizationHistory r) = false := by
    constructor
    · intro h
      exact congrFun h 0
    · intro h
      funext i
      have hi : i = (0 : Fin 1) := Subsingleton.elim _ _
      subst i
      exact h
  change withPacket ψ (fun _ : Fin 2 => false) y = _
  have hTail : Fin.tail (t ∘ coreWire (regularTagWidth n+1) 1) = t ∘ sourcePolarizationData r := rfl
  have hControl : (t ∘ coreWire (regularTagWidth n+1) 1) 0 = t (sourcePolarizationControl r) := rfl
  simp only [choiceFresh,withPacket,hBoth,hCore,hFresh,zeroControlInput,hTail,hControl]
  change (if t (sourcePolarizationControl r) = false ∧ t (sourcePolarizationHistory r) = false then
      ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r)) else 0) =
    if t (sourcePolarizationHistory r) = false then
      (if t (sourcePolarizationControl r) = true then 0 else ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) (t ∘ sourcePolarizationData r))) else 0
  cases t (sourcePolarizationControl r) <;> cases t (sourcePolarizationHistory r) <;> simp

/-- Run extraction followed by the locally polarized marked family
on the recorded source layout. The two appended wires start clean and
survive as the later acceptance guard. -/
def DefectRecordLayout.extractPhaseCircuit {n m : ℕ} (D : DefectRecordLayout n m) (next : RoundStep n)
    (anchor : Fin 9) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) : Layered (m+1+1) :=
  Steane.embedCircuit (coreWire m 2) (Steane.embedCircuit D.data (nativeMarkedExtraction next anchor)) ++
    D.phaseCircuit pair z tail

/-- The native extraction contributes its own gate count. The remaining
cost is the fixed formatter table and its selected live continuation. -/
theorem DefectRecordLayout.extractPhaseCircuit_size {n m : ℕ} (D : DefectRecordLayout n m) (next : RoundStep n)
    (anchor : Fin 9) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) :
    numInstr (D.extractPhaseCircuit next anchor pair z tail) ≤ numInstr (nativeMarkedExtraction next anchor) +
      (5^9*2^9)*(75*(2*96066+2)+9+numInstr tail)*(2*(2+35*(126*38+92))+75) := by
  have hApp {d : ℕ} (a b : Layered d) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
  simp only [extractPhaseCircuit,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_left (D.phaseCircuit_size pair z tail) _

/-- The selected phase stage never populates another protected history
or leaves its initialized dispatch scratch dirty. Both statements hold
before selecting the two stored phase guard bits. -/
theorem DefectRecordLayout.extractPhaseCircuit_support {n m : ℕ} (D : DefectRecordLayout n m) (next : RoundStep n)
    (anchor : Fin 9) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (initial : QState m) (hInit : ∀ y, D.dirtySpace y → initial y = 0) (x : Qubits (m+1+1)) :
    (D.dirtySpace (x ∘ coreWire m 2) ∨ ∀ y, initial (Steane.replaceBits D.data (x ∘ coreWire m 2) y) = 0) →
    runLayered (D.extractPhaseCircuit next anchor pair z tail) (withPacket (n := m) (packet := 2) initial (fun _ => false)) x = 0 := by
  intro hZero
  let W := Steane.embedCircuit D.data (nativeMarkedExtraction next anchor)
  let ψ := runLayered W initial
  let ready := withPacket ψ (fun _ : Fin 2 => false)
  let layout := extendPolarizedDefectLayout D.dispatchLayout
  let dirty (a : Qubits (m+1+1)) := D.dirtySpace (a ∘ coreWire m 2)
  have hSpace (s : DefectSetting) (_ : s ∈ defectDispatchSettings) (a : Qubits (m+1+1)) :
      dirty a ↔ NativeLiteralMatch.dirty (layout.branch s) a ∨ a (layout.branch s).target = true :=
    (D.dirtySpace_case s _).trans (extendPolarizedDefectLayout_dirty D.dispatchLayout s a).symm
  have hReady (a : Qubits (m+1+1)) (ha : dirty a) : ready a = 0 := by
    have hScratch := markedExtraction_keeps_dispatchScratch D next anchor initial hInit _ ha
    simp only [ready,withPacket,show ψ (a ∘ coreWire m 2) = 0 from hScratch,ite_self]
  have hSupport : dirty x ∨ ∀ y, ready (Steane.replaceBits layout.data x y) = 0 := by
    rcases hZero with h | h
    · exact Or.inl h
    · right
      have hFiber (u : Qubits (regularTagWidth n)) : ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) u) = 0 := by
        have hReplace (v : Qubits (regularTagWidth n)) : Steane.replaceBits D.data
            (Steane.replaceBits D.data (x ∘ coreWire m 2) u) v = Steane.replaceBits D.data (x ∘ coreWire m 2) v := by
          funext j
          by_cases hj : j ∈ Set.range D.data
          · obtain ⟨i,rfl⟩ := hj
            simp only [Steane.replaceBits_inside]
          · simp only [Steane.replaceBits_outside _ _ _ _ hj]
        have hLocal : (fun v => initial (Steane.replaceBits D.data
            (Steane.replaceBits D.data (x ∘ coreWire m 2) u) v)) = (0 : QState (regularTagWidth n)) := funext fun v => by
          rw [hReplace,h]
          rfl
        change runLayered (Steane.embedCircuit D.data (nativeMarkedExtraction next anchor)) initial
          (Steane.replaceBits D.data (x ∘ coreWire m 2) u) = 0
        rw [Steane.runEmbedded_apply,hLocal]
        exact congrFun (Steane.runLayered_zero (nativeMarkedExtraction next anchor)) _
      intro y
      change withPacket (n := m) (packet := 2) ψ (fun _ => false) (Steane.replaceBits layout.data x y) = 0
      rw [extendPolarizedDefectLayout_fiber]
      change choiceFresh (zeroControlInput (fun u => ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) u))) y = 0
      rw [show (fun u => ψ (Steane.replaceBits D.data (x ∘ coreWire m 2) u)) = 0 from funext hFiber]
      simp [choiceFresh,withPacket,zeroControlInput]
  rw [extractPhaseCircuit,show ∀ U V : Layered (m+1+1), ∀ α : QState (m+1+1),
      runLayered (U++V) α = runLayered V (runLayered U α) from fun _ _ _ => List.foldl_append ..,withPacket_embed]
  exact NativeWordDispatch.circuit_support layout defectDispatchSettings
    (fun s => (polarizedRetainedWord n pair z s tail).flatten) dirty hSpace ready hReady x hSupport

/-- The combined physical extraction and phase instrument agrees on
each actual first reply with the normalized phase branch, while all
other original records keep their native coordinates. -/
theorem DefectRecordLayout.extractPhaseCircuit_recorded {n m : ℕ} (D : DefectRecordLayout n m)
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (r : SourceRecord S κ L first)
    (input : QState n) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n))
    (initial : QState m) (hInit : ∀ y, D.dirtySpace y → initial y = 0)
    (x : Qubits (m+1+1)) (hx : ¬D.dirtySpace (x ∘ coreWire m 2)) :
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let q := (preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)
    let α := compiledCHSHFirstState S κ L (Question.frameWidth 9) first q input r
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    x (coreWire m 2 (D.record (.inl 0))) = true →
    (∀ i : (Fin 9 × Fin 3) ⊕ Fin 9, x (coreWire m 2 (D.record (.inr i))) = defectRecordBit row (.inr i)) →
    x (packetWire m 2 0) = false →
    x (packetWire m 2 1) = true →
    (∀ y, initial (Steane.replaceBits D.data (x ∘ coreWire m 2) y) = Steane.onRegister (regularTagInputWire n) α y) →
    runLayered (D.extractPhaseCircuit next anchor pair z tail) (withPacket (n := m) (packet := 2) initial (fun _ => false)) x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n) ((x ∘ coreWire m 2) ∘ D.data) := by
  intro row q α H hActive hDecoded hc hh hFiber
  let w := Steane.embedCircuit D.data (nativeMarkedExtraction next anchor)
  let ζ := runLayered w initial
  let pre := withPacket ζ (fun _ : Fin 2 => false)
  let E := extendPolarizedDefectLayout D.dispatchLayout
  let ψ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ α)
  have hζ : ∀ y, D.dirtySpace y → ζ y = 0 :=
    markedExtraction_keeps_dispatchScratch D next anchor initial hInit
  have hPre (y : Qubits (m+1+1)) (hd : D.dirtySpace (y ∘ coreWire m 2)) : pre y = 0 := by
    unfold pre withPacket
    rw [hζ _ hd,ite_self]
  have ha : ∀ t, pre (Steane.replaceBits E.data x t) = choiceFresh (zeroControlInput ψ) t := by
    intro t
    change withPacket ζ (fun _ : Fin 2 => false) (Steane.replaceBits (extendPolarizedDefectLayout D.dispatchLayout).data x t) = _
    rw [extendPolarizedDefectLayout_fiber D.dispatchLayout ζ x t]
    have hs (y : Qubits (regularTagWidth n)) : ζ (Steane.replaceBits D.data (x ∘ coreWire m 2) y) = ψ y :=
      nativeMarkedExtraction_fiber next anchor D.data initial (x ∘ coreWire m 2) α hFiber y
    exact congrArg (fun z => choiceFresh (zeroControlInput z) t) (funext hs)
  have hC : x (E.data (sourcePolarizationControl (regularTagWidth n))) = false := by
    rw [extendPolarizedDefectLayout_control D.dispatchLayout,hc]
  have hH : x (E.data (sourcePolarizationHistory (regularTagWidth n))) = true := by
    change x (E.data (packetWire (regularTagWidth n+1) 1 0)) = true
    rw [extendPolarizedDefectLayout_history D.dispatchLayout,hh]
  have hRead : (x ∘ E.data) ∘ sourcePolarizationData (regularTagWidth n) = (x ∘ coreWire m 2) ∘ D.data := by
    funext i
    exact congrArg x (extendPolarizedDefectLayout_data D.dispatchLayout i)
  rw [extractPhaseCircuit,show ∀ a b : Layered (m+1+1), ∀ p : QState (m+1+1), runLayered (a++b) p = runLayered b (runLayered a p) from
    fun _ _ _ => List.foldl_append ..,withPacket_embed]
  change runLayered (D.phaseCircuit pair z tail) pre x = _
  rw [D.phaseCircuit_recorded S κ L first next anchor axes decode r input pair z tail pre hPre x hx hActive hDecoded hC hH ha]
  exact congrArg (runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n)) hRead

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFixedPhase


set_option autoImplicit false
set_option maxHeartbeats 2900000
set_option maxRecDepth 8700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open scoped Classical Matrix

private theorem cvqcPrivate20_runLayered_scale_at {n : ℕ} (C : Layered n) (c : ℂ) (ψ : QState n) (x : Qubits n) :
    runLayered C (c • ψ) x = c * runLayered C ψ x := by
  simpa only [nativeCircuitLinear_apply,Pi.smul_apply,smul_eq_mul] using
    congrFun ((nativeCircuitLinear C).map_smul c ψ) x

/-- With the nonchallenged key and encryption coins fixed, the physical
phase dispatcher acts directly on the literal prover response. The one
remaining scalar is exactly the fair coin amplitude in the matrix
experiment. -/
theorem DefectRecordLayout.extractPhaseCircuit_fixedSeed {n m : ℕ} {S : QFHEScheme} {κ L bits : ℕ}
    (D : DefectRecordLayout n m) (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ L bits)
    (raw : Qubits first.outW.length) (input : QState n) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (initial : QState m)
    (hInit : ∀ y, D.dirtySpace y → initial y = 0)
    (x : Qubits (m+1+1)) (hx : ¬D.dirtySpace (x ∘ coreWire m 2)) :
    let r : SourceRecord S κ L first := (coins.keygen,coins.encrypt,raw)
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ L first axes decode r))
    let packet := rspAttemptFirstPacket (.prepare axes) coins
    let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ L)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
    let H := sourcePolarizedBranch
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).1 r)
      (nativeDefectSideOperator S κ L first next anchor axes decode (sourceDefectPair pair).2 r) z
    x (coreWire m 2 (D.record (.inl 0))) = true →
    (∀ i : (Fin 9 × Fin 3) ⊕ Fin 9, x (coreWire m 2 (D.record (.inr i))) = defectRecordBit row (.inr i)) →
    x (packetWire m 2 0) = false → x (packetWire m 2 1) = true →
    (∀ y, initial (Steane.replaceBits D.data (x ∘ coreWire m 2) y) =
      Steane.onRegister (regularTagInputWire n) (response (some first) packet input raw) y) →
    c * runLayered (D.extractPhaseCircuit next anchor pair z tail)
      (withPacket (n := m) (packet := 2) initial (fun _ => false)) x =
      runLayered tail ((H *ᵥ input) ∘ retainedLayoutBasis n)
        ((x ∘ coreWire m 2) ∘ D.data) := by
  intro r row packet c H hActive hRow hControl hOutcome hInput
  let C := D.extractPhaseCircuit next anchor pair z tail
  let P := withPacket (n := m) (packet := 2) initial (fun _ => false)
  have hInit' (y : Qubits m) (hy : D.dirtySpace y) : (c • initial) y = 0 := by
    simp only [Pi.smul_apply,smul_eq_mul,hInit y hy,mul_zero]
  have hCompiled : compiledCHSHFirstState S κ L (Question.frameWidth 9) first
      ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) input r =
      c • response (some first) packet input raw := rfl
  have hInput' (y : Qubits (regularTagWidth n)) :
      (c • initial) (Steane.replaceBits D.data (x ∘ coreWire m 2) y) = Steane.onRegister (regularTagInputWire n)
        (compiledCHSHFirstState S κ L (Question.frameWidth 9) first
          ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) input r) y := by
    simp only [Pi.smul_apply,hInput,hCompiled,Steane.onRegister]
    split <;> simp only [smul_zero]
  have hPacket : withPacket (n := m) (packet := 2) (c • initial) (fun _ => false) = c • P := by
    funext y
    simp only [P,withPacket,Pi.smul_apply]
    split <;> simp only [smul_zero]
  change c * runLayered C P x = _
  rw [← cvqcPrivate20_runLayered_scale_at C c P x,← hPacket]
  exact D.extractPhaseCircuit_recorded S κ L first next anchor axes decode r input pair z tail
    (c • initial) hInit' x hx hActive hRow hControl hOutcome hInput'

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceGrowingTape


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 9000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Growing a live source chart preserves the original tape's ordered
addresses after the live region. A newly allocated chart never reuses
a previous secret key, raw reply or measured selection bit. -/
def sourceTapeChartPlacement {n m : ℕ} (e : Fin n ↪ Fin m) (tape : ℕ) : Fin (n+tape) ↪ Fin (m+tape) :=
  finSumFinEquiv.symm.toEmbedding.trans
    ((e.sumMap (Function.Embedding.refl (Fin tape))).trans finSumFinEquiv.toEmbedding)

theorem sourceTapeChartPlacement_data {n m tape : ℕ} (e : Fin n ↪ Fin m) (i : Fin n) :
    sourceTapeChartPlacement e tape (coreWire n tape i) = coreWire m tape (e i) := by
  simp only [sourceTapeChartPlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,coreWire,
    Fin.castAddEmb_apply,finSumFinEquiv_symm_apply_castAdd]
  rfl

theorem sourceTapeChartPlacement_history {n m tape : ℕ} (e : Fin n ↪ Fin m) (i : Fin tape) :
    sourceTapeChartPlacement e tape (packetWire n tape i) = packetWire m tape i := by
  simp only [sourceTapeChartPlacement,Function.Embedding.trans_apply,Equiv.toEmbedding_apply,packetWire,
    Fin.natAddEmb_apply,finSumFinEquiv_symm_apply_natAdd]
  rfl

theorem sourceTapeChartPlacement_comp {n m p : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin p) (tape : ℕ) :
    (sourceTapeChartPlacement e tape).trans (sourceTapeChartPlacement f tape) =
      sourceTapeChartPlacement (e.trans f) tape := by
  apply Function.Embedding.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change sourceTapeChartPlacement f tape (sourceTapeChartPlacement e tape (coreWire n tape j)) =
      sourceTapeChartPlacement (e.trans f) tape (coreWire n tape j)
    simp only [sourceTapeChartPlacement_data,Function.Embedding.trans_apply]
  · intro j
    change sourceTapeChartPlacement f tape (sourceTapeChartPlacement e tape (packetWire n tape j)) =
      sourceTapeChartPlacement (e.trans f) tape (packetWire n tape j)
    simp only [sourceTapeChartPlacement_history]

theorem sourceTapeChartPlacement_refl (n tape : ℕ) :
    sourceTapeChartPlacement (Function.Embedding.refl (Fin n)) tape = Function.Embedding.refl (Fin (n+tape)) := by
  apply Function.Embedding.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change sourceTapeChartPlacement (Function.Embedding.refl (Fin n)) tape (coreWire n tape j) = coreWire n tape j
    simp only [sourceTapeChartPlacement_data,Function.Embedding.refl_apply]
  · intro j
    change sourceTapeChartPlacement (Function.Embedding.refl (Fin n)) tape (packetWire n tape j) = packetWire n tape j
    exact sourceTapeChartPlacement_history _ _

/-- Chronological source calls may read and fill one private tape while
the quantum body gains a clean chart at each kept position. The
compiler realizes them in one physically fixed width. -/
def nativeSourceTapeCircuit (n tape : ℕ) : (K : ℕ) →
    (∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape)) → Layered (nativeSourceWidth n K+tape)
  | 0,_ => []
  | K+1,C =>
    let earlier : Layered (nativeSourceWidth n (K+1)+tape) :=
      Steane.embedCircuit (sourceTapeChartPlacement (regularTagInputWire (nativeSourceWidth n K)) tape)
        (nativeSourceTapeCircuit n tape K (fun j => C j.castSucc))
    let last : Layered (nativeSourceWidth n (K+1)+tape) := C (Fin.last K)
    earlier ++ last

noncomputable def nativeSourceTapeState (n tape : ℕ) (ψ : QState (n+tape)) : (K : ℕ) →
    (∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape)) → QState (nativeSourceWidth n K+tape)
  | 0,_ => ψ
  | K+1,C => runLayered (C (Fin.last K))
    (Steane.onRegister (sourceTapeChartPlacement (regularTagInputWire (nativeSourceWidth n K)) tape)
      (nativeSourceTapeState n tape ψ K (fun j => C j.castSucc)))

/-- The permanently stored classical histories and arbitrary input body
are acted on in their original order. Future source work cells start at
zero and are introduced only when their physical stage runs. -/
theorem nativeSourceTapeCircuit_run (n tape K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape)) (ψ : QState (n+tape)) :
    runLayered (nativeSourceTapeCircuit n tape K C)
      (Steane.onRegister (sourceTapeChartPlacement (nativeSourceLiveCore n K) tape) ψ) =
      nativeSourceTapeState n tape ψ K C := by
  induction K with
  | zero =>
    simp only [nativeSourceTapeCircuit,nativeSourceLiveCore,sourceTapeChartPlacement_refl,nativeSourceTapeState]
    change Steane.onRegister (Function.Embedding.refl (Fin (n+tape))) ψ = ψ
    funext x
    unfold Steane.onRegister
    have h : Steane.outsideZero (Function.Embedding.refl (Fin (n+tape))) x := by
      intro j hj
      exact (hj ⟨j,rfl⟩).elim
    rw [if_pos h]
    rfl
  | succ K ih =>
    let e := sourceTapeChartPlacement (regularTagInputWire (nativeSourceWidth n K)) tape
    let a : Layered (nativeSourceWidth n (K+1)+tape) := C (Fin.last K)
    let b : Layered (nativeSourceWidth n (K+1)+tape) := Steane.embedCircuit e (nativeSourceTapeCircuit n tape K (fun j => C j.castSucc))
    change runLayered (b++a)
      (Steane.onRegister (sourceTapeChartPlacement ((nativeSourceLiveCore n K).trans (regularTagInputWire (nativeSourceWidth n K))) tape) ψ) = _
    rw [← sourceTapeChartPlacement_comp,← Steane.onRegister_comp]
    have hAppend (χ : QState (nativeSourceWidth n (K+1)+tape)) : runLayered (b++a) χ = runLayered a (runLayered b χ) := List.foldl_append ..
    rw [hAppend]
    unfold b
    rw [Steane.run_onRegister,ih]
    rfl

/-- The tape-preserving placement introduces no gates beyond the
actual chronological programs. -/
theorem nativeSourceTapeCircuit_size (n tape K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape)) :
    numInstr (nativeSourceTapeCircuit n tape K C) = ∑ i : Fin K, numInstr (C i) := by
  induction K with
  | zero => simp [nativeSourceTapeCircuit,numInstr]
  | succ K ih =>
    have hApp {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
    rw [nativeSourceTapeCircuit,hApp,NativeRoutedLookup.embedCircuit_numInstr,ih,Fin.sum_univ_castSucc]

/-- Placing every stage on the common source tape preserves layer
validity, including the original prover gates. -/
theorem nativeSourceTapeCircuit_valid (n tape K : ℕ)
    (C : ∀ i : Fin K, Layered (nativeSourceWidth n (i.val+1)+tape))
    (hC : ∀ i l, l ∈ C i → LayerOk l) : ∀ l ∈ nativeSourceTapeCircuit n tape K C, LayerOk l := by
  induction K with
  | zero => simp [nativeSourceTapeCircuit]
  | succ K ih =>
    intro l hl
    rw [nativeSourceTapeCircuit] at hl
    rcases List.mem_append.mp hl with h | h
    · exact NativeRoutedLookup.embedCircuit_valid _ _ (ih _ (fun i => hC i.castSucc)) _ h
    · exact hC (Fin.last K) l h

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeRecordPlacement


set_option autoImplicit false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript NativePacket
open Turing BoundedStackExecution E261Clock NativeTapeTemplate
open scoped Classical
attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

/-- Growing the live chart extends only the quantum input. The ordered
record tape and every raw measurement remain in the same coordinates. -/
theorem sourceTapeChartPlacement_withPacket {n m tape : ℕ} (e : Fin n ↪ Fin m)
    (ψ : QState n) (a : Qubits tape) :
    Steane.onRegister (sourceTapeChartPlacement e tape) (withPacket ψ a) =
      withPacket (Steane.onRegister e ψ) a := by
  funext x
  let f := sourceTapeChartPlacement e tape
  have hCore : (x ∘ f) ∘ coreWire n tape = (x ∘ coreWire m tape) ∘ e :=
    funext fun j => congrArg x (sourceTapeChartPlacement_data e j)
  have hTape : (x ∘ f) ∘ packetWire n tape = x ∘ packetWire m tape :=
    funext fun j => congrArg x (sourceTapeChartPlacement_history e j)
  have hRange (j : Fin m) : coreWire m tape j ∈ Set.range f ↔ j ∈ Set.range e := by
    constructor
    · rintro ⟨i,hi⟩
      revert hi
      refine Fin.addCases ?_ ?_ i
      · intro k hk
        change f (coreWire n tape k) = coreWire m tape j at hk
        rw [show f (coreWire n tape k) = coreWire m tape (e k) from sourceTapeChartPlacement_data e k] at hk
        exact ⟨k,(coreWire m tape).injective hk⟩
      · intro k hk
        change f (packetWire n tape k) = coreWire m tape j at hk
        have hVal := congrArg Fin.val ((sourceTapeChartPlacement_history e k).symm.trans hk)
        change m+k.val = j.val at hVal
        omega
    · rintro ⟨i,rfl⟩
      exact ⟨coreWire n tape i,sourceTapeChartPlacement_data e i⟩
  have hBlank : Steane.outsideZero f x ↔ Steane.outsideZero e (x ∘ coreWire m tape) := by
    constructor
    · intro h j hj
      exact h _ (fun he => hj ((hRange j).mp he))
    · intro h j
      refine Fin.addCases ?_ ?_ j
      · intro i hi
        exact h i (fun he => hi ((hRange i).mpr he))
      · intro i hi
        exact (hi ⟨packetWire n tape i,sourceTapeChartPlacement_history e i⟩).elim
  change (if Steane.outsideZero f x then withPacket ψ a (x ∘ f) else 0) = _
  simp only [withPacket,Steane.onRegister,hBlank,hCore,hTape]
  split <;> split <;> rfl

/-- Allocate the local phase dispatcher on the newly grown quantum
chart. Its existing diagnosis bits and scratch addresses lie on the
ordered private tape. -/
def nativeSourceTapeDefectLayout (n tape : ℕ) (record : DefectRecordWire ↪ Fin tape)
    (scratch : Fin 42 ↪ Fin tape) (hDisjoint : ∀ i j, record i ≠ scratch j) :
    DefectRecordLayout n (regularTagWidth n+tape) where
  data := coreWire (regularTagWidth n) tape
  record := record.trans (packetWire (regularTagWidth n) tape)
  scratch := scratch.trans (packetWire (regularTagWidth n) tape)
  recordOff i := by
    rintro ⟨j,h⟩
    have hVal := congrArg Fin.val h
    change j.val = regularTagWidth n+(record i).val at hVal
    omega
  scratchOff i := by
    rintro ⟨j,h⟩
    have hVal := congrArg Fin.val h
    change j.val = regularTagWidth n+(scratch i).val at hVal
    omega
  recordScratch i j := fun h => hDisjoint i j ((packetWire (regularTagWidth n) tape).injective h)

/-- The active selector and the decoded thirty-six program bits provide
the actual input addresses for the polarized dispatcher. -/
def nativeSourceTapeDiagnosisPorts {tape : ℕ} (active : Fin tape) (payload : Fin 36 ↪ Fin tape)
    (hActive : ∀ i, active ≠ payload i) : DefectRecordWire ↪ Fin tape where
  toFun := Sum.elim (fun _ => active) (payload ∘ markedDefectPayloadIndex)
  inj' := by
    intro a b h
    cases a <;> cases b
    · exact congrArg Sum.inl (Subsingleton.elim _ _)
    · exact (hActive _ h).elim
    · exact (hActive _ h.symm).elim
    · exact congrArg Sum.inr (markedDefectPayloadIndex.injective (payload.injective h))

/-- The old live state stays untouched by diagnosis, and the actual
program outputs select the prescribed phase arm in its new chart. -/
noncomputable def nativeSourceTapeDiagnosisLayout {tape width cap t : ℕ} {f : Str → Str}
    (n : ℕ) (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (hFit : 36 ≤ cap) (active : Fin tape) (scratch : Fin 42 ↪ Fin tape)
    (hActive : active ∉ Set.range L.work) (hScratch : ∀ j, scratch j ∉ Set.range L.work)
    (hApart : ∀ j, active ≠ scratch j) : DefectRecordLayout n (regularTagWidth n+tape) :=
  let payload := markedProgramRecordPorts M L hFit
  let hPayload (i : Fin 36) : payload i ∈ Set.range L.work := ⟨_,rfl⟩
  let record := nativeSourceTapeDiagnosisPorts active payload (fun i he => hActive (he.symm ▸ hPayload i))
  nativeSourceTapeDefectLayout n tape record scratch (fun i j => by
    cases i with
    | inl _ => exact hApart j
    | inr i => exact fun he => hScratch j (he ▸ hPayload (markedDefectPayloadIndex i)))

/-- Decode the recorded original first response and then run the
selected physical phase on its enlarged live chart. -/
noncomputable def nativeSourceTapeDiagnosisCircuit {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (D : DefectRecordLayout n (regularTagWidth n+tape)) (next : RoundStep n) (anchor : Fin 9)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) : Layered (regularTagWidth n+tape+2) :=
  Steane.embedCircuit (coreWire (regularTagWidth n+tape) 2)
    (Steane.embedCircuit (packetWire (regularTagWidth n) tape) (programCircuit M cap t L w)) ++
    D.extractPhaseCircuit next anchor pair z tail

/-- The decoded tape record is fixed before applying the phase to an
arbitrary incoming prover ket. -/
theorem nativeSourceTapeDiagnosisPhase_fixedSeed {n tape width cap t : ℕ} {f : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ j, Fintype (M.tm.Γ j)]
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t))
    (w : Template width) (hFit : 36 ≤ cap) (active : Fin tape) (scratch : Fin 42 ↪ Fin tape)
    (hActive : active ∉ Set.range L.work) (hScratch : ∀ j, scratch j ∉ Set.range L.work)
    (hApart : ∀ j, active ≠ scratch j)
    {S : QFHEScheme} {κ level bits : ℕ} (first next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (decode : RSPFirstDecoder) (coins : RSPAttemptCoins S κ level bits)
    (raw : Qubits first.outW.length) (pair : Fin 3) (z : Fin 4)
    (tail : Layered (regularTagWidth n)) (a : Qubits tape)
    (hInit : ∀ j, a (L.work j) = false) (hReadActive : a active = true) (hBlank : ∀ j, a (scratch j) = false) :
    let payload := markedProgramRecordPorts M L hFit
    let D := nativeSourceTapeDiagnosisLayout n M L hFit active scratch hActive hScratch hApart
    let r : SourceRecord S κ level first := (coins.keygen,coins.encrypt,raw)
    let row : DefectSetting := (axes,preparationBits (oldSourceLabel S κ level first axes decode r))
    let packet := rspAttemptFirstPacket (.prepare axes) coins
    let c : ℂ := Real.sqrt (((2 : ℝ)^S.genCoins κ level)⁻¹ * ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹)
    let circuit := nativeSourceTapeDiagnosisCircuit M L w D next anchor pair z tail
    f (instantiate (a ∘ L.source) w) = markedDefectPayload row →
    M.time.eval w.length ≤ t → w.length+t*pushMax M.tm.m ≤ cap →
    ∃ b : Qubits tape, (∀ j, j ∉ Set.range L.work → b j = a j) ∧ b ∘ payload = markedDefectPayloadBits row ∧
      ∀ input : QState n,
      let ψ := Steane.onRegister (regularTagInputWire n) (response (some first) packet input raw)
      (∀ x : Qubits (regularTagWidth n+tape+1+1),
        ((x ∘ coreWire (regularTagWidth n+tape) 2) ∘ packetWire (regularTagWidth n) tape) ≠ b →
        runLayered circuit (withPacket (n := regularTagWidth n+tape) (packet := 2) (withPacket ψ a) (fun _ => false)) x = 0) ∧
      ∀ x : Qubits (regularTagWidth n+tape+1+1),
        ((x ∘ coreWire (regularTagWidth n+tape) 2) ∘ packetWire (regularTagWidth n) tape) = b →
        x (packetWire (regularTagWidth n+tape) 2 0) = false →
        x (packetWire (regularTagWidth n+tape) 2 1) = true →
        c * runLayered circuit (withPacket (n := regularTagWidth n+tape) (packet := 2) (withPacket ψ a) (fun _ => false)) x =
          runLayered tail (nativeSourcePhaseBranchKet S κ level first next anchor axes decode pair z r input ∘ retainedLayoutBasis n)
            ((x ∘ coreWire (regularTagWidth n+tape) 2) ∘ D.data) := by
  intro payload D r row packet c circuit hRead hTime hCap
  let prog := Steane.embedCircuit (packetWire (regularTagWidth n) tape) (programCircuit M cap t L w)
  let word := instantiate (a ∘ L.source) w
  obtain ⟨work,hWork⟩ := markedProgramRecord_basis_family M L hFit w word (markedDefectPayloadBits row)
    (List.length_map _) hTime hCap (hRead.trans (markedDefectPayload_eq_ofFn row))
  let b := Steane.replaceBits L.work a work
  obtain ⟨hProg,hDecoded,hKeep⟩ := hWork a hInit rfl
  refine ⟨b,hKeep,hDecoded,?_⟩
  intro input ψ
  let m := regularTagWidth n+tape
  have hProgRun : runLayered prog (withPacket ψ a) = withPacket ψ b :=
    withPacket_compute _ a b hProg ψ
  have hb (j : Fin 42) : b (scratch j) = false := (hKeep _ (hScratch j)).trans (hBlank j)
  have hClean (y : Qubits m) : y ∘ packetWire (regularTagWidth n) tape = b → ¬D.dirtySpace y := by
    intro hy
    have h (j : Fin 42) : y (D.scratch j) = false := (congrFun hy (scratch j)).trans (hb j)
    simp only [DefectRecordLayout.dirtySpace,h,Bool.false_eq_true,or_false,exists_false,not_false_eq_true]
  have hSpace (y : Qubits m) (hd : D.dirtySpace y) : withPacket ψ b y = 0 :=
    if_neg (fun hy => hClean y hy hd)
  have hCompose : runLayered circuit (withPacket (n := m) (packet := 2) (withPacket ψ a) (fun _ => false)) =
      runLayered (D.extractPhaseCircuit next anchor pair z tail)
        (withPacket (n := m) (packet := 2) (withPacket ψ b) (fun _ => false)) := by
    change runLayered (Steane.embedCircuit (coreWire m 2) prog ++ D.extractPhaseCircuit next anchor pair z tail) _ = _
    rw [show ∀ U W : Layered (m+1+1), ∀ σ : QState (m+1+1), runLayered (U++W) σ =
      runLayered W (runLayered U σ) from fun _ _ _ => List.foldl_append ..,withPacket_embed,hProgRun]
  have dataReplacement_preserves_tape (y : Qubits m) (q : Qubits (regularTagWidth n)) :
      Steane.replaceBits D.data y q ∘ packetWire (regularTagWidth n) tape = y ∘ packetWire (regularTagWidth n) tape := by
    funext j
    apply Steane.replaceBits_outside
    rintro ⟨k,hk⟩
    have he := congrArg Fin.val hk
    change k.val = regularTagWidth n+j.val at he
    omega
  constructor
  · intro x hx
    rw [hCompose]
    have hZero (q : Qubits (regularTagWidth n)) :
        withPacket ψ b (Steane.replaceBits D.data (x ∘ coreWire m 2) q) = 0 := by
      apply if_neg
      rw [dataReplacement_preserves_tape]
      exact hx
    exact D.extractPhaseCircuit_support next anchor pair z tail (withPacket ψ b) hSpace x (Or.inr hZero)
  · intro x hx hControl hOutcome
    let y := x ∘ coreWire m 2
    have hXActive : x (coreWire m 2 (D.record (.inl 0))) = true :=
      ((congrFun hx active).trans (hKeep _ hActive)).trans hReadActive
    have hXDecoded (i : (Fin 9 × Fin 3) ⊕ Fin 9) :
        x (coreWire m 2 (D.record (.inr i))) = defectRecordBit row (.inr i) := by
      change ((x ∘ coreWire m 2) ∘ packetWire (regularTagWidth n) tape) (payload (markedDefectPayloadIndex i)) = _
      rw [hx]
      exact (congrFun hDecoded (markedDefectPayloadIndex i)).trans
        (congrArg (fun j => defectRecordBit row (.inr j)) (markedDefectPayloadIndex.symm_apply_apply i))
    have hFiber (d : Qubits (regularTagWidth n)) : withPacket ψ b (Steane.replaceBits D.data y d) = ψ d := by
      simp only [withPacket,dataReplacement_preserves_tape,show y ∘ packetWire (regularTagWidth n) tape = b from hx,if_true]
      exact congrArg ψ (funext fun j => Steane.replaceBits_inside D.data y d j)
    rw [hCompose]
    exact D.extractPhaseCircuit_fixedSeed first next anchor axes decode coins raw input pair z tail (withPacket ψ b)
      hSpace x (hClean y hx) hXActive hXDecoded hControl hOutcome hFiber

end QSampVerif.HNTest.NativeLabel

end


