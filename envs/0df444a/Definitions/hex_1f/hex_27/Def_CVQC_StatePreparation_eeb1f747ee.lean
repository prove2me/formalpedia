-- Prove2me | Definitions.hex_1f.hex_27.Def_CVQC_StatePreparation_eeb1f747ee
-- name    : CVQC_StatePreparation_eeb1f747ee
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T18:42:01.091422+00:00
-- url     : https://prove2.me/theorems/1f275c59-86f5-56cf-a917-0332cc26d2da
-- title:
--   Source Sparse Chart
-- statement:
--   - **Source Sparse Chart.** Extending the active retained chart across omitted attempt slots preserves the gate compiler's physical ordering.
--   - **Source Tape Guard Tests.** Actual physical coordinates of the two successful phase flags.
--   - **Source Label Dyad.** A labelled shape with the source width retained explicitly.
--   - **Source Local Call Density.** The original raw ket's matrix can be recovered on every incoming state by linearity of the native circuit and its protected projection.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceSparseChart](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSparseChart.lean), [Lem_QSampVerif_NativeSourceTapeGuardTests](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeGuardTests.lean), [Lem_QSampVerif_NativeSourceLabelDyad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLabelDyad.lean), [Lem_QSampVerif_NativeSourceLocalCallDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLocalCallDensity.lean), [Lem_QSampVerif_NativeSourceLoggedCall](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceLoggedCall.lean), [Lem_QSampVerif_NativeSourceMarkedSideDensity](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedSideDensity.lean), [Lem_QSampVerif_NativeSourcePhaseCipherHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePhaseCipherHistory.lean), [Lem_QSampVerif_NativeSourceSelectedWordScore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSelectedWordScore.lean), [Lem_QSampVerif_NativeSourceTapeFixedRetainedWord](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeFixedRetainedWord.lean), [Lem_QSampVerif_NativeSourceTapeInitialize](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeInitialize.lean), [Lem_QSampVerif_NativeSourceTapeSelectedReply](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeSelectedReply.lean), [Lem_QSampVerif_NativeSourceMarkedPacketReindex](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedPacketReindex.lean), [Lem_QSampVerif_NativeSourceRetainedCutCircuit](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceRetainedCutCircuit.lean), [Lem_QSampVerif_NativeSourceSavedPhaseAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSavedPhaseAverage.lean), [Lem_QSampVerif_NativeSourceSelectedWordPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSelectedWordPaths.lean), [Lem_QSampVerif_NativeSourceStoppedTapePayoff](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceStoppedTapePayoff.lean), [Lem_QSampVerif_NativeSourceTapeOrderedCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeOrderedCut.lean), [Lem_QSampVerif_NativeSourceTapeOriginalSchedule](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTapeOriginalSchedule.lean), [Lem_QSampVerif_NativeSourceChronologyIntervals](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceChronologyIntervals.lean), [Lem_QSampVerif_NativeSourceMarkedRawReplay](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedRawReplay.lean), [Lem_QSampVerif_NativeSourceMarkedSlotAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceMarkedSlotAverage.lean), [Lem_QSampVerif_NativeSourceReconstructedPhaseAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceReconstructedPhaseAverage.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceSparseChart.lean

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

import Definitions.hex_36.hex_45.Def_CVQC_StatePreparation_d58239e72c
import Definitions.hex_13.hex_b6.Def_CVQC_StatePreparation_e217c9ddf7
import Definitions.hex_1e.hex_90.Def_CVQC_StatePreparation_292ddfb37f
import Definitions.hex_cf.hex_07.Def_CVQC_StatePreparation_6ed65f16c2
import Definitions.hex_0a.hex_48.Def_CVQC_StatePreparation_63e1b17c21
import Definitions.hex_1f.hex_9a.Def_CVQC_StatePreparation_9523ccd997
import Definitions.hex_43.hex_27.Def_CVQC_QuantumCircuits_69a35964f8
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_0c.hex_91.Def_CVQC_StatePreparation_f0ea8aa789
import Mathlib.LinearAlgebra.Matrix.Bilinear
import Definitions.hex_4f.hex_54.Def_CVQC_StatePreparation_3ccdb01c50


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSparseChart


set_option autoImplicit false
set_option maxRecDepth 10500
set_option maxHeartbeats 3350000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFiniteChoice NativePacket

private theorem cvqcPrivate1_anchoredBody_strictMono {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e) :
    StrictMono (nativeAnchoredBodyPlacement e) := by
  intro i j hij
  refine Fin.lastCases (fun h => ?_) (fun a h => ?_) i hij
  · have hy := j.isLt
    change n < j.val at h
    omega
  · refine Fin.lastCases (fun _ => ?_) (fun b h => ?_) j h
    · change nativeAnchoredBodyPlacement e (coreWire n 1 a) <
        nativeAnchoredBodyPlacement e (packetWire n 1 0)
      rw [nativeAnchoredBodyPlacement_data,nativeAnchoredBodyPlacement_tag]
      exact (e a).isLt
    · change nativeAnchoredBodyPlacement e (coreWire n 1 a) <
        nativeAnchoredBodyPlacement e (coreWire n 1 b)
      rw [nativeAnchoredBodyPlacement_data,nativeAnchoredBodyPlacement_data]
      exact he (show a < b from h)

/-- Extending the active retained chart across omitted attempt slots
preserves the gate compiler's physical ordering. -/
theorem retainedChartPlacement_strictMono {n m : ℕ} (e : Fin n ↪ Fin m) (he : StrictMono e) :
    StrictMono (retainedChartPlacement e) := by
  intro i j hij
  have hs := cvqcPrivate1_anchoredBody_strictMono e he
  rcases selector_body_clean_cover (n+1) regularTagCount i with ⟨a,rfl⟩ | ⟨a,rfl⟩ | ⟨a,rfl⟩
  all_goals
    rcases selector_body_clean_cover (n+1) regularTagCount j with ⟨b,rfl⟩ | ⟨b,rfl⟩ | ⟨b,rfl⟩
  all_goals simp only [retainedChartPlacement_selector,retainedChartPlacement_body,retainedChartPlacement_clean]
  · exact hij
  · change a.val < regularTagCount+(nativeAnchoredBodyPlacement e b).val
    have ha := a.isLt
    omega
  · change a.val < regularTagCount+(m+1)+b.val
    have ha := a.isLt
    omega
  · change regularTagCount+a.val < b.val at hij
    have hb := b.isLt
    omega
  · change regularTagCount+a.val < regularTagCount+b.val at hij
    have h : a < b := by omega
    change regularTagCount+(nativeAnchoredBodyPlacement e a).val < regularTagCount+(nativeAnchoredBodyPlacement e b).val
    exact Nat.add_lt_add_left (hs h) _
  · change regularTagCount+(nativeAnchoredBodyPlacement e a).val < regularTagCount+(m+1)+b.val
    have ha := (nativeAnchoredBodyPlacement e a).isLt
    omega
  · change regularTagCount+(n+1)+a.val < b.val at hij
    have hb := b.isLt
    omega
  · change regularTagCount+(n+1)+a.val < regularTagCount+b.val at hij
    have hb := b.isLt
    omega
  · change regularTagCount+(n+1)+a.val < regularTagCount+(n+1)+b.val at hij
    change regularTagCount+(m+1)+a.val < regularTagCount+(m+1)+b.val
    omega

/-- Number of actual retained positions among the completed attempts. -/
def nativeSparseChartCount (retain : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | j+1 => if retain j then nativeSparseChartCount retain j+1 else nativeSparseChartCount retain j

/-- Embed the chronologically retained chart in the original attempt
layout. Every skipped attempt contributes only its blank extra bank. -/
def nativeSparseHistoryChart (n : ℕ) (retain : ℕ → Bool) :
    ∀ j, Fin (nativeSourceWidth n (nativeSparseChartCount retain j)) ↪ Fin (nativeSourceWidth n j)
  | 0 => Function.Embedding.refl _
  | j+1 =>
    let E := nativeSparseHistoryChart n retain j
    if h : retain j then
      (finCongr (by simp [nativeSparseChartCount,h])).toEmbedding.trans (retainedChartPlacement E)
    else
      (finCongr (by simp [nativeSparseChartCount,h])).toEmbedding.trans
        (E.trans (regularTagInputWire (nativeSourceWidth n j)))

theorem nativeSparseHistoryChart_strictMono (n : ℕ) (retain : ℕ → Bool) (j : ℕ) :
    StrictMono (nativeSparseHistoryChart n retain j) := by
  induction j with
  | zero => exact strictMono_id
  | succ j ih =>
    simp only [nativeSparseHistoryChart]
    split
    · exact (retainedChartPlacement_strictMono _ ih).comp (fun _ _ h => h)
    · have hIn : StrictMono (regularTagInputWire (nativeSourceWidth n j)) := by
        intro a b hab
        change regularTagCount+a.val < regularTagCount+b.val
        exact Nat.add_lt_add_left hab _
      exact (hIn.comp ih).comp (fun _ _ h => h)

private theorem cvqcPrivate1_nativeSourceLiveCore_cast (n u v : ℕ) (h : u = v) (a : Fin n) :
    (finCongr (congrArg (nativeSourceWidth n) h)).toEmbedding (nativeSourceLiveCore n u a) = nativeSourceLiveCore n v a := by
  subst v
  rfl

theorem nativeSparseHistoryChart_core (n : ℕ) (retain : ℕ → Bool) (j : ℕ) :
    (nativeSourceLiveCore n (nativeSparseChartCount retain j)).trans (nativeSparseHistoryChart n retain j) =
      nativeSourceLiveCore n j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    apply Function.Embedding.ext
    intro a
    simp only [nativeSparseHistoryChart]
    split
    · rename_i h
      have hCount : nativeSparseChartCount retain (j+1) = nativeSparseChartCount retain j+1 := by
        simp [nativeSparseChartCount,h]
      have hOld := congrFun (congrArg DFunLike.coe ih) a
      change _ = regularTagInputWire (nativeSourceWidth n j) (nativeSourceLiveCore n j a)
      simp only [Function.Embedding.trans_apply]
      rw [cvqcPrivate1_nativeSourceLiveCore_cast n _ _ hCount a]
      change retainedChartPlacement (nativeSparseHistoryChart n retain j)
        (regularTagInputWire _ (nativeSourceLiveCore n (nativeSparseChartCount retain j) a)) = _
      rw [retainedChartPlacement_originalData]
      exact congrArg (regularTagInputWire (nativeSourceWidth n j)) hOld
    · rename_i h
      have hCount : nativeSparseChartCount retain (j+1) = nativeSparseChartCount retain j := by
        simp [nativeSparseChartCount,h]
      have hOld := congrFun (congrArg DFunLike.coe ih) a
      change _ = regularTagInputWire (nativeSourceWidth n j) (nativeSourceLiveCore n j a)
      simp only [Function.Embedding.trans_apply]
      rw [cvqcPrivate1_nativeSourceLiveCore_cast n _ _ hCount a]
      exact congrArg (regularTagInputWire (nativeSourceWidth n j)) hOld

theorem nativeSparseHistoryChart_growing (n : ℕ) (retain : ℕ → Bool) (j : ℕ) (h : retain j = true) :
    let hCount : nativeSparseChartCount retain (j+1) = nativeSparseChartCount retain j+1 := by
      simp [nativeSparseChartCount,h]
    (finCongr (congrArg (nativeSourceWidth n) hCount.symm)).toEmbedding.trans (nativeSparseHistoryChart n retain (j+1)) =
      retainedChartPlacement (nativeSparseHistoryChart n retain j) := by
  intro hCount
  apply Function.Embedding.ext
  intro u
  simp only [nativeSparseHistoryChart,dif_pos h,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  exact congrArg _ ((finCongr (congrArg (nativeSourceWidth n) hCount)).apply_symm_apply u)

theorem nativeSparseHistoryChart_stationary (n : ℕ) (retain : ℕ → Bool) (j : ℕ) (h : ¬retain j = true) :
    let hCount : nativeSparseChartCount retain (j+1) = nativeSparseChartCount retain j := by
      simp [nativeSparseChartCount,h]
    (finCongr (congrArg (nativeSourceWidth n) hCount.symm)).toEmbedding.trans (nativeSparseHistoryChart n retain (j+1)) =
      (nativeSparseHistoryChart n retain j).trans (regularTagInputWire (nativeSourceWidth n j)) := by
  intro hCount
  apply Function.Embedding.ext
  intro u
  simp only [nativeSparseHistoryChart,dif_neg h,Function.Embedding.trans_apply,Equiv.toEmbedding_apply]
  exact congrArg (fun w => regularTagInputWire _ (nativeSparseHistoryChart n retain j w))
    ((finCongr (congrArg (nativeSourceWidth n) hCount)).apply_symm_apply u)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeGuardTests


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Actual physical coordinates of the two successful phase flags. -/
def nativeSourcePhaseTests {m : ℕ} (flags : Fin 2 ↪ Fin m) : List (Fin m × Bool) :=
  (List.finRange 2).map fun j => (flags j,nativeSourceAcceptedPhaseBits j)

theorem nativeSourcePhaseTests_all {m : ℕ} (flags : Fin 2 ↪ Fin m) (x : Qubits m) :
    (nativeSourcePhaseTests flags).all (fun p => x p.1 == p.2) = decide (x ∘ flags = nativeSourceAcceptedPhaseBits) := by
  rw [Bool.eq_iff_iff,List.all_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    funext j
    exact beq_iff_eq.mp (h _ (List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩))
  · intro h p hp
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hp
    exact beq_iff_eq.mpr (congrFun h j)

/-- Joining the literal phase checks and the terminal checks gives
exactly the conjunction accepting the entire unnormalized source path. -/
theorem nativeSourceGuardTests_all {m tape : ℕ} (ss : List (NativeSourceRecordedStage m tape))
    (tests : NativeSourceRecordedStage m tape → List (Fin (m+tape) × Bool))
    (terminal : List (Fin (m+tape) × Bool)) (accept : Qubits (m+tape) → Bool)
    (hStage : ∀ s ∈ ss, ∀ x, (tests s).all (fun p => x p.1 == p.2) = s.guard x)
    (hTerminal : ∀ x, terminal.all (fun p => x p.1 == p.2) = accept x) (x : Qubits (m+tape)) :
    ((ss.flatMap tests) ++ terminal).all (fun p => x p.1 == p.2) = (ss.all (fun s => s.guard x) && accept x) := by
  rw [List.all_append,hTerminal,List.all_flatMap]
  congr 1
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  exact forall_congr' fun s => forall_congr' fun hs => by rw [hStage s hs]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLabelDyad


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- A labelled shape with the source width retained explicitly. -/
noncomputable def nativeSourceLabelDyad {n : ℕ} (k : ℕ) (labels : List (Qubits 9))
    (ket : QState (nativeSourceWidth n k)) :
    List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ :=
  Finsupp.single labels (Matrix.vecMulVec ket (star ket))

/-- Recorded first replies and their quantum branches on the chart
that the original reserved response sees. -/
structure NativeSourceReservedBranches (m : ℕ) (R : Type*) where
  record : R → NativeSourcePublicRecord
  state : R → QState (regularTagWidth m)

namespace NativeSourceReservedBranches

noncomputable def paths {n : ℕ} (k : ℕ) {R : Type*} (T : NativeSourceReservedBranches (nativeSourceWidth n k) R) (rows : Finset R)
    (history : List NativeSourcePublicRecord) : NativeSourceKetHistory n (k+1) :=
  ∑ r ∈ rows, Finsupp.single (history++[T.record r],T.state r) 1

noncomputable def density {m : ℕ} {R : Type*} (T : NativeSourceReservedBranches m R) (rows : Finset R)
    (B : RoundStep m) (anchor : Fin 9) (labels : List (Qubits 9)) :
    List (Qubits 9) →₀ Matrix (Qubits (regularTagWidth m)) (Qubits (regularTagWidth m)) ℂ :=
  ∑ r ∈ rows, ∑ b : Qubits B.outW.length,
    let φ := nativeMarkedSecondLinear B anchor [] b (T.state r)
    Finsupp.single (labels++[(T.record r).2.2]) (Matrix.vecMulVec φ (star φ))

end NativeSourceReservedBranches

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLocalCallDensity


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical Matrix

variable {before after tape : ℕ}

/-- The original raw ket's matrix can be recovered on every incoming
state by linearity of the native circuit and its protected projection. -/
noncomputable def NativeSourceLocalCall.ketLinear (T : NativeSourceLocalCall before after tape)
    (r : T.Report) : QState before →ₗ[ℂ] QState after where
  toFun := T.ket r
  map_smul' c ψ := T.ket_smul r c ψ
  map_add' ψ φ := by
    have hInput : withPacket (Steane.onRegister T.input (ψ+φ)) T.seed =
        withPacket (Steane.onRegister T.input ψ) T.seed + withPacket (Steane.onRegister T.input φ) T.seed := by
      funext x
      by_cases h : x ∘ packetWire after tape = T.seed
      · by_cases hClean : Steane.outsideZero T.input (x ∘ coreWire after tape) <;>
          simp [withPacket,Steane.onRegister,h,hClean]
      · simp [withPacket,h]
    funext x
    change T.ket r (ψ+φ) x = T.ket r ψ x + T.ket r φ x
    rw [T.ket_apply,T.ket_apply,T.ket_apply,hInput,← nativeCircuitLinear_apply,map_add]
    simp only [nativeCircuitLinear_apply,markedHistoryFiber,Pi.add_apply]
    split <;> simp

/-- The same actual outcome can be read as a ket transition or a
density transition, using the raw tape to supply its public record. -/
noncomputable def NativeSourceLocalCall.publicKetStep {Log : Type*}
    (T : NativeSourceLocalCall before after tape) (write : Log → T.Report → Log) :
    ((Log × QState before) →₀ ℝ) →ₗ[ℝ] ((Log × QState after) →₀ ℝ) :=
  letI := T.finiteReport
  Finsupp.linearCombination ℝ fun p => ∑ r : T.Report, Finsupp.single (write p.1 r,T.ket r p.2) 1

noncomputable def NativeSourceLocalCall.publicDensityStep {Log : Type*}
    (T : NativeSourceLocalCall before after tape) (write : Log → T.Report → Log) :
    (Log →₀ Matrix (Qubits before) (Qubits before) ℂ) →ₗ[ℝ]
      (Log →₀ Matrix (Qubits after) (Qubits after) ℂ) :=
  letI := T.finiteReport
  Finsupp.lsum ℝ fun history =>
    ∑ r : T.Report,
      let M := (T.ketLinear r).toMatrix'
      (Finsupp.lsingle (R := ℝ) (write history r)).comp
        ((mulRightLinearMap (Qubits after) ℝ Mᴴ).comp (mulLeftLinearMap (Qubits before) ℝ M))

/-- Unnormalized pure branches can be summed before or after passing
to any one public-record density block. -/
noncomputable def nativeRecordedKetDensity {Log : Type*} (n : ℕ) :
    ((Log × QState n) →₀ ℝ) →ₗ[ℝ] (Log →₀ Matrix (Qubits n) (Qubits n) ℂ) :=
  Finsupp.linearCombination ℝ fun p => Finsupp.single p.1 (Matrix.vecMulVec p.2 (star p.2))

theorem NativeSourceLocalCall.publicDensityStep_ketDensity {Log : Type*}
    (T : NativeSourceLocalCall before after tape) (write : Log → T.Report → Log)
    (x : (Log × QState before) →₀ ℝ) :
    nativeRecordedKetDensity after (T.publicKetStep write x) =
      T.publicDensityStep write (nativeRecordedKetDensity before x) := by
  let _ := T.finiteReport
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [NativeSourceLocalCall.publicKetStep,NativeSourceLocalCall.publicDensityStep,nativeRecordedKetDensity,
      Finsupp.linearCombination_single,Finsupp.lsum_single,map_smul,map_sum,one_smul,
      LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply]
    apply congrArg (fun y : Log →₀ Matrix (Qubits after) (Qubits after) ℂ => c • y)
    apply Finset.sum_congr rfl
    intro r _
    let M := (T.ketLinear r).toMatrix'
    have hKet : M *ᵥ p.2 = T.ket r p.2 := by rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']; rfl
    change Finsupp.single (write p.1 r) (Matrix.vecMulVec (T.ket r p.2) (star (T.ket r p.2))) =
      Finsupp.single (write p.1 r) (M * Matrix.vecMulVec p.2 (star p.2) * Mᴴ)
    rw [Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,hKet]

/-- Resolve a recorded density on exact raw reports using the
original outcomes' indexing at that call. -/
theorem NativeSourceLocalCall.publicDensityStep_single {Log R : Type*} [Fintype R]
    (T : NativeSourceLocalCall before after tape) (e : R ≃ T.Report)
    (write : Log → T.Report → Log) (history : Log) (ψ : QState before) :
    T.publicDensityStep write (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) =
      ∑ r : R, let φ := T.ket (e r) ψ
        Finsupp.single (write history (e r)) (Matrix.vecMulVec φ (star φ)) := by
  let _ := T.finiteReport
  have h := T.publicDensityStep_ketDensity write (Finsupp.single (history,ψ) 1)
  simp only [nativeRecordedKetDensity,NativeSourceLocalCall.publicKetStep,Finsupp.linearCombination_single,
    one_smul,map_sum] at h
  rw [← h]
  exact (Equiv.sum_comp e (fun r => Finsupp.single (write history r)
    (Matrix.vecMulVec (T.ket r ψ) (star (T.ket r ψ))))).symm

/-- Move a fixed private coin weight outside the original complete
raw sum whenever its exact report and dyad match the physical call. -/
theorem NativeSourceLocalCall.publicDensityStep_weighted {Log R : Type*} [Fintype R]
    (T : NativeSourceLocalCall before after tape) (e : R ≃ T.Report)
    (write : Log → T.Report → Log) (history : Log) (ψ : QState before)
    (weight : ℝ) (key : R → Log) (ket : R → QState after)
    (hKey : ∀ r, key r = write history (e r))
    (hKet : ∀ r, Matrix.vecMulVec (ket r) (star (ket r)) =
      weight • Matrix.vecMulVec (T.ket (e r) ψ) (star (T.ket (e r) ψ))) :
    (∑ r, Finsupp.single (key r) (Matrix.vecMulVec (ket r) (star (ket r)))) =
      weight • T.publicDensityStep write (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) := by
  rw [T.publicDensityStep_single e write history ψ,Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [hKey r,hKet r]
  exact map_smul (Finsupp.lsingle (R := ℝ) (write history (e r))) _ _

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceLoggedCall


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- A native source call supplies the nine protected verifier bits
used by the terminal log and the literal tests on this call's slice. -/
structure NativeSourceLoggedCall (before after width : ℕ) where
  call : NativeSourceLocalCall before after width
  ports : Fin 9 → Fin width
  tests : List (Fin width × Bool)
  tests_all : ∀ b, tests.all (fun p => b p.1 == p.2) = call.guard b

namespace NativeSourceLoggedCall

variable {before after width m tape N : ℕ}

def label (T : NativeSourceLoggedCall before after width) (a : Qubits width) : Qubits 9 := a ∘ T.ports

def placedTests (T : NativeSourceLoggedCall before after width) (m : ℕ) (slot : Fin width ↪ Fin tape) :
    List (Fin (m+tape) × Bool) :=
  T.tests.map fun p => (packetWire m tape (slot p.1),p.2)

theorem placedTests_all (T : NativeSourceLoggedCall before after width)
    (chart : Fin after ↪ Fin m) (slot : Fin width ↪ Fin tape) (x : Qubits (m+tape)) :
    (T.placedTests m slot).all (fun p => x p.1 == p.2) = (T.call.placed chart slot).guard x := by
  rw [placedTests,List.all_map]
  exact T.tests_all ((x ∘ packetWire m tape) ∘ slot)

/-- A real, ideal, or fixed selected call requires no phase flags. -/
def unguarded (T : NativeSourceLocalCall before after width) (ports : Fin 9 → Fin width)
    (hGuard : ∀ b, T.guard b = true) : NativeSourceLoggedCall before after width :=
  ⟨T,ports,[],fun b => (hGuard b).symm⟩

/-- A polarized call accepts exactly its pair of physical flags. -/
def phase (T : NativeSourceLocalCall before after (width+2)) (ports : Fin 9 → Fin width)
    (hGuard : ∀ b, T.guard b = decide (b ∘ packetWire width 2 = nativeSourceAcceptedPhaseBits)) :
    NativeSourceLoggedCall before after (width+2) :=
  ⟨T,coreWire width 2 ∘ ports,nativeSourcePhaseTests (packetWire width 2),
    fun b => (nativeSourcePhaseTests_all _ b).trans (hGuard b).symm⟩

theorem phase_label (T : NativeSourceLocalCall before after (width+2)) (ports : Fin 9 → Fin width)
    (hGuard : ∀ b, T.guard b = decide (b ∘ packetWire width 2 = nativeSourceAcceptedPhaseBits))
    (raw : T.Report) (a : Qubits width) (hRaw : T.record raw = nativeSourcePhaseBlock a nativeSourceAcceptedPhaseBits) :
    (phase T ports hGuard).label (T.record raw) = a ∘ ports := by
  rw [hRaw]
  funext j
  change Fin.addCases (motive := fun _ => Bool) a nativeSourceAcceptedPhaseBits (Fin.castAdd 2 (ports j)) = a (ports j)
  exact Fin.addCases_left (ports j)

/-- On the actual call, the preceding log is unchanged and exactly
this stage's protected verifier bits are appended. -/
theorem read_placed (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (hSeparate : ∀ i j, i ≠ j → ∀ p, slot i p ∉ Set.range (slot j))
    (i : Fin N) (a : Qubits tape) (r : (T i).call.Report) :
    let read := nativeSourceTapeHistoryPrefix slot (fun j => (T j).label)
    read (i.val+1) (((T i).call.placed (chart (i.val+1)) (slot i)).next a r) =
      read i.val a ++ [(T i).label ((T i).call.record r)] :=
  nativeSourceTapeHistoryPrefix_placed slot (fun j => (T j).label) hSeparate i (T i).call (chart (i.val+1)) a r

/-- Concatenating the original phase tests in chronological order
preserves the circuit's complete protected event. -/
theorem tests_placed (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (chart : ∀ i, Fin (live i) ↪ Fin m) (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape)
    (tests : List (Fin (m+tape) × Bool)) (x : Qubits (m+tape)) :
    let stage := List.ofFn fun i => (T i).call.placed (chart (i.val+1)) (slot i)
    let checks := (List.ofFn fun i => (T i).placedTests m (slot i)).flatten
    ((checks++tests).all (fun p => x p.1 == p.2)) =
      (stage.all (fun s => s.guard x) && tests.all (fun p => x p.1 == p.2)) := by
  intro stage checks
  rw [List.all_append]
  congr 1
  rw [Bool.eq_iff_iff,List.all_eq_true,List.all_eq_true]
  constructor
  · intro h s hs
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    rw [← (T i).placedTests_all (chart (i.val+1)) (slot i) x,List.all_eq_true]
    intro p hp
    exact h p (List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,hp⟩)
  · intro h p hp
    obtain ⟨ls,hls,hm⟩ := List.mem_flatten.mp hp
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hls
    have hi := h _ (List.mem_ofFn.mpr ⟨i,rfl⟩)
    rw [← (T i).placedTests_all (chart (i.val+1)) (slot i) x,List.all_eq_true] at hi
    exact hi p hm

/-- The terminal circuit uses one protected layout and one list of
literal checks across all selected ciphertext inputs. -/
theorem update_preserves_terminal {N m tape : ℕ} (live : ℕ → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (width i))
    (selected : Fin N) (U : NativeSourceLoggedCall (live selected.val) (live (selected.val+1)) (width selected))
    (slot : ∀ i, Fin (width i) ↪ Fin tape)
    (hPorts : U.ports = (T selected).ports) (hTests : U.tests = (T selected).tests) :
    let V := Function.update T selected U
    (∀ i, (V i).ports = (T i).ports) ∧
    (List.ofFn (fun i => (V i).placedTests m (slot i))).flatten =
      (List.ofFn (fun i => (T i).placedTests m (slot i))).flatten := by
  intro V
  have hLabel (i : Fin N) : (V i).ports = (T i).ports := by
    by_cases h : i = selected
    · subst i
      simpa only [V,Function.update_self] using hPorts
    · simp only [V,Function.update_of_ne h]
  have hCheck (i : Fin N) : (V i).placedTests m (slot i) = (T i).placedTests m (slot i) := by
    by_cases h : i = selected
    · subst i
      simp only [V,Function.update_self,placedTests,hTests]
    · simp only [V,Function.update_of_ne h]
  exact ⟨hLabel,congrArg (fun f : Fin N → List (Fin (m+tape) × Bool) => (List.ofFn f).flatten) (funext hCheck)⟩

end NativeSourceLoggedCall

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedSideDensity


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7200

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- Observe one positive marked side on the original native public
register, before the reserved second reply. -/
noncomputable def nativeSourceMarkedSideFirstDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) : NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  Finsupp.lsum ℝ fun history =>
    ∑ packet ∈ nativeSourceQuestionSupport S κ L first (choose history).reference,
      (Finsupp.lsingle (history++[packet])).comp
        (nativeSourceMarkedSidePacketDensity S κ L first next (choose history) f right packet)

private theorem cvqcPrivate6_nativeSourceMarkedSideFirstDensity_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (history : List NativeSourcePublicRecord)
    (ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    nativeSourceMarkedSideFirstDensity k S κ L first next choose f right (Finsupp.single history ρ) =
      ∑ packet ∈ nativeSourceQuestionSupport S κ L first (choose history).reference,
        Finsupp.single (history++[packet])
          (nativeSourceMarkedSidePacketDensity S κ L first next (choose history) f right packet ρ) := by
  rw [nativeSourceMarkedSideFirstDensity,Finsupp.lsum_single]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply]

private theorem cvqcPrivate6_sourceSelectedHistoryMap {A B Y : Type*} [AddCommMonoid A] [Module ℝ A] [AddCommMonoid B] [Module ℝ B]
    (Q : Finset Y) (f : A →ₗ[ℝ] B) (a : Y → A) (b : Y → B) (h : ∀ y, f (a y) = b y) :
    f (∑ y ∈ Q, a y) = ∑ y ∈ Q, b y := by
  rw [map_sum]
  exact Finset.sum_congr rfl fun y _ => h y

/-- Group a positive marked side by its actual first packet and reserved
second reply, retaining all its internal native raw refinements. -/
theorem nativeSourceMarkedSideFixedRawCall_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9)
    (choose : List NativeSourcePublicRecord → NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (history : List NativeSourcePublicRecord)
    (before ρ : Matrix (Qubits (nativeSourceWidth n k)) (Qubits (nativeSourceWidth n k)) ℂ) :
    let c := choose history
    let M (second : Qubits next.outW.length) := (nativeMarkedSecondLinear next anchor [] second).toMatrix'
    nativeRetainedSecondTransform k next anchor
      (nativeSourceMarkedSideFirstDensity k S κ L first next choose f right
        (Finsupp.single history (before * ρ * beforeᴴ))) =
      ∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference, ∑ second : Qubits next.outW.length,
        Finsupp.single (history ++ [(r.1,tup [r.2.1,List.ofFn second],r.2.2)])
          (krausApply (fun s => M second * nativeSourceMarkedSidePacketKraus S κ L first next c f right r s * before) ρ) := by
  intro c M
  rw [nativeSourceMarkedSideFirstDensity,Finsupp.lsum_single]
  simp only [LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply,map_sum]
  apply Finset.sum_congr rfl
  intro packet _
  rw [nativeRetainedSecondTransform_single]
  apply Finset.sum_congr rfl
  intro second _
  apply congrArg (Finsupp.single _)
  rw [nativeSourceMarkedSidePacketDensity_kraus]
  simp only [krausApply, Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul, Matrix.mul_assoc, M, c]

attribute [local irreducible] nativeSourceQuestionSupport nativeSourceMarkedPairPacketPaths nativeOriginalSourceStep

private theorem cvqcPrivate6_nativeSourceMarkedSideFirst_density {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (f : SourceDefectFamily) (right : Bool) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeSourceMarkedSideFirst k S κ L first next choose f right x) =
      nativeSourceMarkedSideFirstDensity k S κ L first next choose f right (nativeSourceKetDensity n k x) := by
  let observed := nativeSourceKetDensity n (k+1)
  let M := nativeSourceMarkedSideFirstDensity k S κ L first next choose f right
  let before := nativeSourceKetDensity n k
  let kept := nativeSourceMarkedSideFirst k S κ L first next choose f right
  have hComp : observed.comp kept = M.comp before := by
    apply Finsupp.lhom_ext
    rintro ⟨history,ψ⟩ weight
    rw [← Finsupp.smul_single_one, map_smul, map_smul]
    apply congrArg (weight • ·)
    let Q := nativeSourceQuestionSupport S κ L first (choose history).reference
    let a (packet : NativeSourcePublicRecord) := nativeSourcePairedSide n (k+1) right
      (nativeSourceMarkedPairPacketPaths k S κ L first next (choose history) f history packet ψ ψ)
    let b (packet : NativeSourcePublicRecord) := Finsupp.single (history++[packet])
      (nativeSourceMarkedSidePacketDensity S κ L first next (choose history) f right packet (Matrix.vecMulVec ψ (star ψ)))
    have hk : kept (Finsupp.single (history,ψ) 1) = ∑ packet ∈ Q, a packet :=
      nativeSourceMarkedSideFirst_single k S κ L first next choose f right history ψ
    have hSeq : observed (∑ packet ∈ Q, a packet) = ∑ packet ∈ Q, b packet :=
      cvqcPrivate6_sourceSelectedHistoryMap Q observed a b
        (nativeSourceMarkedSidePacketDensity_eq k S κ L first next (choose history) f right history · ψ)
    have hb : before (Finsupp.single (history,ψ) 1) = Finsupp.single history (Matrix.vecMulVec ψ (star ψ)) :=
      nativeSourceKetDensity_single (n := n) (k := k) history ψ
    have hm : M (Finsupp.single history (Matrix.vecMulVec ψ (star ψ))) = ∑ packet ∈ Q, b packet :=
      cvqcPrivate6_nativeSourceMarkedSideFirstDensity_single k S κ L first next choose f right history _
    simp only [LinearMap.comp_apply,hk,hb,hm,hSeq]
  exact LinearMap.congr_fun hComp x

theorem nativeSourceMarkedSideRetained_marked_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (anchor : ℕ → Fin 9) (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (k i : ℕ) (f : SourceDefectFamily) (x : NativeSourceKetHistory P.n k) :
    nativeSourceKetDensity P.n (k+1) (nativeSourceMarkedSideRetained P S κ L anchor choose right k i (.inr f) x) =
      nativeRetainedSecondTransform k (nativeOriginalSourceStep P k i true) (anchor k)
        (nativeSourceMarkedSideFirstDensity k S κ L (nativeOriginalSourceStep P k i false)
          (nativeOriginalSourceStep P k i true) (choose k) f right (nativeSourceKetDensity P.n k x)) := by
  rw [nativeSourceMarkedSideRetained_eq_marked]
  simp only [LinearMap.comp_apply, nativeSourceMarkedSideSecond_density (n := P.n),
    cvqcPrivate6_nativeSourceMarkedSideFirst_density (n := P.n)]

/-- The retained density transfer is either the same original source
instrument or one definite marked side. -/
noncomputable def nativeSourceMarkedSideRetainedDensity {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : (i : ℕ) → RoundStep (nativeSourceWidth n i))
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (right : Bool) (k : ℕ) : Bool ⊕ SourceDefectFamily → NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1)
  | .inl b => nativeSourcePublicTransform S κ L first next (fun j h => { choose j h with ideal := b }) k
  | .inr f => nativeSourceMarkedSideFirstDensity k S κ L (first k) (next k) (choose k) f right

/-- The complete physical positive source side across the native
chronology, on exactly the original windows and reserved reply clocks. -/
theorem nativeSourceMarkedSideWindows_density (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (choose : ℕ → List NativeSourcePublicRecord → NativeSourceChoice)
    (ψ : QState P.n) (mode : Fin windows.before.length → Bool ⊕ SourceDefectFamily) (right : Bool) :
    let first := nativeOriginalRetainedStep P windows false
    let second := nativeOriginalRetainedStep P windows true
    nativeSourceKetDensity P.n windows.before.length
      (nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ mode right) =
      nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
        (fun i => nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i)) := by
  intro first second
  let N := windows.before.length
  let U := nativeSourceMarkedSideOrdinary P S κ L decode request right
  let Q k j := nativeUnretainedPublicTransform k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let U' k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false)
    (nativeOriginalSourceStep P k j true) decode (request j)
  let R (k i : ℕ) := nativeSourceMarkedSideRetained P S κ L anchor choose right k i
    (if h : k < N then mode ⟨k,h⟩ else .inl false)
  let step (i : Fin N) := (R i.val (windows.before.get i).2).comp (nativeAttemptWindow (U i.val) (windows.before.get i).1)
  let start : NativeSourceKetHistory P.n 0 := Finsupp.single ([],ψ) 1
  have hPhysical : nativeSourceMarkedSideWindows P S κ L windows anchor decode request choose ψ mode right =
      nativeAttemptWindow (U N) windows.after (dependentChronologicalApply (NativeSourceKetHistory P.n) start N step) := by
    have hTag := nativeSourceMarkedSideWindows_tagged P S κ L windows anchor decode request choose ψ mode right
    change windows.tagged.foldl (dependentSourceTaggedStep U R) ⟨0,start⟩ = _ at hTag
    rw [dependentSourceKeepWindows_eq_tagged] at hTag
    symm
    exact eq_of_heq (Sigma.mk.inj_iff.mp hTag).2
  have hWindow (k : ℕ) (L₀ : List ℕ) (x : NativeSourceKetHistory P.n k) :
      nativeSourceKetDensity P.n k (nativeAttemptWindow (U k) L₀ x) =
        nativeAttemptWindow (Q k) L₀ (nativeSourceKetDensity P.n k x) := by
    have hU : U k = U' k := funext (nativeSourceMarkedSideOrdinary_eq_ket P S κ L decode request right k)
    rw [hU]
    exact nativeSourceKetDensity_window k S κ L _ _ decode request L₀ x
  have hStart : nativeSourceKetDensity P.n 0 start = Finsupp.single [] (Matrix.vecMulVec ψ (star ψ)) := by
    simp only [start,nativeSourceKetDensity,Finsupp.linearCombination_single,one_smul]
  let stepDensity (i : Fin N) := ((nativeRetainedSecondTransform i.val (second i.val) (anchor i.val)).comp
    (nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i))).comp
      (nativeAttemptWindow (Q i.val) (windows.before.get i).1)
  have hStep (i : Fin N) (x : NativeSourceKetHistory P.n i.val) :
      nativeSourceKetDensity P.n (i.val+1) (step i x) = stepDensity i (nativeSourceKetDensity P.n i.val x) := by
    let prior := nativeAttemptWindow (U i.val) (windows.before.get i).1 x
    have hp := hWindow i.val (windows.before.get i).1 x
    change nativeSourceKetDensity P.n (i.val+1) (R i.val (windows.before.get i).2 prior) =
      nativeRetainedSecondTransform i.val (second i.val) (anchor i.val)
        (nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i)
          (nativeAttemptWindow (Q i.val) (windows.before.get i).1 (nativeSourceKetDensity P.n i.val x)))
    rw [← hp]
    have hf : first i.val = nativeOriginalSourceStep P i.val (windows.before.get i).2 false := by
      unfold first nativeOriginalRetainedStep
      rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
      rfl
    have hs : second i.val = nativeOriginalSourceStep P i.val (windows.before.get i).2 true := by
      unfold second nativeOriginalRetainedStep
      rw [List.getElem?_eq_getElem i.isLt,Option.getD_some]
      rfl
    simp only [R,dif_pos i.isLt]
    cases hMode : mode i with
    | inl b =>
      rw [nativeSourceMarkedSideRetained_unmarked_eq_ket]
      simp only [LinearMap.comp_apply,← hf,← hs,nativeSourceMarkedSideRetainedDensity]
      rw [nativeSourceMarkedSideSecond_density]
      rw [nativeSourceKetDensity_preparation i.val S κ L first second (fun j h => {choose j h with ideal := b})]
    | inr f =>
      rw [nativeSourceMarkedSideRetained_marked_density]
      simp only [← hf,← hs,nativeSourceMarkedSideRetainedDensity,prior]
  have hChron := dependentChronologicalApply_map (nativeSourceKetDensity P.n) start N step stepDensity hStep
  have hPublic := nativeSourceOriginalWindows_apply P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
    (fun i => nativeSourceMarkedSideRetainedDensity S κ L first second choose right i.val (mode i))
  change _ = nativeAttemptWindow (Q N) windows.after
    (dependentChronologicalApply (NativeSourcePublicState P.n) (Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))) N stepDensity) at hPublic
  rw [hPhysical,hWindow,hChron,hStart]
  exact hPublic.symm

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePhaseCipherHistory


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhaseBranchKet retainedRecordedKet nativeMarkedSecondLinear

/-- Ungroup a physical preparation by its literal key, encryption and
raw reply record. A ciphertext collision keeps all its actual branches. -/
theorem nativeSourceQuestionSupport_sum_records {n : ℕ} {V : Type*} [AddCommMonoid V]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (reference question : Question 9)
    (hQuestion : question = reference ∨ ∃ axes, question = preparationQuestion 9 axes)
    (F : NativeSourcePublicRecord → SourceRecord S κ L first → V) :
    (∑ r ∈ nativeSourceQuestionSupport S κ L first reference,
      ∑ s ∈ nativeSourcePublicSelection S κ L first (r.1,r.2.1) question, F r s) =
      ∑ s : SourceRecord S κ L first, ∑ v : Qubits 9,
        let p := nativeSourceOriginalPacket S κ L first question s
        F (p.1,p.2,v) s := by
  let A := SourceRecord S κ L first × Qubits 9
  let key (z : A) : NativeSourcePublicRecord :=
    let p := nativeSourceOriginalPacket S κ L first question z.1
    (p.1,p.2,z.2)
  change _ = ∑ s : SourceRecord S κ L first, ∑ v : Qubits 9, F (key (s,v)) s
  rw [← Fintype.sum_prod_type (fun z : A => F (key z) z.1)]
  have hKey (z : A) (_ : z ∈ Finset.univ) : key z ∈ nativeSourceQuestionSupport S κ L first reference := by
    rcases hQuestion with h | ⟨axes,h⟩
    · refine Finset.mem_image.mpr ⟨((none,z.1),z.2),Finset.mem_univ _,?_⟩
      simp only [key,h,Option.elim_none]
    · refine Finset.mem_image.mpr ⟨((some axes,z.1),z.2),Finset.mem_univ _,?_⟩
      simp only [key,h,Option.elim_some]
  rw [← Finset.sum_fiberwise_of_maps_to hKey (fun z => F (key z) z.1)]
  apply Finset.sum_congr rfl
  intro r _
  let p := (r.1,r.2.1)
  let v := r.2.2
  let packet := nativeSourceOriginalPacket S κ L first question
  have hFiber (z : A) : key z = r ↔ packet z.1 = p ∧ z.2 = v := by
    simp only [key,packet,p,v,Prod.ext_iff]
    tauto
  simp only [nativeSourcePublicSelection,Finset.sum_filter]
  symm
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro s _
  change (∑ u : Qubits 9, if key (s,u) = r then F (key (s,u)) s else 0) =
    (if packet s = p then F r s else 0)
  by_cases h : packet s = p
  · simp only [hFiber,h,true_and,if_true]
    rw [Finset.sum_eq_single v]
    · have hk : key (s,v) = r := (hFiber (s,v)).mpr ⟨h,rfl⟩
      simp only [if_true,hk]
    · intro u _ hu
      simp only [if_neg hu]
    · simp
  · simp only [hFiber,h,false_and,if_false,Finset.sum_const_zero]

/-- In the saved-label polarized phase, the physical diagnosis labels
choose exactly one record for each original encrypted reply. -/
theorem nativeSourceSavedPhaseKet_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (pair : Fin 3) (z : Fin 4) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := nativeSourceWidth n k
    let c := choose history
    let q := preparationQuestion 9 c.axes
    nativeSourcePhaseKetStep k S κ L first next choose ((none,false),pair) z (Finsupp.single (history,ψ) 1) =
      ∑ s : SourceRecord S κ L first,
        let p := nativeSourceOriginalPacket S κ L first q s
        let v := preparationBits (oldSourceLabel S κ L first c.axes c.decode s)
        let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor c.axes c.decode pair z s ψ ∘ retainedLayoutBasis w
        Finsupp.single (history ++ [(p.1,p.2,v)],φ) 1 := by
  intro w c q
  rw [nativeSourcePhaseKetStep,Finsupp.linearCombination_single,one_smul]
  let F (r : NativeSourcePublicRecord) (s : SourceRecord S κ L first) : NativeSourceKetHistory n (k+1) :=
    let v := preparationBits (oldSourceLabel S κ L first c.axes c.decode s)
    let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor c.axes c.decode pair z s ψ ∘ retainedLayoutBasis w
    if r.2.2 = v then Finsupp.single (history ++ [r],φ) 1 else 0
  change (∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference,
    ∑ s ∈ nativeSourcePublicSelection S κ L first (r.1,r.2.1) q, F r s) = _
  rw [nativeSourceQuestionSupport_sum_records S κ L first c.reference q (.inr ⟨c.axes,rfl⟩) F]
  apply Finset.sum_congr rfl
  intro s _
  let v := preparationBits (oldSourceLabel S κ L first c.axes c.decode s)
  rw [Finset.sum_eq_single v]
  · simp only [F,v,if_true]
  · intro r _ hr
    have h : r ≠ preparationBits (oldSourceLabel S κ L first c.axes c.decode s) := hr
    simp only [F,if_neg h]
  · simp

/-- In the reconstructed-label phase, the label readout accompanies
the same exact original encrypted first reply. -/
theorem nativeSourceReconstructedPhaseKet_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (pair : Fin 3) (z : Fin 4) (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := nativeSourceWidth n k
    let c := choose history
    let q := preparationQuestion 9 c.axes
    let tail := reconstructionCircuit (retainedLabelLayout w) c.axes
    nativeSourcePhaseKetStep k S κ L first next choose ((none,true),pair) z (Finsupp.single (history,ψ) 1) =
      ∑ s : SourceRecord S κ L first, ∑ v : Qubits 9,
        let p := nativeSourceOriginalPacket S κ L first q s
        let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor c.axes c.decode pair z s ψ ∘ retainedLayoutBasis w
        let χ := retainedRecordedKet v (runLayered tail φ) ∘ retainedLayoutBasis w
        Finsupp.single (history ++ [(p.1,p.2,v)],χ) 1 := by
  intro w c q tail
  rw [nativeSourcePhaseKetStep,Finsupp.linearCombination_single,one_smul]
  let F (r : NativeSourcePublicRecord) (s : SourceRecord S κ L first) : NativeSourceKetHistory n (k+1) :=
    let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor c.axes c.decode pair z s ψ ∘ retainedLayoutBasis w
    let χ := retainedRecordedKet r.2.2 (runLayered tail φ) ∘ retainedLayoutBasis w
    Finsupp.single (history ++ [r],χ) 1
  change (∑ r ∈ nativeSourceQuestionSupport S κ L first c.reference,
    ∑ s ∈ nativeSourcePublicSelection S κ L first (r.1,r.2.1) q, F r s) = _
  exact nativeSourceQuestionSupport_sum_records S κ L first c.reference q (.inr ⟨c.axes,rfl⟩) F

private theorem cvqcPrivate7_nativeSourceSumAdvice_comm {R A V : Type*} [Fintype A] [AddCommMonoid V] [Module ℝ V]
    (records : Finset R) (weight : ℝ) (F : R → A → V) :
    (∑ r ∈ records, weight • ∑ a, F r a) = weight • ∑ a, ∑ r ∈ records, F r a := by
  simp only [Finset.smul_sum]
  exact Finset.sum_comm

/-- The forced-axis phase chooses its axes and prefix twirl outside
the actual encrypted raw response. Each remains an independent finite
average when the public ciphertext and label fibers are ungrouped. -/
theorem nativeSourceForcedPhaseKet_single {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (choose : List NativeSourcePublicRecord → NativeSourceChoice)
    (i : Fin 19) (side : Bool) (pair : Fin 3) (z : Fin 4)
    (history : List NativeSourcePublicRecord) (ψ : QState (nativeSourceWidth n k)) :
    let w := nativeSourceWidth n k
    let c := choose history
    nativeSourcePhaseKetStep k S κ L first next choose ((some i,side),pair) z (Finsupp.single (history,ψ) 1) =
      ((1/2 : ℝ)^i.val) • ∑ coins : Qubits i.val,
        (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ W : SourceAxisRequest,
          ∑ s : SourceRecord S κ L first, ∑ v : Qubits 9,
            let p := nativeSourceOriginalPacket S κ L first (forcedSourceQuestion i W) s
            let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor (forcedSourceAxes i W) c.decode pair z s ψ ∘
              retainedLayoutBasis w
            let χ := retainedRecordedKet v (runLayered (defectRecordedTail w c.axes i side coins) φ) ∘ retainedLayoutBasis w
            Finsupp.single (history ++ [(p.1,p.2,v)],χ) 1 := by
  intro w c
  rw [nativeSourcePhaseKetStep,Finsupp.linearCombination_single,one_smul]
  let F (coins : Qubits i.val) (W : SourceAxisRequest) (r : NativeSourcePublicRecord) (s : SourceRecord S κ L first) :
      NativeSourceKetHistory n (k+1) :=
    let φ := nativeSourcePhaseBranchKet S κ L first next c.anchor (forcedSourceAxes i W) c.decode pair z s ψ ∘
      retainedLayoutBasis w
    let χ := retainedRecordedKet r.2.2 (runLayered (defectRecordedTail w c.axes i side coins) φ) ∘ retainedLayoutBasis w
    Finsupp.single (history ++ [r],χ) 1
  let support := nativeSourceQuestionSupport S κ L first c.reference
  let select (W : SourceAxisRequest) (r : NativeSourcePublicRecord) :=
    nativeSourcePublicSelection S κ L first (r.1,r.2.1) (forcedSourceQuestion i W)
  change (∑ r ∈ support, ((1/2 : ℝ)^i.val) • ∑ coins : Qubits i.val,
    (Fintype.card SourceAxisRequest : ℝ)⁻¹ • ∑ W : SourceAxisRequest, ∑ s ∈ select W r, F coins W r s) = _
  rw [cvqcPrivate7_nativeSourceSumAdvice_comm]
  apply congrArg (fun x : NativeSourceKetHistory n (k+1) => ((1/2 : ℝ)^i.val) • x)
  apply Finset.sum_congr rfl
  intro coins _
  rw [cvqcPrivate7_nativeSourceSumAdvice_comm]
  apply congrArg (fun x : NativeSourceKetHistory n (k+1) => (Fintype.card SourceAxisRequest : ℝ)⁻¹ • x)
  apply Finset.sum_congr rfl
  intro W _
  exact nativeSourceQuestionSupport_sum_records S κ L first c.reference (forcedSourceQuestion i W)
    (.inr ⟨forcedSourceAxes i W,rfl⟩) (F coins W)

/-- The physical phase executes with fixed ciphertext coins. Its
normalized native ket contributes the same density once that choice's
original probability has been taken outside the whole guarded run. -/
theorem nativeSourcePhaseCipherDyad {d : Type*} (S : QFHEScheme) (κ L : ℕ) (φ : d → ℂ) :
    let w := nativeSourceCipherWeight S κ L
    let c : ℂ := Real.sqrt w
    let physical := c⁻¹ • φ
    Matrix.vecMulVec φ (star φ) = w • Matrix.vecMulVec physical (star physical) := by
  intro w c physical
  have hNonzero : c ≠ 0 := nativeSourceCipherWeight_nonzero S κ L
  have hNonneg : 0 ≤ w := by unfold w nativeSourceCipherWeight; positivity
  have h : c • physical = φ := by
    rw [show c • physical = c • c⁻¹ • φ from rfl,smul_smul,mul_inv_cancel₀ hNonzero,one_smul]
  have hWeight := nativeSourceWeightedDyad w hNonneg physical
  change Matrix.vecMulVec (c • physical) (star (c • physical)) = _ at hWeight
  rw [h] at hWeight
  exact hWeight

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSelectedWordScore


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 8100

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The selected source word is scored across the entire original
recorded history. The same continuation reads the actual packet, raw
reply and reconstructed label for either question. -/
noncomputable def nativeSourceCutWordValue {n k : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (x : NativeSourcePublicState n k) (finish : NativeSourcePublicState n (k+1) →ₗ[ℝ] ℝ)
    (word : PublicSourceResidualWord) (question : Question 9) : ℝ :=
  let e := (retainedLayoutBasis (nativeSourceWidth n k)).symm
  ∑ history ∈ x.support, ∑ packet ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
    let select := nativeSourcePublicSelection S κ L first packet
    let ρ := nativeSourceFilteredQuestion S κ L first next anchor question (select question) (x history)
    let σ := markedAnswerRead v (nativeWordChannel (word.circuit (nativeSourceWidth n k) axes) ρ)
    finish (Finsupp.single (history++[(packet.1,packet.2,v)]) (Matrix.reindex e e σ))

/-- Each tested question keeps its literal key seed, encryption seed,
and original measured reply until the continuation. This also holds
when the earlier protected history has an unnormalized incoming block. -/
theorem nativeSourceCutWordValue_eq_records {n k : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (x : NativeSourcePublicState n k) (finish : NativeSourcePublicState n (k+1) →ₗ[ℝ] ℝ)
    (word : PublicSourceResidualWord) (question : Question 9)
    (hq : question = reference ∨ ∃ W, question = preparationQuestion 9 W) :
    let w := nativeSourceWidth n k
    let e := (retainedLayoutBasis w).symm
    nativeSourceCutWordValue S κ L first next anchor axes reference x finish word question =
      ∑ history ∈ x.support, ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9,
        let packet := nativeSourceOriginalPacket S κ L first question r
        let K := (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis w) id
        let σ := markedAnswerRead v (nativeWordChannel (word.circuit w axes) (K * x history * Kᴴ))
        finish (Finsupp.single (history++[(packet.1,packet.2,v)]) (Matrix.reindex e e σ)) := by
  intro w e
  unfold nativeSourceCutWordValue
  apply Finset.sum_congr rfl
  intro h _
  let packet := nativeSourceOriginalPacket S κ L first question
  let K (r : SourceRecord S κ L first) :=
    (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis w) id
  let F (p : Str × Str) (v : Qubits 9) : RetainedDensity w →ₗ[ℝ] ℝ :=
    finish.comp ((Finsupp.lsingle (h++[(p.1,p.2,v)])).comp
      ((Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap.comp
        ((markedAnswerRead v).comp (nativeWordChannel (word.circuit w axes)))))
  change (∑ p ∈ nativePublicSourcePacketSupport S κ L first reference, ∑ v : Qubits 9,
    F p v (∑ r ∈ Finset.univ.filter (fun r => packet r = p), K r * x h * (K r)ᴴ)) =
    ∑ r, ∑ v : Qubits 9, F (packet r) v (K r * x h * (K r)ᴴ)
  have hMem (r : SourceRecord S κ L first) (_ : r ∈ Finset.univ) :
      packet r ∈ nativePublicSourcePacketSupport S κ L first reference :=
    nativePublicSourcePacketSupport_mem S κ L first reference question r hq
  rw [← Finset.sum_fiberwise_of_maps_to hMem (fun r => ∑ v : Qubits 9, F (packet r) v (K r * x h * (K r)ᴴ))]
  apply Finset.sum_congr rfl
  intro p _
  simp only [map_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [(Finset.mem_filter.mp hr).2]

/-- Cutting the original chronology at the selected ciphertext and
expanding its signed residual gives one score over the complete
previous and future raw histories. The coefficient bound can be applied
after summing those histories in each physical comparison. -/
theorem nativeSourceOriginalWindows_selected_residual_wordScore
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (axes : ℕ → SourceAxisRequest) (reference : Question 9) (j : Fin windows.before.length)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let R := nativeSourceResidualTransform S κ L first next choose j.val
    ∃ x : NativeSourcePublicState P.n j.val,
      ∃ tail : NativeSourcePublicState P.n (j.val+1) →ₗ[ℝ] NativeSourcePublicState P.n windows.before.length,
        (∀ op : NativeSourcePublicState P.n j.val →ₗ[ℝ] NativeSourcePublicState P.n (j.val+1),
          nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (Function.update retained j op) = tail (op x)) ∧
        finish (nativeSourceOriginalWindows P S κ L ρ windows anchor decode request (Function.update retained j R)) =
          publicSourceResidualScore
            (nativeSourceCutWordValue (n := P.n) S κ L (first j.val) (next j.val) (anchor j.val)
              (axes j.val) reference x (finish.comp tail)) (axes j.val) reference := by
  intro first next choose R
  obtain ⟨x,tail,hCut⟩ := nativeSourceOriginalWindows_selected_cut P S κ L ρ windows anchor decode request retained j
  refine ⟨x,tail,hCut,?_⟩
  let C := finish.comp tail
  let e := (retainedLayoutBasis (nativeSourceWidth P.n j.val)).symm
  rw [hCut R]
  change C (R x) = _
  have hSelected := nativeSourceResidualTransform_observable S κ L first next choose j.val x C
  change C (R x) = _ at hSelected
  rw [hSelected]
  unfold nativeSourceCutWordValue
  rw [publicSourceResidualScore_sum]
  apply Finset.sum_congr rfl
  intro history _
  change (∑ r ∈ nativeSourceQuestionSupport S κ L (first j.val) reference,
      let select := nativeSourcePublicSelection S κ L (first j.val) (r.1,r.2.1)
      let σ := nativeSourceFilteredResidualMap S κ L (first j.val) (next j.val)
        (anchor j.val) (axes j.val) reference select (x history) r.2.2
      C (Finsupp.single (history++[r]) (Matrix.reindex e e σ))) = _
  rw [nativeSourceQuestionSupport_sum_packets,publicSourceResidualScore_sum]
  apply Finset.sum_congr rfl
  intro packet _
  rw [publicSourceResidualScore_sum]
  apply Finset.sum_congr rfl
  intro v _
  let F : Matrix (RetainedBasis (nativeSourceWidth P.n j.val)) (RetainedBasis (nativeSourceWidth P.n j.val)) ℂ →ₗ[ℝ] ℝ :=
    C.comp ((Finsupp.lsingle (history++[(packet.1,packet.2,v)])).comp
      (Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap)
  exact (publicSourceResidualScore_eq_filtered S κ L (first j.val) (next j.val) (anchor j.val)
    (axes j.val) reference (nativeSourcePublicSelection S κ L (first j.val) packet) (x history) v F).symm

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeFixedRetainedWord


set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical Matrix

/-- This retained circuit sends the verifier's fixed nonchallenged
packet to the original first response before applying its native word
and reserved reentry response. Each raw result has its own tape row. -/
def nativeSourceTapeFixedRetainedWord {n tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) :
    Layered (regularTagWidth n+tape) :=
  Steane.embedCircuit (sourceTapeChartPlacement (regularTagInputWire n) tape)
    (nativeSourceFixedReply first message firstRaw) ++ nativeSourceTapeRetainedWord next anchor word answer secondRaw

/-- The raw first response followed by the chosen retained word,
before the same original reserved response. -/
noncomputable def nativeSourceRetainedWordPreparedKet {n : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (ψ : QState n)
    (u : Qubits first.outW.length) (v : Qubits 9) : QState (regularTagWidth n) :=
  let φ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ response (some first) message ψ u)
  retainedRecordedKet v (runLayered word φ) ∘ retainedLayoutBasis n

noncomputable def nativeSourceRetainedWordKet {n : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n)) (ψ : QState n)
    (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) : QState (regularTagWidth n) :=
  let φ := retainedSignedDataChart n (sourceSignedDilation next anchor *ᵥ response (some first) message ψ u)
  nativeMarkedSecondLinear next anchor [] raw (retainedRecordedKet v (runLayered word φ) ∘ retainedLayoutBasis n)

noncomputable def nativeSourceRetainedWordLog {n tape : ℕ} (first next : RoundStep n) (anchor : Fin 9)
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) (a : Qubits tape)
    (u : Qubits first.outW.length) (v : Qubits 9) (raw : Qubits next.outW.length) : Qubits tape :=
  Steane.replaceBits secondRaw (Steane.replaceBits answer (Steane.replaceBits firstRaw a u) v)
    (reentryResponseReport next anchor [] raw)

/-- An ideal retained preparation with fixed independent choices has
one physical circuit for all incoming histories and raw replies. The
recorded states use the exact native ideal word before the second
prover response. -/
theorem nativeSourceTapeFixedRetainedWord_run {n tape : ℕ} (first next : RoundStep n)
    (message : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape)
    (a : Qubits tape) (ψ : QState n)
    (hFirst : ∀ j, a (firstRaw j) = false)
    (hAnswer : ∀ j, a (answer j) = false) (hSecond : ∀ j, a (secondRaw j) = false)
    (hAnswerFirst : ∀ j, answer j ∉ Set.range firstRaw)
    (hSecondFirst : ∀ j, secondRaw j ∉ Set.range firstRaw)
    (hSecondAnswer : ∀ j, secondRaw j ∉ Set.range answer) :
    runLayered (nativeSourceTapeFixedRetainedWord first next message anchor word firstRaw answer secondRaw)
      (withPacket (Steane.onRegister (regularTagInputWire n) ψ) a) =
      ∑ u : Qubits first.outW.length, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
        withPacket (nativeSourceRetainedWordKet first next message anchor word ψ u v raw)
          (nativeSourceRetainedWordLog first next anchor firstRaw answer secondRaw a u v raw) := by
  let e := sourceTapeChartPlacement (regularTagInputWire n) tape
  let U := nativeSourceFixedReply first message firstRaw
  let W := nativeSourceTapeRetainedWord next anchor word answer secondRaw
  let branch (u : Qubits first.outW.length) :=
    withPacket (response (some first) message ψ u) (Steane.replaceBits firstRaw a u)
  let placed (u : Qubits first.outW.length) :=
    withPacket (Steane.onRegister (regularTagInputWire n) (response (some first) message ψ u))
      (Steane.replaceBits firstRaw a u)
  let initial := withPacket (Steane.onRegister (regularTagInputWire n) ψ) a
  have hFirst₀ : runLayered U (withPacket ψ a) = ∑ u, branch u :=
    nativeSourceFixedReply_run first message firstRaw a hFirst ψ
  have hLift : Steane.onRegister e (∑ u, branch u) = ∑ u, Steane.onRegister e (branch u) := by
    funext x
    simp only [Steane.onRegister,Finset.sum_apply]
    split <;> simp_all
  have hInput : initial = Steane.onRegister e (withPacket ψ a) :=
    (sourceTapeChartPlacement_withPacket (regularTagInputWire n) ψ a).symm
  have hFirstPlaced : runLayered (Steane.embedCircuit e U) initial = ∑ u, placed u := by
    rw [hInput,Steane.run_onRegister,hFirst₀,hLift]
    exact Finset.sum_congr rfl (fun u _ => sourceTapeChartPlacement_withPacket (regularTagInputWire n)
      (response (some first) message ψ u) (Steane.replaceBits firstRaw a u))
  have hSum : runLayered W (∑ u, placed u) = ∑ u, runLayered W (placed u) := by
    simpa only [nativeCircuitLinear_apply] using map_sum (nativeCircuitLinear W) placed Finset.univ
  change runLayered (Steane.embedCircuit e U ++ W) initial = _
  rw [show runLayered (Steane.embedCircuit e U ++ W) initial =
      runLayered W (runLayered (Steane.embedCircuit e U) initial) from List.foldl_append ..,hFirstPlaced,hSum]
  apply Finset.sum_congr rfl
  intro u _
  simp only [nativeSourceRetainedWordKet,nativeSourceRetainedWordLog]
  exact nativeSourceTapeRetainedWord_run next anchor word answer secondRaw (Steane.replaceBits firstRaw a u)
    (fun j => (Steane.replaceBits_outside firstRaw a u _ (hAnswerFirst j)).trans (hAnswer j))
    (fun j => (Steane.replaceBits_outside firstRaw a u _ (hSecondFirst j)).trans (hSecond j)) hSecondAnswer
    (response (some first) message ψ u)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeInitialize


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

private def cvqcPrivate10_sourceTapeBasisWord {tape : ℕ} (a : Qubits tape) : Layered tape :=
  singletonLayers [((List.finRange tape).filter a).map Instr.x]

/-- Install independent fixed advice and active selectors on the
private tape, before any prover gate or challenged sample runs. -/
def nativeSourceTapeInitialize {n tape : ℕ} (a : Qubits tape) : Layered (n+tape) :=
  Steane.embedCircuit (packetWire n tape) (cvqcPrivate10_sourceTapeBasisWord a)

theorem nativeSourceTapeInitialize_run {n tape : ℕ} (a : Qubits tape) (ψ : QState n) :
    runLayered (nativeSourceTapeInitialize a) (withPacket ψ (fun _ => false)) = withPacket ψ a := by
  let w := (List.finRange tape).filter a
  have hBasis : runLayered (cvqcPrivate10_sourceTapeBasisWord a) (basisAmplitudes (fun _ => false)) = basisAmplitudes a := by
    rw [cvqcPrivate10_sourceTapeBasisWord,singletonLayers_run]
    change runLayer (w.map Instr.x) (basisAmplitudes (fun _ => false)) = _
    rw [xWord_run w ((List.nodup_finRange tape).filter _)]
    funext x
    have hMask (j : Fin tape) : decide (j ∈ w) = a j := by
      simp [w]
    have hFlip : (fun j => xor (x j) (decide (j ∈ w))) = (fun _ => false) ↔ x = a := by
      constructor
      · intro h
        funext j
        have hj := congrFun h j
        rw [hMask] at hj
        have hXor (b c : Bool) : xor b c = false → b = c := by cases b <;> cases c <;> decide
        exact hXor _ _ hj
      · intro h
        subst x
        exact funext (fun j => by rw [hMask,Bool.xor_self])
    simp only [basisAmplitudes,hFlip]
  exact withPacket_compute _ _ _ hBasis ψ

theorem nativeSourceTapeInitialize_size {n tape : ℕ} (a : Qubits tape) :
    numInstr (nativeSourceTapeInitialize (n := n) a) ≤ tape := by
  rw [nativeSourceTapeInitialize,NativeRoutedLookup.embedCircuit_numInstr,cvqcPrivate10_sourceTapeBasisWord,singletonLayers_numInstr]
  simp only [numInstr,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero,List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem nativeSourceTapeInitialize_valid {n tape : ℕ} (a : Qubits tape) :
    ∀ l ∈ nativeSourceTapeInitialize (n := n) a, LayerOk l :=
  NativeRoutedLookup.embedCircuit_valid _ _ (singletonLayers_layerOk _)

/-- A fresh raw-response address already blank in the fixed advice is
never a target of the private tape initialization. -/
theorem nativeSourceTapeInitialize_preserves_blank {n tape : ℕ} (a : Qubits tape) (p : Fin tape)
    (hBlank : a p = false) :
    ∀ l ∈ nativeSourceTapeInitialize (n := n) a, ∀ g ∈ l, historyMixingWire g ≠ some (packetWire n tape p) := by
  intro l hl g hg hm
  rw [nativeSourceTapeInitialize,Steane.embedCircuit] at hl
  obtain ⟨row,hRow,rfl⟩ := List.mem_map.mp hl
  obtain ⟨gate,hGate,rfl⟩ := List.mem_map.mp hg
  simp only [cvqcPrivate10_sourceTapeBasisWord,singletonLayers,List.flatten_cons,List.flatten_nil,List.append_nil] at hRow
  obtain ⟨reported,hReported,rfl⟩ := List.mem_map.mp hRow
  obtain rfl := List.mem_singleton.mp hGate
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hReported
  have hEq : packetWire n tape j = packetWire n tape p := Option.some.inj hm
  have hTrue : a p = true := ((packetWire n tape).injective hEq) ▸ (List.mem_filter.mp hj).2
  rw [hBlank] at hTrue
  contradiction

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeSelectedReply


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

/-- Copy the challenge reply into its assigned fresh attempt row. The
copy preserves all coordinates of the earlier live chart, including
the previous raw replies and phase flags. -/
def nativeSourceSelectedReplyLayout {n m : ℕ} (core : Fin n ↪ Fin m) (out : List (Fin n))
    (dst : Fin out.length ↪ Fin m) (hOff : ∀ i j, core i ≠ dst j) :
    NativeWireGather.Layout m n out.length where
  input := core
  output := dst
  disjoint := hOff
  route j := some (out.get j)

/-- On an arbitrary coherent source input with a clean selected row,
conditioning on the copied reply gives exactly the actual measured
prover response, transported through the copy circuit. -/
theorem nativeSourceSelectedReply_fiber {n m : ℕ} (core : Fin n ↪ Fin m) (out : List (Fin n))
    (dst : Fin out.length ↪ Fin m) (hOff : ∀ i j, core i ≠ dst j) (ψ : QState m)
    (hZero : ∀ x, ψ x ≠ 0 → ∀ j, x (dst j) = false) (raw : Qubits out.length) :
    let L := nativeSourceSelectedReplyLayout core out dst hOff
    markedHistoryFiber (fun x => x ∘ dst) raw (runLayered (NativeWireGather.circuit L) ψ) =
      runLayered (NativeWireGather.circuit L) (project (out.map core) (placedFirstReplyEquiv out core raw) ψ) := by
  intro L
  funext x
  rw [show markedHistoryFiber (fun y => y ∘ dst) raw (runLayered (NativeWireGather.circuit L) ψ) x =
    (if x ∘ dst = raw then runLayered (NativeWireGather.circuit L) ψ x else 0) from rfl,
    NativeWireGather.run_circuit,NativeWireGather.run_circuit]
  set y := NativeWireGather.gatherBasis L x
  by_cases hz : ψ y = 0
  · simp [project,hz]
  have hSource (j : Fin out.length) : y (core (out.get j)) = x (core (out.get j)) :=
    NativeWireGather.gatherBasis_input L x _
  have hDestination (j : Fin out.length) : x (dst j) = y (core (out.get j)) := by
    have h := NativeWireGather.gatherBasis_output L x j
    change y (dst j) = xor (x (dst j)) (x (core (out.get j))) at h
    rw [hZero y hz j,← hSource j] at h
    exact (show ∀ a b : Bool, false = xor a b → a = b from by decide) _ _ h
  let cast : Fin (out.map core).length ≃ Fin out.length := finCongr (List.length_map (as := out) core)
  have hRead (j : Fin (out.map core).length) :
      y ((out.map core).get j) = x (dst (cast j)) := by
    have hc : (out.map core).get j = core (out.get (cast j)) := by
      simp [cast,List.get_eq_getElem,finCongr,Fin.cast]
    rw [hc,hDestination]
  have hMatch : x ∘ dst = raw ↔
      ∀ j : Fin (out.map core).length, y ((out.map core).get j) = placedFirstReplyEquiv out core raw j := by
    constructor
    · intro h j
      change y ((out.map core).get j) = raw (cast j)
      exact (hRead j).trans (congrFun h (cast j))
    · intro h
      funext j
      have hj := h (cast.symm j)
      change y ((out.map core).get (cast.symm j)) = raw (cast (cast.symm j)) at hj
      rw [hRead,Equiv.apply_symm_apply] at hj
      exact hj
  simp only [project,hMatch]

/-- The original selected ciphertext circuit may keep a coherent
duplicate of its measured reply in protected tape. Each projected
continuation contributes exactly its own tape fiber to the Born sum. -/
theorem nativeSourceSelectedReply_event {n m : ℕ} (core : Fin n ↪ Fin m) (out : List (Fin n))
    (dst : Fin out.length ↪ Fin m) (hOff : ∀ i j, core i ≠ dst j) (ψ : QState m)
    (hZero : ∀ x, ψ x ≠ 0 → ∀ j, x (dst j) = false) (W : Layered m)
    (hKeep : ∀ l ∈ W, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ i, dst i ≠ j)
    (accept : Qubits m → Bool) :
    let C := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core out dst hOff) ++ W
    (∑ raw : Qubits (out.map core).length, ∑ x : Qubits m, if accept x then
      ‖runLayered C (project (out.map core) raw ψ) x‖^2 else 0) =
      ∑ x : Qubits m, if accept x then ‖runLayered C ψ x‖^2 else 0 := by
  intro C
  let L := nativeSourceSelectedReplyLayout core out dst hOff
  let copy := NativeWireGather.circuit L
  let read (x : Qubits m) := x ∘ dst
  have hRead (l : List (Instr m)) (hl : l ∈ W) (g : Instr m) (hg : g ∈ l)
      (j : Fin m) (hj : historyMixingWire g = some j) (x : Qubits m) (b : Bool) :
      read (Function.update x j b) = read x := by
    funext i
    exact Function.update_of_ne (hKeep l hl g hg j hj i) b x
  have hRun (raw : Qubits out.length) :
      runLayered C (project (out.map core) (placedFirstReplyEquiv out core raw) ψ) =
        markedHistoryFiber read raw (runLayered C ψ) := by
    change runLayered (copy++W) _ = markedHistoryFiber read raw (runLayered (copy++W) ψ)
    simp only [show ∀ φ, runLayered (copy++W) φ = runLayered W (runLayered copy φ) from fun _ => List.foldl_append ..]
    rw [runLayered_historyFiber read raw W hRead,nativeSourceSelectedReply_fiber core out dst hOff ψ hZero raw]
  let f (raw : Qubits (out.map core).length) := ∑ x : Qubits m,
    if accept x then ‖runLayered C (project (out.map core) raw ψ) x‖^2 else 0
  change (∑ raw, f raw) = _
  rw [← (placedFirstReplyEquiv out core).sum_comp f]
  simp only [f,hRun]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  cases accept x
  · simp only [Bool.false_eq_true,if_false,Finset.sum_const_zero]
  · simp only [if_true,markedHistoryFiber]
    rw [Finset.sum_eq_single (read x)]
    · simp
    · intro raw _ hr
      simp [Ne.symm hr]
    · simp

/-- If no prefix instruction mixes a reserved report coordinate,
then the actual prechallenge state still has that coordinate blank.
This includes the case where its tape was allocated at the start. -/
theorem nativeSourceFreshReply_of_mixOff {n m raw : ℕ} (first : RoundStep n) (prep : Layered n)
    (core : Fin n ↪ Fin m) (dst : Fin raw ↪ Fin m)
    (hOff : ∀ msg, ∀ l ∈ Steane.embedCircuit core (prep++first.nativeResponse msg),
      ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ i, dst i ≠ j)
    (msg : Str) (x : Qubits m)
    (hx : Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) x ≠ 0)
    (i : Fin raw) : x (dst i) = false := by
  let C := Steane.embedCircuit core (prep++first.nativeResponse msg)
  let read (y : Qubits m) := y (dst i)
  have hRead (l : List (Instr m)) (hl : l ∈ C) (g : Instr m) (hg : g ∈ l)
      (j : Fin m) (hj : historyMixingWire g = some j) (y : Qubits m) (b : Bool) :
      read (Function.update y j b) = read y := Function.update_of_ne (hOff msg l hl g hg j hj i) b y
  have hInitial : markedHistoryFiber read false (zeroState m) = zeroState m := by
    funext y
    by_cases hy : y = fun _ => false
    · subst y
      rfl
    · simp only [markedHistoryFiber,zeroState,hy,if_false,ite_self]
  have hRun : runLayered C (zeroState m) =
      Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) := by
    unfold C
    rw [← Steane.onRegister_zero core,Steane.run_onRegister]
    exact congrArg (Steane.onRegister core) (List.foldl_append ..)
  have h := congrFun (runLayered_historyFiber read false C hRead (zeroState m)) x
  rw [hInitial] at h
  change (if read x = false then runLayered C (zeroState m) x else 0) = _ at h
  rw [hRun] at h
  by_contra hFalse
  have hFalse' : ¬ read x = false := hFalse
  rw [if_neg hFalse'] at h
  exact hx h.symm

/-- Run the entire comparator with its internal protected challenge
reply. Only the original QFHE key and encryption coins remain outside
the guarded native Born probability. -/
theorem nativeSourceGuardedWordValue_recorded_on {n m live : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m)
    (source : Fin live ↪ Fin m) (out : List (Fin live)) (hOut : first.outW.map core = out.map source)
    (dst : Fin out.length ↪ Fin m) (hOff : ∀ i j, source i ≠ dst j)
    (hFresh : ∀ (msg : Str) (x : Qubits m),
      Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) x ≠ 0 →
      ∀ j, x (dst j) = false)
    (W : PublicSourceResidualWord → Layered m) (tests : List (Fin m × Bool))
    (hKeep : ∀ word, ∀ l ∈ W word, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ i, dst i ≠ j)
    (word : PublicSourceResidualWord) (q : Question 9) :
    let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout source out dst hOff)
    nativeSourceGuardedWordValue S κ L first prep core (fun w => copy ++ W w) tests word q =
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ c : Qubits (S.encCoins κ (Question.frameWidth 9)),
          let msg := tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)]
          let full := Steane.embedCircuit core (prep ++ first.nativeResponse msg) ++ copy ++ W word
          ∑ x : Qubits m, if tests.all (fun p => x p.1 == p.2) then ‖runLayered full (zeroState m) x‖^2 else 0 := by
  intro copy
  unfold nativeSourceGuardedWordValue
  refine congrArg (fun r : ℝ => ((2 : ℝ)^S.genCoins κ L)⁻¹ * r) (Finset.sum_congr rfl fun g _ => ?_)
  refine congrArg (fun r : ℝ => ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * r) (Finset.sum_congr rfl fun c _ => ?_)
  let keys := S.gen κ L (List.ofFn g)
  let msg := tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)]
  let φ := Steane.onRegister core (runLayered first.circ (loadX first.inW (padEnc msg) (runLayered prep (zeroState n))))
  have hFirst : Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) = φ := by
    rw [first.nativeResponse_run,first.responseMatrix_mulVec]
  have hZero (x : Qubits m) (hx : φ x ≠ 0) (j : Fin out.length) : x (dst j) = false :=
    hFresh msg x (hFirst ▸ hx) j
  let accept (x : Qubits m) := tests.all (fun p => x p.1 == p.2)
  have hResponse : runLayered (Steane.embedCircuit core (prep++first.nativeResponse msg)) (zeroState m) = φ := by
    rw [← Steane.onRegister_zero core,Steane.run_onRegister,
      show runLayered (prep++first.nativeResponse msg) (zeroState n) =
        runLayered (first.nativeResponse msg) (runLayered prep (zeroState n)) from List.foldl_append ..,
      hFirst]
  change (∑ raw : Qubits (first.outW.map core).length, ∑ x : Qubits m, if accept x then
      ‖runLayered (copy++W word) (project (first.outW.map core) raw φ) x‖^2 else 0) =
    ∑ x : Qubits m, if accept x then
      ‖runLayered (Steane.embedCircuit core (prep++first.nativeResponse msg) ++ copy ++ W word) (zeroState m) x‖^2 else 0
  rw [hOut,nativeSourceSelectedReply_event source out dst hOff φ hZero (W word) (hKeep word) accept]
  rw [List.append_assoc,show runLayered (_++(copy++W word)) (zeroState m) =
    runLayered (copy++W word) (runLayered (Steane.embedCircuit core (prep++first.nativeResponse msg)) (zeroState m)) from List.foldl_append ..,
    hResponse]

/-- An attempt row outside the entire prechallenge arena begins blank. -/
theorem nativeSourceGuardedWordValue_recorded {n m : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (prep : Layered n) (core : Fin n ↪ Fin m)
    (dst : Fin first.outW.length ↪ Fin m) (hOff : ∀ i j, core i ≠ dst j)
    (W : PublicSourceResidualWord → Layered m) (tests : List (Fin m × Bool))
    (hKeep : ∀ word, ∀ l ∈ W word, ∀ g ∈ l, ∀ j, historyMixingWire g = some j → ∀ i, dst i ≠ j)
    (word : PublicSourceResidualWord) (q : Question 9) :
    let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core first.outW dst hOff)
    nativeSourceGuardedWordValue S κ L first prep core (fun w => copy ++ W w) tests word q =
      ((2 : ℝ)^S.genCoins κ L)⁻¹ * ∑ g : Qubits (S.genCoins κ L),
        let keys := S.gen κ L (List.ofFn g)
        ((2 : ℝ)^S.encCoins κ (Question.frameWidth 9))⁻¹ * ∑ c : Qubits (S.encCoins κ (Question.frameWidth 9)),
          let msg := tup [keys.2, S.enc κ keys.1 (q.fixedCode (Question.frameWidth 9)) (List.ofFn c)]
          let full := Steane.embedCircuit core (prep ++ first.nativeResponse msg) ++ copy ++ W word
          ∑ x : Qubits m, if tests.all (fun p => x p.1 == p.2) then ‖runLayered full (zeroState m) x‖^2 else 0 := by
  have hFresh (msg : Str) (x : Qubits m)
      (hx : Steane.onRegister core (runLayered (first.nativeResponse msg) (runLayered prep (zeroState n))) x ≠ 0)
      (j : Fin first.outW.length) : x (dst j) = false := by
    have hOutside : Steane.outsideZero core x := by
      by_contra h
      exact hx (if_neg h)
    exact hOutside (dst j) (fun ⟨i,hi⟩ => hOff i j hi)
  exact nativeSourceGuardedWordValue_recorded_on S κ L first prep core core first.outW rfl dst hOff hFresh W tests hKeep word q

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedPacketReindex


set_option autoImplicit false
set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

/-- A selected question's contribution can be summed over its original
private records and measured labels. Its public support may also contain
packets from other questions, whose corresponding fibers are empty. -/
theorem nativeSourceQuestionSupport_sum_selected {n : ℕ} {T : Type*} [AddCommMonoid T]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (reference : Question 9) (q : Option SourceAxisRequest)
    (F : NativeSourcePublicRecord → SourceRecord S κ L first → T) :
    let question := q.elim reference (preparationQuestion 9)
    let asPublic (r : SourceRecord S κ L first) (label : Qubits 9) : NativeSourcePublicRecord :=
      let packet := nativeSourceOriginalPacket S κ L first question r
      (packet.1,packet.2,label)
    (∑ p ∈ nativeSourceQuestionSupport S κ L first reference,
      ∑ r ∈ nativeSourcePublicSelection S κ L first (p.1,p.2.1) question, F p r) =
      ∑ r : SourceRecord S κ L first, ∑ label : Qubits 9, F (asPublic r label) r := by
  intro question asPublic
  let Raw := SourceRecord S κ L first × Qubits 9
  let read (r : Raw) := asPublic r.1 r.2
  let support := nativeSourceQuestionSupport S κ L first reference
  have hRead (r : Raw) : read r ∈ support :=
    Finset.mem_image.mpr ⟨((q,r.1),r.2),Finset.mem_univ _,rfl⟩
  have hFiber (p : NativeSourcePublicRecord) (r : Raw) : read r = p ↔
      r.1 ∈ nativeSourcePublicSelection S κ L first (p.1,p.2.1) question ∧ r.2 = p.2.2 := by
    unfold read asPublic nativeSourcePublicSelection
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,Prod.ext_iff]
    tauto
  change (∑ p ∈ support, ∑ r ∈ nativeSourcePublicSelection S κ L first (p.1,p.2.1) question, F p r) = _
  calc
    _ = ∑ p ∈ support, ∑ r ∈ (Finset.univ : Finset Raw).filter (fun r => read r = p), F (read r) r.1 := by
      apply Finset.sum_congr rfl
      intro p _
      refine Finset.sum_nbij' (fun r => (r,p.2.2)) Prod.fst ?_ ?_ ?_ ?_ ?_
      · intro r hr
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hFiber p (r,p.2.2)).mpr ⟨hr,rfl⟩⟩
      · intro r hr
        exact ((hFiber p r).mp (Finset.mem_filter.mp hr).2).1
      · intro r hr
        rfl
      · intro r hr
        exact Prod.ext rfl ((hFiber p r).mp (Finset.mem_filter.mp hr).2).2.symm
      · intro r hr
        exact congrArg (fun a => F a r) ((hFiber p (r,p.2.2)).mpr ⟨hr,rfl⟩).symm
    _ = ∑ r : Raw, F (read r) r.1 := Finset.sum_fiberwise_of_maps_to (fun r _ => hRead r) _
    _ = _ := Fintype.sum_prod_type _

/-- Marginalizing the public packet after a marked call leaves exactly
the direct sum over the inherited or forced diagnosis and original raw
records. The continuation still sees the entire original public packet. -/
theorem nativeSourceMarkedRecordFold_sum_public {n : ℕ} {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (first : RoundStep n) (reference : Question 9)
    (force : Option (Fin 19)) (axes : SourceAxisRequest)
    (F : NativeSourcePublicRecord → SourceAxisRequest → SourceRecord S κ L first → Qubits 19 → T) :
    let support := nativeSourceQuestionSupport S κ L first reference
    let read (a : SourceAxisRequest) (r : SourceRecord S κ L first) (label : Qubits 9) : NativeSourcePublicRecord :=
      let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
      (packet.1,packet.2,label)
    (∑ p ∈ support, nativeSourceMarkedRecordFold force axes
      (fun a => nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 a)) (F p)) =
      nativeSourceMarkedRecordFold force axes (fun _ => Finset.univ)
        (fun a r w => ∑ label : Qubits 9, F (read a r label) a r w) := by
  intro support read
  cases force with
  | none =>
    simp only [nativeSourceMarkedRecordFold]
    exact nativeSourceQuestionSupport_sum_selected S κ L first reference (some axes) (fun p r => F p axes r (fun _ => false))
  | some i =>
    let α : ℝ := ((5 : ℝ)^8)⁻¹
    let β : ℝ := (1/2 : ℝ)^19
    simp only [nativeSourceMarkedRecordFold]
    rw [← Finset.smul_sum]
    apply congrArg (α • ·)
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro fresh _
    let a := independentForcedAxes i fresh
    let selector (p : NativeSourcePublicRecord) := nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 a)
    let inner (p : NativeSourcePublicRecord) (r : SourceRecord S κ L first) := β • ∑ w : Qubits 19, F p a r w
    have hPacket : (∑ p ∈ support, ∑ r ∈ selector p, inner p r) =
        ∑ r : SourceRecord S κ L first, ∑ label : Qubits 9, inner (read a r label) r :=
      nativeSourceQuestionSupport_sum_selected S κ L first reference (some a) inner
    change (∑ p ∈ support, ∑ r ∈ selector p, inner p r) = _
    rw [hPacket]
    apply Finset.sum_congr rfl
    intro r _
    simp only [inner,← Finset.smul_sum]
    exact congrArg (β • ·) (Finset.sum_comm (s := Finset.univ) (t := Finset.univ))

/-- The local positive marked density before the reserved response sums
the exact record operator with its private diagnosis and twirl weights. -/
theorem nativeSourceMarkedSidePacketDensity_recordFold {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (p : NativeSourcePublicRecord) (ρ : Matrix (Qubits n) (Qubits n) ℂ) :
    let D (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (twirl : Qubits 19) :=
      let op (label : Qubits 9) := nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label
      if markedReconstructsLabel (.paired f) then op p.2.2 * ρ * (op p.2.2)ᴴ
      else if p.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode r) then
        op (fun _ => false) * ρ * (op (fun _ => false))ᴴ
      else 0
    nativeSourceMarkedSidePacketDensity S κ L first next c f right p ρ =
      nativeSourceMarkedRecordFold f.1.1 c.axes
        (fun axes => nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 axes)) D := by
  intro D
  let A := Matrix (Qubits n) (Qubits n) ℂ
  let B := Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ
  let op (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (label : Qubits 9) :=
    nativeSourceMarkedSideRecordOp S κ L first next c f right a r w label
  let sandwich (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (label : Qubits 9) :
      Matrix (Qubits n) (Qubits n) ℂ →ₗ[ℝ] Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ :=
    { toFun := fun X => op a r w label * X * (op a r w label)ᴴ
      map_add' X Y := by simp only [Matrix.mul_add,Matrix.add_mul]
      map_smul' z X := by rw [Matrix.mul_smul,Matrix.smul_mul,RingHom.id_apply] }
  let branch (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) : A →ₗ[ℝ] B :=
    if markedReconstructsLabel (.paired f) then sandwich a r w p.2.2
    else if p.2.2 = preparationBits (oldSourceLabel S κ L first a c.decode r) then sandwich a r w (fun _ => false)
    else 0
  let select (a : SourceAxisRequest) := nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 a)
  let eval : (A →ₗ[ℝ] B) →ₗ[ℝ] B := LinearMap.applyₗ ρ
  change eval (nativeSourceMarkedRecordFold f.1.1 c.axes select branch) = nativeSourceMarkedRecordFold f.1.1 c.axes select D
  rw [nativeSourceMarkedRecordFold_map]
  have hBranch : (fun a r w => eval (branch a r w)) = D := by
    funext a r w
    by_cases hRec : markedReconstructsLabel (.paired f) = true
    · simp only [branch,D,if_pos hRec]
      rfl
    · by_cases hLab : p.2.2 = preparationBits (oldSourceLabel S κ L first a c.decode r)
      · simp only [branch,D,if_neg hRec,if_pos hLab]
        rfl
      · simp only [branch,D,if_neg hRec,if_neg hLab]
        rfl
  rw [hBranch]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceRetainedCutCircuit


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical

private theorem cvqcPrivate13_nativeSourceEmbedCircuit_flatMap {n m : ℕ} {I : Type*} (e : Fin n ↪ Fin m)
    (f : I → Layered n) (l : List I) :
    Steane.embedCircuit e (l.flatMap f) = l.flatMap (fun i => Steane.embedCircuit e (f i)) := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [List.flatMap_cons,List.flatMap_cons,native_embedCircuit_append,ih]

theorem nativeSourceWireGather_embed {n m inputs outputs : ℕ} (e : Fin n ↪ Fin m)
    (L : NativeWireGather.Layout n inputs outputs) (M : NativeWireGather.Layout m inputs outputs)
    (hInput : ∀ i, e (L.input i) = M.input i) (hOutput : ∀ j, e (L.output j) = M.output j)
    (hRoute : L.route = M.route) :
    Steane.embedCircuit e (NativeWireGather.circuit L) = NativeWireGather.circuit M := by
  rw [NativeWireGather.circuit_eq_templates,NativeWireGather.circuit_eq_templates,cvqcPrivate13_nativeSourceEmbedCircuit_flatMap]
  apply List.flatMap_congr
  intro j _
  rw [← hRoute]
  cases hj : L.route j with
  | none => rfl
  | some i =>
    change Steane.embedCircuit e (Steane.embedCircuit
      (NativeWireGather.pairEmbedding (L.input i) (L.output j) (L.disjoint i j)) NativeWireGather.copyTemplate) =
      Steane.embedCircuit (NativeWireGather.pairEmbedding (M.input i) (M.output j) (M.disjoint i j)) NativeWireGather.copyTemplate
    rw [NativeWireGather.copyTemplate_embed,NativeWireGather.copyTemplate_embed]
    change [[Instr.cnot (e (L.input i)) (e (L.output j)) (fun h => L.disjoint i j (e.injective h))]] = _
    simp only [hInput,hOutput]

/-- The actual retained call factors at its original encrypted reply.
Only the genuine first prover response uses the selected ciphertext.
The recorded copy, native word, reconstructed label and reserved
second response form one common continuation. -/
theorem nativeSourceTapeFixedRetainedWord_cut {n tape : ℕ} (first next : RoundStep n) (msg : Str)
    (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) :
    let m := regularTagWidth n
    let core := (regularTagInputWire n).trans (coreWire m tape)
    let dst := firstRaw.trans (packetWire m tape)
    let hDisjoint : ∀ i j, core i ≠ dst j := by
      intro i j h
      have hFit : (regularTagInputWire n i).val < m := (regularTagInputWire n i).isLt
      have hVal := congrArg Fin.val h
      change (regularTagInputWire n i).val = m+(firstRaw j).val at hVal
      omega
    let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core first.outW dst hDisjoint)
    nativeSourceTapeFixedRetainedWord first next msg anchor word firstRaw answer secondRaw =
      Steane.embedCircuit core (first.nativeResponse msg) ++ copy ++
        nativeSourceTapeRetainedWord next anchor word answer secondRaw := by
  intro m core dst hDisjoint copy
  let e := sourceTapeChartPlacement (regularTagInputWire n) tape
  have hCore : (coreWire n tape).trans e = core := by
    apply Function.Embedding.ext
    exact sourceTapeChartPlacement_data (regularTagInputWire n)
  have hCopy : Steane.embedCircuit e (NativeWireGather.circuit (reportIntoTapeLayout first.outW firstRaw)) = copy :=
    nativeSourceWireGather_embed e (reportIntoTapeLayout first.outW firstRaw)
      (nativeSourceSelectedReplyLayout core first.outW dst hDisjoint)
      (sourceTapeChartPlacement_data (regularTagInputWire n))
      (fun j => sourceTapeChartPlacement_history (regularTagInputWire n) (firstRaw j)) rfl
  rw [nativeSourceTapeFixedRetainedWord,nativeSourceFixedReply]
  change Steane.embedCircuit e (Steane.embedCircuit (coreWire n tape) (first.nativeResponse msg) ++
    NativeWireGather.circuit (reportIntoTapeLayout first.outW firstRaw)) ++ _ = _
  rw [native_embedCircuit_append,native_embedCircuit_trans,hCore,hCopy]

private theorem cvqcPrivate13_nativeSourceWireGather_mixing {n inputs outputs : ℕ} (L : NativeWireGather.Layout n inputs outputs)
    (l : List (Instr n)) (hl : l ∈ NativeWireGather.circuit L) (g : Instr n) (hg : g ∈ l)
    (i : Fin n) (hMix : historyMixingWire g = some i) : i ∈ Set.range L.output := by
  rw [NativeWireGather.circuit_eq_templates] at hl
  obtain ⟨j,_,h⟩ := List.mem_flatMap.mp hl
  cases hj : L.route j with
  | none => simp only [hj,List.not_mem_nil] at h
  | some k =>
    simp only [hj,NativeWireGather.copyTemplate_embed,List.mem_singleton] at h
    subst l
    obtain rfl := List.mem_singleton.mp hg
    exact ⟨j,Option.some.inj hMix⟩

/-- The selected call's continuation keeps its copied first raw
reply. It can write only the live chart, the reconstructed label row,
and its own reserved second response row. -/
theorem nativeSourceTapeRetainedWord_preserves_tape {n tape : ℕ} (next : RoundStep n)
    (anchor : Fin 9) (word : Layered (regularTagWidth n)) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) (p : Fin tape)
    (hAnswer : p ∉ Set.range answer) (hSecond : p ∉ Set.range secondRaw) :
    ∀ l ∈ nativeSourceTapeRetainedWord next anchor word answer secondRaw,
      ∀ g ∈ l, historyMixingWire g ≠ some (packetWire (regularTagWidth n) tape p) := by
  intro l hl g hg hMix
  let m := regularTagWidth n
  let target := packetWire m tape p
  have hOff (j : Fin m) : coreWire m tape j ≠ target := by
    intro he
    have h := congrArg Fin.val he
    change j.val = m+p.val at h
    omega
  rw [nativeSourceTapeRetainedWord] at hl
  rcases List.mem_append.mp hl with hLive | hRest
  · obtain ⟨j,hj⟩ := embeddedSuffix_mixing_mem _ _ l hLive g hg _ hMix
    exact hOff j hj
  · rcases List.mem_append.mp hRest with hMove | hReply
    · rw [MarkedReentryLayout.moveLabel] at hMove
      rcases List.mem_append.mp hMove with hCopy | hClear
      · obtain ⟨j,hj⟩ := cvqcPrivate13_nativeSourceWireGather_mixing _ l hCopy g hg _ hMix
        exact hAnswer ⟨j,(packetWire m tape).injective hj⟩
      · obtain ⟨j,hj⟩ := cvqcPrivate13_nativeSourceWireGather_mixing _ l hClear g hg _ hMix
        exact hOff _ hj
    · exact nativeSourceFixedReply_preserves_tape (reentryResponseStep next anchor []) [] secondRaw p hSecond l hReply g hg hMix

/-- After growing to the final comparison chart, the full selected
retained stage still has the literal ciphertext response followed by
its original protected copy and the common physical word. -/
theorem nativeSourceTapeFixedRetainedWord_cut_placed {n m tape : ℕ} (chart : Fin (regularTagWidth n) ↪ Fin m)
    (first next : RoundStep n) (msg : Str) (anchor : Fin 9) (word : Layered (regularTagWidth n))
    (firstRaw : Fin first.outW.length ↪ Fin tape) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) :
    let live := (regularTagInputWire n).trans chart
    let core := live.trans (coreWire m tape)
    let before := sourceTapeChartPlacement live tape
    let after := sourceTapeChartPlacement chart tape
    let dst := firstRaw.trans (packetWire m tape)
    let hOff : ∀ i j, core i ≠ dst j := by
      intro i j h
      have hFit : (live i).val < m := (live i).isLt
      have hVal := congrArg Fin.val h
      change (live i).val = m+(firstRaw j).val at hVal
      omega
    let reply := placeSourceRound (coreWire n tape) first
    let copy := NativeWireGather.circuit (nativeSourceSelectedReplyLayout core first.outW dst hOff)
    Steane.embedCircuit after (nativeSourceTapeFixedRetainedWord first next msg anchor word firstRaw answer secondRaw) =
      Steane.embedCircuit before (reply.nativeResponse msg) ++ copy ++
        Steane.embedCircuit after (nativeSourceTapeRetainedWord next anchor word answer secondRaw) := by
  intro live core before after dst hOff reply copy
  let current := (regularTagInputWire n).trans (coreWire (regularTagWidth n) tape)
  let raw := firstRaw.trans (packetWire (regularTagWidth n) tape)
  have hDisjoint : ∀ i j, current i ≠ raw j := by
    intro i j h
    have hFit := (regularTagInputWire n i).isLt
    have hVal := congrArg Fin.val h
    change (regularTagInputWire n i).val = regularTagWidth n+(firstRaw j).val at hVal
    omega
  have hCore : current.trans after = core := by
    apply Function.Embedding.ext
    intro i
    exact sourceTapeChartPlacement_data chart (regularTagInputWire n i)
  have hBefore : (coreWire n tape).trans before = core := by
    apply Function.Embedding.ext
    intro i
    exact sourceTapeChartPlacement_data live i
  have hCopy : Steane.embedCircuit after (NativeWireGather.circuit (nativeSourceSelectedReplyLayout current first.outW raw hDisjoint)) =
      copy := by
    apply nativeSourceWireGather_embed
    · intro i
      exact congrArg (fun f : Fin n ↪ Fin (m+tape) => f i) hCore
    · intro j
      exact sourceTapeChartPlacement_history chart (firstRaw j)
    · rfl
  have hMono : StrictMono (coreWire n tape) := fun _ _ h => h
  have hReply : reply.nativeResponse msg = Steane.embedCircuit (coreWire n tape) (first.nativeResponse msg) :=
    placeSourceRound_nativeResponse (coreWire n tape) hMono first msg
  rw [nativeSourceTapeFixedRetainedWord_cut,native_embedCircuit_append,native_embedCircuit_append,
    native_embedCircuit_trans,hReply,native_embedCircuit_trans,hBefore,hCore,hCopy]

/-- The native selected suffix uses one label copy and clear, the
original extractor and reserved reply, and a bounded residual word. -/
theorem nativeSourceTapeRetainedWord_size_le {n tape : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (axes : SourceAxisRequest) (word : PublicSourceResidualWord) (answer : Fin 9 ↪ Fin tape)
    (secondRaw : Fin (reentryResponseStep next anchor []).outW.length ↪ Fin tape) :
    let second := reentryResponseStep next anchor []
    numInstr (nativeSourceTapeRetainedWord next anchor (word.circuit n axes) answer secondRaw) ≤
      numInstr (nativeMarkedExtraction next anchor)+48904+18+regularTagWidth n+numInstr second.circ+second.outW.length := by
  intro second
  have hAppend {k : ℕ} (U V : Layered k) : numInstr (U++V) = numInstr U+numInstr V := by simp [numInstr]
  have hMove : numInstr (nativeSourceTapeReentryLayout n tape answer).moveLabel ≤ 18 := by
    rw [MarkedReentryLayout.moveLabel,hAppend]
    exact Nat.add_le_add (NativeWireGather.circuit_numInstr_le _) (NativeWireGather.circuit_numInstr_le _)
  have hReply := nativeSourceFixedReply_size (reentryResponseStep next anchor []) [] secondRaw
  change _ ≤ regularTagWidth n+numInstr second.circ+second.outW.length at hReply
  have hWord := word.circuit_size_le (n := n) axes
  rw [nativeSourceTapeRetainedWord,hAppend,NativeRoutedLookup.embedCircuit_numInstr,hAppend,hAppend]
  omega

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSavedPhaseAverage


set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 4800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhaseBranchKet nativeMarkedSecondLinear

/-- The exact two-round saved polarized ket with the original cipher
amplitude. It applies the genuine reserved response after reentry. -/
noncomputable def nativeSourceSavedPhaseOutput {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (pair : Fin 3) (z : Fin 4) (r : SourceRecord S κ L first) (raw : Qubits next.outW.length)
    (ψ : QState n) : QState (regularTagWidth n) :=
  nativeMarkedSecondLinear next anchor [] raw
    (nativeSourcePhaseBranchKet S κ L first next anchor axes decode pair z r ψ ∘ retainedLayoutBasis n)

/-- The two original raw replies, resolved over the original ciphertext
coins, give the saved phase's density on the verifier label sectors. -/
noncomputable def nativeSourceSavedPhaseLabelDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k)) :
    List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ :=
  ∑ r : SourceRecord S κ L first, ∑ raw : Qubits next.outW.length,
    let v := preparationBits (oldSourceLabel S κ L first axes decode r)
    let φ := nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z r raw ψ
    nativeSourceLabelDyad (n := n) (k+1) (labels ++ [v]) φ

/-- The saved phase's original coin distribution gives the exact
mixture of its normalized physical fixed-cipher calls. -/
theorem nativeSourceSavedPhase_average {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4)
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a u raw, (T a).label ((T a).call.record (e a (u,raw))) =
      preparationBits (oldSourceLabel S κ L first axes decode (a.1,a.2,u)))
    (hKet : ∀ a u raw, (T a).call.ket (e a (u,raw)) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
      nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z (a.1,a.2,u) raw ψ) :
    let x := Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))
    nativeSourceSavedPhaseLabelDensity k S κ L first next anchor axes decode pair z labels ψ =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun labels raw => labels ++ [(T a).label ((T a).call.record raw)]) x := by
  intro x
  let C := RSPAttemptCipherCoins S κ L
  let E : (C × Qubits first.outW.length) ≃ SourceRecord S κ L first := Equiv.prodAssoc _ _ _
  let R := Qubits first.outW.length × Qubits next.outW.length
  let value (r : SourceRecord S κ L first) (raw : Qubits next.outW.length) :=
    let v := preparationBits (oldSourceLabel S κ L first axes decode r)
    let φ := nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z r raw ψ
    nativeSourceLabelDyad (n := n) (k+1) (labels ++ [v]) φ
  calc
    _ = ∑ a : C, ∑ r : R, value (E (a,r.1)) r.2 := by
      change (∑ r : SourceRecord S κ L first, ∑ raw : Qubits next.outW.length, value r raw) = _
      rw [← E.sum_comp (fun r => ∑ raw, value r raw),Fintype.sum_prod_type]
      exact Finset.sum_congr rfl fun a _ => (Fintype.sum_prod_type (fun r : R => value (E (a,r.1)) r.2)).symm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      let label (r : R) := labels ++ [preparationBits (oldSourceLabel S κ L first axes decode (E (a,r.1)))]
      let branch (r : R) := nativeSourceSavedPhaseOutput S κ L first next anchor axes decode pair z (E (a,r.1)) r.2 ψ
      have hRead (r : R) : label r = labels ++ [(T a).label ((T a).call.record (e a r))] :=
        congrArg (fun b => labels ++ [b]) (hLabel a r.1 r.2).symm
      refine (T a).call.publicDensityStep_weighted (e a) (fun prev r => prev ++ [(T a).label ((T a).call.record r)])
        labels ψ (nativeSourceCipherWeight S κ L) label branch hRead fun r => ?_
      have hk := hKet a r.1 r.2
      exact (nativeSourcePhaseCipherDyad S κ L (branch r)).trans (congrArg
        (fun φ => nativeSourceCipherWeight S κ L • Matrix.vecMulVec φ (star φ)) hk.symm)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceSelectedWordPaths


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8800

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

private noncomputable def cvqcPrivate15_nativeRectangularSandwich {d e : Type*} [Fintype d] [Fintype e]
    (M : Matrix d e ℂ) : Matrix e e ℂ →ₗ[ℝ] Matrix d d ℂ :=
  (mulRightLinearMap d ℝ Mᴴ).comp (mulLeftLinearMap e ℝ M)

private theorem cvqcPrivate15_nativeRectangularSandwich_apply {d e : Type*} [Fintype d] [Fintype e]
    (M : Matrix d e ℂ) (X : Matrix e e ℂ) : cvqcPrivate15_nativeRectangularSandwich M X = M*X*Mᴴ := rfl

/-- Put the physical selected word's outcome blocks on the same
chronological chart used by the remaining original source. -/
noncomputable def nativeSourceWordPublicTransform {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (word : PublicSourceResidualWord) (question : Question 9) :
    NativeSourcePublicState n k →ₗ[ℝ] NativeSourcePublicState n (k+1) :=
  let w := nativeSourceWidth n k
  let e := (retainedLayoutBasis w).symm
  Finsupp.lsum ℝ fun history =>
    ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9,
      let packet := nativeSourceOriginalPacket S κ L first question r
      let K := (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis w) id
      (Finsupp.lsingle (history++[(packet.1,packet.2,v)])).comp
        ((Matrix.reindexLinearEquiv ℝ ℂ e e).toLinearMap.comp
          ((markedAnswerRead v).comp ((nativeWordChannel (word.circuit w axes)).comp (cvqcPrivate15_nativeRectangularSandwich K))))

/-- The verified selected score inserts the physical word transform at
the original source cut on all incoming protected public histories. -/
theorem nativeSourceCutWordValue_eq_transform {n k : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (reference : Question 9) (x : NativeSourcePublicState n k)
    (finish : NativeSourcePublicState n (k+1) →ₗ[ℝ] ℝ)
    (word : PublicSourceResidualWord) (question : Question 9)
    (hq : question = reference ∨ ∃ W, question = preparationQuestion 9 W) :
    nativeSourceCutWordValue S κ L first next anchor axes reference x finish word question =
      finish (nativeSourceWordPublicTransform k S κ L first next anchor axes word question x) := by
  rw [nativeSourceCutWordValue_eq_records S κ L first next anchor axes reference x finish word question hq]
  simp only [nativeSourceWordPublicTransform,Finsupp.lsum_apply,Finsupp.sum,LinearMap.sum_apply,map_sum,
    LinearMap.comp_apply,Finsupp.lsingle_apply,cvqcPrivate15_nativeRectangularSandwich_apply,
    LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv]

/-- The selected physical word records the original packet and raw
reply, then copies and clears the reconstructed label. Its kets are
unnormalized by exactly the original key and encryption weights. -/
noncomputable def nativeSourceWordKetStep {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (word : PublicSourceResidualWord) (question : Question 9) :
    NativeSourceKetHistory n k →ₗ[ℝ] NativeSourceKetHistory n (k+1) :=
  let w := nativeSourceWidth n k
  Finsupp.linearCombination ℝ fun p => ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9,
    let packet := nativeSourceOriginalPacket S κ L first question r
    let K := (retainedRecordOperator S κ L first next anchor question r).submatrix (retainedLayoutBasis w) id
    let φ := retainedRecordedKet v (runLayered (word.circuit w axes) (K *ᵥ p.2))
    Finsupp.single (p.1++[(packet.1,packet.2,v)],φ ∘ retainedLayoutBasis w) 1

theorem nativeSourceKetDensity_word {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (word : PublicSourceResidualWord) (question : Question 9) (x : NativeSourceKetHistory n k) :
    nativeSourceKetDensity n (k+1) (nativeSourceWordKetStep k S κ L first next anchor axes word question x) =
      nativeSourceWordPublicTransform k S κ L first next anchor axes word question (nativeSourceKetDensity n k x) := by
  induction x using Finsupp.induction_linear with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add,hx,hy]
  | single p c =>
    simp only [nativeSourceWordKetStep,nativeSourceKetDensity,Finsupp.linearCombination_single,map_smul]
    apply congrArg (fun ρ : NativeSourcePublicState n (k+1) => c • ρ)
    rw [nativeSourceWordPublicTransform,Finsupp.lsum_single]
    simp only [map_sum,LinearMap.sum_apply,LinearMap.comp_apply,Finsupp.lsingle_apply,
      cvqcPrivate15_nativeRectangularSandwich_apply,LinearEquiv.coe_coe,Matrix.coe_reindexLinearEquiv,
      Finsupp.linearCombination_single,one_smul,Matrix.mul_vecMulVec,Matrix.vecMulVec_mul,← Matrix.star_mulVec,
      nativeWordChannel_dyad,markedAnswerRead_apply,retainedAnswerBlock_vecMulVec]
    rfl

/-- The selected original residual equals the signed public score
of complete physical word paths, with every previous and subsequent
normalized phase and both original responses in the same chronology. -/
theorem nativeSourceOriginalWindows_selected_wordPaths
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (windows : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (retained : ∀ i : Fin windows.before.length, NativeSourcePublicState P.n i.val →ₗ[ℝ] NativeSourcePublicState P.n (i.val+1))
    (paths : ∀ i : Fin windows.before.length, NativeSourceKetHistory P.n i.val →ₗ[ℝ] NativeSourceKetHistory P.n (i.val+1))
    (hPaths : ∀ i x, nativeSourceKetDensity P.n (i.val+1) (paths i x) = retained i (nativeSourceKetDensity P.n i.val x))
    (axes : ℕ → SourceAxisRequest) (reference : Question 9) (j : Fin windows.before.length)
    (finish : NativeSourcePublicState P.n windows.before.length →ₗ[ℝ] ℝ) :
    let first := nativeOriginalRetainedStep P windows false
    let next := nativeOriginalRetainedStep P windows true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let R := nativeSourceResidualTransform S κ L first next choose j.val
    let test (word : PublicSourceResidualWord) (q : Question 9) :=
      nativeSourceWordKetStep j.val S κ L (first j.val) (next j.val) (anchor j.val) (axes j.val) word q
    finish (nativeSourceOriginalWindows P S κ L (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request
      (Function.update retained j R)) =
      publicSourceResidualScore (fun w q => finish (nativeSourceKetDensity P.n windows.before.length
        (nativeSourceWindowKetPaths P S κ L windows anchor decode request ψ (Function.update paths j (test w q)))))
        (axes j.val) reference := by
  intro first next choose R test
  obtain ⟨x,tail,hCut,hScore⟩ := nativeSourceOriginalWindows_selected_residual_wordScore P S κ L
    (Matrix.vecMulVec ψ (star ψ)) windows anchor decode request retained axes reference j finish
  rw [hScore]
  apply publicSourceResidualScore_congr
  intro w q hq
  let D := nativeSourceWordPublicTransform j.val S κ L (first j.val) (next j.val) (anchor j.val) (axes j.val) w q
  rw [nativeSourceCutWordValue_eq_transform S κ L (first j.val) (next j.val) (anchor j.val) (axes j.val)
    reference x _ w q hq]
  have hRefine (i : Fin windows.before.length) (z : NativeSourceKetHistory P.n i.val) :
      nativeSourceKetDensity P.n (i.val+1) (Function.update paths j (test w q) i z) =
        Function.update retained j D i (nativeSourceKetDensity P.n i.val z) := by
    by_cases hi : i = j
    · subst i
      rw [Function.update_self,Function.update_self]
      exact nativeSourceKetDensity_word j.val S κ L (first j.val) (next j.val) (anchor j.val) (axes j.val) w q z
    · rw [Function.update_of_ne hi,Function.update_of_ne hi]
      exact hPaths i z
  rw [nativeSourceWindowKetPaths_density P S κ L windows anchor decode request ψ
    (Function.update paths j (test w q)) (Function.update retained j D) hRefine,hCut]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceStoppedTapePayoff


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.HNTest.NativeLabel

open FiniteDyadicRounding
open scoped Classical

/-- The tape contributes to the stopped remainder only when it has the
designated number of marks and every marked position supplies a family. -/
noncomputable def nativeStoppedTapePayoff {K : ℕ} (d : ℕ)
    (payoff : (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → ℝ)
    (tape : Fin K → Bool × Option SourceDefectFamily) : ℝ :=
  let A := Finset.univ.filter fun i => (tape i).1 = true
  if A.card = d then
    if h : ∀ i : ↥A, (tape i.val).2.isSome = true then
      payoff A (fun i => (tape i.val).2.get (h i))
    else 0
  else 0

private theorem cvqcPrivate16_nativeStoppedTapePayoff_sum {K : ℕ} (d : ℕ)
    (payoff : (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → ℝ)
    (tape : Fin K → Bool × Option SourceDefectFamily) :
    nativeStoppedTapePayoff d payoff tape =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily,
        if (∀ i, (tape i).1 = decide (i ∈ A)) ∧ (∀ i : ↥A, (tape i.val).2 = some (f i)) then
          payoff A f else 0 := by
  let A := Finset.univ.filter fun i : Fin K => (tape i).1 = true
  have hMark (B : Finset (Fin K)) : (∀ i, (tape i).1 = decide (i ∈ B)) ↔ A = B := by
    constructor
    · intro h
      ext i
      simp only [A,Finset.mem_filter,Finset.mem_univ,true_and,h i,decide_eq_true_eq]
    · rintro rfl i
      cases h : (tape i).1 <;> simp [A,h]
  let sets := (Finset.univ : Finset (Fin K)).powersetCard d
  have hIn : A ∈ sets ↔ A.card = d := by simp [sets,Finset.mem_powersetCard]
  simp only [hMark]
  by_cases hSize : A.card = d
  · rw [Finset.sum_eq_single A]
    · simp only [true_and,nativeStoppedTapePayoff,A,if_pos hSize]
      by_cases hDraw : ∀ i : ↥A, (tape i.val).2.isSome = true
      · rw [dif_pos hDraw]
        let f : ↥A → SourceDefectFamily := fun i => (tape i.val).2.get (hDraw i)
        have hF (i : ↥A) : (tape i.val).2 = some (f i) := (Option.some_get (hDraw i)).symm
        rw [Finset.sum_eq_single f,if_pos hF]
        · intro g _ hg
          apply if_neg
          intro h
          apply hg
          funext i
          exact Option.some.inj ((h i).symm.trans (hF i))
        · simp
      · rw [dif_neg hDraw]
        symm
        apply Finset.sum_eq_zero
        intro g _
        apply if_neg
        intro h
        exact hDraw (fun i => by simp [h i])
    · intro B _ hB
      simp [show A ≠ B from Ne.symm hB]
    · exact fun h => (h (hIn.mpr hSize)).elim
  · simp only [nativeStoppedTapePayoff,A,if_neg hSize]
    symm
    apply Finset.sum_eq_zero
    intro B hB
    have hNe : A ≠ B := fun he => hSize (hIn.mp (he.symm ▸ hB))
    change (∑ f : ↥B → SourceDefectFamily,
      if A = B ∧ (∀ i : ↥B, (tape i.val).2 = some (f i)) then payoff B f else 0) = 0
    simp only [hNe,false_and,if_false,Finset.sum_const_zero]

/-- Averaging the same stopped payoff over the normalized tape exactly
recovers the absolute source-expansion coefficients. -/
theorem nativeStoppedTapePayoff_exact_expectation {K : ℕ} (d : ℕ) (r : ℝ)
    (payoff : (A : Finset (Fin K)) → (↥A → SourceDefectFamily) → ℝ) :
    (∑ tape : Fin K → Bool × Option SourceDefectFamily,
      (∏ i, sourceMarkCoin r (tape i).1 * sourceDefectFamilyLaw (tape i).2) *
        nativeStoppedTapePayoff d payoff tape) =
      ∑ A ∈ (Finset.univ : Finset (Fin K)).powersetCard d, ∑ f : ↥A → SourceDefectFamily,
        (r^d * (1-r)^(K-d) / (63 : ℝ)^d) * |∏ i : ↥A, sourceDefectCoefficient (f i)| * payoff A f := by
  let p (tape : Fin K → Bool × Option SourceDefectFamily) :=
    ∏ i, sourceMarkCoin r (tape i).1 * sourceDefectFamilyLaw (tape i).2
  simp_rw [cvqcPrivate16_nativeStoppedTapePayoff_sum,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro A hA
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro f _
  let left (tape : Fin K → Bool × Option SourceDefectFamily) := p tape *
    (if (∀ i, (tape i).1 = decide (i ∈ A)) ∧ (∀ i : ↥A, (tape i.val).2 = some (f i)) then payoff A f else 0)
  let right (pair : (Fin K → Bool) × (Fin K → Option SourceDefectFamily)) :=
    p (fun i => (pair.1 i,pair.2 i)) *
      (if (∀ i, pair.1 i = decide (i ∈ A)) ∧ (∀ i : ↥A, pair.2 i.val = some (f i)) then payoff A f else 0)
  have he : (∑ tape, left tape) = ∑ pair, right pair :=
    Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow (Fin K) (fun _ => Bool) (fun _ => Option SourceDefectFamily))
      left right (fun _ => rfl)
  change (∑ tape, left tape) = _
  rw [he,Fintype.sum_prod_type_right]
  simp only [right]
  have hInner (families : Fin K → Option SourceDefectFamily) :
      (∑ marks : Fin K → Bool, p (fun i => (marks i,families i)) *
        (if (∀ i, marks i = decide (i ∈ A)) ∧ (∀ i : ↥A, families i.val = some (f i)) then
          payoff A f else 0)) =
        (if ∀ i : ↥A, families i.val = some (f i) then
          (∏ i : Fin K, sourceMarkCoin r (decide (i ∈ A)) * sourceDefectFamilyLaw (families i))
        else 0) * payoff A f := by
    let marks (i : Fin K) := decide (i ∈ A)
    by_cases h : ∀ i : ↥A, families i.val = some (f i)
    · rw [if_pos h,Finset.sum_eq_single marks]
      · rw [if_pos (show (∀ i, marks i = decide (i ∈ A)) ∧
          (∀ i : ↥A, families i.val = some (f i)) from ⟨fun _ => rfl,h⟩)]
      · intro other _ ho
        rw [if_neg (fun he => ho (funext he.1)),mul_zero]
      · simp
    · have hNo (marks : Fin K → Bool) : ¬((∀ i, marks i = decide (i ∈ A)) ∧
          (∀ i : ↥A, families i.val = some (f i))) := fun he => h he.2
      simp only [if_neg h,if_neg (hNo _),mul_zero,zero_mul,Finset.sum_const_zero]
  simp_rw [hInner,← Finset.sum_mul]
  rw [nativeStoppedMarkedTape_mass A (Finset.mem_powersetCard.mp hA).2 f r]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeOrderedCut


set_option autoImplicit false
set_option maxHeartbeats 1250000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

/-- Extending the live chart and allocating a local tape block commute.
The earlier attempts therefore occupy the same physical addresses at
the selected cutoff and at the end of the full source schedule. -/
theorem nativeSourceTapeSlicePlacement_comp_chart {n m size tape : ℕ} (chart : Fin n ↪ Fin m)
    (slot : Fin size ↪ Fin tape) :
    (nativeSourceTapeSlicePlacement n slot).trans (sourceTapeChartPlacement chart tape) =
      (sourceTapeChartPlacement chart size).trans (nativeSourceTapeSlicePlacement m slot) := by
  apply Function.Embedding.ext
  intro i
  refine Fin.addCases ?_ ?_ i
  · intro j
    change sourceTapeChartPlacement chart tape (nativeSourceTapeSlicePlacement n slot (coreWire n size j)) =
      nativeSourceTapeSlicePlacement m slot (sourceTapeChartPlacement chart size (coreWire n size j))
    rw [nativeSourceTapeSlicePlacement_core,sourceTapeChartPlacement_data,sourceTapeChartPlacement_data,nativeSourceTapeSlicePlacement_core]
  · intro j
    change sourceTapeChartPlacement chart tape (nativeSourceTapeSlicePlacement n slot (packetWire n size j)) =
      nativeSourceTapeSlicePlacement m slot (sourceTapeChartPlacement chart size (packetWire n size j))
    rw [nativeSourceTapeSlicePlacement_packet,sourceTapeChartPlacement_history,sourceTapeChartPlacement_history,nativeSourceTapeSlicePlacement_packet]

/-- A fixed advice stage compiled at its original time agrees exactly
with its placement on the larger chart after the selected response. -/
theorem NativeSourceLocalCall.placed_circuit_grow {before after n m size tape : ℕ}
    (T : NativeSourceLocalCall before after size) (early : Fin after ↪ Fin n) (late : Fin n ↪ Fin m)
    (slot : Fin size ↪ Fin tape) :
    Steane.embedCircuit (sourceTapeChartPlacement late tape) (T.placed early slot).circuit =
      (T.placed (early.trans late) slot).circuit := by
  change Steane.embedCircuit (sourceTapeChartPlacement late tape)
    (Steane.embedCircuit (nativeSourceTapeSlicePlacement n slot) (Steane.embedCircuit (sourceTapeChartPlacement early size) T.circuit)) =
    Steane.embedCircuit (nativeSourceTapeSlicePlacement m slot) (Steane.embedCircuit (sourceTapeChartPlacement (early.trans late) size) T.circuit)
  rw [native_embedCircuit_trans (nativeSourceTapeSlicePlacement n slot) (sourceTapeChartPlacement late tape),
    nativeSourceTapeSlicePlacement_comp_chart,
    ← native_embedCircuit_trans (sourceTapeChartPlacement late size) (nativeSourceTapeSlicePlacement m slot),
    native_embedCircuit_trans (sourceTapeChartPlacement early size) (sourceTapeChartPlacement late size),sourceTapeChartPlacement_comp]

/-- The tape initialization follows the same protected coordinates
when the comparison grows the live source chart. -/
theorem nativeSourceTapeInitialize_grow {n m tape : ℕ} (chart : Fin n ↪ Fin m) (a : Qubits tape) :
    Steane.embedCircuit (sourceTapeChartPlacement chart tape) (nativeSourceTapeInitialize (n := n) a) =
      nativeSourceTapeInitialize (n := m) a := by
  rw [nativeSourceTapeInitialize,nativeSourceTapeInitialize,native_embedCircuit_trans]
  congr 1
  exact Function.Embedding.ext fun j => sourceTapeChartPlacement_history chart j

/-- Compile the exact original prefix on the live chart at the chosen
cut, including the one common private tape initialization. -/
noncomputable def nativeSourceTapeOrderedPrefix {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m) (a : Qubits tape) : Layered (m+tape) :=
  nativeSourceTapeInitialize a ++ (List.finRange cut.val).flatMap (fun j =>
    let i := Fin.castLE cut.isLt.le j
    ((T i).placed (chart j) (slot i)).circuit)

/-- The selected circuit's prefix is exactly the prefix of the already
placed native schedule. Growing to the final chart changes addresses
in the expected way and leaves the ordered protected tape intact. -/
theorem nativeSourceTapeOrderedPrefix_embed {N m final tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (early : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m)
    (late : ∀ i : Fin (N+1), Fin (live i) ↪ Fin final) (e : Fin m ↪ Fin final)
    (hChart : ∀ j, (early j).trans e = late (Fin.castLE cut.isLt.le j).succ) (a : Qubits tape) :
    let ss := List.ofFn fun i => (T i).placed (late i.succ) (slot i)
    Steane.embedCircuit (sourceTapeChartPlacement e tape) (nativeSourceTapeOrderedPrefix live width T slot cut early a) =
      nativeSourceTapeInitialize a ++ (ss.take cut.val).flatMap NativeSourceRecordedStage.circuit := by
  intro ss
  let beforeCalls (j : Fin cut.val) :=
    let i := Fin.castLE cut.isLt.le j
    (T i).placed (late i.succ) (slot i)
  have hTake : ss.take cut.val = List.ofFn beforeCalls := by
    apply List.ext_getElem
    · simp only [ss,List.length_take,List.length_ofFn,Nat.min_eq_left cut.isLt.le]
    · intro j h1 h2
      simp only [ss,List.getElem_take,List.getElem_ofFn,beforeCalls]
      rfl
  let placement := sourceTapeChartPlacement e tape
  have hFlatMap (f : Fin cut.val → Layered (m+tape)) (l : List (Fin cut.val)) :
      Steane.embedCircuit (sourceTapeChartPlacement e tape) (l.flatMap f) =
        l.flatMap (fun i => Steane.embedCircuit (sourceTapeChartPlacement e tape) (f i)) := by
    induction l with
    | nil => rfl
    | cons i l ih => rw [List.flatMap_cons,List.flatMap_cons,native_embedCircuit_append,ih]
  rw [nativeSourceTapeOrderedPrefix,native_embedCircuit_append,nativeSourceTapeInitialize_grow,hFlatMap,hTake]
  congr 1
  have hList : List.ofFn beforeCalls = (List.finRange cut.val).map beforeCalls := by
    apply List.ext_getElem
    · simp
    · intro j h1 h2
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_finRange]
      congr
  rw [hList,List.flatMap_map]
  apply List.flatMap_congr
  intro j _
  change Steane.embedCircuit placement ((T (Fin.castLE cut.isLt.le j)).placed (early j) (slot (Fin.castLE cut.isLt.le j))).circuit = _
  rw [NativeSourceLocalCall.placed_circuit_grow,hChart]

/-- A fresh selected raw row is outside all earlier physical stages
and remains blank through the actual prepared cutoff. -/
theorem nativeSourceTapeOrderedPrefix_preserves_blank {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m) (a : Qubits tape)
    (p : Fin tape) (hBlank : a p = false) (hApart : ∀ i : Fin N, i.val < cut.val → p ∉ Set.range (slot i)) :
    ∀ l ∈ nativeSourceTapeOrderedPrefix live width T slot cut chart a,
      ∀ g ∈ l, historyMixingWire g ≠ some (packetWire m tape p) := by
  intro l hl g hg
  rw [nativeSourceTapeOrderedPrefix] at hl
  rcases List.mem_append.mp hl with hSeed | hCalls
  · exact nativeSourceTapeInitialize_preserves_blank a p hBlank l hSeed g hg
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp hCalls
    let i := Fin.castLE cut.isLt.le j
    exact nativeSourceTapePlacedStage_preserves_unallocated (chart j) (slot i) (T i).circuit p
      (hApart i j.isLt) l hj g hg

/-- Substituting the retained word at the selected occurrence never
changes any earlier physical circuit in the completed prefix. -/
theorem nativeSourceTapeOrderedPrefix_update {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m) (a : Qubits tape)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut)) :
    nativeSourceTapeOrderedPrefix live width (Function.update T cut selected) slot cut chart a =
      nativeSourceTapeOrderedPrefix live width T slot cut chart a := by
  unfold nativeSourceTapeOrderedPrefix
  congr 1
  apply List.flatMap_congr
  intro j _
  have hj : Fin.castLE cut.isLt.le j ≠ cut := by
    intro he
    have h := congrArg Fin.val he
    exact (Nat.ne_of_lt j.isLt) h
  simp only [Function.update_of_ne hj]

/-- The complete tail contains only the subsequent original attempts,
so its physical gates are independent of the selected ciphertext. -/
theorem nativeSourceTapeOrderedTail_update {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut)) :
    (List.ofFn (fun i => ((Function.update T cut selected i).placed (chart i.succ) (slot i)))).drop (cut.val+1) =
      (List.ofFn (fun i => ((T i).placed (chart i.succ) (slot i)))).drop (cut.val+1) := by
  apply List.ext_getElem
  · simp only [List.length_drop,List.length_ofFn]
  · intro j h1 h2
    simp only [List.getElem_drop,List.getElem_ofFn]
    have hNe (h : cut.val+1+j < N) : (⟨cut.val+1+j,h⟩ : Fin N) ≠ cut := by
      intro he
      have eq := congrArg Fin.val he
      change cut.val+1+j = cut.val at eq
      omega
    simp only [Function.update_of_ne (hNe (by simp only [List.length_drop,List.length_ofFn] at h1; omega))]

/-- Every later original source stage uses a tape slice disjoint from
the selected ciphertext response. Its raw copied bits stay protected. -/
theorem nativeSourceTapeOrderedTail_preserves_cut {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N) (chart : ∀ i, Fin (live i) ↪ Fin m)
    (hApart : ∀ i j, i ≠ j → ∀ p, slot i p ∉ Set.range (slot j)) (p : Fin (width cut)) :
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))
    ∀ l ∈ (ss.drop (cut.val+1)).flatMap NativeSourceRecordedStage.circuit,
      ∀ g ∈ l, historyMixingWire g ≠ some (packetWire m tape (slot cut p)) := by
  intro ss l hl g hg
  obtain ⟨s,hs,hL⟩ := List.mem_flatMap.mp hl
  obtain ⟨j,hj,hS⟩ := List.mem_iff_getElem.mp hs
  have hIndex : cut.val+1+j < N := by
    simp only [ss,List.length_drop,List.length_ofFn] at hj
    omega
  let i : Fin N := ⟨cut.val+1+j,hIndex⟩
  have hEq : (T i).placed (chart i.succ) (slot i) = s := by
    simpa only [ss,List.getElem_drop,List.getElem_ofFn,i] using hS
  rw [← hEq] at hL
  have hNe : cut ≠ i := by
    intro eq
    have he := congrArg Fin.val eq
    change cut.val = cut.val+1+j at he
    omega
  exact nativeSourceTapePlacedStage_preserves_unallocated (chart i.succ) (slot i) (T i).circuit (slot cut p)
    (hApart cut i hNe p) l hL g hg

/-- Change only the chosen original retained operation in the complete
chronological circuit, preserving both its actual prefix and its tail. -/
theorem nativeSourceTapeOrderedStages_update {N m tape : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (slot : ∀ i : Fin N, Fin (width i) ↪ Fin tape) (cut : Fin N)
    (chart : ∀ i, Fin (live i) ↪ Fin m)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut)) :
    let ss := List.ofFn (fun i => (T i).placed (chart i.succ) (slot i))
    let switched := List.ofFn (fun i => (Function.update T cut selected i).placed (chart i.succ) (slot i))
    switched = ss.take cut.val ++ (selected.placed (chart cut.succ) (slot cut))::ss.drop (cut.val+1) := by
  intro ss switched
  have hFit : cut.val < switched.length := by simp [switched]
  have hPrefix : switched.take cut.val = ss.take cut.val := by
    apply List.ext_getElem
    · simp only [ss,switched,List.length_take,List.length_ofFn]
    · intro j h1 h2
      simp only [ss,switched,List.getElem_take,List.getElem_ofFn]
      have hj : j < cut.val := by
        simp only [switched,List.length_take,List.length_ofFn,Nat.min_eq_left cut.isLt.le] at h1
        exact h1
      have hNe (h : j < N) : (⟨j,h⟩ : Fin N) ≠ cut := fun eq => (Nat.ne_of_lt hj) (congrArg Fin.val eq)
      simp only [Function.update_of_ne (hNe (hj.trans cut.isLt))]
  have hTail : switched.drop (cut.val+1) = ss.drop (cut.val+1) :=
    nativeSourceTapeOrderedTail_update live width T slot cut chart selected
  have hCut : switched[cut.val] = selected.placed (chart cut.succ) (slot cut) := by
    simp only [switched,List.getElem_ofFn]
    change (Function.update T cut selected cut).placed (chart cut.succ) (slot cut) = _
    rw [Function.update_self]
  have hSplit : switched = switched.take cut.val ++ switched[cut.val]::switched.drop (cut.val+1) :=
    (List.take_append_drop cut.val switched).symm.trans
      (congrArg (switched.take cut.val ++ ·) (List.drop_eq_getElem_cons hFit))
  rw [hPrefix,hCut,hTail] at hSplit
  exact hSplit

/-- The selected packet enters its response gate word, leaving the
physical tape initialization independent of that packet. -/
theorem nativeSourceTapeOrderedSeed_update {N : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i)) (cut : Fin N)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut))
    (hSeed : selected.seed = (T cut).seed) :
    nativeSourceTapeSeed width (fun i => (Function.update T cut selected i).seed) =
      nativeSourceTapeSeed width (fun i => (T i).seed) := by
  apply congrArg (nativeSourceTapeSeed width)
  funext i
  by_cases h : i = cut
  · subst i
    rw [Function.update_self,hSeed]
  · rw [Function.update_of_ne h]

/-- The ciphertext-specific selected operation is inserted exactly once
between the physical preparation at the cut and the unchanged tail. -/
theorem nativeSourceTapeOrderedCircuit_atCut {N m final : ℕ} (live : Fin (N+1) → ℕ) (width : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLocalCall (live i.castSucc) (live i.succ) (width i))
    (cut : Fin N) (early : ∀ i : Fin cut.val, Fin (live (Fin.castLE cut.isLt.le i).succ) ↪ Fin m)
    (late : ∀ i : Fin (N+1), Fin (live i) ↪ Fin final) (e : Fin m ↪ Fin final)
    (hChart : ∀ j, (early j).trans e = late (Fin.castLE cut.isLt.le j).succ)
    (selected : NativeSourceLocalCall (live cut.castSucc) (live cut.succ) (width cut))
    (hSeed : selected.seed = (T cut).seed) :
    let tape := Fintype.card (NativeSourceTapeCells width)
    let slot := nativeSourceTapeSlice width
    let a := nativeSourceTapeSeed width (fun i => (T i).seed)
    let prepend := nativeSourceTapeOrderedPrefix live width T slot cut early a
    let tail := ((List.ofFn fun i => (T i).placed (late i.succ) (slot i)).drop (cut.val+1)).flatMap
      NativeSourceRecordedStage.circuit
    let mid := (selected.placed (late cut.succ) (slot cut)).circuit
    let switched := List.ofFn fun i => ((Function.update T cut selected i).placed (late i.succ) (slot i))
    nativeSourceTapeInitialize (n := final) (nativeSourceTapeSeed width (fun i => (Function.update T cut selected i).seed)) ++
      switched.flatMap NativeSourceRecordedStage.circuit =
      Steane.embedCircuit (sourceTapeChartPlacement e tape) prepend ++ (mid ++ tail) := by
  intro tape slot a prepend tail mid switched
  rw [nativeSourceTapeOrderedSeed_update live width T cut selected hSeed]
  have hSplit := nativeSourceTapeOrderedStages_update live width T slot cut late selected
  change switched = _ at hSplit
  rw [hSplit,List.flatMap_append,List.flatMap_cons,nativeSourceTapeOrderedPrefix_embed live width T slot cut early late e hChart a]
  simp only [a,mid,tail,List.append_assoc]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTapeOriginalSchedule


set_option autoImplicit false

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- The live source chart grows precisely at the actual retained calls
in the original attempt order. Tests and surplus preparations use the
same current chart. -/
def nativeSourceAttemptRank (windows : RSPKeepWindows) (i : ℕ) : ℕ :=
  ((windows.tagged.take i).filter Prod.snd).length

theorem nativeSourceAttemptRank_zero (windows : RSPKeepWindows) : nativeSourceAttemptRank windows 0 = 0 := rfl

theorem nativeSourceAttemptRank_mono (windows : RSPKeepWindows) : Monotone (nativeSourceAttemptRank windows) := by
  intro i j hij
  unfold nativeSourceAttemptRank
  exact ((List.take_isPrefix_take.mpr (Or.inl hij)).filter Prod.snd).length_le

theorem nativeSourceAttemptRank_succ (windows : RSPKeepWindows) (i : Fin windows.tagged.length) :
    nativeSourceAttemptRank windows (i.val+1) = nativeSourceAttemptRank windows i.val + (windows.tagged.get i).2.toNat := by
  rw [nativeSourceAttemptRank,List.take_succ_eq_append_getElem i.isLt,List.filter_append,List.length_append]
  change _ + ([windows.tagged.get i].filter Prod.snd).length = _
  cases h : (windows.tagged.get i).2 <;> simp [nativeSourceAttemptRank,List.get_eq_getElem] at h ⊢ <;> simp [h]

theorem nativeSourceAttemptRank_le (windows : RSPKeepWindows) (i : ℕ) :
    nativeSourceAttemptRank windows i ≤ windows.before.length := by
  have hLength : (windows.tagged.filter Prod.snd).length = windows.before.length := by
    have h := congrArg List.length windows.tagged_retained
    simpa only [List.length_map] using h
  rw [← hLength]
  exact ((List.take_sublist i windows.tagged).filter Prod.snd).length_le

theorem nativeSourceAttemptRank_final (windows : RSPKeepWindows) :
    nativeSourceAttemptRank windows windows.tagged.length = windows.before.length := by
  unfold nativeSourceAttemptRank
  rw [List.take_length]
  have h := congrArg List.length windows.tagged_retained
  simpa only [List.length_map] using h

theorem nativeSourceAttemptRank_literal_succ (choose : ℕ → Bool) (K N : ℕ)
    (i : Fin N) :
    let windows := rspSourceKeepWindows choose K N
    nativeSourceAttemptRank windows (i.val+1) = nativeSourceAttemptRank windows i.val +
      (decide (i.val ∈ rspKeptIndices choose K N)).toNat := by
  intro windows
  have hTags := rspSourceKeepWindows_tagged choose K N
  have hLength : windows.tagged.length = N := by simp only [windows,hTags,List.length_map,List.length_range]
  let j : Fin windows.tagged.length := Fin.cast hLength.symm i
  have hRank := nativeSourceAttemptRank_succ windows j
  have hRead : (windows.tagged.get j).2 = decide (i.val ∈ rspKeptIndices choose K N) := by
    change (windows.tagged[j.val]'j.isLt).2 = _
    simp only [windows,hTags,List.getElem_map,List.getElem_range,j,Fin.val_cast]
  rw [hRead] at hRank
  exact hRank

/-- The actual live register at any original attempt occupies its
chronological coordinates in the final retained chart. -/
def nativeSourceAttemptChart (n : ℕ) (windows : RSPKeepWindows) (i : ℕ) :
    Fin (nativeSourceWidth n (nativeSourceAttemptRank windows i)) ↪ Fin (nativeSourceWidth n windows.before.length) :=
  let k := nativeSourceAttemptRank windows i
  let extra := windows.before.length-k
  (nativeSourceFuturePlacement n k extra).trans (finCongr
    (congrArg (nativeSourceWidth n) (Nat.add_sub_of_le (nativeSourceAttemptRank_le windows i)))).toEmbedding

private theorem cvqcPrivate18_nativeSourceFuturePlacement_val (n k extra : ℕ) (j : Fin (nativeSourceWidth n k)) :
    (nativeSourceFuturePlacement n k extra j).val = j.val+extra*(headTagTail 9+2) := by
  induction extra with
  | zero => simp [nativeSourceFuturePlacement]
  | succ extra ih =>
    change (headTagTail 9+2)+(nativeSourceFuturePlacement n k extra j).val = j.val+(extra+1)*(headTagTail 9+2)
    rw [ih,Nat.add_mul,one_mul]
    omega

theorem nativeSourceAttemptChart_val (n : ℕ) (windows : RSPKeepWindows) (i : ℕ)
    (j : Fin (nativeSourceWidth n (nativeSourceAttemptRank windows i))) :
    (nativeSourceAttemptChart n windows i j).val = j.val+(windows.before.length-nativeSourceAttemptRank windows i)*(headTagTail 9+2) :=
  cvqcPrivate18_nativeSourceFuturePlacement_val n _ _ j

/-- Relative placement from any earlier original attempt to the
selected cutoff. The exact later retained count determines its shift. -/
def nativeSourceAttemptChartTo (n : ℕ) (windows : RSPKeepWindows) (i j : ℕ) (h : i ≤ j) :
    Fin (nativeSourceWidth n (nativeSourceAttemptRank windows i)) ↪
      Fin (nativeSourceWidth n (nativeSourceAttemptRank windows j)) :=
  let a := nativeSourceAttemptRank windows i
  let b := nativeSourceAttemptRank windows j
  (nativeSourceFuturePlacement n a (b-a)).trans (finCongr
    (congrArg (nativeSourceWidth n) (Nat.add_sub_of_le (nativeSourceAttemptRank_mono windows h)))).toEmbedding

theorem nativeSourceAttemptChartTo_val (n : ℕ) (windows : RSPKeepWindows) (i j : ℕ) (h : i ≤ j)
    (q : Fin (nativeSourceWidth n (nativeSourceAttemptRank windows i))) :
    (nativeSourceAttemptChartTo n windows i j h q).val =
      q.val+(nativeSourceAttemptRank windows j-nativeSourceAttemptRank windows i)*(headTagTail 9+2) :=
  cvqcPrivate18_nativeSourceFuturePlacement_val n _ _ q

theorem nativeSourceAttemptChartTo_trans_final (n : ℕ) (windows : RSPKeepWindows) (i j : ℕ) (h : i ≤ j) :
    (nativeSourceAttemptChartTo n windows i j h).trans (nativeSourceAttemptChart n windows j) = nativeSourceAttemptChart n windows i := by
  apply Function.Embedding.ext
  intro q
  apply Fin.ext
  change (nativeSourceAttemptChart n windows j (nativeSourceAttemptChartTo n windows i j h q)).val = _
  rw [nativeSourceAttemptChart_val,nativeSourceAttemptChartTo_val,nativeSourceAttemptChart_val]
  let a := nativeSourceAttemptRank windows i
  let b := nativeSourceAttemptRank windows j
  let c := windows.before.length
  let d := headTagTail 9+2
  change (q.val+(b-a)*d)+(c-b)*d = q.val+(c-a)*d
  have hab : a ≤ b := nativeSourceAttemptRank_mono windows h
  have hbc : b ≤ c := nativeSourceAttemptRank_le windows j
  have h := show (b-a)+(c-b) = c-a by omega
  rw [Nat.add_assoc,← Nat.add_mul,h]

theorem nativeSourceAttemptChart_stationary (n : ℕ) (windows : RSPKeepWindows) (i : Fin windows.tagged.length)
    (h : (windows.tagged.get i).2 = false) :
    let hRank : nativeSourceAttemptRank windows i.val = nativeSourceAttemptRank windows (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    ((finCongr (congrArg (nativeSourceWidth n) hRank)).toEmbedding.trans (nativeSourceAttemptChart n windows (i.val+1))) =
      nativeSourceAttemptChart n windows i.val := by
  intro hRank
  ext j
  rw [Function.Embedding.trans_apply,nativeSourceAttemptChart_val,nativeSourceAttemptChart_val]
  change j.val+_ = j.val+_
  exact congrArg (fun k => j.val+(windows.before.length-k)*(headTagTail 9+2)) hRank.symm

theorem nativeSourceAttemptChart_growing (n : ℕ) (windows : RSPKeepWindows) (i : Fin windows.tagged.length)
    (h : (windows.tagged.get i).2 = true) :
    let hRank : nativeSourceAttemptRank windows i.val+1 = nativeSourceAttemptRank windows (i.val+1) := by
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    let k := nativeSourceAttemptRank windows i.val
    (((regularTagInputWire (nativeSourceWidth n k)).trans (finCongr (congrArg (nativeSourceWidth n) hRank)).toEmbedding).trans
      (nativeSourceAttemptChart n windows (i.val+1))) = nativeSourceAttemptChart n windows i.val := by
  intro hRank k
  ext j
  let j' := (finCongr (congrArg (nativeSourceWidth n) hRank)) (regularTagInputWire (nativeSourceWidth n k) j)
  change (nativeSourceAttemptChart n windows (i.val+1) j').val = (nativeSourceAttemptChart n windows i.val j).val
  rw [nativeSourceAttemptChart_val n windows (i.val+1) j',nativeSourceAttemptChart_val n windows i.val j]
  change ((headTagTail 9+2)+j.val)+(windows.before.length-nativeSourceAttemptRank windows (i.val+1))*(headTagTail 9+2) =
    j.val+(windows.before.length-nativeSourceAttemptRank windows i.val)*(headTagTail 9+2)
  have hCount := nativeSourceAttemptRank_le windows (i.val+1)
  have hExtra : windows.before.length-nativeSourceAttemptRank windows i.val =
      (windows.before.length-nativeSourceAttemptRank windows (i.val+1))+1 := by omega
  rw [hExtra,Nat.add_mul,one_mul]
  omega

/-- The selected retained cutoff uses the actual grown chart.
Every earlier native stage goes to its same final coordinates after
placing the original prefix in this cutoff chart. -/
theorem nativeSourceAttemptCut_prefix_chart (n : ℕ) (windows : RSPKeepWindows) (i : Fin windows.tagged.length)
    (h : (windows.tagged.get i).2 = true) (j : ℕ) (hj : j ≤ i.val) :
    let rank := nativeSourceAttemptRank windows
    let hRank : rank i.val+1 = rank (i.val+1) := by
      change nativeSourceAttemptRank windows i.val+1 = nativeSourceAttemptRank windows (i.val+1)
      rw [nativeSourceAttemptRank_succ,h]
      rfl
    let chart := (finCongr (congrArg (nativeSourceWidth n) hRank)).toEmbedding.trans
      (nativeSourceAttemptChart n windows (i.val+1))
    (nativeSourceAttemptChartTo n windows j i.val hj).trans
        ((regularTagInputWire (nativeSourceWidth n (rank i.val))).trans chart) =
      nativeSourceAttemptChart n windows j := by
  intro rank hRank chart
  have hCut : (regularTagInputWire (nativeSourceWidth n (rank i.val))).trans chart = nativeSourceAttemptChart n windows i.val := by
    exact nativeSourceAttemptChart_growing n windows i h
  rw [hCut,nativeSourceAttemptChartTo_trans_final]

/-- Read the physical attempt index and retained rank from its place
in the original tagged list. -/
theorem nativeSourceAttemptRank_ofSplit (choose : ℕ → Bool) (K N i : ℕ) (kept : Bool)
    (prior rest : List (ℕ × Bool))
    (hSplit : (rspSourceKeepWindows choose K N).tagged = prior ++ (i,kept)::rest) :
    let windows := rspSourceKeepWindows choose K N
    nativeSourceAttemptRank windows i = (prior.filter Prod.snd).length ∧ i < N ∧ windows.tagged[i]? = some (i,kept) := by
  intro windows
  change windows.tagged = prior ++ (i,kept)::rest at hSplit
  have hLength : windows.tagged.length = N := by simp [windows,rspSourceKeepWindows_tagged]
  have hFit : prior.length < N := by
    have h := congrArg List.length hSplit
    simp only [List.length_append,List.length_cons,hLength] at h
    omega
  have hHere : windows.tagged[prior.length]? = some (i,kept) := by
    rw [hSplit,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    rfl
  have hAt : i = prior.length := by
    have hIndex := congrArg (fun (l : List ℕ) => l[prior.length]?)
      ((windows.tagged_indices).trans (rspSourceKeepWindows_spec choose K N).2)
    change (windows.tagged.map Prod.fst)[prior.length]? = (List.range N)[prior.length]? at hIndex
    rw [List.getElem?_map,hHere,Option.map_some,List.getElem?_eq_getElem (by simpa using hFit),List.getElem_range] at hIndex
    exact Option.some.inj hIndex
  refine ⟨?_,hAt ▸ hFit,hAt ▸ hHere⟩
  unfold nativeSourceAttemptRank
  rw [hAt,hSplit,List.take_append_length]

/-- The ordered execution reaches the original kept attempt at its
window rank, after every intervening unretained reply in that window. -/
theorem nativeSourceAttemptRank_atRetained (choose : ℕ → Bool) (K N : ℕ)
    (k : Fin (rspSourceKeepWindows choose K N).before.length) :
    let windows := rspSourceKeepWindows choose K N
    let row := windows.before.get k
    nativeSourceAttemptRank windows row.2 = k.val ∧
      row.2 < N ∧ windows.tagged[row.2]? = some (row.2,true) := by
  intro windows row
  let emit (w : List ℕ × ℕ) := w.1.map (fun i => (i,false)) ++ [(w.2,true)]
  let prior := (windows.before.take k.val).flatMap emit ++ row.1.map (fun i => (i,false))
  let rest := (windows.before.drop (k.val+1)).flatMap emit ++ windows.after.map (fun i => (i,false))
  have hRows : windows.before = windows.before.take k.val ++ row :: windows.before.drop (k.val+1) := by
    exact (List.take_append_drop k.val windows.before).symm.trans
      (congrArg ((windows.before.take k.val) ++ ·) (List.drop_eq_getElem_cons k.isLt))
  have hSplit : windows.tagged = prior ++ (row.2,true)::rest := by
    have h := congrArg (fun rows => rows.flatMap emit ++ windows.after.map (fun i => (i,false))) hRows
    simpa only [RSPKeepWindows.tagged,emit,prior,rest,List.flatMap_append,List.flatMap_cons,List.append_assoc,
      List.singleton_append,List.cons_append,List.nil_append] using h
  obtain ⟨hRank,hFit,hHere⟩ := nativeSourceAttemptRank_ofSplit choose K N row.2 true prior rest hSplit
  refine ⟨hRank.trans ?_,hFit,hHere⟩
  have hRowFilter (w : List ℕ × ℕ) : (emit w).filter Prod.snd = [(w.2,true)] := by
    simp [emit,List.filter_map,Function.comp_def]
  simp only [prior,List.filter_append,List.filter_flatMap,hRowFilter,List.filter_map,Function.comp_def]
  have hLe : k.val ≤ windows.before.length := k.isLt.le
  simp only [List.length_append,List.length_flatMap,List.length_singleton,List.map_const',List.sum_replicate,
    List.length_take,Nat.min_eq_left hLe,List.filter_false,List.map_nil,List.length_nil,Nat.add_zero,nsmul_eq_mul,Nat.mul_one]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceChronologyIntervals


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

/-- Splitting the chronological tape at an original response preserves
the exact width at that cut. The suffix carries the changed live chart
of each subsequent operation. -/
theorem dependentChronologicalApply_add {V : ℕ → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module ℝ (V i)] (a b : ℕ) (x : V 0)
    (T : ∀ i : Fin (a+b), V i.val →ₗ[ℝ] V (i.val+1)) :
    dependentChronologicalApply V x (a+b) T =
      dependentChronologicalApply (fun i => V (a+i))
        (dependentChronologicalApply V x a (fun i => T ⟨i.val,by have := i.isLt; omega⟩)) b
        (fun i => T ⟨a+i.val,by have := i.isLt; omega⟩) := by
  induction b with
  | zero => rfl
  | succ b ih =>
    change dependentChronologicalApply V x (a+b+1) T = _
    rw [dependentChronologicalApply_succ,dependentChronologicalApply_succ]
    exact congrArg (fun y => T (Fin.last (a+b)) y) (ih fun i => T i.castSucc)

/-- No retained position occurs in the unretained portion of a fixed
window. Each original attempt there uses that window's input rank. -/
theorem nativeSourceAttemptRank_inBefore (choose : ℕ → Bool) (K N : ℕ)
    (k : Fin (rspSourceKeepWindows choose K N).before.length)
    (j : Fin ((rspSourceKeepWindows choose K N).before.get k).1.length) :
    let windows := rspSourceKeepWindows choose K N
    let row := windows.before.get k
    let i := row.1.get j
    nativeSourceAttemptRank windows i = k.val ∧ i < N ∧ windows.tagged[i]? = some (i,false) := by
  intro windows row i
  let emit (w : List ℕ × ℕ) := w.1.map (fun i => (i,false)) ++ [(w.2,true)]
  let beforeRows := (windows.before.take k.val).flatMap emit
  let left := (row.1.take j.val).map (fun i => (i,false))
  let prior := beforeRows ++ left
  let right := (row.1.drop (j.val+1)).map (fun i => (i,false))
  let rest := right ++ [(row.2,true)] ++ (windows.before.drop (k.val+1)).flatMap emit ++ windows.after.map (fun i => (i,false))
  have hRows : windows.before = windows.before.take k.val ++ row :: windows.before.drop (k.val+1) :=
    (List.take_append_drop k.val windows.before).symm.trans
      (congrArg ((windows.before.take k.val) ++ ·) (List.drop_eq_getElem_cons k.isLt))
  have hUnretained : row.1 = row.1.take j.val ++ i :: row.1.drop (j.val+1) :=
    (List.take_append_drop j.val row.1).symm.trans
      (congrArg ((row.1.take j.val) ++ ·) (List.drop_eq_getElem_cons j.isLt))
  have hSplit : windows.tagged = prior ++ (i,false)::rest := by
    have h := congrArg (fun rows => rows.flatMap emit ++ windows.after.map (fun i => (i,false))) hRows
    change windows.tagged = _ at h
    rw [h]
    simp only [List.flatMap_append,List.flatMap_cons]
    change (beforeRows ++ (row.1.map (fun i => (i,false)) ++ [(row.2,true)] ++ _) ++ _) = _
    nth_rw 1 [hUnretained]
    simp only [prior,left,right,rest,List.map_append,List.map_cons,List.cons_append,List.append_assoc]
  obtain ⟨hRank,hFit,hHere⟩ := nativeSourceAttemptRank_ofSplit choose K N i false prior rest hSplit
  refine ⟨hRank.trans ?_,hFit,hHere⟩
  have hRowFilter (w : List ℕ × ℕ) : (emit w).filter Prod.snd = [(w.2,true)] := by
    simp [emit,List.filter_map,Function.comp_def]
  simp only [prior,beforeRows,left,List.filter_append,List.filter_flatMap,hRowFilter,List.filter_map,Function.comp_def]
  have hLe : k.val ≤ windows.before.length := k.isLt.le
  simp only [List.length_append,List.length_flatMap,List.length_singleton,List.map_const',List.sum_replicate,
    List.length_take,Nat.min_eq_left hLe,List.filter_false,List.map_nil,List.length_nil,Nat.add_zero,nsmul_eq_mul,Nat.mul_one]
  rfl

/-- Surplus attempts after the last retained position use the final
live width, with their original indices and with no further growth. -/
theorem nativeSourceAttemptRank_inAfter (choose : ℕ → Bool) (K N : ℕ)
    (j : Fin (rspSourceKeepWindows choose K N).after.length) :
    let windows := rspSourceKeepWindows choose K N
    let i := windows.after.get j
    nativeSourceAttemptRank windows i = windows.before.length ∧ i < N ∧ windows.tagged[i]? = some (i,false) := by
  intro windows i
  let emit (w : List ℕ × ℕ) := w.1.map (fun i => (i,false)) ++ [(w.2,true)]
  let prior := windows.before.flatMap emit ++ (windows.after.take j.val).map (fun i => (i,false))
  let rest := (windows.after.drop (j.val+1)).map (fun i => (i,false))
  have hTail : windows.after = windows.after.take j.val ++ i :: windows.after.drop (j.val+1) :=
    (List.take_append_drop j.val windows.after).symm.trans
      (congrArg ((windows.after.take j.val) ++ ·) (List.drop_eq_getElem_cons j.isLt))
  have hSplit : windows.tagged = prior ++ (i,false)::rest := by
    change windows.before.flatMap emit ++ windows.after.map (fun i => (i,false)) = _
    nth_rw 1 [hTail]
    simp only [prior,rest,List.map_append,List.map_cons,List.append_assoc]
  obtain ⟨hRank,hFit,hHere⟩ := nativeSourceAttemptRank_ofSplit choose K N i false prior rest hSplit
  refine ⟨hRank.trans ?_,hFit,hHere⟩
  have hRowFilter (w : List ℕ × ℕ) : (emit w).filter Prod.snd = [(w.2,true)] := by
    simp [emit,List.filter_map,Function.comp_def]
  simp only [prior,List.filter_append,List.filter_flatMap,hRowFilter,List.filter_map,Function.comp_def,
    List.length_append,List.length_flatMap,List.length_singleton,List.map_const',List.sum_replicate,
    List.filter_false,List.map_nil,List.length_nil,Nat.add_zero,nsmul_eq_mul,Nat.mul_one]
  rfl

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedRawReplay


set_option autoImplicit false
set_option maxRecDepth 12300
set_option maxHeartbeats 4400000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix

private theorem cvqcPrivate20_sourceSiteEffects_smul {n : ℕ} (L : RotationLayout n) (axes : Fin 9 → Axis)
    (v : Qubits 9) (z : ℂ) (ψ : QState n) (sites : List (Fin 9)) :
    applySiteEffects L axes v (z • ψ) sites = z • applySiteEffects L axes v ψ sites := by
  induction sites with
  | nil => rfl
  | cons i t ih =>
    simp only [applySiteEffects,ih]
    funext x
    simp only [siteMix,apply1,Pi.smul_apply,smul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring

private theorem cvqcPrivate20_sourceSignedBranch_smul {n : ℕ} (B : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (z : ℂ) (ψ : QState n) :
    MarkedKeepLayout.signedBranch B anchor decoded active good (z • ψ) =
      z • MarkedKeepLayout.signedBranch B anchor decoded active good ψ := by
  funext y
  simp only [MarkedKeepLayout.signedBranch,Matrix.mulVec_smul,map_smul,cvqcPrivate20_sourceSiteEffects_smul,← smul_sub]
  by_cases h : y (retainedDefectWire n) = true <;> cases active <;> cases good <;>
    simp only [h,if_pos,if_false,Bool.false_eq_true,Pi.smul_apply,smul_zero]

/-- The fixed physical branch up to its selected and reset retained
label is homogeneous in the first-response amplitude. -/
theorem nativeMarkedBeforeReply_smul {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting)
    (active good : Bool) (t : MarkedContinuationSetting) (label : Qubits 9) (z : ℂ) (ψ : QState n) :
    resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good (z • ψ))) =
      z • resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch B anchor decoded active good ψ)) := by
  have hReset (u : QState (regularTagWidth n)) : resetMarkedReport label (z • u) = z • resetMarkedReport label u := by
    funext y
    simp only [resetMarkedReport,reportSlice,Pi.smul_apply]
    split <;> simp only [smul_zero]
  simp only [cvqcPrivate20_sourceSignedBranch_smul,Steane.runLayered_smul,hReset]

/-- The actual chronologically measured marked reply is linear on each
fixed raw path. The original fair ciphertext weight can be moved from
its first response to the final physical branch. -/
theorem nativeMarkedRoundBranch_smul {n : ℕ} (B : RoundStep n) (anchor : Fin 9) (decoded : DefectSetting)
    (active good : Bool) (t : MarkedContinuationSetting) (message : Str) (label : Qubits 9)
    (z : ℂ) (ψ : QState n) (raw : Qubits B.outW.length) :
    nativeMarkedRoundBranch B anchor decoded active good t message label raw (z • ψ) =
      z • nativeMarkedRoundBranch B anchor decoded active good t message label raw ψ := by
  simp only [nativeMarkedRoundBranch_eq_second,nativeMarkedBeforeReply_smul,map_smul]

private theorem cvqcPrivate20_markedPairContinuation_phase (n : ℕ) (f : SourceDefectFamily)
    (axes : SourceAxisRequest) (twirl : Qubits 19) (phase : Bool) :
    nativeMarkedContinuationWord n (.paired f) axes twirl phase =
      nativeMarkedContinuationWord n (.paired f) axes twirl false := rfl

/-- On a fixed original cipher record, the first physical response is
weighted by the square root of the original uniform cipher probability. -/
theorem nativeSourceCompiledFirstState_scale {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first : RoundStep n) (q : Question 9) (r : SourceRecord S κ L first) (ψ : QState n) :
    compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r =
      (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) • response (some first) (nativeSourceOriginalPacket S κ L first q r).1 ψ
        (show Outcome (some first) from r.2.2) := by
  rcases r with ⟨g,enc,a⟩
  rfl

private theorem cvqcPrivate20_markedPairKet_signedBranches {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (ψ : QState n) :
    let recorded := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
      ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) ψ r
    let decoded := (axes,preparationBits (oldSourceLabel S κ L first axes c.decode r))
    nativeSourceMarkedPairKet S κ L first next c f axes r ψ ψ =
      (MarkedKeepLayout.signedBranch next c.anchor decoded true (sourceDefectPair f.2).1 recorded,
        MarkedKeepLayout.signedBranch next c.anchor decoded true (sourceDefectPair f.2).2 recorded) := rfl

attribute [local irreducible] nativeSourceMarkedSideRecordOp nativeSourceMarkedPairKet nativeMarkedContinuationWord
  compiledCHSHFirstState nativeSourceOriginalPacket MarkedKeepLayout.signedBranch nativeMarkedRoundBranch

/-- The positive side of the original source operator, before the
reserved raw reply, is the selected physical chart. -/
theorem nativeSourceMarkedSideRecordOp_branch {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right : Bool) (axes : SourceAxisRequest) (r : SourceRecord S κ L first)
    (twirl : Qubits 19) (phase : Bool) (label : Qubits 9) (ψ : QState n) :
    let recorded := compiledCHSHFirstState S κ L (Question.frameWidth 9) first
      ((preparationQuestion 9 axes).fixedCode (Question.frameWidth 9)) ψ r
    let decoded := (axes,preparationBits (oldSourceLabel S κ L first axes c.decode r))
    let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
    let t : MarkedContinuationSetting := ⟨.paired f,c.axes,twirl,phase⟩
    nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label *ᵥ ψ =
      resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch next c.anchor decoded true good recorded)) := by
  intro recorded decoded good t
  rw [nativeSourceMarkedSideRecordOp_apply]
  have hPair : nativeSourceMarkedPairKet S κ L first next c f axes r ψ ψ =
      (MarkedKeepLayout.signedBranch next c.anchor decoded true (sourceDefectPair f.2).1 recorded,
        MarkedKeepLayout.signedBranch next c.anchor decoded true (sourceDefectPair f.2).2 recorded) :=
    cvqcPrivate20_markedPairKet_signedBranches S κ L first next c f axes r ψ
  simp only [hPair,retainedRecordedKet_chart,t,MarkedContinuationSetting.word,good,
    cvqcPrivate20_markedPairContinuation_phase n f c.axes twirl phase]
  cases right <;> simp only [Bool.false_eq_true,if_false,if_true]

/-- The original key and encryption choice supplies exactly its
probability amplitude to the selected marked record on the retained chart. -/
theorem nativeSourceMarkedSideRecordOp_unweighted {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily) (right : Bool)
    (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (twirl : Qubits 19) (phase : Bool)
    (label : Qubits 9) (ψ : QState n) :
    let q := preparationQuestion 9 axes
    let packet := (nativeSourceOriginalPacket S κ L first q r).1
    let firstKet := response (some first) packet ψ (show Outcome (some first) from r.2.2)
    let decoded := (axes,preparationBits (oldSourceLabel S κ L first axes c.decode r))
    let good := if right then (sourceDefectPair f.2).2 else (sourceDefectPair f.2).1
    let t : MarkedContinuationSetting := ⟨.paired f,c.axes,twirl,phase⟩
    nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label *ᵥ ψ =
      (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ) •
        resetMarkedReport label (runLayered (t.word n) (MarkedKeepLayout.signedBranch next c.anchor decoded true good firstKet)) := by
  intro q packet firstKet decoded good t
  let recorded := compiledCHSHFirstState S κ L (Question.frameWidth 9) first (q.fixedCode (Question.frameWidth 9)) ψ r
  let factor : ℂ := Real.sqrt (nativeSourceCipherWeight S κ L)
  let prepared (v : QState n) := resetMarkedReport label (runLayered (t.word n)
    (MarkedKeepLayout.signedBranch next c.anchor decoded true good v))
  have hFirst : recorded = factor • firstKet := nativeSourceCompiledFirstState_scale S κ L first q r ψ
  have hRecord : nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label *ᵥ ψ = prepared recorded :=
    nativeSourceMarkedSideRecordOp_branch S κ L first next c f right axes r twirl phase label ψ
  have hScale : prepared (factor • firstKet) = factor • prepared firstKet :=
    nativeMarkedBeforeReply_smul next c.anchor decoded true good t label factor firstKet
  exact hRecord.trans ((congrArg prepared hFirst).trans hScale)

/-- Move the original first-reply amplitude through the selected chart
and the reserved physical response. -/
theorem nativeMarkedSecondLinear_scaled_roundBranch {n : ℕ} (next : RoundStep n) (anchor : Fin 9)
    (decoded : DefectSetting) (active good : Bool) (t : MarkedContinuationSetting) (message : Str)
    (label : Qubits 9) (raw : Qubits next.outW.length) (z : ℂ) (φ ψ : QState n)
    (h : φ = z • ψ) :
    nativeMarkedSecondLinear next anchor message raw (resetMarkedReport label
      (runLayered (t.word n) (MarkedKeepLayout.signedBranch next anchor decoded active good φ))) =
        z • nativeMarkedRoundBranch next anchor decoded active good t message label raw ψ := by
  rw [← nativeMarkedRoundBranch_eq_second,h,nativeMarkedRoundBranch_smul]

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceMarkedSlotAverage


set_option autoImplicit false
set_option maxRecDepth 9700
set_option maxHeartbeats 3550000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical BigOperators Matrix

/-- Read the marked packet and any linear continuation by summing the
original raw first responses, the native auxiliary axes and twirl, and
the measured label. Every ciphertext remains at its literal record. -/
theorem nativeSourceMarkedSidePackets_finish_raw {n : ℕ} {T : Type*} [AddCommMonoid T] [Module ℝ T]
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n) (c : NativeSourceChoice) (f : SourceDefectFamily)
    (right : Bool) (ρ : Matrix (Qubits n) (Qubits n) ℂ)
    (finish : NativeSourcePublicRecord → Matrix (Qubits (regularTagWidth n)) (Qubits (regularTagWidth n)) ℂ →ₗ[ℝ] T) :
    let D (p : NativeSourcePublicRecord) (axes : SourceAxisRequest) (r : SourceRecord S κ L first) (twirl : Qubits 19) :=
      let op (label : Qubits 9) := nativeSourceMarkedSideRecordOp S κ L first next c f right axes r twirl label
      if markedReconstructsLabel (.paired f) then op p.2.2 * ρ * (op p.2.2)ᴴ
      else if p.2.2 = preparationBits (oldSourceLabel S κ L first axes c.decode r) then
        op (fun _ => false) * ρ * (op (fun _ => false))ᴴ
      else 0
    let emit (a : SourceAxisRequest) (r : SourceRecord S κ L first) (w : Qubits 19) (label : Qubits 9) :=
      let packet := nativeSourceOriginalPacket S κ L first (preparationQuestion 9 a) r
      let p : NativeSourcePublicRecord := (packet.1,packet.2,label)
      finish p (D p a r w)
    (∑ p ∈ nativeSourceQuestionSupport S κ L first c.reference,
      finish p (nativeSourceMarkedSidePacketDensity S κ L first next c f right p ρ)) =
      nativeSourceMarkedRecordFold f.1.1 c.axes (fun _ => Finset.univ)
        (fun a r w => ∑ label : Qubits 9, emit a r w label) := by
  intro D emit
  let select (p : NativeSourcePublicRecord) (axes : SourceAxisRequest) :=
    nativeSourcePublicSelection S κ L first (p.1,p.2.1) (preparationQuestion 9 axes)
  have hPacket (p : NativeSourcePublicRecord) :
      finish p (nativeSourceMarkedSidePacketDensity S κ L first next c f right p ρ) =
        nativeSourceMarkedRecordFold f.1.1 c.axes (select p) (fun a r w => finish p (D p a r w)) := by
    rw [nativeSourceMarkedSidePacketDensity_recordFold]
    exact nativeSourceMarkedRecordFold_map f.1.1 c.axes (select p) (D p) (finish p)
  simp_rw [hPacket]
  exact nativeSourceMarkedRecordFold_sum_public S κ L first c.reference f.1.1 c.axes (fun p a r w => finish p (D p a r w))

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceReconstructedPhaseAverage


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 5500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix
attribute [local irreducible] nativeSourceReconstructedPhaseKet nativeMarkedSecondLinear nativeSourcePhaseBranchKet retainedRecordedKet

/-- The reconstructed phase output depends on the original encrypted
raw record and the chosen physical word. -/
noncomputable def nativeSourceReconstructedPhaseOutput {n : ℕ} (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep n) (anchor : Fin 9) (axes : SourceAxisRequest) (decode : RSPFirstDecoder)
    (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth n)) (r : SourceRecord S κ L first)
    (v : Qubits 9) (raw : Qubits next.outW.length) (ψ : QState n) : QState (regularTagWidth n) :=
  nativeMarkedSecondLinear next anchor [] raw
    (nativeSourceReconstructedBeforeKet S κ L first next anchor axes decode pair z tail r v ψ)

/-- Keep the two original raw replies and label inside one outcome
sum, with the original key and ciphertext draw outside that sum. -/
theorem nativeSourceCipherTripleSum {n : ℕ} {A : Type*} [AddCommMonoid A]
    (S : QFHEScheme) (κ L : ℕ) (first next : RoundStep n)
    (F : SourceRecord S κ L first → Qubits 9 → Qubits next.outW.length → A) :
    (∑ r, ∑ v, ∑ raw, F r v raw) = ∑ a : RSPAttemptCipherCoins S κ L,
      ∑ r : Qubits first.outW.length × Qubits 9 × Qubits next.outW.length, F (a.1,a.2,r.1) r.2.1 r.2.2 := by
  let C := RSPAttemptCipherCoins S κ L
  let E : (C × Qubits first.outW.length) ≃ SourceRecord S κ L first := Equiv.prodAssoc _ _ _
  rw [← E.sum_comp (fun r => ∑ v, ∑ raw, F r v raw),Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  exact (Fintype.sum_prod_type (fun p : Qubits 9 × Qubits next.outW.length => F (E (a,u)) p.1 p.2)).symm

/-- On fixed axes and prefix twirl, the reconstructed phase keeps all
original raw replies and label outcomes in one physical density. -/
noncomputable def nativeSourceReconstructedPhaseLabelDensity {n : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth (nativeSourceWidth n k)))
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k)) :
    List (Qubits 9) →₀ Matrix (Qubits (nativeSourceWidth n (k+1))) (Qubits (nativeSourceWidth n (k+1))) ℂ :=
  ∑ r : SourceRecord S κ L first, ∑ v : Qubits 9, ∑ raw : Qubits next.outW.length,
    let φ := nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail r v raw ψ
    Finsupp.single (labels ++ [v]) (Matrix.vecMulVec φ (star φ))

/-- Independently fixing the original key and ciphertext coins gives
the physical reconstructed phase on that same protected raw record. -/
theorem nativeSourceReconstructedPhase_average {n tape : ℕ} (k : ℕ) (S : QFHEScheme) (κ L : ℕ)
    (first next : RoundStep (nativeSourceWidth n k)) (anchor : Fin 9) (axes : SourceAxisRequest)
    (decode : RSPFirstDecoder) (pair : Fin 3) (z : Fin 4) (tail : Layered (regularTagWidth (nativeSourceWidth n k)))
    (labels : List (Qubits 9)) (ψ : QState (nativeSourceWidth n k))
    (T : RSPAttemptCipherCoins S κ L → NativeSourceLoggedCall (nativeSourceWidth n k) (nativeSourceWidth n (k+1)) tape)
    (e : ∀ a, (Qubits first.outW.length × Qubits 9 × Qubits next.outW.length) ≃ (T a).call.Report)
    (hLabel : ∀ a r, (T a).label ((T a).call.record (e a r)) = r.2.1)
    (hKet : ∀ a r,
      (T a).call.ket (e a r) ψ = (Real.sqrt (nativeSourceCipherWeight S κ L) : ℂ)⁻¹ •
        nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail (a.1,a.2,r.1) r.2.1 r.2.2 ψ) :
    nativeSourceReconstructedPhaseLabelDensity k S κ L first next anchor axes decode pair z tail labels ψ =
      ∑ a, nativeSourceCipherWeight S κ L • (T a).call.publicDensityStep
        (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)]) (Finsupp.single labels (Matrix.vecMulVec ψ (star ψ))) := by
  let C := RSPAttemptCipherCoins S κ L
  let R := Qubits first.outW.length × Qubits 9 × Qubits next.outW.length
  let value (r : SourceRecord S κ L first) (v : Qubits 9) (raw : Qubits next.outW.length) :=
    let φ := nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail r v raw ψ
    Finsupp.single (labels ++ [v]) (Matrix.vecMulVec φ (star φ))
  calc
    _ = ∑ a : C, ∑ r : R, value (a.1,a.2,r.1) r.2.1 r.2.2 :=
      nativeSourceCipherTripleSum S κ L first next value
    _ = _ := by
      apply Finset.sum_congr rfl
      intro a _
      let branch (r : R) := nativeSourceReconstructedPhaseOutput S κ L first next anchor axes decode pair z tail
        (a.1,a.2,r.1) r.2.1 r.2.2 ψ
      refine (T a).call.publicDensityStep_weighted (e a) (fun prev raw => prev ++ [(T a).label ((T a).call.record raw)])
        labels ψ (nativeSourceCipherWeight S κ L) (fun r => labels ++ [r.2.1]) branch
        (fun r => congrArg (fun v => labels ++ [v]) (hLabel a r).symm) fun r => ?_
      exact (nativeSourcePhaseCipherDyad S κ L (branch r)).trans (congrArg
        (fun φ => nativeSourceCipherWeight S κ L • Matrix.vecMulVec φ (star φ)) (hKet a r).symm)

end QSampVerif.HNTest.NativeLabel

end


