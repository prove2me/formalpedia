-- Prove2me | Definitions.hex_15.hex_cb.Def_CVQC_StatePreparation_5a9c499d1a
-- name    : CVQC_StatePreparation_5a9c499d1a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T19:01:23.315903+00:00
-- url     : https://prove2.me/theorems/15cb7f21-7b51-5a40-87fa-788d909173d5
-- title:
--   Source Window Word Readout
-- statement:
--   - **Source Window Word Readout.** The selected word and every unchanged retained mode use the original reserved response at their own positions in the attempt clock.
--   - **Source Configured Clock Readout.** Once the original local rows have been compiled, replacing the selected retained row by the literal encrypted word yields the complete word observable on the same chronological comparison clock.
--   - **Source Fixed Clock Test Support.** A proved retained row gives a genuine preparation seed for the terminal's fixed continuation advice, using that row's original setup.
--   - **Source Original Cut Budget.** The selected ciphertext uses the original first reply and reserved continuation with no formatter workspace. One polynomial bounds its literal tape, placeholder, and the resource parameters of the comparison.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceWindowWordReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceWindowWordReadout.lean), [Lem_QSampVerif_NativeSourceConfiguredClockReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceConfiguredClockReadout.lean), [Lem_QSampVerif_NativeSourceFixedClockTestSupport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceFixedClockTestSupport.lean), [Lem_QSampVerif_NativeSourceOriginalCutBudget](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceOriginalCutBudget.lean), [Lem_QSampVerif_NativeSourceRetainedPhaseCPA](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceRetainedPhaseCPA.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceWindowWordReadout.lean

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

import Definitions.hex_ec.hex_b3.Def_CVQC_StatePreparation_3da0c09852
import Definitions.hex_6d.hex_10.Def_CVQC_StatePreparation_c1b6b1027c
import Definitions.hex_ab.hex_4a.Def_CVQC_StatePreparation_4d3c822c75


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceWindowWordReadout


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8700

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- The selected word and every unchanged retained mode use the
original reserved response at their own positions in the attempt clock. -/
noncomputable def nativeSourceWindowWordRetained (P : Prover) (S : QFHEScheme) (κ L : ℕ)
    (W : RSPKeepWindows) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder) (reference : Question 9) (axes : ℕ → SourceAxisRequest)
    (cut : Fin W.before.length) (mode : Fin W.before.length → SourcePhysicalPhaseMode)
    (word : PublicSourceResidualWord) (q : Question 9) (k i : ℕ) :
    NativeSourceKetHistory P.n k →ₗ[ℝ] NativeSourceKetHistory P.n (k+1) :=
  let first := nativeOriginalRetainedStep P W false
  let next := nativeOriginalRetainedStep P W true
  let choose := nativeWindowChoice reference decode anchor (fun j _ => axes j)
  let paths (j : Fin W.before.length) := nativeSourcePhysicalModeKet j.val S κ L (first j.val) (next j.val) (choose j.val) (mode j)
  let selected := nativeSourceWordKetStep cut.val S κ L (first cut.val) (next cut.val) (anchor cut.val) (axes cut.val) word q
  let kept := Function.update paths cut selected
  if hk : k < W.before.length then
    (nativeSourceSecondKetStep k (nativeOriginalSourceStep P k i true) (anchor k)).comp (kept ⟨k,hk⟩)
  else 0

/-- Read the original stopped word using the checked local replay
at every literal clock position. -/
theorem nativeSourceWindowWordReadout (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (keep : ℕ → Bool) (K N : ℕ) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (reference : Question 9)
    (axes : ℕ → SourceAxisRequest) (effect : List (Qubits 9) → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let W := rspSourceKeepWindows keep K N
    let count := W.before.length
    let rank := nativeSourceAttemptRank W
    let V := NativeSourceLabelState P.n
    ∀ (cut : Fin count) (mode : Fin count → SourcePhysicalPhaseMode)
      (word : PublicSourceResidualWord) (q : Question 9)
      (clock : ∀ i : Fin W.tagged.length, V (rank i.val) →ₗ[ℝ] V (rank (i.val+1))),
      let unretained k j := nativeUnretainedKetStep k S κ L (nativeOriginalSourceStep P k j false)
        (nativeOriginalSourceStep P k j true) decode (request j)
      let retained := nativeSourceWindowWordRetained P S κ L W anchor decode reference axes cut mode word q
      let read := nativeSourceLabelKetDensity P.n
      let U (k j : ℕ) := nativeSourceClockChannel (V := V) W clock j k k
      let R (k j : ℕ) := nativeSourceClockChannel (V := V) W clock j k (k+1)
      let initial : V 0 := Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))
      (∀ i : Fin W.tagged.length, (W.tagged.get i).2 = false →
        ∀ y, read (rank i.val) (unretained (rank i.val) i.val y) =
          U (rank i.val) i.val (read (rank i.val) y)) →
      (∀ i : Fin W.tagged.length, (W.tagged.get i).2 = true →
        ∀ y, read (rank i.val+1) (retained (rank i.val) i.val y) =
          R (rank i.val) i.val (read (rank i.val) y)) →
      nativeSourceWindowPhysicalWordValue P S κ L ψ W anchor decode request reference axes (effect ∘ nativeSourceLabels)
          cut mode word q =
        nativeSourceLabelObservable P.n count effect (nativeAttemptWindow (U count) W.after
          (dependentChronologicalApply V initial count (fun i =>
            (R i.val (W.before.get i).2).comp (nativeAttemptWindow (U i.val) (W.before.get i).1)))) := by
  intro W count rank V cut mode word q clock unretained retained read U R initial hU hR
  let H := NativeSourceKetHistory P.n
  let first := nativeOriginalRetainedStep P W false
  let next := nativeOriginalRetainedStep P W true
  let choice := nativeWindowChoice reference decode anchor (fun i _ => axes i)
  let paths (j : Fin count) := nativeSourcePhysicalModeKet j.val S κ L (first j.val) (next j.val) (choice j.val) (mode j)
  let selected := nativeSourceWordKetStep cut.val S κ L (first cut.val) (next cut.val) (anchor cut.val) (axes cut.val) word q
  let kept := Function.update paths cut selected
  let ket : H 0 := Finsupp.single ([],ψ) 1
  let observe := nativeSourceLabelObservable P.n count effect
  have hWin := nativeSourceWindowClockIntertwine (A := H) (B := V) keep K N ket read unretained retained clock hU hR
  have hKept (i : Fin count) : retained i.val (W.before.get i).2 =
      (nativeSourceSecondKetStep i.val (next i.val) (anchor i.val)).comp (kept i) := by
    simp only [retained,nativeSourceWindowWordRetained,next,nativeOriginalRetainedStep]
    rw [dif_pos i.isLt,List.getElem?_eq_getElem i.isLt,Option.getD_some]
    rfl
  have hInit : read 0 ket = initial := by
    simp only [read,ket,initial,nativeSourceLabelKetDensity,Finsupp.linearCombination_single,one_smul,nativeSourceLabels,List.map_nil]
  let after (x : H count) := read count (nativeAttemptWindow (unretained count) W.after x)
  let prior (i : Fin count) := nativeAttemptWindow (unretained i.val) (W.before.get i).1
  let stage (i : Fin count) := (retained i.val (W.before.get i).2).comp (prior i)
  let physical (i : Fin count) :=
    ((nativeSourceSecondKetStep i.val (next i.val) (anchor i.val)).comp (kept i)).comp (prior i)
  let run (L : ∀ i : Fin count, H i.val →ₗ[ℝ] H (i.val+1)) :=
    after (dependentChronologicalApply H ket count L)
  let result (x : V 0) := nativeAttemptWindow (U count) W.after
    (dependentChronologicalApply V x count (fun i => (R i.val (W.before.get i).2).comp
      (nativeAttemptWindow (U i.val) (W.before.get i).1)))
  have hClocks : run stage = result (read 0 ket) := hWin
  have hStage : stage = physical := funext (fun i => congrArg (fun L => L.comp (prior i)) (hKept i))
  have hReplay : run physical = result initial :=
    (congrArg run hStage.symm).trans (hClocks.trans (congrArg result hInit))
  have hWord := nativeSourceWindowPhysicalWordValue_labels P S κ L ψ W anchor decode request reference axes effect cut mode word q
  exact hWord.trans (congrArg observe hReplay)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceConfiguredClockReadout


set_option autoImplicit false
set_option maxHeartbeats 2350000
set_option maxRecDepth 9300

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript
open scoped Classical Matrix
attribute [local irreducible] nativeSourcePhysicalModeKet nativeSourceWordKetStep nativeSourceSecondKetStep
  nativeSourceLabelKetDensity nativeUnretainedKetStep

private theorem cvqcPrivate2_configuredOriginalStep (P : Prover) (keep : ℕ → Bool) (K N : ℕ)
    (W : RSPKeepWindows) (hW : W = rspSourceKeepWindows keep K N)
    (i : Fin W.tagged.length) (flag : (W.tagged.get i).2 = true) (second : Bool) :
    nativeOriginalRetainedStep P W second (nativeSourceAttemptRank W i.val) =
      nativeOriginalSourceStep P (nativeSourceAttemptRank W i.val) i.val second := by
  subst W
  exact nativeSourceOriginalRetainedStep_atClock P keep K N i flag second

private theorem cvqcPrivate2_configuredOriginalIndex (keep : ℕ → Bool) (K N : ℕ)
    (W : RSPKeepWindows) (hW : W = rspSourceKeepWindows keep K N)
    (i : Fin W.tagged.length) (flag : (W.tagged.get i).2 = true) :
    (W.before.get ⟨nativeSourceAttemptRank W i.val,nativeSourceAttemptRank_lt_of_kept W i flag⟩).2 = i.val := by
  subst W
  exact nativeSourceAttemptRank_windowIndex keep K N i flag

/-- Once the original local rows have been compiled, replacing the selected
retained row by the literal encrypted word yields the complete word observable
on the same chronological comparison clock. -/
theorem nativeSourceConfiguredClockWord_readout (P : Prover) (S : QFHEScheme) (κ L : ℕ) (ψ : QState P.n)
    (keep : ℕ → Bool) (K N : ℕ) (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest) (reference : Question 9)
    (axes : ℕ → SourceAxisRequest) (effect : List (Qubits 9) → Matrix (Qubits P.n) (Qubits P.n) ℂ) (bound : ℕ)
    (W : RSPKeepWindows) (hW : W = rspSourceKeepWindows keep K N) :
    let rank := nativeSourceAttemptRank W
    let live j := nativeSourceWidth P.n (rank j)
    let V := NativeSourceLabelState P.n
    ∀ (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
      (mode : Fin W.before.length → SourcePhysicalPhaseMode) (word : PublicSourceResidualWord) (q : Question 9),
    let index : Fin W.before.length := ⟨rank cut.val,nativeSourceAttemptRank_lt_of_kept W cut hTag⟩
    let amode := nativeSourceAttemptMode W mode
    let otherTy (j : Fin W.tagged.length) := NativeSourceAttemptAdvice S κ L (amode j)
    ∀ (stage : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, NativeSourceClockStageFamily P.n W i.val (otherTy i.val) bound)
      (width : Fin W.tagged.length → ℕ) (hWidth : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, (stage i).width = width i.val),
    let first j := nativeOriginalSourceStep P (rank j) j false
    let next j := nativeOriginalSourceStep P (rank j) j true
    let c := anchor (rank cut.val)
    let cutOut : rank cut.val+1 = rank (cut.val+1) := by dsimp only [rank]; rw [nativeSourceAttemptRank_succ,hTag]; rfl
    ∀ (work : ℕ) (hTape : nativeSourceAttemptTapeWidth (first cut.val).outW.length
      (reentryResponseStep (next cut.val) c []).outW.length work = width cut),
    let chosen (a : RSPAttemptCipherCoins S κ L) := nativeSourceSelectedClockCall (first cut.val) (next cut.val)
      (nativeSourceSelectedMessage S κ L q a) c (word.circuit (live cut.val) (axes index.val)) work
      (congrArg (nativeSourceWidth P.n) cutOut) hTape
    let other (j : {j : Fin W.tagged.length // j ≠ cut}) (a : otherTy j.val) := ((stage j).run a).withTapeWidth (hWidth j)
    let A (j : Fin W.tagged.length) := V (rank j.val) →ₗ[ℝ] V (rank (j.val+1))
    let call := nativeSourceChallengeAdviceCall (A := A) S κ L cut amode (fun a => (chosen a).labelStep) (fun j a => (other j a).labelStep)
    let average (j : Fin W.tagged.length) : A j := ∑ a, nativeSourceChallengeAdviceWeight S κ L cut amode j a • call j a
    let prep (i : Fin W.tagged.length) := nativeUnretainedKetStep (rank i.val) S κ L (first i.val) (next i.val) decode (request i.val)
    let grow (i : Fin W.tagged.length) (h : (W.tagged.get i).2 = true) :=
      nativeSourceClockModeHistory P S κ L (rank i.val) i.val anchor axes reference decode
        (mode ⟨rank i.val,nativeSourceAttemptRank_lt_of_kept W i h⟩)
    let read := nativeSourceLabelKetDensity P.n
    (∀ (i : {i : Fin W.tagged.length // i ≠ cut}) (h : (W.tagged.get i.val).2 = false)
      (history : List NativeSourcePublicRecord) (φ : QState (live i.val.val)),
      let hOut : rank i.val.val = rank (i.val.val+1) := by dsimp only [rank]; rw [nativeSourceAttemptRank_succ,h]; rfl
      let ρ := Finsupp.single (nativeSourceLabels history) (Matrix.vecMulVec φ (star φ))
      cast (congrArg V hOut) (nativeSourceLabelKetDensity P.n (rank i.val.val) (prep i.val (Finsupp.single (history,φ) 1))) =
        ∑ a : otherTy i.val, nativeSourceAttemptAdviceWeight S κ L (amode i.val) • ((stage i).run a).labelStep ρ) →
    (∀ (i : {i : Fin W.tagged.length // i ≠ cut}) (h : (W.tagged.get i.val).2 = true),
      let k := rank i.val.val
      (read (k+1)).comp (grow i.val h) = (nativeSourceClockChannel W average i.val.val k (k+1)).comp (read k)) →
    ((read (rank cut.val+1)).comp (nativeSourceSelectedClockHistory (rank cut.val) S κ L (first cut.val) (next cut.val)
      c (axes index.val) word q) = (nativeSourceClockChannel W average cut.val (rank cut.val) (rank cut.val+1)).comp
        (read (rank cut.val))) →
    let U (k j : ℕ) := nativeSourceClockChannel (V := V) W average j k k
    let R (k j : ℕ) := nativeSourceClockChannel (V := V) W average j k (k+1)
    let initial : V 0 := Finsupp.single [] (Matrix.vecMulVec ψ (star ψ))
    nativeSourceWindowPhysicalWordValue P S κ L ψ W anchor decode request reference axes (effect ∘ nativeSourceLabels)
      index mode word q =
      nativeSourceLabelObservable P.n W.before.length effect (nativeAttemptWindow (U W.before.length) W.after
        (dependentChronologicalApply V initial W.before.length (fun i =>
          (R i.val (W.before.get i).2).comp (nativeAttemptWindow (U i.val) (W.before.get i).1)))) := by
  intro rank live V cut hTag mode word q index amode otherTy stage width hWidth first next c cutOut work hTape
    chosen other A call average prep grow read hStationary hGrowing hSelected U R initial
  let initialFirst := nativeOriginalRetainedStep P W false
  let initialNext := nativeOriginalRetainedStep P W true
  let choice := nativeWindowChoice reference decode anchor (fun k _ => axes k)
  let paths (j : Fin W.before.length) :=
    nativeSourcePhysicalModeKet j.val S κ L (initialFirst j.val) (initialNext j.val) (choice j.val) (mode j)
  let selected := nativeSourceWordKetStep index.val S κ L (initialFirst index.val) (initialNext index.val)
    (anchor index.val) (axes index.val) word q
  let kept := Function.update paths index selected
  let H := NativeSourceKetHistory P.n
  let retained (i : Fin W.tagged.length) :=
    nativeSourceWindowWordRetained P S κ L W anchor decode reference axes index mode word q (rank i.val) i.val
  have hStationaryReplay (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = false) :
      ∀ x, nativeSourceLabelKetDensity P.n (rank i.val) (prep i x) = U (rank i.val) i.val
        (nativeSourceLabelKetDensity P.n (rank i.val) x) := by
    have hDifferent : i ≠ cut := by
      intro h
      subst i
      rw [hTag] at hFlag
      contradiction
    let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hDifferent⟩
    have hOut : rank i.val = rank (i.val+1) := by dsimp only [rank]; rw [nativeSourceAttemptRank_succ,hFlag]; rfl
    exact nativeSourceFixedClockOther_intertwine S κ L W cut amode stage width hWidth chosen j hOut (prep i) (hStationary j hFlag)
  let Replays (i : Fin W.tagged.length) : Prop :=
    ∀ x : H (rank i.val), nativeSourceLabelKetDensity P.n (rank i.val+1) (retained i x) = R (rank i.val) i.val
      (nativeSourceLabelKetDensity P.n (rank i.val) x)
  have hSelectedReplay : Replays cut := by
    let k := rank cut.val
    let reserve := nativeSourceSecondKetStep k (next cut.val) c
    let wordStep := nativeSourceWordKetStep k S κ L (first cut.val) (next cut.val) c (axes index.val) word q
    let actual := nativeSourceSelectedClockHistory k S κ L (first cut.val) (next cut.val) c (axes index.val) word q
    have hFirst := cvqcPrivate2_configuredOriginalStep P keep K N W hW cut hTag false
    have hNext := cvqcPrivate2_configuredOriginalStep P keep K N W hW cut hTag true
    have hRetain : retained cut = reserve.comp (kept index) := by
      unfold retained nativeSourceWindowWordRetained
      dsimp only
      exact dif_pos index.isLt
    have hKeep : kept index = selected := by simp only [kept,Function.update_self]
    have hWord : selected = wordStep :=
      congrArg₂ (fun first next => nativeSourceWordKetStep k S κ L first next c (axes index.val) word q) hFirst hNext
    have hMap : retained cut = actual := hRetain.trans (congrArg reserve.comp (hKeep.trans hWord))
    have hReplay := (congrArg (read (k+1)).comp hMap).trans hSelected
    intro x
    simpa only [LinearMap.comp_apply] using DFunLike.congr_fun hReplay x
  have hRetainedReplay (i : Fin W.tagged.length) (hFlag : (W.tagged.get i).2 = true) : Replays i := by
    by_cases hSame : i = cut
    · exact Eq.mp (congrArg Replays hSame.symm) hSelectedReplay
    let k := rank i.val
    let j : Fin W.before.length := ⟨k,nativeSourceAttemptRank_lt_of_kept W i hFlag⟩
    have hFirst := cvqcPrivate2_configuredOriginalStep P keep K N W hW i hFlag false
    have hNext := cvqcPrivate2_configuredOriginalStep P keep K N W hW i hFlag true
    have hRetain : retained i = (nativeSourceSecondKetStep k (next i.val) (anchor k)).comp (kept j) := by
      unfold retained nativeSourceWindowWordRetained
      dsimp only
      exact dif_pos j.isLt
    have hDifferent : j ≠ index := by
      intro e
      have hI := cvqcPrivate2_configuredOriginalIndex keep K N W hW i hFlag
      have hC := cvqcPrivate2_configuredOriginalIndex keep K N W hW cut hTag
      exact hSame (Fin.ext (hI.symm.trans ((congrArg (fun r => (W.before.get r).2) e).trans hC)))
    have hKeep : kept j = paths j := Function.update_of_ne hDifferent _ _
    let reserve := nativeSourceSecondKetStep k (next i.val) (anchor k)
    let physical := nativeSourcePhysicalModeKet k S κ L (first i.val) (next i.val) (choice k) (mode j)
    have hPath : paths j = physical :=
      congrArg₂ (fun first next => nativeSourcePhysicalModeKet k S κ L first next (choice k) (mode j)) hFirst hNext
    have hMap : retained i = grow i hFlag := hRetain.trans (congrArg reserve.comp (hKeep.trans hPath))
    let side : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hSame⟩
    have hReplay := (congrArg (read (k+1)).comp hMap).trans (hGrowing side hFlag)
    intro x
    simpa only [LinearMap.comp_apply] using DFunLike.congr_fun hReplay x
  subst W
  exact nativeSourceWindowWordReadout P S κ L ψ keep K N anchor decode request reference axes effect index mode word q average
    hStationaryReplay hRetainedReplay

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceFixedClockTestSupport


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity

theorem nativeSourceSectionCoins_reindex {S : QFHEScheme} {κ L bits N N' : ℕ} (h : N = N')
    (setup : Fin N' → RSPAttemptSetupCoins bits) (cipher : Fin N' → RSPAttemptCipherCoins S κ L) :
    rspSourceSectionCoins (setup ∘ Fin.cast h) (cipher ∘ Fin.cast h) = rspSourceSectionCoins setup cipher := by
  subst N'
  rfl

/-- A proved retained row gives a genuine preparation seed for the
terminal's fixed continuation advice, using that row's original setup. -/
theorem nativeSourceFixedClock_preparationSeed {S : QFHEScheme} {κ L bits N : ℕ}
    (C₀ d : ℕ) (modes : List RSPComputationMode) (setup : Fin N → RSPAttemptSetupCoins bits)
    (cipher : Fin N → RSPAttemptCipherCoins S κ L) (i : Fin N) (axes : SourceAxisRequest)
    (hRequest : rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup cipher) i.val = .prepare axes) :
    rspChoosePreparation C₀ modes.length d (setup i).1.1.1 = true := by
  unfold rspIndexedRequest rspAttemptRequestAtCount at hRequest
  split at hRequest
  · rename_i hPrepare
    rw [rspSourceSectionCoins_fin setup cipher i] at hPrepare
    exact hPrepare
  · contradiction

/-- On the fixed comparison tape every unchallenged test uses the genuine
private ciphertext draw already present in its original compiled row. -/
theorem nativeSourceFixedClock_testReport {bits n bound : ℕ} (S : QFHEScheme) (κ L : ℕ) (W : RSPKeepWindows)
    (cut : Fin W.tagged.length) (mode : Fin W.tagged.length → Option SourcePhysicalPhaseMode)
    (setup : Fin W.tagged.length → RSPAttemptSetupCoins bits)
    (base : Fin W.tagged.length → RSPAttemptCipherCoins S κ L) (dummy : RSPAttemptCipherCoins S κ L)
    (C₀ d : ℕ) (modes : List RSPComputationMode) (code : Str)
    (stage : ∀ i : {i : Fin W.tagged.length // i ≠ cut},
      NativeSourceClockStageFamily n W i.val (NativeSourceAttemptAdvice S κ L (mode i.val)) bound)
    (width : Fin W.tagged.length → ℕ)
    (hWidth : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, (stage i).width = width i.val)
    (rest : NativeSourceUnchallengedAdvice S κ L cut mode)
    (T : ∀ i : Fin W.tagged.length, NativeSourceLoggedCall (nativeSourceWidth n (nativeSourceAttemptRank W i.val))
      (nativeSourceWidth n (nativeSourceAttemptRank W (i.val+1))) (width i))
    (hT : ∀ i : {i : Fin W.tagged.length // i ≠ cut}, T i.val = ((stage i).run (rest i)).withTapeWidth (hWidth i))
    (hVote : ∀ (i : {i : Fin W.tagged.length // i ≠ cut}) (a : NativeSourceAttemptAdvice S κ L (mode i.val))
      (trial : Trial 9), rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup base) i.val.val = .test trial →
      NativeSourceClockTestReport code trial (rspAttemptCoinsFromSections (setup i.val)
        (nativeSourceAttemptCipherAdvice S κ L (mode i.val) a)) ((stage i).run a)) :
    let coins := rspSourceSectionCoins setup (nativeSourceUnchallengedCiphers S κ L cut mode rest dummy)
    ∀ (i : Fin W.tagged.length) (trial : Trial 9), i ≠ cut → rspIndexedRequest C₀ d modes coins i.val = .test trial →
      NativeSourceClockTestReport code trial (coins i.val) (T i) := by
  intro coins i trial hCut hRequest
  let j : {i : Fin W.tagged.length // i ≠ cut} := ⟨i,hCut⟩
  have hReq : rspIndexedRequest C₀ d modes coins = rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup base) :=
    rspIndexedRequest_sections C₀ d modes setup (nativeSourceUnchallengedCiphers S κ L cut mode rest dummy) base
  have hTrial : rspIndexedRequest C₀ d modes (rspSourceSectionCoins setup base) i.val = .test trial := by
    rw [← hReq]
    exact hRequest
  have hCoins : coins i.val = rspAttemptCoinsFromSections (setup i) (nativeSourceAttemptCipherAdvice S κ L (mode i) (rest j)) :=
    nativeSourceUnchallengedCoins_at S κ L cut mode setup rest dummy j
  rw [hCoins,hT j]
  exact (hVote j (rest j) trial hTrial).withTapeWidth (hWidth j)

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceOriginalCutBudget


set_option autoImplicit false
set_option maxHeartbeats 1250000
set_option maxRecDepth 7500

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript

/-- The selected ciphertext uses the original first reply and reserved
continuation with no formatter workspace. One polynomial bounds its
literal tape, placeholder, and the resource parameters of the comparison. -/
theorem nativeSourceOriginalCutResources_polynomial :
    ∃ p : Polynomial ℕ, ∀ (P : Prover) (k i : ℕ) (anchor : Fin 9) (B : ℕ),
      P.size ≤ B → k ≤ B →
      let m := nativeSourceWidth P.n k
      let first := nativeOriginalSourceStep P k i false
      let next := nativeOriginalSourceStep P k i true
      let second := reentryResponseStep next anchor []
      nativeSourceAttemptTapeWidth first.outW.length second.outW.length 0 ≤ p.eval B ∧
      numInstr (nativeSourceRetainedWordLoggedCall first next [] anchor [] 0).call.circuit ≤ p.eval B ∧
      first.inW.length+numInstr first.circ+first.outW.length ≤ p.eval B ∧
      numInstr (nativeMarkedExtraction next anchor)+regularTagWidth m+numInstr second.circ+second.outW.length ≤ p.eval B := by
  let X : Polynomial ℕ := Polynomial.X
  let ext := 92+Polynomial.C (152^58)*(48*(119*X)+3)+8*(119*X)
  let p := 8*ext+3*(118*X)+4*X+187
  refine ⟨p,?_⟩
  intro P k i anchor B hP hK m first next second
  have hN : P.n ≤ P.size := Nat.le_add_right _ _
  have hM : m ≤ 118*B := by
    change nativeSourceWidth P.n k ≤ _
    rw [nativeSourceLiveWidth_eq]
    omega
  have hFirst : first.inW.length+numInstr first.circ+first.outW.length ≤ B :=
    (nativeSourceOriginalRoundCost_le P k i false).trans hP
  have hNext : next.inW.length+numInstr next.circ+next.outW.length ≤ B :=
    (nativeSourceOriginalRoundCost_le P k i true).trans hP
  have hSecond : second.outW.length = next.outW.length := List.length_map _
  have hCount : m+P.size ≤ 119*B := by omega
  have hSize : 92+152^58*(48*(m+P.size)+3)+8*(m+P.size) ≤ ext.eval B := by
    simp only [ext,X,Polynomial.eval_add,Polynomial.eval_C,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_ofNat]
    exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left (152^58)
      (show 48*(m+P.size)+3 ≤ 48*(119*B)+3 by omega)) 92) (Nat.mul_le_mul_left 8 hCount)
  let reserve := numInstr (nativeMarkedExtraction next anchor)+regularTagWidth m+numInstr second.circ+second.outW.length
  have hReserve : reserve ≤ 8*ext.eval B+2*m+117+P.size := by
    have h := nativeSourceOriginalReservedCost_le P k i anchor
    change reserve ≤ 8*(92+152^58*(48*(m+P.size)+3)+8*(m+P.size))+2*m+117+P.size at h
    exact h.trans (Nat.add_le_add_right (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.mul_le_mul_left 8 hSize) (2*m)) 117) P.size)
  have hCircuit : numInstr (nativeSourceRetainedWordLoggedCall first next [] anchor [] 0).call.circuit ≤
      m+numInstr first.circ+first.outW.length+reserve+18 := by
    let word : Layered (regularTagWidth m) := []
    have hEmpty : numInstr word = 0 := rfl
    have h := (nativeSourceRetainedWordLoggedCall_resources first next [] anchor word 0).2.2
    rw [hEmpty] at h
    change numInstr (nativeSourceRetainedWordLoggedCall first next [] anchor [] 0).call.circuit ≤
      m+numInstr first.circ+first.outW.length+(numInstr (nativeMarkedExtraction next anchor)+0+18+
        regularTagWidth m+numInstr second.circ+second.outW.length) at h
    unfold reserve
    omega
  have hTape : nativeSourceAttemptTapeWidth first.outW.length second.outW.length 0 ≤ 2*B+52 := by
    rw [nativeSourceAttemptTapeWidth_eq,hSecond]
    omega
  change _ ≤ p.eval B ∧ _ ≤ p.eval B ∧ _ ≤ p.eval B ∧ reserve ≤ p.eval B
  simp only [p,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  omega

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceRetainedPhaseCPA


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativePacket NativeFixedTranscript
open scoped Classical Matrix

/-- Use the actual attempt index of a retained phase and average its
unselected private advice before applying IND-CPA. -/
theorem nativeSourceRetainedPhaseCPA (P : Prover) (S : QFHEScheme) (κ L key cipher : ℕ)
    (ψ : QState P.n) (keep : ℕ → Bool) (K N : ℕ)
    (anchor : ℕ → Fin 9) (decode : RSPFirstDecoder)
    (request : ℕ → List NativeSourcePublicRecord → RSPAttemptRequest)
    (reference : Question 9) (axes : ℕ → SourceAxisRequest) (hRef : reference.jointSize ≤ 3)
    (effect : List NativeSourcePublicRecord → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hEffect : ∀ log, (effect log).IsHermitian) (σ η : ℝ)
    (hCap : ∀ (g : Qubits (S.genCoins κ L)) (e : Qubits (S.encCoins κ (Question.frameWidth 9))) (q : Str),
      q.length = Question.frameWidth 9 →
      let keys := S.gen κ L (List.ofFn g)
      keys.2.length ≤ key ∧ (S.enc κ keys.1 q (List.ofFn e)).length ≤ cipher)
    (hSecure : ∀ P : Prover, P.Valid → (P.size : ℝ) ≤ σ → indcpaAdvantage S κ L P ≤ η) :
    let W := rspSourceKeepWindows keep K N
    (∀ (cut : Fin W.tagged.length) (hTag : (W.tagged.get cut).2 = true)
      (mode : Fin W.before.length → SourcePhysicalPhaseMode),
      let index : Fin W.before.length := ⟨nativeSourceAttemptRank W cut.val,nativeSourceAttemptRank_lt_of_kept W cut hTag⟩
      let amode := nativeSourceAttemptMode W mode
      let Advice := NativeSourceUnchallengedAdvice S κ L cut amode
      ∃ T : Advice → NativeSourceGuardedExperiment,
        (∀ (a : Advice) word, ((T a).cost key cipher word : ℝ) ≤ σ) ∧
        ∀ word q, nativeSourceWindowPhysicalWordValue P S κ L ψ W anchor decode request reference axes effect index mode word q =
          ∑ a : Advice, nativeSourceUnchallengedAdviceWeight S κ L cut amode * (T a).value S κ L word q) →
    ∀ (A : Finset (Fin W.before.length)) (i : Fin W.before.length)
      (realOutside : Fin W.before.length → Bool) (mode : ↥(A.erase i) → SourcePhysicalPhaseMode),
    let first := nativeOriginalRetainedStep P W false
    let next := nativeOriginalRetainedStep P W true
    let choose := nativeWindowChoice reference decode anchor (fun k _ => axes k)
    let R (j : Fin W.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := false}) j.val
    let I (j : Fin W.before.length) :=
      nativeSourcePublicTransformComplex S κ L first next (fun k h => {choose k h with ideal := true}) j.val
    let phase (j : Fin W.before.length) := nativeSourcePolarizedTransformComplex S κ L first next choose j.val
    let outside (j : Fin W.before.length) := if realOutside j then R j else I j
    let residual := nativeSourceResidualTransformComplex S κ L first next choose i.val
    ‖nativeSourceHistoryObservableComplex P.n W.before.length effect
      (nativeSourceOriginalWindowsComplex P S κ L (Matrix.vecMulVec ψ (star ψ)) W anchor decode request
        (fun j => if h : j ∈ A.erase i then sourceHybridPhaseTerm (R j) (I j) (phase j) (mode ⟨j,h⟩) else
          Function.update outside i residual j))‖ ≤ 20*η := by
  intro W hWord A i realOutside mode first next choose R I phase outside residual
  obtain ⟨j,hFlag,hRank,_⟩ := nativeSourceClockPosition_retained keep K N i
  let cut : Fin W.tagged.length := ⟨(W.before.get i).2,j⟩
  let index : Fin W.before.length := ⟨nativeSourceAttemptRank W cut.val,nativeSourceAttemptRank_lt_of_kept W cut hFlag⟩
  let fixedMode (j : Fin W.before.length) : SourcePhysicalPhaseMode :=
    if h : j ∈ A.erase i then mode ⟨j,h⟩ else .inl (realOutside j)
  let amode := nativeSourceAttemptMode W fixedMode
  let Advice := NativeSourceUnchallengedAdvice S κ L cut amode
  obtain ⟨T,hSize,hReplay⟩ := hWord cut hFlag fixedMode
  have hIndex : index = i := Fin.ext hRank
  refine nativeSourceWindows_physicalResidual_le_of_fixedAdvice P S κ L key cipher ψ W anchor decode request reference axes hRef
    effect hEffect A i realOutside mode (fun _ : Advice => nativeSourceUnchallengedAdviceWeight S κ L cut amode) T σ η
    (fun _ => nativeSourceUnchallengedAdviceWeight_nonneg S κ L cut amode)
    (nativeSourceUnchallengedAdviceWeight_sum S κ L cut amode) hCap hSecure hSize ?_
  intro word q _
  let value (j : Fin W.before.length) := nativeSourceWindowPhysicalWordValue P S κ L ψ W anchor decode request
    reference axes effect j fixedMode word q
  exact (congrArg value hIndex.symm).trans (hReplay word q)

end QSampVerif.HNTest.NativeLabel

end


