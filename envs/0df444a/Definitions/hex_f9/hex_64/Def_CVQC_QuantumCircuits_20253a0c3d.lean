-- Prove2me | Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d
-- name    : CVQC_QuantumCircuits_20253a0c3d
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:09:29.360823+00:00
-- url     : https://prove2.me/theorems/f96436cd-2aeb-5fff-b93f-0e29fe0e4748
-- title:
--   Shared Core Trajectory
-- statement:
--   - **Shared Core Trajectory.** One chronological interpreter block preserves the physical core state exactly. Earlier and newly used workspaces contribute only a basis translation which fixes every core wire.
--   - **Four Eval Core.** The exact native reply on the shared register: the three consumed reports followed by deterministic zero padding.
--   - **Chronological Mass.** A finite schedule can use a different report alphabet on every turn. If every reachable step preserves mass after summing its reports, the whole chronological fold preserves mass over the Cartesian report space.
--   - **Shared Honest Events.** The finite physical path formula for an accepted event on the original core, indexed by the original complete padded replies.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSharedCoreTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedCoreTrajectory.lean), [Lem_QSampVerif_NativeFourEvalCore](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFourEvalCore.lean), [Lem_QSampVerif_NativeChronologicalMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeChronologicalMass.lean), [Lem_QSampVerif_NativeSharedHonestEvents](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedHonestEvents.lean), [Lem_QSampVerif_NativePackedDistinguisher](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativePackedDistinguisher.lean), [Lem_QSampVerif_NativeSharedCoreFactors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedCoreFactors.lean), [Lem_QSampVerif_NativeAdaptiveDistinguisher](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveDistinguisher.lean), [Lem_QSampVerif_NativeAcceptedDistinguisherEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAcceptedDistinguisherEffect.lean), [Lem_QSampVerif_NativeSharedCoreFullMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedCoreFullMass.lean), [Lem_QSampVerif_NativeSharedCoreFutureWorkspace](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedCoreFutureWorkspace.lean), [Lem_QSampVerif_NativeSharedCoreEventEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedCoreEventEffect.lean), [Lem_QSampVerif_NativeSharedReducedEvents](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedReducedEvents.lean), [Lem_QSampVerif_NativeSharedReducedContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedReducedContinuation.lean), [Lem_QSampVerif_NativeSharedHonestSourcePaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedHonestSourcePaths.lean), [Lem_QSampVerif_NativeSharedPipelineHorizon](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedPipelineHorizon.lean), [Lem_QSampVerif_NativeSharedTerminalPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedTerminalPrefix.lean), [Lem_QSampVerif_NativeSharedContinuationMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedContinuationMass.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSharedCoreTrajectory.lean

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

import Definitions.hex_fb.hex_b1.Def_CVQC_QuantumCircuits_4cdd1a595e
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_f7.hex_ed.Def_CVQC_QuantumCircuits_d1ce3bc019
import Definitions.hex_34.hex_a5.Def_CVQC_QuantumCircuits_c688efc220
import Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d
import Definitions.hex_76.hex_a4.Def_CVQC_QuantumCircuits_87c0491eff
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_8f.hex_66.Def_CVQC_StatePreparation_92f6f44c01
import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_5c.hex_5f.Def_CVQC_StatePreparation_f7ccdb0102
import Definitions.hex_37.hex_da.Def_CVQC_StatePreparation_4f8cf0744f
import Definitions.hex_6f.hex_84.Def_CVQC_QuantumCircuits_17325b4176
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedCoreTrajectory


set_option autoImplicit false
set_option maxHeartbeats 1550000
set_option maxRecDepth 7800

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped Classical

noncomputable section

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate1_work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)

private abbrev cvqcPrivate1_fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- One chronological interpreter block preserves the physical core
state exactly. Earlier and newly used workspaces contribute only a
basis translation which fixes every core wire. -/
theorem sharedEvalReplay_coreState (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1))
    (ψ : QState P.n) (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux
      (appendZeroState ψ (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits carried))
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    ∃ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → mask j = false) ∧
      records.foldl (sharedEvalReplayStep M P gates reports rounds)
        (appendZeroState ψ (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits carried) =
          appendZeroState (records.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ) (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits mask := by
  let initial : QState (sharedEvalWidth M P gates reports rounds) := appendZeroState ψ (cvqcPrivate1_work M P gates reports rounds)
  let step := sharedEvalReplayStep M P gates reports rounds
  let direct := sharedEvalDirectStep M P gates reports rounds
  obtain ⟨mask,hMask,hReplay⟩ := sharedEvalReplay_exact M P gates reports rounds records hOrder (initial ∘ xorBits carried) hClean hDecoder
  have hCoreFold (word : List (Fin rounds × SharedEvalRecord P.n gates reports)) (φ : QState P.n) :
      word.foldl direct (appendZeroState φ (cvqcPrivate1_work M P gates reports rounds)) =
      appendZeroState (word.foldl (fun state r => sharedEvalCoreStep state r.2) φ) (cvqcPrivate1_work M P gates reports rounds) := by
    induction word generalizing φ with
    | nil => rfl
    | cons r rest ih =>
      change rest.foldl direct (direct (appendZeroState φ (cvqcPrivate1_work M P gates reports rounds)) r) = _
      rw [show direct (appendZeroState φ (cvqcPrivate1_work M P gates reports rounds)) r = _ from
        sharedEvalDirectStep_appendZero M P gates reports rounds φ r]
      exact ih (sharedEvalCoreStep φ r.2)
  refine ⟨fun j => xor (mask j) (carried j),?_,?_⟩
  · intro j hj
    change xor (mask j) (carried j) = false
    rw [hMask j hj,hCore j hj]
    rfl
  funext x
  have hAt := hReplay (xorBits mask x)
  change records.foldl step (initial ∘ xorBits carried) (xorBits mask (xorBits mask x)) = _ at hAt
  rw [show xorBits mask (xorBits mask x) = x from xorMask_involutive mask x,
    sharedEvalDirect_fold_xor M P gates reports rounds records initial carried hCore,
    show records.foldl direct initial = _ from hCoreFold records ψ] at hAt
  refine hAt.trans ?_
  apply congrArg (appendZeroState _ _)
  funext j
  change xor (xor (x j) (mask j)) (carried j) = xor (x j) (xor (mask j) (carried j))
  exact Bool.xor_assoc _ _ _

/-- The exact same state transport holds on a reachable branch of the
original adaptive prover, using its literal command and reply records. -/
theorem sharedEvalAdaptivePath_coreState (next : Transcript → Str) (start count : ℕ)
    (path : Path (cvqcPrivate1_fullProver M P gates reports rounds) start count) (history : Transcript)
    (ψ : QState P.n) (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (records : List (Fin rounds × SharedEvalRecord P.n gates reports))
    (hRecords : adaptiveRecords (cvqcPrivate1_fullProver M P gates reports rounds) next start count path history =
      records.map (sharedEvalLiteralRecord M P gates reports rounds))
    (hOrder : records.Pairwise (fun a b => a.1 < b.1))
    (hClean : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux
      (appendZeroState ψ (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits carried))
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let leaf := adaptivePath (cvqcPrivate1_fullProver M P gates reports rounds) next start count path history
      (appendZeroState ψ (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits carried)
    leaf.1 = history ++ (records.map (sharedEvalLiteralRecord M P gates reports rounds)).map Prod.snd ∧
    ∃ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → mask j = false) ∧
      leaf.2 = appendZeroState (records.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ)
        (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits mask := by
  intro leaf
  let initial : QState (cvqcPrivate1_fullProver M P gates reports rounds).n := appendZeroState ψ (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits carried
  have hPath := adaptivePath_eq_replay (cvqcPrivate1_fullProver M P gates reports rounds) next start count path history initial
  let rows := adaptiveRecords (cvqcPrivate1_fullProver M P gates reports rounds) next start count path history
  change leaf = (history++rows.map Prod.snd,rows.foldl replayRecord initial) at hPath
  rw [show rows = _ from hRecords,sharedEvalLiteralRecord_replay M P gates reports rounds] at hPath
  rw [hPath]
  exact ⟨rfl,sharedEvalReplay_coreState M P gates reports rounds records hOrder ψ carried hCore hClean hDecoder⟩

/-- Certified next messages on chronological prefixes give exactly the
literal quantum record list for the complete padded outcome array. -/
theorem sharedEvalAdaptiveRecords_of_next (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ rounds) (past : Transcript) (raw : Fin count → Qubits reports)
    (record : Fin count → SharedEvalRecord P.n gates reports) (hReply : ∀ i, (record i).reply = raw i) :
    let atRound := P.steps.length+first
    let words := sharedEvalReplyWords M P gates reports rounds first count hFit
    let actual := adaptiveRecords (cvqcPrivate1_fullProver M P gates reports rounds) next atRound count (words.symm raw) past
    let terminal := past++actual.map Prod.snd
    let index (i : Fin count) : Fin rounds := ⟨first+i.val,by have := i.isLt; omega⟩
    (∀ i : Fin count, next (terminal.take (past.length+i.val)) =
      evalProgram P.n gates reports (record i).circuit (record i).dataFits) →
    actual = (List.ofFn fun i => (index i,record i)).map (sharedEvalLiteralRecord M P gates reports rounds) := by
  intro atRound words actual terminal index hNext
  let candidate := (List.ofFn fun i => (index i,record i)).map (sharedEvalLiteralRecord M P gates reports rounds)
  have hLength : candidate.length = count := by simp only [candidate,List.length_map,List.length_ofFn]
  have hAt (i : Fin count) : candidate[i.val]? = some (sharedEvalLiteralRecord M P gates reports rounds (index i,record i)) := by
    simp only [candidate,List.map_ofFn,List.getElem?_ofFn,dif_pos i.isLt,Fin.eta,Function.comp_apply]
  have hWords : actual.map (fun r => r.2.2) = List.ofFn (fun i => List.ofFn (raw i)) := by
    have h := sharedEvalReplyWords_records M P gates reports rounds next first count hFit (words.symm raw) past
    change actual.map (fun r => r.2.2) = List.ofFn (fun i => List.ofFn ((words (words.symm raw)) i)) at h
    rw [Equiv.apply_symm_apply] at h
    exact h
  refine adaptiveRecords_eq_of_fields (cvqcPrivate1_fullProver M P gates reports rounds) next atRound count (words.symm raw) past
    candidate hLength ?_ ?_
  · intro j hj
    let i : Fin count := ⟨j,hj⟩
    rw [List.getElem?_map,show candidate[j]? = _ from hAt i,Option.map_some]
    change some (cvqcPrivate1_fullProver M P gates reports rounds).steps[P.steps.length+(first+j)]? = _
    rw [← Nat.add_assoc]
  · intro j act want hAct hWant
    have hj : j < count := (adaptiveRecords_length (cvqcPrivate1_fullProver M P gates reports rounds) next atRound count
      (words.symm raw) past) ▸ (List.getElem?_eq_some_iff.mp hAct).choose
    let i : Fin count := ⟨j,hj⟩
    have hw := Option.some.inj (hWant.symm.trans (hAt i))
    subst want
    have hm := (adaptiveRecords_at (cvqcPrivate1_fullProver M P gates reports rounds) next atRound count
      (words.symm raw) past j act hAct).2.1
    have hr := congrArg (fun rs : List Str => rs[j]?) hWords
    rw [List.getElem?_map,show actual[j]? = some act from hAct,Option.map_some,List.getElem?_ofFn,dif_pos hj] at hr
    exact Prod.ext (hm.trans (hNext i)) ((Option.some.inj hr).trans (congrArg List.ofFn (hReply i)).symm)

/-- A raw reply array appears in the actual extended transcript at its
original chronological positions, before any verifier-side clipping. -/
theorem sharedEvalReplyWords_terminal (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ rounds) (past : Transcript) (raw : Fin count → Qubits reports) :
    let words := sharedEvalReplyWords M P gates reports rounds first count hFit
    let actual := adaptiveRecords (cvqcPrivate1_fullProver M P gates reports rounds) next (P.steps.length+first) count (words.symm raw) past
    let terminal := past++actual.map Prod.snd
    terminal.length = past.length+count ∧
      ∀ i : Fin count, (terminal[past.length+i.val]?).map Prod.snd = some (List.ofFn (raw i)) := by
  intro words actual terminal
  refine ⟨by simp only [terminal,List.length_append,List.length_map,actual,adaptiveRecords_length],?_⟩
  intro i
  have hWords := sharedEvalReplyWords_records M P gates reports rounds next first count hFit (words.symm raw) past
  change actual.map (fun r => r.2.2) = List.ofFn (fun j => List.ofFn ((words (words.symm raw)) j)) at hWords
  rw [Equiv.apply_symm_apply] at hWords
  change ((past++actual.map Prod.snd)[past.length+i.val]?).map Prod.snd = _
  rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,← List.getElem?_map,List.map_map]
  change (actual.map (fun r => r.2.2))[i.val]? = _
  rw [hWords,List.getElem?_ofFn,dif_pos i.isLt,Fin.eta]

/-- Complete native report words with checked commands transfer their
physical mass into the corresponding actual adaptive successor paths. -/
theorem sharedEvalAdaptivePath_good_mass (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ rounds) (past : Transcript) (ψ : QState P.n)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (good : Transcript → QState (sharedEvalWidth M P gates reports rounds) → Prop)
    (valid : (Fin count → Qubits reports) → Prop)
    (record : (Fin count → Qubits reports) → Fin count → SharedEvalRecord P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let atRound := P.steps.length+first
    let words := sharedEvalReplyWords M P gates reports rounds first count hFit
    let initial : QState (cvqcPrivate1_fullProver M P gates reports rounds).n := appendZeroState ψ (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits carried
    let successor (raw : Fin count → Qubits reports) := (List.ofFn (record raw)).foldl sharedEvalCoreStep ψ
    let terminal (raw : Fin count → Qubits reports) := past++
      (adaptiveRecords (cvqcPrivate1_fullProver M P gates reports rounds) next atRound count (words.symm raw) past).map Prod.snd
    (∀ raw, valid raw → ∀ j : Fin count, (record raw j).reply = raw j ∧
      (sharedEvalPlacement M P gates reports rounds ⟨first+j.val,by have := j.isLt; omega⟩).WorkspaceZero M.toTM2ComputableAux initial ∧
      next ((terminal raw).take (past.length+j.val)) =
        evalProgram P.n gates reports (record raw j).circuit (record raw j).dataFits) →
    (∀ raw, valid raw → ∀ mask : Qubits (sharedEvalWidth M P gates reports rounds),
      (∀ j, j.val < P.n → mask j = false) →
      good (terminal raw) (appendZeroState (successor raw) (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits mask)) →
    (∑ raw : Fin count → Qubits reports, if valid raw then bornWeight (successor raw) else 0) ≤
      ∑ path : Path (cvqcPrivate1_fullProver M P gates reports rounds) atRound count,
        let leaf := adaptivePath (cvqcPrivate1_fullProver M P gates reports rounds) next atRound count path past initial
        if good leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro atRound words initial successor terminal hCommand hGood
  let weight (path : Path (cvqcPrivate1_fullProver M P gates reports rounds) atRound count) :=
    let leaf := adaptivePath (cvqcPrivate1_fullProver M P gates reports rounds) next atRound count path past initial
    if good leaf.1 leaf.2 then bornWeight leaf.2 else 0
  change _ ≤ ∑ path, weight path
  rw [← Equiv.sum_comp words.symm weight]
  apply Finset.sum_le_sum
  intro raw _
  let leaf := adaptivePath (cvqcPrivate1_fullProver M P gates reports rounds) next atRound count (words.symm raw) past initial
  change (if valid raw then bornWeight (successor raw) else 0) ≤ (if good leaf.1 leaf.2 then bornWeight leaf.2 else 0)
  by_cases h : valid raw
  · let index (j : Fin count) : Fin rounds := ⟨first+j.val,by have := j.isLt; omega⟩
    let records := List.ofFn fun j => (index j,record raw j)
    have hOrder : records.Pairwise (fun a b => a.1 < b.1) := List.pairwise_ofFn.mpr (fun _ _ hj => Nat.add_lt_add_left hj first)
    have hRecords := sharedEvalAdaptiveRecords_of_next M P gates reports rounds next first count hFit past raw (record raw)
      (fun j => (hCommand raw h j).1) (fun j => (hCommand raw h j).2.2)
    have hReady : ∀ r ∈ records, (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux initial := by
      intro r hr
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hr
      exact (hCommand raw h j).2.1
    obtain ⟨hTr,mask,hMask,hState⟩ := sharedEvalAdaptivePath_coreState M P gates reports rounds next atRound count
      (words.symm raw) past ψ carried hCore records hRecords hOrder hReady hDecoder
    have hState' : leaf.2 = appendZeroState (successor raw) (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits mask := by
      refine hState.trans ?_
      change appendZeroState (records.foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ) (cvqcPrivate1_work M P gates reports rounds) ∘ xorBits mask = _
      rw [← List.foldl_map]
      simp only [records,successor,List.map_ofFn,Function.comp_def]
    have hTr' : leaf.1 = terminal raw := hTr.trans (congrArg (fun rows => past++rows.map Prod.snd) hRecords.symm)
    have hAccept : good leaf.1 leaf.2 := by rw [hTr',hState']; exact hGood raw h mask hMask
    rw [if_pos h,if_pos hAccept,hState']
    let value : QState (sharedEvalWidth M P gates reports rounds) := appendZeroState (successor raw) (cvqcPrivate1_work M P gates reports rounds)
    have hChange : bornWeight (value ∘ xorBits mask) = bornWeight value := by
      unfold bornWeight
      exact Fintype.sum_equiv (xorMask_involutive mask).toPerm _ _ (fun _ => rfl)
    exact (hChange.trans (appendZeroState_bornWeight (successor raw) _)).ge
  · rw [if_neg h]
    split
    · exact Finset.sum_nonneg fun _ _ => sq_nonneg _
    · rfl

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFourEvalCore


set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 2000000

namespace QSampVerif.Distillation

open QAlgorithms QAlgorithms.Complexity NativeEvalProgram NativeFixedTranscript PauliBinary
open HNTest.NativeMeasurement
open scoped Classical

private abbrev cvqcPrivate2_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate2_Key (n : ℕ) := cvqcPrivate2_Word n × cvqcPrivate2_Word n
private abbrev cvqcPrivate2_Reports (n : ℕ) := Fin 3 → cvqcPrivate2_Word n

/-- The exact native reply on the shared register: the three consumed
reports followed by deterministic zero padding. -/
def fourSharedReport {n reports : ℕ} (_h : 3*n ≤ reports) (r : cvqcPrivate2_Reports n) : Qubits reports :=
  fun j => if hj : j.val < 3*n then distillationRawBits r ⟨j.val,hj⟩ else false

theorem fourSharedReport_bits {n reports : ℕ} (h : 3*n ≤ reports) (r : cvqcPrivate2_Reports n) :
    List.ofFn (fourSharedReport h r) = distillationRawReport r ++ List.replicate (reports-3*n) false := by
  apply List.ext_getElem
  · simp only [distillationRawReport,List.length_ofFn,List.length_append,List.length_replicate]
    omega
  · intro j hj hk
    simp only [List.getElem_ofFn,fourSharedReport]
    by_cases hJ : j < 3*n
    · rw [dif_pos hJ,List.getElem_append_left (by simpa [distillationRawReport] using hJ)]
      simp only [distillationRawReport,List.getElem_ofFn]
    · rw [dif_neg hJ,List.getElem_append_right (by simpa [distillationRawReport] using Nat.le_of_not_gt hJ),
        List.getElem_replicate]

theorem fourSharedReport_take {n reports : ℕ} (h : 3*n ≤ reports) (r : cvqcPrivate2_Reports n) :
    (List.ofFn (fourSharedReport h r)).take (3*n) = distillationRawReport r := by
  rw [fourSharedReport_bits h r]
  have he : (distillationRawReport r).length = 3*n := List.length_ofFn
  rw [← he,List.take_left]

theorem fourSharedReport_injective {n reports : ℕ} (h : 3*n ≤ reports) :
    Function.Injective (fourSharedReport h) := fun r s he =>
  distillationRawReport_injective ((fourSharedReport_take h r).symm.trans
    ((congrArg (fun a : Qubits reports => (List.ofFn a).take (3*n)) he).trans (fourSharedReport_take h s)))

private theorem cvqcPrivate2_embedCircuit_same {n : ℕ} (C : Layered n) :
    Steane.embedCircuit (Fin.castLEEmb (le_rfl : n ≤ n)) C = C := by
  unfold Steane.embedCircuit
  induction C with
  | nil => rfl
  | cons l rest ih =>
    simp only [List.map_cons,ih,List.cons.injEq,and_true]
    induction l with
    | nil => rfl
    | cons g gs h =>
      simp only [List.map_cons,h,List.cons.injEq,and_true]
      cases g <;> rfl

/-- One exact public shared command implementing the native Four node. Its
payload retains the entire physical original measurement bank. -/
def nativeFourSharedRecord {n ambient gates reports : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (hg : 6*n ≤ gates) (hr : 3*n ≤ reports) (raw : cvqcPrivate2_Reports n) :
    SharedEvalRecord ambient gates reports :=
  ⟨⟨ambient,(nativeDistillationRound p place).circ,(nativeDistillationRound p place).outW⟩,
    le_rfl,(nativeDistillationRound_bounds p place).1.trans hg,fourSharedReport hr raw⟩

/-- Removing shared evaluator workspaces replaces the actual Four command
by exactly the labelled physical node cut. Strict acceptance is checked
on the same decoded original raw report. -/
theorem nativeFourSharedRecord_core {n ambient gates reports : ℕ} (p : Fin n → Bool)
    (place : Fin 4 × Fin n ↪ Fin ambient) (hg : 6*n ≤ gates) (hr : 3*n ≤ reports)
    (check : cvqcPrivate2_Reports n → Prop) (key : Fin 4 → cvqcPrivate2_Key n) (raw : cvqcPrivate2_Reports n) (msg : Str)
    (hCheck : check (decodeGadgetReport (distillationMixedKeySplit p key).2 raw)) (ψ : QState ambient) :
    sharedEvalCoreStep ψ (nativeFourSharedRecord p place hg hr raw) =
      nativeDistillationAccepted p place check key raw msg ψ := by
  funext x
  let s := nativeDistillationRound p place
  let idEmb : Fin ambient ↪ Fin ambient := Fin.castLEEmb le_rfl
  have hx : x ∘ idEmb = x := rfl
  have hWidth : s.outW.length = 3*n := List.length_ofFn
  have hGuard : desiredReport s.outW (x ∘ idEmb) = fourSharedReport hr raw ↔
      s.outW.map x = distillationRawReport raw := by
    rw [hx,← List.ofFn_injective.eq_iff]
    rw [desiredReport_word s.outW x (hWidth ▸ hr),fourSharedReport_bits hr raw,hWidth]
    exact ⟨List.append_cancel_right,fun h => congrArg (· ++ List.replicate (reports-3*n) false) h⟩
  change (if desiredReport s.outW (x ∘ idEmb) = fourSharedReport hr raw then
      runLayered (Steane.embedCircuit idEmb s.circ) ψ x else 0) = _
  rw [nativeDistillationAccepted,if_pos hCheck]
  change (if desiredReport s.outW (x ∘ idEmb) = fourSharedReport hr raw then
      runLayered (Steane.embedCircuit idEmb s.circ) ψ x else 0) =
    (if s.outW.map x = distillationRawReport raw then runLayered s.circ (loadX s.inW (padEnc msg) ψ) x else 0)
  have hLoad : loadX s.inW (padEnc msg) ψ = ψ := by
    unfold loadX
    have hm (j : Fin ambient) : xmask s.inW (padEnc msg) j = false := rfl
    simp only [hm,Bool.xor_false]
  rw [hLoad,cvqcPrivate2_embedCircuit_same]
  simp only [hGuard]

/-- A chronological Four command can refer to any original roster job,
with its exact native width rather than an ambient padding width. -/
structure FourPhysicalRecord (ambient gates reports : ℕ) where
  n : ℕ
  pattern : Fin n → Bool
  place : Fin 4 × Fin n ↪ Fin ambient
  gatesFit : 6*n ≤ gates
  reportFit : 3*n ≤ reports
  check : cvqcPrivate2_Reports n → Prop
  keys : Fin 4 → cvqcPrivate2_Key n
  raw : cvqcPrivate2_Reports n
  message : Str
  accepted : check (decodeGadgetReport (distillationMixedKeySplit pattern keys).2 raw)

def FourPhysicalRecord.shared {ambient gates reports : ℕ} (rec : FourPhysicalRecord ambient gates reports) :
    SharedEvalRecord ambient gates reports :=
  nativeFourSharedRecord rec.pattern rec.place rec.gatesFit rec.reportFit rec.raw

noncomputable def FourPhysicalRecord.project {ambient gates reports : ℕ}
    (ψ : QState ambient) (rec : FourPhysicalRecord ambient gates reports) : QState ambient :=
  nativeDistillationAccepted rec.pattern rec.place rec.check rec.keys rec.raw rec.message ψ

/-- All checked Four commands, even with mixed resource widths from the
original job bank, reduce to the checked native physical fold. -/
theorem nativeFourSharedRecord_fold {ambient gates reports : ℕ} (ρ : QState ambient)
    (list : List (FourPhysicalRecord ambient gates reports)) :
    (list.map FourPhysicalRecord.shared).foldl sharedEvalCoreStep ρ = list.foldl FourPhysicalRecord.project ρ := by
  induction list generalizing ρ with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.map_cons,List.foldl_cons]
    have he : sharedEvalCoreStep ρ a.shared = FourPhysicalRecord.project ρ a :=
      nativeFourSharedRecord_core a.pattern a.place a.gatesFit a.reportFit a.check a.keys a.raw a.message a.accepted ρ
    rw [he]
    exact ih _

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeChronologicalMass


set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 1900000

namespace QSampVerif.NativeFixedTranscript

open scoped Classical

/-- A finite schedule can use a different report alphabet on every turn.
If every reachable step preserves mass after summing its reports, the
whole chronological fold preserves mass over the Cartesian report space. -/
theorem chronologicalFold_mass {σ : Type} (weight : σ → ℝ)
    (n : ℕ) (reports : Fin n → Type) [∀ i, Fintype (reports i)]
    (advance : ∀ i, reports i → σ → σ) (invariant : Fin (n+1) → σ → Prop)
    (initial : σ) (hInitial : invariant 0 initial)
    (hStep : ∀ (i : Fin n) s, invariant i.castSucc s →
      (∑ a : reports i, weight (advance i a s)) = weight s ∧
        ∀ a : reports i, invariant i.succ (advance i a s)) :
    (∑ raw : ∀ i, reports i, weight ((List.ofFn fun i => advance i (raw i)).foldl (fun s f => f s) initial)) =
      weight initial := by
  induction n generalizing initial with
  | zero =>
    rw [Fintype.sum_unique]
    simp
  | succ n ih =>
    let E := Fin.consEquiv reports
    let finish (raw : ∀ i, reports i) := weight ((List.ofFn fun i => advance i (raw i)).foldl (fun s f => f s) initial)
    have hSplit (a : reports 0) (later : ∀ i : Fin n, reports i.succ) : finish (E (a,later)) =
        weight ((List.ofFn fun i => advance i.succ (later i)).foldl (fun s f => f s) (advance 0 a initial)) := by
      simp only [finish,List.ofFn_succ,List.foldl_cons,E,Fin.consEquiv_apply,Fin.cons_zero,Fin.cons_succ]
    change (∑ raw, finish raw) = weight initial
    rw [← Equiv.sum_comp E finish,Fintype.sum_prod_type]
    calc
      _ = ∑ a : reports 0, weight (advance 0 a initial) := by
        apply Finset.sum_congr rfl
        intro a _
        rw [show (∑ later : ∀ i : Fin n, reports i.succ, finish (E (a,later))) = _ from
          Finset.sum_congr rfl (fun later _ => hSplit a later)]
        let B (i : Fin n) := reports i.succ
        let move (i : Fin n) := advance i.succ
        let I (i : Fin (n+1)) := invariant i.succ
        exact ih B move I (advance 0 a initial) ((hStep 0 initial hInitial).2 a) (fun i s hs => hStep i.succ s hs)
      _ = _ := (hStep 0 initial hInitial).1

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedHonestEvents


set_option autoImplicit false
set_option maxHeartbeats 2100000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped Classical

noncomputable section

def acceptedEvent (output : Option Str) (event : Finset Str) : Bool :=
  (output.map (fun s => decide (s ∈ event))).getD false

private def cvqcPrivate4_eventVerifier (V : ClassicalVerifier) (event : Finset Str) : ClassicalVerifier :=
  { V with output := fun view => if acceptedEvent (V.output view) event then some [true] else none }

private theorem cvqcPrivate4_outDist_eventVerifier (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit) (event : Finset Str) :
    outDist (cvqcPrivate4_eventVerifier V event) P lam C (some [true]) = ∑ s ∈ event, outDist V P lam C (some s) := by
  let x := commonInput lam C
  let count := V.rounds x
  let w := ((2 : ℝ)^V.coinLen x)⁻¹
  let V' := cvqcPrivate4_eventVerifier V event
  change w*(∑ tape : Qubits (V.coinLen x), runParty (V'.party x (List.ofFn tape)) P count (some [true])) =
    ∑ s ∈ event, w*(∑ tape : Qubits (V.coinLen x), runParty (V.party x (List.ofFn tape)) P count (some s))
  rw [← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro tape _
  let next := fun tr => (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
  let output := fun tr => V.output (V.view x (List.ofFn tape) tr)
  let test := fun tr => acceptedEvent (output tr) event
  have hEvent := runFrom_event_eq_sum P next output 0 count [] (zeroState P.n) event
  refine Eq.trans ?_ hEvent
  change runFrom (adaptiveParty next (fun tr => if test tr then some [true] else none)) P (some [true]) 0 count [] (zeroState P.n) =
    runFrom (adaptiveParty next (fun tr => some [test tr])) P (some [true]) 0 count [] (zeroState P.n)
  simp only [runFrom_eq_adaptivePaths]
  apply Finset.sum_congr rfl
  intro path _
  cases test (adaptivePath P next 0 count path [] (zeroState P.n)).1 <;> simp

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate4_Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- The finite physical path formula for an accepted event on the
original core, indexed by the original complete padded replies. -/
def SharedEvalEventPathLaw (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (event : Finset Str) : Prop :=
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let accept (tape : Qubits (V.coinLen x)) tr := acceptedEvent (V.output (V.view x (List.ofFn tape) tr)) event
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (cvqcPrivate4_Q M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a raw, accept tape (terminal tape a raw) = true →
        rows tape a raw = (records tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i))) ∧
      (∑ s ∈ event, outDist V (cvqcPrivate4_Q M P gates reports rounds) lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if accept tape (terminal tape a raw) then
            bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0

/-- The finite event law retains a certificate for each original physical
command evaluated in the accepted report sum. -/
def SharedEvalEventPathLawWith (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (event : Finset Str)
    (certified : Str → Transcript → ℕ → SharedEvalCommand P.n gates → Prop) : Prop :=
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let accept (tape : Qubits (V.coinLen x)) tr := acceptedEvent (V.output (V.view x (List.ofFn tape) tr)) event
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (cvqcPrivate4_Q M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ records : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
        List (Fin rounds × SharedEvalRecord P.n gates reports),
      (∀ tape a raw, accept tape (terminal tape a raw) = true →
        rows tape a raw = (records tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (records tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i)) ∧
        ∀ r ∈ records tape a raw, certified (List.ofFn tape) (terminal tape a raw) (P.steps.length+r.1.val) r.2.toCommand) ∧
      (∑ s ∈ event, outDist V (cvqcPrivate4_Q M P gates reports rounds) lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if accept tape (terminal tape a raw) then
            bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0

theorem outDist_event_eq_sharedEvalCoreReplyWords_with (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (event : Finset Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (certified : Str → Transcript → ℕ → SharedEvalCommand P.n gates → Prop)
    (hSpec : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports certified)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    SharedEvalEventPathLawWith M P gates reports rounds V lam C event certified := by
  unfold SharedEvalEventPathLawWith
  intro x next accept init path rows terminal
  let W := cvqcPrivate4_eventVerifier V event
  have hAccept (tape : Qubits (V.coinLen x)) (tr : Transcript) :
      W.output (W.view x (List.ofFn tape) tr) = some [true] ↔ accept tape tr = true := by
    change (if accept tape tr then some [true] else none) = some [true] ↔ _
    cases accept tape tr <;> simp
  have hCommands : ProtocolEvalCommandSpecWith W lam C P.steps.length P.n gates reports certified := by
    intro tape tr k _ hLen hStart hStop hEvent
    apply hSpec tape tr k hLen hStart hStop
    change (if acceptedEvent (V.output (V.view x tape tr)) event then some [true] else none).isSome = true at hEvent
    cases h : V.output (V.view x tape tr) with
    | none => simp [acceptedEvent,h] at hEvent
    | some s => rfl
  obtain ⟨records,hRecords,hMass⟩ := outDist_eq_sharedEvalCoreReplyWords_with M P gates reports rounds W lam C [true]
    hRounds certified hCommands hDecoder
  refine ⟨records,fun tape a raw h => hRecords tape a raw ((hAccept tape (terminal tape a raw)).mpr h),?_⟩
  rw [← cvqcPrivate4_outDist_eventVerifier, hMass]
  congr 1
  apply Finset.sum_congr rfl
  intro tape _
  change Qubits (V.coinLen x) at tape
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro raw _
  let mass := bornWeight ((records tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2)
  change (if W.output (W.view x (List.ofFn tape) (terminal tape a raw)) = some [true] then mass else 0) =
    if accept tape (terminal tape a raw) = true then mass else 0
  exact if_congr (hAccept tape (terminal tape a raw)) rfl rfl

/-- The actual honest mass of an accepted event is a finite array sum
of its physical continuations on the original prover core. -/
theorem outDist_event_eq_sharedEvalCoreReplyWords (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (event : Finset Str)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpec V lam C P.steps.length P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    SharedEvalEventPathLaw M P gates reports rounds V lam C event := by
  unfold SharedEvalEventPathLaw
  intro x next accept init path rows terminal
  obtain ⟨records,hRecords,hMass⟩ := outDist_event_eq_sharedEvalCoreReplyWords_with M P gates reports rounds
    V lam C event hRounds _ hSpec.toWith hDecoder
  exact ⟨records,fun tape a raw h => ⟨(hRecords tape a raw h).1,(hRecords tape a raw h).2.1⟩,hMass⟩

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativePackedDistinguisher


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity NativePacket
open scoped Classical

private theorem cvqcPrivate5_withPacket_sum_norm_sq {n tape : ℕ} {I : Type} [Fintype I] (record : I → Qubits tape)
    (hRecord : Function.Injective record) (ψ : I → QState n) (x : Qubits (n+tape)) :
    ‖(∑ p, withPacket (ψ p) (record p)) x‖^2 = ∑ p, ‖withPacket (ψ p) (record p) x‖^2 := by
  let branch (p : I) := withPacket (ψ p) (record p)
  have hAt (p : I) (x : Qubits (n+tape)) (h : x ∘ packetWire n tape ≠ record p) : branch p x = 0 := by
    simp only [branch,withPacket,if_neg h]
  change ‖(∑ p, branch p) x‖^2 = ∑ p, ‖branch p x‖^2
  rw [Finset.sum_apply]
  by_cases hex : ∃ p, x ∘ packetWire n tape = record p
  · obtain ⟨p,hp⟩ := hex
    have hOther (q : I) (hq : q ≠ p) : branch q x = 0 :=
      hAt q x (fun he => hq (hRecord (he.symm.trans hp)))
    rw [Finset.sum_eq_single p (fun q _ hq => hOther q hq) (by simp),
      Finset.sum_eq_single p (fun q _ hq => by rw [hOther q hq]; simp) (by simp)]
  · have hz (p : I) : branch p x = 0 := hAt p x (fun he => hex ⟨p,he⟩)
    simp only [hz,Finset.sum_const_zero,norm_zero,zero_pow (by decide : 2 ≠ 0)]

/-- Distinct copied transcript packets permit a final event that reads
both the classical packet and a separate live quantum output wire. -/
theorem withPacket_sum_jointEvent {n tape : ℕ} {I : Type} [Fintype I] (record : I → Qubits tape)
    (hRecord : Function.Injective record) (ψ : I → QState n) (event : Qubits n → Qubits tape → Bool) :
    (∑ x : Qubits (n+tape), if event (x ∘ coreWire n tape) (x ∘ packetWire n tape)
      then ‖(∑ p, withPacket (ψ p) (record p)) x‖^2 else 0) =
      ∑ p, ∑ y : Qubits n, if event y (record p) then ‖ψ p y‖^2 else 0 := by
  let branch (p : I) := withPacket (ψ p) (record p)
  have hAt (p : I) (x : Qubits (n+tape)) (h : x ∘ packetWire n tape ≠ record p) : branch p x = 0 := by
    simp only [branch,withPacket,if_neg h]
  have hBorn (x : Qubits (n+tape)) : ‖(∑ p, branch p) x‖^2 = ∑ p, ‖branch p x‖^2 :=
    cvqcPrivate5_withPacket_sum_norm_sq record hRecord ψ x
  calc
    _ = ∑ x : Qubits (n+tape), ∑ p : I,
        if event (x ∘ coreWire n tape) (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      change (if event (x ∘ coreWire n tape) (x ∘ packetWire n tape) then ‖(∑ p, branch p) x‖^2 else 0) = _
      rw [hBorn]
      split <;> simp_all
    _ = ∑ p : I, ∑ x : Qubits (n+tape),
        if event (x ∘ coreWire n tape) (x ∘ packetWire n tape) then ‖branch p x‖^2 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ x : Qubits (n+tape), if event (x ∘ coreWire n tape) (record p) then ‖branch p x‖^2 else 0 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases he : x ∘ packetWire n tape = record p
          · rw [he]
          · rw [hAt p x he]
            simp
        _ = _ := withPacket_event (ψ p) (record p) (fun y => event y (record p))

/-- A real weight read from a distinct recorded packet can be summed
before or after measuring its branch. -/
theorem withPacket_sum_weight {n tape : ℕ} {I : Type} [Fintype I] (record : I → Qubits tape)
    (hRecord : Function.Injective record) (ψ : I → QState n) (weight : Qubits tape → ℝ) :
    (∑ x : Qubits (n+tape), weight (x ∘ packetWire n tape) * ‖(∑ p, withPacket (ψ p) (record p)) x‖^2) =
      ∑ p, weight (record p) * bornWeight (ψ p) := by
  let branch (p : I) := withPacket (ψ p) (record p)
  have hBorn (x : Qubits (n+tape)) : ‖(∑ p, branch p) x‖^2 = ∑ p, ‖branch p x‖^2 :=
    cvqcPrivate5_withPacket_sum_norm_sq record hRecord ψ x
  calc
    _ = ∑ x : Qubits (n+tape), ∑ p : I, weight (x ∘ packetWire n tape) * ‖branch p x‖^2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [hBorn,Finset.mul_sum]
    _ = ∑ p : I, ∑ x : Qubits (n+tape), weight (x ∘ packetWire n tape) * ‖branch p x‖^2 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p _
      calc
        _ = ∑ x : Qubits (n+tape), weight (record p) * ‖branch p x‖^2 := by
          apply Finset.sum_congr rfl
          intro x _
          by_cases he : x ∘ packetWire n tape = record p
          · rw [he]
          · simp [branch,withPacket,he]
        _ = _ := by
          rw [← Finset.mul_sum]
          congr 1
          simpa only [branch,bornWeight,if_true] using withPacket_event (ψ p) (record p) (fun _ => true)

private theorem cvqcPrivate5_packet_core_ne (n tape : ℕ) (j : Fin tape) (i : Fin n) :
    packetWire n tape j ≠ coreWire n tape i := by
  intro h
  have hs := congrArg Fin.val h
  change n+j.val=i.val at hs
  omega

/-- Load the actual padded verifier output into the supplied quantum
distinguisher using read-only transcript bits, then run its circuit. -/
def packedDistinguisher {tape : ℕ} (D : QDistinguisher) (h : D.inW.Nodup) (bank : Fin D.inW.length ↪ Fin tape) :
    Layered (D.n+tape) :=
  transfer D.inW h (coreWire D.n tape) (bank.trans (packetWire D.n tape)) (fun i j => cvqcPrivate5_packet_core_ne D.n tape (bank i) j) ++
    Steane.embedCircuit (coreWire D.n tape) D.circ

theorem packedDistinguisher_valid {tape : ℕ} (D : QDistinguisher) (h : D.Valid) (bank : Fin D.inW.length ↪ Fin tape) :
    ∀ l ∈ packedDistinguisher D h.1 bank, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact transfer_valid D.inW h.1 (coreWire D.n tape) (bank.trans (packetWire D.n tape))
      (fun i j => cvqcPrivate5_packet_core_ne D.n tape (bank i) j) l hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ h.2 l hl

theorem packedDistinguisher_size_le {tape : ℕ} (D : QDistinguisher) (h : D.inW.Nodup) (bank : Fin D.inW.length ↪ Fin tape) :
    numInstr (packedDistinguisher D h bank) ≤ D.inW.length+numInstr D.circ := by
  have hApp {m : ℕ} (a b : Layered m) : numInstr (a++b) = numInstr a+numInstr b := by simp [numInstr]
  simp only [packedDistinguisher,hApp,NativeRoutedLookup.embedCircuit_numInstr]
  exact Nat.add_le_add_right (transfer_numInstr_le ..) _

set_option backward.isDefEq.respectTransparency false in
private theorem cvqcPrivate5_packedDistinguisher_run {tape : ℕ} (D : QDistinguisher) (h : D.inW.Nodup) (bank : Fin D.inW.length ↪ Fin tape)
    (a : Qubits tape) (o : Option Str) (hBit : ∀ i, a (bank i) = (padEnc (encOpt o)).getD i.val false) :
    runLayered (packedDistinguisher D h bank) (withPacket (zeroState D.n) a) =
      withPacket (runLayered D.circ (loadX D.inW (padEnc (encOpt o)) (zeroState D.n))) a := by
  let load := transfer D.inW h (coreWire D.n tape) (bank.trans (packetWire D.n tape))
    (fun i j => cvqcPrivate5_packet_core_ne D.n tape (bank i) j)
  let circuit := Steane.embedCircuit (coreWire D.n tape) D.circ
  let initial := withPacket (zeroState D.n) a
  have hRun : runLayered (load++circuit) initial = runLayered circuit (runLayered load initial) := List.foldl_append ..
  change runLayered (load++circuit) initial = _
  rw [hRun]
  have hLoad := withPacket_transfer D.inW h bank (padEnc (encOpt o)) (zeroState D.n) a hBit
  change runLayered (Steane.embedCircuit (coreWire D.n tape) D.circ) (runLayered load initial) = _
  rw [show runLayered load initial = _ from hLoad,withPacket_embed]

private theorem cvqcPrivate5_packetZeroCore_expand {n tape : ℕ} (ψ : QState tape) :
    Steane.onRegister (packetWire n tape) ψ = ∑ a : Qubits tape, ψ a • withPacket (zeroState n) a := by
  classical
  funext x
  let p := x ∘ packetWire n tape
  have hOutside : Steane.outsideZero (packetWire n tape) x ↔ x ∘ coreWire n tape = (fun _ => false) := by
    constructor
    · intro h
      funext i
      exact h (coreWire n tape i) (fun ⟨j,hj⟩ => cvqcPrivate5_packet_core_ne n tape j i hj)
    · intro h i hi
      refine Fin.addCases (motive := fun j => j ∉ Set.range (packetWire n tape) → x j = false) (fun k _ => congrFun h k)
        (fun j hj => False.elim (hj ⟨j,rfl⟩)) i hi
  rw [Finset.sum_apply,Finset.sum_eq_single p]
  · by_cases h : x ∘ coreWire n tape = (fun _ => false)
    · simp [Steane.onRegister,hOutside,h,withPacket,zeroState,p]
    · simp [Steane.onRegister,hOutside,h,withPacket,zeroState,p]
  · intro q _ hq
    simp only [Pi.smul_apply,withPacket,show x ∘ packetWire n tape ≠ q from hq.symm,if_false,smul_zero]
  · simp

/-- Running the original quantum distinguisher on a coherent packed
verifier output gives its exact acceptance weight on every enabled
transcript. Disabled branches contribute zero to the joint event. -/
theorem packedDistinguisher_jointAcceptance {tape : ℕ} (D : QDistinguisher) (h : D.inW.Nodup)
    (bank : Fin D.inW.length ↪ Fin tape) (ψ : QState tape) (output : Qubits tape → Option Str) (enabled : Qubits tape → Bool)
    (hBit : ∀ a, ψ a ≠ 0 → ∀ i, a (bank i) = (padEnc (encOpt (output a))).getD i.val false) :
    (∑ x : Qubits (D.n+tape), if enabled (x ∘ packetWire D.n tape) && x (coreWire D.n tape D.outWire)
      then ‖runLayered (packedDistinguisher D h bank) (Steane.onRegister (packetWire D.n tape) ψ) x‖^2 else 0) =
      ∑ a, if enabled a then ‖ψ a‖^2 * D.accept (output a) else 0 := by
  classical
  let final (a : Qubits tape) : QState D.n := runLayered D.circ (loadX D.inW (padEnc (encOpt (output a))) (zeroState D.n))
  have hRun : runLayered (packedDistinguisher D h bank) (Steane.onRegister (packetWire D.n tape) ψ) =
      ∑ a : Qubits tape, withPacket (ψ a • final a) a := by
    rw [cvqcPrivate5_packetZeroCore_expand,← nativeCircuitLinear_apply,map_sum]
    apply Finset.sum_congr rfl
    intro a _
    rw [map_smul,nativeCircuitLinear_apply]
    by_cases ha : ψ a = 0
    · simp only [ha,zero_smul]
      funext x
      simp only [withPacket,Pi.zero_apply,ite_self]
    · rw [cvqcPrivate5_packedDistinguisher_run _ _ _ _ _ (hBit a ha)]
      funext x
      simp only [withPacket,Pi.smul_apply,smul_ite,smul_zero,final]
  rw [hRun]
  let event (y : Qubits D.n) (a : Qubits tape) := enabled a && y D.outWire
  change (∑ x : Qubits (D.n+tape), if event (x ∘ coreWire D.n tape) (x ∘ packetWire D.n tape)
      then ‖(∑ a, withPacket (ψ a • final a) a) x‖^2 else 0) = _
  refine (withPacket_sum_jointEvent (fun a : Qubits tape => a) (fun _ _ h => h) (fun a => ψ a • final a) event).trans ?_
  apply Finset.sum_congr rfl
  intro a _
  dsimp only [event,id]
  by_cases he : enabled a = true
  · rw [if_pos he]
    unfold QDistinguisher.accept
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    simp only [he,Bool.true_and,Pi.smul_apply]
    by_cases hy : y D.outWire = true
    · simp only [if_pos hy,smul_eq_mul,Complex.norm_mul,mul_pow,final]
    · simp only [if_neg hy,mul_zero]
  · simp only [Bool.eq_false_of_not_eq_true he,Bool.false_and,Bool.false_eq_true,if_false,Finset.sum_const_zero]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedCoreFactors


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity HNTest.NativeMeasurement Steane
open scoped Classical

noncomputable section

/-- An amplitude depending only on the untouched wires factors out of a
native branch, including its padded report projection. -/
theorem SharedEvalRecord.Placed.step_factor {n m gates localGates reports : ℕ} {e : Fin n ↪ Fin m}
    {small : SharedEvalRecord n localGates reports} {large : SharedEvalRecord m gates reports}
    (hPlace : small.Placed e large) (ψ factor : QState m)
    (hOutside : ∀ x y : Qubits m, (∀ j ∉ Set.range e, x j = y j) → factor x = factor y) :
    sharedEvalCoreStep (fun x => factor x * ψ x) large =
      fun x => factor x * sharedEvalCoreStep ψ large x := by
  funext x
  have hc := hPlace.1
  let p := Fin.castLEEmb large.dataFits
  let c := embedCircuit (Fin.castLEEmb small.dataFits) small.circuit.circ
  change embedCircuit p large.circuit.circ = embedCircuit e c at hc
  have hFiber : (fun y : Qubits n => factor (replaceBits e x y) * ψ (replaceBits e x y)) =
      factor x • (fun y => ψ (replaceBits e x y)) := by
    funext y
    rw [hOutside (replaceBits e x y) x (fun j hj => replaceBits_outside e x y j hj)]
    rfl
  change (if desiredReport large.circuit.outW (x ∘ p) = large.reply then
    runLayered (embedCircuit p large.circuit.circ) (fun y => factor y * ψ y) x else 0) =
    factor x * (if desiredReport large.circuit.outW (x ∘ p) = large.reply then
      runLayered (embedCircuit p large.circuit.circ) ψ x else 0)
  rw [hc]
  by_cases h : desiredReport large.circuit.outW (x ∘ p) = large.reply
  · simp only [if_pos h,runEmbedded_apply e c,hFiber,runLayered_smul]
    rfl
  · simp only [if_neg h,mul_zero]

/-- Future resource amplitudes remain outside the active wires of every
command in a chronological native block, so the whole block preserves
their pointwise factor. -/
theorem sharedEvalCoreFold_factor {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : List (SharedEvalRecord n localGates reports)) (large : List (SharedEvalRecord m gates reports))
    (hPlaced : List.Forall₂ (SharedEvalRecord.Placed e) small large) (ψ factor : QState m)
    (hOutside : ∀ x y : Qubits m, (∀ j ∉ Set.range e, x j = y j) → factor x = factor y) :
    large.foldl sharedEvalCoreStep (fun x => factor x * ψ x) =
      fun x => factor x * (large.foldl sharedEvalCoreStep ψ) x := by
  induction hPlaced generalizing ψ with
  | nil => rfl
  | cons h _ ih =>
    rw [List.foldl_cons,List.foldl_cons,h.step_factor _ _ hOutside]
    exact ih _

/-- A native record whose active wires avoid a region preserves
independence of the incoming amplitude from that region. -/
theorem SharedEvalRecord.Placed.step_ignores {n m gates localGates reports : ℕ} {e : Fin n ↪ Fin m}
    {small : SharedEvalRecord n localGates reports} {large : SharedEvalRecord m gates reports}
    (hPlace : small.Placed e large) (ψ : QState m) (later : Set (Fin m))
    (hDisjoint : ∀ j : Fin n, e j ∉ later)
    (hInput : ∀ x y : Qubits m, (∀ j ∉ later, x j = y j) → ψ x = ψ y) :
    ∀ x y : Qubits m, (∀ j ∉ later, x j = y j) → sharedEvalCoreStep ψ large x = sharedEvalCoreStep ψ large y := by
  intro x y hAgree
  let chart := wireSubsetBasisEquiv e
  have hData : (chart x).1 = (chart y).1 := funext fun j => hAgree (e j) (hDisjoint j)
  have hSlice : (fun z : Qubits n => ψ (chart.symm (z,(chart x).2))) =
      (fun z : Qubits n => ψ (chart.symm (z,(chart y).2))) := by
    funext z
    apply hInput
    intro j hj
    by_cases hOn : j ∈ Set.range e
    · obtain ⟨i,rfl⟩ := hOn
      exact (congrFun (congrArg Prod.fst (chart.apply_symm_apply (z,(chart x).2))) i).trans
        ((congrFun (congrArg Prod.fst (chart.apply_symm_apply (z,(chart y).2))) i).symm)
    · let j' : {i : Fin m // i ∉ Set.range e} := ⟨j,hOn⟩
      have hx := congrFun (congrArg Prod.snd (chart.apply_symm_apply (z,(chart x).2))) j'
      have hy := congrFun (congrArg Prod.snd (chart.apply_symm_apply (z,(chart y).2))) j'
      exact hx.trans ((hAgree j hj).trans hy.symm)
  have hX := congrFun (hPlace.step_fiber ψ (chart x).2) (chart x).1
  have hY := congrFun (hPlace.step_fiber ψ (chart y).2) (chart y).1
  change sharedEvalCoreStep ψ large (chart.symm (chart x)) =
    sharedEvalCoreStep (fun z => ψ (chart.symm (z,(chart x).2))) small (chart x).1 at hX
  change sharedEvalCoreStep ψ large (chart.symm (chart y)) =
    sharedEvalCoreStep (fun z => ψ (chart.symm (z,(chart y).2))) small (chart y).1 at hY
  rw [Equiv.symm_apply_apply,hSlice,hData] at hX
  rw [Equiv.symm_apply_apply] at hY
  exact hX.trans hY.symm

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveDistinguisher


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option maxRecDepth 8500

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Turing NativePacket
open BoundedStackExecution E261Clock NativeTapeTemplate
open scoped Classical

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin

namespace AdaptiveTapeSchedule

variable {P : Prover} {tape width : ℕ} (T : AdaptiveTapeSchedule P tape)
variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]

/-- Addresses for the original quantum distinguisher's padded input slots
in the final bounded classical machine's output bank. -/
noncomputable def distinguisherBank (D : QDistinguisher) (cap t : ℕ)
    (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (hSize : D.inW.length ≤ 2*cap) :
    Fin D.inW.length ↪ Fin (P.n+tape) :=
  (((Fin.castLEEmb hSize).trans (Padded.outputWire M.toTM2ComputableAux cap t)).trans L.work).trans (packetWire P.n tape)

/-- Execute the supplied quantum distinguisher after the exact adaptive
reply sequence. The terminal verifier code supplies both the acceptance
bit and the actual padded distinguisher input in every surviving branch. -/
theorem circuit_terminal_distinguisher (i k : ℕ) (a : Qubits tape) (hReady : T.ready i a)
    (ψ : QState P.n) (output : Transcript → Option Str) (D : QDistinguisher) (hD : D.inW.Nodup)
    (cap t : ℕ) (L : ProgramLayout tape width (Padded.width M.toTM2ComputableAux cap t)) (w : Template width)
    (hCapPos : 0 < cap) (hSize : D.inW.length ≤ 2*cap) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length+t*pushMax M.tm.m ≤ cap)
    (hFresh : ∀ b, T.ready (i+k) b → ∀ j, b (L.work j) = false)
    (hInput : ∀ b, T.ready (i+k) b → f (instantiate (b ∘ L.source) w) = encOpt (output (T.read (i+k) b)))
    (hKeep : ∀ b z, T.read (i+k) (Steane.replaceBits L.work b z) = T.read (i+k) b) :
    let bank := distinguisherBank (P := P) M D cap t L hSize
    let accepted := packetWire P.n tape (terminalAnswer M cap t L hCapPos)
    let stages := T.circuit i k ++ Steane.embedCircuit (packetWire P.n tape) (programCircuit M cap t L w)
    let place := packetWire D.n (P.n+tape)
    let entire := Steane.embedCircuit place stages ++ packedDistinguisher D hD bank
    (∑ x : Qubits (D.n+(P.n+tape)), if x (place accepted) && x (coreWire D.n (P.n+tape) D.outWire) then
      ‖runLayered entire (Steane.onRegister place (withPacket ψ a)) x‖^2 else 0) =
      ∑ p : Path P i k,
        let leaf := adaptivePath P T.next i k p (T.read i a) ψ
        let o := output leaf.1
        if o.isSome then D.accept o * bornWeight leaf.2 else 0 := by
  intro bank accepted stages place entire
  let hist (p : Path P i k) := T.tapeAt i k a p
  let leaf (p : Path P i k) := adaptivePath P T.next i k p (T.read i a) ψ
  let F := Steane.embedCircuit (packetWire P.n tape) (programCircuit M cap t L w)
  have hBorn (p : Path P i k) : T.ready (i+k) (hist p) := T.tapeAt_ready i k a hReady p
  have hWork (p : Path P i k) := programCircuit_basis M cap t L w (hist p) (hFresh _ (hBorn p)) hTime hCap
  let work (p : Path P i k) := Classical.choose (hWork p)
  let written (p : Path P i k) := Steane.replaceBits L.work (hist p) (work p)
  have hInj : Function.Injective written := by
    intro p q he
    exact T.tapeAt_replay_injective i k a hReady
      ((hKeep _ _).symm.trans ((congrArg (T.read (i+k)) he).trans (hKeep _ _)))
  let readOutput (b : Qubits (P.n+tape)) := output (T.read (i+k) (b ∘ packetWire P.n tape))
  have hBranchOutput (p : Path P i k) : work p ∘ Padded.outputWire M.toTM2ComputableAux cap t =
      paddedBank cap (encOpt (output (leaf p).1)) := by
    have h : work p ∘ Padded.outputWire M.toTM2ComputableAux cap t =
        paddedBank cap (f (instantiate (hist p ∘ L.source) w)) := (Classical.choose_spec (hWork p)).2
    exact h.trans (congrArg (paddedBank cap) ((hInput _ (hBorn p)).trans
      (congrArg (fun tr => encOpt (output tr)) (T.tapeAt_read i k a hReady p ψ))))
  have hRun : runLayered stages (withPacket ψ a) =
      ∑ p : Path P i k, withPacket (leaf p).2 (written p) := by
    change runLayered (T.circuit i k ++ F) (withPacket ψ a) = _
    rw [show runLayered (T.circuit i k ++ F) (withPacket ψ a) =
      runLayered F (runLayered (T.circuit i k) (withPacket ψ a)) from List.foldl_append,
      T.circuit_sum i k a hReady ψ,← nativeCircuitLinear_apply,map_sum]
    exact Finset.sum_congr rfl fun p _ => by
      rw [nativeCircuitLinear_apply]
      exact NativePacket.withPacket_compute _ _ _ (Classical.choose_spec (hWork p)).1 _
  have hFiberOutput (p : Path P i k) : output (T.read (i+k) (written p)) = output (leaf p).1 := by
    rw [show T.read (i+k) (written p) = T.read (i+k) (hist p) from hKeep _ _,T.tapeAt_read i k a hReady p ψ]
  have hBit (b : Qubits (P.n+tape)) (hn : runLayered stages (withPacket ψ a) b ≠ 0) (j : Fin D.inW.length) :
      b (bank j) = (padEnc (encOpt (readOutput b))).getD j.val false := by
    have hex : ∃ p : Path P i k, b ∘ packetWire P.n tape = written p := by
      by_contra! h
      apply hn
      rw [hRun,Finset.sum_apply]
      simp only [withPacket,if_neg (h _),Finset.sum_const_zero]
    obtain ⟨p,hp⟩ := hex
    let slot := Padded.outputWire M.toTM2ComputableAux cap t (Fin.castLE hSize j)
    have hRead := congrFun hp (L.work slot)
    change b (bank j) = written p (L.work slot) at hRead
    have hOut := congrFun (hBranchOutput p) (Fin.castLE hSize j)
    change work p slot = _ at hOut
    unfold readOutput
    rw [hp,hFiberOutput p]
    exact hRead.trans ((Steane.replaceBits_inside L.work (hist p) (work p) slot).trans hOut)
  have hFlag (p : Path P i k) : written p (terminalAnswer M cap t L hCapPos) = (output (leaf p).1).isSome := by
    let j : Fin (2*cap) := ⟨1,by omega⟩
    let slot := Padded.outputWire M.toTM2ComputableAux cap t j
    have he := congrFun (hBranchOutput p) j
    change work p slot = paddedBank cap (encOpt (output (leaf p).1)) j at he
    change written p (L.work slot) = _
    refine (Steane.replaceBits_inside L.work (hist p) (work p) slot).trans (he.trans ?_)
    cases output (leaf p).1 <;> rfl
  have hEntire : runLayered entire (Steane.onRegister place (withPacket ψ a)) =
      runLayered (packedDistinguisher D hD bank) (Steane.onRegister place (runLayered stages (withPacket ψ a))) := by
    change runLayered (Steane.embedCircuit place stages ++ packedDistinguisher D hD bank) _ = _
    rw [show runLayered (Steane.embedCircuit place stages ++ packedDistinguisher D hD bank)
      (Steane.onRegister place (withPacket ψ a)) = runLayered (packedDistinguisher D hD bank)
      (runLayered (Steane.embedCircuit place stages) (Steane.onRegister place (withPacket ψ a))) from List.foldl_append,
      Steane.run_onRegister]
  rw [hEntire]
  let weight (b : Qubits tape) := if b (terminalAnswer M cap t L hCapPos) then D.accept (output (T.read (i+k) b)) else 0
  have hDRead := packedDistinguisher_jointAcceptance D hD bank (runLayered stages (withPacket ψ a)) readOutput (fun b => b accepted) hBit
  refine hDRead.trans ?_
  have hMove (b : Qubits (P.n+tape)) :
      (if b accepted then ‖runLayered stages (withPacket ψ a) b‖^2 * D.accept (readOutput b) else 0) =
      weight (b ∘ packetWire P.n tape) * ‖runLayered stages (withPacket ψ a) b‖^2 := by
    change (if b accepted then _ else _) = (if b accepted then D.accept (readOutput b) else 0)*_
    split <;> ring
  refine (Finset.sum_congr rfl fun b _ => hMove b).trans ?_
  rw [hRun,withPacket_sum_weight written hInj (fun p => (leaf p).2) weight]
  apply Finset.sum_congr rfl
  intro p _
  change (if written p (terminalAnswer M cap t L hCapPos) then D.accept (output (T.read (i+k) (written p))) else 0)*bornWeight (leaf p).2 = _
  rw [hFlag p,hFiberOutput]
  change (if (output (leaf p).1).isSome then D.accept (output (leaf p).1) else 0)*bornWeight (leaf p).2 =
    if (output (leaf p).1).isSome then D.accept (output (leaf p).1)*bornWeight (leaf p).2 else 0
  by_cases hp : (output (leaf p).1).isSome = true <;> simp only [hp,Bool.false_eq_true,if_pos,if_false,zero_mul]

end AdaptiveTapeSchedule
end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAcceptedDistinguisherEffect


set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option maxRecDepth 7800

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix

/-- An adaptive path keeps an exact packet of subsequent messages and
reports at the original absolute clock. -/
theorem adaptivePath_extends_history (P : Prover) (next : Transcript → Str)
    (i k : ℕ) (history : Transcript) (p : Path P i k) (ψ : QState P.n) :
    ∃ tail : Transcript, tail.length = k ∧ (adaptivePath P next i k p history ψ).1 = history++tail := by
  induction k generalizing i history ψ with
  | zero => exact ⟨[],rfl,by simp [adaptivePath]⟩
  | succ k ih =>
    rcases p with ⟨raw,path⟩
    let packet := (next history,reply P.steps[i]? raw)
    obtain ⟨tail,hLen,hHist⟩ := ih (i+1) (history++[packet]) path (response P.steps[i]? (next history) ψ raw)
    refine ⟨packet::tail,by simp [hLen],?_⟩
    exact hHist.trans (by rw [List.append_assoc]; rfl)

/-- The exact quantum distinguisher applied to each accepted leaf is the
literal weighted effect used by the original verifier source comparison. -/
theorem acceptedDistinguisher_effect_dyad (D : QDistinguisher) (width : ℕ)
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (i k : ℕ) (history : Transcript) (ψ : QState P.n)
    (hWidth : ∀ tail : Transcript, tail.length = k → ∀ s, output (history++tail) = some s → s.length = width) :
    (nativeAcceptedWeightedEffect P next (fun tr => nativeOutputWord width (output tr)) i k history
      (fun o => D.accept (some (nativeOutputBits width o))) * Matrix.vecMulVec ψ (star ψ)).trace.re =
      ∑ p : Path P i k, let leaf := adaptivePath P next i k p history ψ
        let o := output leaf.1
        if o.isSome then D.accept o * bornWeight leaf.2 else 0 := by
  let out (h : Transcript) := nativeOutputWord width (output h)
  let weight (w : Qubits width) := D.accept (some (nativeOutputBits width w))
  let leaf (p : Path P i k) := adaptivePath P next i k p history ψ
  have hOne (w : Qubits width) :
      (nativeAcceptedOutput P next out i k history (Matrix.vecMulVec ψ (star ψ)) w).re =
        ∑ p : Path P i k, if out (leaf p).1 = some w then bornWeight (leaf p).2 else 0 := by
    rw [nativeAcceptedOutput_dyad]
    change runFrom (adaptiveParty next (fun tr => some [decide (out tr = some w)])) P (some [true]) i k history ψ = _
    rw [runFrom_eq_adaptivePaths]
    apply Finset.sum_congr rfl
    intro p _
    simp only [leaf,Option.some.injEq,List.cons.injEq,decide_eq_true_eq,and_true]
  rw [nativeAcceptedWeightedEffect_trace]
  simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  change (∑ w : Qubits width, weight w * (nativeAcceptedOutput P next out i k history (Matrix.vecMulVec ψ (star ψ)) w).re) = _
  simp only [hOne,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro p _
  change (∑ w : Qubits width, weight w * (if out (leaf p).1 = some w then bornWeight (leaf p).2 else 0)) =
    if (output (leaf p).1).isSome then D.accept (output (leaf p).1)*bornWeight (leaf p).2 else 0
  cases ho : output (leaf p).1 with
  | none => simp only [ho,out,nativeOutputWord,Option.bind_none,reduceCtorEq,if_false,mul_zero,Finset.sum_const_zero,Option.isSome_none,Bool.false_eq_true]
  | some s =>
    obtain ⟨tail,hLen,hHist⟩ := adaptivePath_extends_history P next i k history p ψ
    have hs : s.length = width := hWidth tail hLen s (by rw [← hHist]; exact ho)
    let w : Qubits width := fun j => s.getD j.val false
    have hw : out (leaf p).1 = some w := by
      unfold out nativeOutputWord
      rw [ho,Option.bind_some,if_pos hs]
    have he : output (leaf p).1 = some (nativeOutputBits width w) := (nativeOutputWord_some ..).mp hw
    rw [Finset.sum_eq_single w]
    · have hBits : nativeOutputBits width w = s := Option.some.inj (he.symm.trans ho)
      simp only [hw,if_true,Option.isSome_some,weight,hBits]
    · intro w' _ hne
      simp only [hw,Option.some.injEq,if_neg (Ne.symm hne),mul_zero]
    · simp

/-- The exact original accepted expectation is the quantum readout of
the bounded relative schedule, whenever the protected synthetic replay
sends the original messages on live prefixes and decodes its terminal
output exactly. -/
theorem acceptedExpectation_relativeDistinguisher (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (x tape : Str) (start rounds width : ℕ) (left right : Transcript) (ψ : QState P.n)
    (synthetic : Transcript → Str) (syntheticOut : Transcript → Option Str)
    (hSend : ∀ tail : Transcript, tail.length < rounds →
      (∃ extra : Transcript, (tail++extra).length = rounds ∧ (V.output (V.view x tape (left++tail++extra))).isSome = true) →
      (V.next (V.view x tape (left++tail))).take (V.msgBound x) = synthetic (right++tail))
    (hOutput : ∀ tail : Transcript, tail.length = rounds → V.output (V.view x tape (left++tail)) = syntheticOut (right++tail))
    (hWidth : ∀ tail : Transcript, tail.length = rounds → ∀ s, V.output (V.view x tape (left++tail)) = some s → s.length = width) :
    let Q := boundedRelativeProver P start rounds
    let rho := Matrix.vecMulVec ψ (star ψ)
    acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape start rounds left rho s).re) =
      ∑ p : Path Q 0 rounds,
        let leaf := adaptivePath Q synthetic 0 rounds p right ψ
        let o := syntheticOut leaf.1
        if o.isSome then D.accept o * bornWeight leaf.2 else 0 := by
  intro Q rho
  let relativeRho : Matrix (Qubits Q.n) (Qubits Q.n) ℂ := Matrix.vecMulVec ψ (star ψ)
  let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
  let output (tr : Transcript) := V.output (V.view x tape tr)
  let read (tr : Transcript) := nativeOutputWord width (output tr)
  let readSynthetic (tr : Transcript) := nativeOutputWord width (syntheticOut tr)
  let w (o : Qubits width) := D.accept (some (nativeOutputBits width o))
  have hSynWidth (tail : Transcript) (ht : tail.length = rounds) (s : Str)
      (h : syntheticOut (right++tail) = some s) : s.length = width := by
    exact hWidth tail ht s ((hOutput tail ht).trans h)
  have hPair := nativeAcceptedWeightedEffect_congr_accepting_suffix Q next synthetic read readSynthetic 0 rounds left right w
    (fun tail ht hLive => by
      obtain ⟨extra,hLen,hLive⟩ := hLive
      apply hSend tail ht
      refine ⟨extra,hLen,?_⟩
      change (output (left++tail++extra)).isSome = true
      cases ho : output (left++tail++extra)
      · simp only [read,ho,nativeOutputWord,Option.bind_none,Option.isSome_none,Bool.false_eq_true] at hLive
      · rfl)
    (fun tail ht => congrArg (nativeOutputWord width) (hOutput tail ht))
  have hMass (o : Qubits width) :
      (nativeAcceptedOutput Q next read 0 rounds left relativeRho o).re =
        (verifierAcceptedSuffix V P x tape start rounds left rho (nativeOutputBits width o)).re := by
    rw [verifierAcceptedSuffix_nativeOutput V P x tape start rounds width left rho o]
    change (nativeAcceptedOutput Q next read 0 rounds left relativeRho o).re = (nativeAcceptedOutput P next read start rounds left rho o).re
    exact (nativeAcceptedOutput_dyad Q next read 0 rounds left ψ o).trans
      ((runFrom_boundedRelativeProver (party next (fun tr => decide (read tr = some o))) P (some [true])
        start rounds 0 rounds (by omega) left ψ).trans (nativeAcceptedOutput_dyad P next read start rounds left ψ o).symm)
  calc
    _ = acceptedExpectation D (finiteNativeOutput (nativeOutputBits width)
        (fun o => (nativeAcceptedOutput P next read start rounds left rho o).re)) := by
      apply congrArg (acceptedExpectation D)
      funext s
      exact verifierAcceptedSuffix_nativeOutput_finite V P x tape start rounds width left rho hWidth s
    _ = ∑ o : Qubits width, w o * (nativeAcceptedOutput Q next read 0 rounds left relativeRho o).re := by
      rw [acceptedExpectation_nativeOutput]
      simp only [hMass]
      apply Finset.sum_congr rfl
      intro o _
      rw [verifierAcceptedSuffix_nativeOutput]
    _ = (nativeAcceptedWeightedEffect Q next read 0 rounds left w * relativeRho).trace.re := by
      rw [nativeAcceptedWeightedEffect_trace]
      simp only [Complex.re_sum,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
    _ = _ := by
      rw [hPair]
      exact acceptedDistinguisher_effect_dyad D width Q synthetic syntheticOut 0 rounds right ψ hSynWidth

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedCoreFullMass


set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped BigOperators Classical

noncomputable section

/-- A certified physical reply block carrying the whole core mass
advances the literal adaptive prover on the same original transcript.
The controller contracts use only the stored chronological reply words. -/
theorem sharedEvalAdaptivePath_full_mass {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ rounds) (past : Transcript) (ψ : QState P.n)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (good : Transcript → QState (sharedEvalWidth M P gates reports rounds) → Prop)
    (valid : (Fin count → Qubits reports) → Prop)
    (record : (Fin count → Qubits reports) → Fin count → SharedEvalRecord P.n gates reports)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let initial : QState Q.n := appendZeroState ψ work ∘ xorBits carried
    let successor (raw : Fin count → Qubits reports) := (List.ofFn (record raw)).foldl sharedEvalCoreStep ψ
    let words (raw : Fin count → Qubits reports) (tr : Transcript) :=
      ∀ j : Fin count, (tr[past.length+j.val]?).map Prod.snd = some (List.ofFn (raw j))
    (∀ j : Fin count, (sharedEvalPlacement M P gates reports rounds ⟨first+j.val,by have := j.isLt; omega⟩).WorkspaceZero
      M.toTM2ComputableAux initial) →
    (∀ raw, valid raw → ∀ tr, past <+: tr → tr.length = past.length+count → words raw tr → ∀ j : Fin count,
      (record raw j).reply = raw j ∧ next (tr.take (past.length+j.val)) =
        evalProgram P.n gates reports (record raw j).circuit (record raw j).dataFits) →
    (∀ raw, valid raw → ∀ tr, past <+: tr → tr.length = past.length+count → words raw tr →
      ∀ mask : Qubits Q.n, (∀ j, j.val < P.n → mask j = false) →
        good tr (appendZeroState (successor raw) work ∘ xorBits mask)) →
    (∑ raw, if valid raw then bornWeight (successor raw) else 0) = bornWeight ψ →
    bornWeight initial ≤ ∑ path : Path Q (P.steps.length+first) count,
      let leaf := adaptivePath Q next (P.steps.length+first) count path past initial
      if good leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro Q work initial successor words hClean hCommand hGood hWeight
  let w := sharedEvalReplyWords M P gates reports rounds first count hFit
  let terminal (raw : Fin count → Qubits reports) := past ++
    (adaptiveRecords Q next (P.steps.length+first) count (w.symm raw) past).map Prod.snd
  have hPrefix (raw) : past <+: terminal raw := List.prefix_append ..
  have hReply (raw) : (terminal raw).length = past.length+count ∧ words raw (terminal raw) :=
    sharedEvalReplyWords_terminal M P gates reports rounds next first count hFit past raw
  have hLower := sharedEvalAdaptivePath_good_mass M P gates reports rounds next first count hFit past ψ carried hCore
    good valid record hDecoder (fun raw hv j => by
      obtain ⟨hRecord,hNext⟩ := hCommand raw hv (terminal raw) (hPrefix raw) (hReply raw).1 (hReply raw).2 j
      exact ⟨hRecord,hClean j,hNext⟩)
    (fun raw hv mask hMask => hGood raw hv (terminal raw) (hPrefix raw) (hReply raw).1 (hReply raw).2 mask hMask)
  have hInitial : bornWeight initial = bornWeight ψ := by
    trans bornWeight (appendZeroState ψ work)
    · unfold bornWeight
      exact Equiv.sum_comp (xorMask_involutive carried).toPerm (fun x => ‖appendZeroState ψ work x‖ ^ 2)
    · exact appendZeroState_bornWeight _ _
  rw [hInitial,← hWeight]
  exact hLower

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedCoreFutureWorkspace


set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped Classical BigOperators

/-- The workspace for an unused scheduled cut remains zero through an
arbitrary intervening block of the actual prover and verifier. -/
theorem sharedEval_workspace_through_block {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) (j : Fin rounds)
    (next : Transcript → Str) (first count : ℕ)
    (hFit : first+count ≤ P.steps.length+j.val) (past : Transcript) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let site := sharedEvalPlacement M P gates reports rounds j
    ∀ (path : Path Q first count) (ψ : QState Q.n),
      site.WorkspaceZero M.toTM2ComputableAux ψ →
      site.WorkspaceZero M.toTM2ComputableAux (adaptivePath Q next first count path past ψ).2 := by
  intro Q site
  induction count generalizing first past with
  | zero => intro path ψ h; exact h
  | succ count ih =>
    intro path ψ h
    obtain ⟨a,tail⟩ := path
    let step := Q.steps[first]?
    let msg := next past
    let raw := reply step a
    have hStep := appendSharedPipeline_workspace_before M.toTM2ComputableAux P
      (sharedEvalBounds M P.n gates reports) rfl rounds j first (by omega) msg raw ψ h
    change site.WorkspaceZero M.toTM2ComputableAux (rawResponse step msg raw ψ) at hStep
    erw [rawResponse_reply step msg a ψ] at hStep
    exact ih (first+1) (by omega) (past++[(msg,raw)]) tail (response step msg ψ a) hStep

/-- Adding freshness of all future workspaces to the branch invariant
does not remove any of the mass certified by a successful block. -/
theorem sharedEval_good_mass_with_futureWork {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds : ℕ) (next : Transcript → Str) (first count : ℕ)
    (past : Transcript) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    ∀ (ψ : QState Q.n) (good : Transcript → QState Q.n → Prop),
    let clean (_tr : Transcript) (ψ : QState Q.n) :=
      ∀ j : Fin rounds, first+count ≤ P.steps.length+j.val →
        (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux ψ
    clean past ψ →
    (∑ path : Path Q first count,
      let leaf := adaptivePath Q next first count path past ψ
      if good leaf.1 leaf.2 then bornWeight leaf.2 else 0) =
    ∑ path : Path Q first count,
      let leaf := adaptivePath Q next first count path past ψ
      if good leaf.1 leaf.2 ∧ clean leaf.1 leaf.2 then bornWeight leaf.2 else 0 := by
  intro Q ψ good clean hReady
  apply Finset.sum_congr rfl
  intro path _
  have hClean : clean (adaptivePath Q next first count path past ψ).1 (adaptivePath Q next first count path past ψ).2 := by
    intro j hj
    exact sharedEval_workspace_through_block M P gates reports rounds j next first count hj past path ψ (hReady j hj)
  simp only [hClean,and_true]

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedCoreEventEffect


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity HNTest HNTest.NativeMeasurement Steane
open IndependentEnsembleHybrid
open scoped Classical Matrix

noncomputable section

def SharedEvalRecord.operator {n gates reports : ℕ} (record : SharedEvalRecord n gates reports) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  let e := Fin.castLEEmb record.dataFits
  reportRows (nativeCircuitLinear (embedCircuit e record.circuit.circ)).toMatrix'
    (fun x => decide (desiredReport record.circuit.outW (x ∘ e) = record.reply))

theorem SharedEvalRecord.operator_mulVec {n gates reports : ℕ} (record : SharedEvalRecord n gates reports)
    (ψ : QState n) : record.operator *ᵥ ψ = sharedEvalCoreStep ψ record := by
  funext x
  unfold operator
  rw [reportRows_mulVec]
  simp only [decide_eq_true_eq,sharedEvalCoreStep]
  have h := congrFun (nativeCircuitLinear_apply
    (embedCircuit (Fin.castLEEmb record.dataFits) record.circuit.circ) ψ) x
  rw [← Matrix.toLin'_apply,Matrix.toLin'_toMatrix']
  exact if_congr Iff.rfl h rfl

/-- The Gram effect of one selected chronological path on the original
prover core, with the padded report projection at each step. -/
def sharedEvalPathEffect {n gates reports : ℕ} : List (SharedEvalRecord n gates reports) →
    Matrix (Qubits n) (Qubits n) ℂ
  | [] => 1
  | record :: rest => record.operatorᴴ * sharedEvalPathEffect rest * record.operator

theorem sharedEvalPathEffect_quad {n gates reports : ℕ} (records : List (SharedEvalRecord n gates reports))
    (ψ : QState n) : (quad (sharedEvalPathEffect records) ψ).re =
    bornWeight (records.foldl sharedEvalCoreStep ψ) := by
  induction records generalizing ψ with
  | nil => simp only [sharedEvalPathEffect,List.foldl_nil,quad,Matrix.one_mulVec,dotProduct,
      Pi.star_apply,Complex.re_sum,bornWeight,Complex.star_def,← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re,Complex.sq_norm]
  | cons record rest ih =>
    rw [sharedEvalPathEffect,List.foldl_cons,← record.operator_mulVec,← ih]
    unfold quad
    simp only [Matrix.star_mulVec,Matrix.dotProduct_mulVec,Matrix.vecMul_vecMul]

/-- The mass of each passing physical path depends only on the ordered
reduced input density of the used wires. This holds before summing reports. -/
theorem sharedEvalCoreFold_placed_marginal {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : List (SharedEvalRecord n localGates reports)) (large : List (SharedEvalRecord m gates reports))
    (hPlaced : List.Forall₂ (SharedEvalRecord.Placed e) small large) (ψ : QState m) :
    bornWeight (large.foldl sharedEvalCoreStep ψ) =
      ((sharedEvalPathEffect small) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  rw [sharedEvalCoreFold_placed_weight e small large hPlaced]
  simp_rw [← sharedEvalPathEffect_quad]
  rw [← Complex.re_sum,referenceMarginal_quad_trace]

/-- Feeding a rank-one conditional prepared state multiplies the compact
path weight by exactly the original preparation branch mass. -/
theorem sharedEvalCoreFold_placed_rankOne {n m gates localGates reports : ℕ} (e : Fin n ↪ Fin m)
    (small : List (SharedEvalRecord n localGates reports)) (large : List (SharedEvalRecord m gates reports))
    (hPlaced : List.Forall₂ (SharedEvalRecord.Placed e) small large) (ψ : QState m) (base : QState n) (weight : ℝ)
    (hMarginal : referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) =
      (weight : ℂ) • Matrix.vecMulVec base (star base)) :
    bornWeight (large.foldl sharedEvalCoreStep ψ) = weight*bornWeight (small.foldl sharedEvalCoreStep base) := by
  have hTrace (E : Matrix (Qubits n) (Qubits n) ℂ) :
      (E * Matrix.vecMulVec base (star base)).trace = quad E base := by
    change (∑ i : Qubits n, ∑ j : Qubits n, E i j*(base j*star (base i))) =
      ∑ i : Qubits n, star (base i)*∑ j : Qubits n, E i j*base j
    simp_rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [sharedEvalCoreFold_placed_marginal e small large hPlaced,hMarginal,Matrix.mul_smul,Matrix.trace_smul,
    smul_eq_mul,hTrace,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero,sharedEvalPathEffect_quad]

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedReducedEvents


set_option autoImplicit false
set_option maxHeartbeats 1700000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement
open scoped Classical Matrix

noncomputable section

theorem compactRecords_of_placed {n core gates reports : ℕ} (e : Fin n ↪ Fin core)
    (large : List (SharedEvalRecord core gates reports)) (hPlaced : ∀ r ∈ large, r.toCommand.PlacedOn e) :
    ∃ small : List (SharedEvalRecord n gates reports), List.Forall₂ (SharedEvalRecord.Placed e) small large := by
  induction large with
  | nil => exact ⟨[],List.Forall₂.nil⟩
  | cons r rs ih =>
    obtain ⟨small,hSmall⟩ := r.placed_of_command e (hPlaced r List.mem_cons_self)
    obtain ⟨rest,hRest⟩ := ih (fun s hs => hPlaced s (List.mem_cons_of_mem _ hs))
    exact ⟨small::rest,List.Forall₂.cons hSmall hRest⟩

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate12_fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds

/-- Evaluate an actual honest output event on the reduced input density
of the private tape's active computation wires. Every local branch uses
the literal chronological padded reports and the original acceptance. -/
def SharedEvalReducedEventPathLaw (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (event : Finset Str) (width : Str → ℕ) (e : ∀ tape, Fin (width tape) ↪ Fin P.n) : Prop :=
    let x := commonInput lam C
    let next (tape : Qubits (V.coinLen x)) tr := (V.next (V.view x (List.ofFn tape) tr)).take (V.msgBound x)
    let accept (tape : Qubits (V.coinLen x)) tr := acceptedEvent (V.output (V.view x (List.ofFn tape) tr)) event
    let init tape (a : Path P 0 P.steps.length) := adaptivePath P (next tape) 0 P.steps.length a [] (zeroState P.n)
    let path (raw : Fin rounds → Qubits reports) := (sharedEvalReplyWords M P gates reports rounds 0 rounds (by simp)).symm raw
    let rows tape a raw := adaptiveRecords (cvqcPrivate12_fullProver M P gates reports rounds) (next tape) P.steps.length rounds
      (path raw) (init tape a).1
    let terminal tape a raw := (init tape a).1 ++ (rows tape a raw).map Prod.snd
    ∃ (large : Qubits (V.coinLen x) → Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
          List (Fin rounds × SharedEvalRecord P.n gates reports))
      (small : ∀ tape : Qubits (V.coinLen x), Path P 0 P.steps.length → (Fin rounds → Qubits reports) →
          List (SharedEvalRecord (width (List.ofFn tape)) gates reports)),
      (∀ tape a raw, accept tape (terminal tape a raw) = true →
        rows tape a raw = (large tape a raw).map (sharedEvalLiteralRecord M P gates reports rounds) ∧
        (large tape a raw).map (fun r => List.ofFn r.2.reply) = List.ofFn (fun i => List.ofFn (raw i)) ∧
        List.Forall₂ (SharedEvalRecord.Placed (e (List.ofFn tape))) (small tape a raw) ((large tape a raw).map Prod.snd)) ∧
      (∑ s ∈ event, outDist V (cvqcPrivate12_fullProver M P gates reports rounds) lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
        ∑ tape : Qubits (V.coinLen x), ∑ a : Path P 0 P.steps.length, ∑ raw : Fin rounds → Qubits reports,
          if accept tape (terminal tape a raw) then
            let input := (init tape a).2
            ((sharedEvalPathEffect (small tape a raw)) *
              referenceMarginal (e (List.ofFn tape)) (Matrix.vecMulVec input (star input))).trace.re else 0

theorem outDist_event_eq_sharedEvalReducedPaths (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (event : Finset Str) (width : Str → ℕ) (e : ∀ tape, Fin (width tape) ↪ Fin P.n)
    (hEvent : SharedEvalEventPathLawWith M P gates reports rounds V lam C event (fun tape _ _ cmd => cmd.PlacedOn (e tape))) :
    SharedEvalReducedEventPathLaw M P gates reports rounds V lam C event width e := by
  unfold SharedEvalReducedEventPathLaw
  intro x next accept init path rows terminal
  obtain ⟨large,hLarge,hMass⟩ := hEvent
  have hSmall (tape : Qubits (V.coinLen x)) (a : Path P 0 P.steps.length) (raw : Fin rounds → Qubits reports) :
      ∃ small : List (SharedEvalRecord (width (List.ofFn tape)) gates reports),
        accept tape (terminal tape a raw) = true →
        List.Forall₂ (SharedEvalRecord.Placed (e (List.ofFn tape))) small ((large tape a raw).map Prod.snd) := by
    by_cases h : accept tape (terminal tape a raw) = true
    · obtain ⟨small,hPlaced⟩ := compactRecords_of_placed (e (List.ofFn tape)) ((large tape a raw).map Prod.snd) (by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        exact (hLarge tape a raw h).2.2 s hs)
      exact ⟨small,fun _ => hPlaced⟩
    · exact ⟨[],fun he => (h he).elim⟩
  choose small hPlaced using hSmall
  refine ⟨large,small,fun tape a raw h => ⟨(hLarge tape a raw h).1,(hLarge tape a raw h).2.1,hPlaced tape a raw h⟩,?_⟩
  rw [hMass]
  congr 1
  apply Finset.sum_congr rfl
  intro tape _
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro raw _
  change (if accept tape (terminal tape a raw) then
      bornWeight ((large tape a raw).foldl (fun ψ r => sharedEvalCoreStep ψ r.2) (init tape a).2) else 0) =
    (if accept tape (terminal tape a raw) then
      ((sharedEvalPathEffect (small tape a raw)) * referenceMarginal (e (List.ofFn tape))
        (Matrix.vecMulVec (init tape a).2 (star (init tape a).2))).trace.re else 0)
  by_cases h : accept tape (terminal tape a raw) = true
  · simp only [if_pos h,← List.foldl_map]
    exact sharedEvalCoreFold_placed_marginal (e (List.ofFn tape)) _ _ (hPlaced tape a raw h) (init tape a).2
  · simp only [if_neg h]

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedReducedContinuation


set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeProgramEncoding
open HNTest.NativeMeasurement IndependentEnsembleHybrid
open scoped Matrix ComplexOrder MatrixOrder Classical

noncomputable section

private theorem cvqcPrivate13_pathEffect_posSemidef {n gates reports : ℕ} (records : List (SharedEvalRecord n gates reports)) :
    (sharedEvalPathEffect records).PosSemidef := by
  induction records with
  | nil => exact Matrix.PosSemidef.one
  | cons r rs ih => exact ih.conjTranspose_mul_mul_same r.operator

private theorem cvqcPrivate13_quad_one_value {n : ℕ} [DecidableEq (Qubits n)] (ψ : QState n) :
    quad (1 : Matrix (Qubits n) (Qubits n) ℂ) ψ = (bornWeight ψ : ℂ) := by
  simp only [quad,Matrix.one_mulVec,dotProduct,Pi.star_apply,bornWeight,Complex.star_def,
    ← Complex.normSq_eq_conj_mul_self,Complex.ofReal_sum,Complex.sq_norm]

private theorem cvqcPrivate13_quad_trace {n : ℕ} (F : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    (F * Matrix.vecMulVec ψ (star ψ)).trace = quad F ψ := by
  rw [Matrix.mul_vecMulVec,Matrix.trace_vecMulVec,quad,dotProduct_comm]

private theorem cvqcPrivate13_quad_one_sub {n : ℕ} [DecidableEq (Qubits n)] (F : Matrix (Qubits n) (Qubits n) ℂ) (ψ : QState n) :
    quad (1-F) ψ = (bornWeight ψ : ℂ)-quad F ψ := by
  rw [← cvqcPrivate13_quad_one_value ψ]
  simp only [quad,Matrix.sub_mulVec,dotProduct_sub]

private theorem cvqcPrivate13_runFrom_bool_le_weight (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start count : ℕ) (history : Transcript) (ψ : QState P.n) :
    runFrom (party next accept) P (some [true]) start count history ψ ≤ bornWeight ψ := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  rw [runFrom_eq_adaptiveEffect]
  let E := adaptiveEffect P next accept start count history
  have h := (Complex.nonneg_iff.mp ((adaptiveEffect_bounded P next accept start count history).2.dotProduct_mulVec_nonneg ψ)).1
  change 0 ≤ (quad ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)-E) ψ).re at h
  rw [cvqcPrivate13_quad_one_sub,Complex.sub_re,Complex.ofReal_re] at h
  exact sub_nonneg.mp h

private theorem cvqcPrivate13_exists_compactInput {n m : ℕ} (e : Fin n ↪ Fin m) (u : QState n) :
    ∃ ψ : QState m, referenceMarginal e (Matrix.vecMulVec ψ (star ψ)) = Matrix.vecMulVec u (star u) ∧
      bornWeight ψ = bornWeight u := by
  let chart := wireSubsetBasisEquiv e
  let zero : {i : Fin m // i ∉ Set.range e} → Bool := fun _ => false
  let ψ : QState m := fun x => if (chart x).2 = zero then u (chart x).1 else 0
  have hChart (x : Qubits n) (s : {i : Fin m // i ∉ Set.range e} → Bool) :
      ψ (chart.symm (x,s)) = if s = zero then u x else 0 := by simp [ψ]
  refine ⟨ψ,?_,?_⟩
  · ext x y
    change (∑ s, ψ (chart.symm (x,s))*star (ψ (chart.symm (y,s)))) = u x*star (u y)
    simp_rw [hChart]
    rw [Finset.sum_eq_single zero]
    · simp
    · intro s _ hs
      simp [hs]
    · simp
  · change (∑ x, ‖ψ x‖^2) = _
    rw [← chart.symm.sum_comp (fun x => ‖ψ x‖^2),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    simp_rw [hChart]
    rw [Finset.sum_eq_single zero]
    · simp
    · intro s _ hs
      simp [hs]
    · simp

variable {f : Str → Str} (M : TM2ComputableInPolyTime (id : Str → Str) id f) [∀ k, Fintype (M.tm.Γ k)]
variable (P : Prover) (gates reports rounds : ℕ)

private abbrev cvqcPrivate13_fullProver := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
private abbrev cvqcPrivate13_work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)

/-- The exact accepted continuation after a fixed preparation history
is one bounded effect on the active computation input. The equivalence
holds for arbitrary incoming entanglement and all literal suffix reports. -/
theorem exists_sharedEvalReducedEffect {n : ℕ} (e : Fin n ↪ Fin P.n)
    (next : Transcript → Str) (accept : Transcript → Bool) (history : Transcript)
    (hCertified : ∀ a : Path (cvqcPrivate13_fullProver M P gates reports rounds) P.steps.length rounds,
      let rows := adaptiveRecords (cvqcPrivate13_fullProver M P gates reports rounds) next P.steps.length rounds a history
      let last := history++rows.map Prod.snd
      accept last = true → ∀ i : Fin rounds,
        ∃ cmd : SharedEvalCommand P.n gates,
          next (last.take (history.length+i.val)) = evalProgram P.n gates reports cmd.circuit cmd.dataFits ∧ cmd.PlacedOn e)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    ∃ E : Matrix (Qubits n) (Qubits n) ℂ, IndependentEnsembleHybrid.IsEffect E ∧
      ∀ ψ : QState P.n,
        runFrom (party next accept) (cvqcPrivate13_fullProver M P gates reports rounds) (some [true]) P.steps.length rounds history
          (appendZeroState ψ (cvqcPrivate13_work M P gates reports rounds)) =
          (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  let Q := cvqcPrivate13_fullProver M P gates reports rounds
  let decide (tr : Transcript) := some [accept tr]
  let last (a : Path Q P.steps.length rounds) := history++(adaptiveRecords Q next P.steps.length rounds a history).map Prod.snd
  have hAccepted (tr : Transcript) : decide tr = some [true] ↔ accept tr = true := by cases h : accept tr <;> simp [decide,h]
  obtain ⟨large,hLarge,hMass⟩ := runFrom_sharedEvalCorePaths_with M P gates reports rounds next decide [true] history
    (fun _ _ cmd => cmd.PlacedOn e) (fun a h => hCertified a ((hAccepted (last a)).mp h)) hDecoder
  have chooseSmall (a : Path Q P.steps.length rounds) : ∃ small : List (SharedEvalRecord n gates reports),
      accept (last a) = true → List.Forall₂ (SharedEvalRecord.Placed e) small ((large a).map Prod.snd) := by
    by_cases h : accept (last a) = true
    · obtain ⟨small,hPlaced⟩ := compactRecords_of_placed e ((large a).map Prod.snd) (by
        intro r hr
        obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hr
        exact (hLarge a ((hAccepted (last a)).mpr h)).2.2 s hs)
      exact ⟨small,fun _ => hPlaced⟩
    · exact ⟨[],fun he => (h he).elim⟩
  choose small hSmall using chooseSmall
  let effect (a : Path Q P.steps.length rounds) := if accept (last a) then sharedEvalPathEffect (small a) else 0
  let E := ∑ a : Path Q P.steps.length rounds, effect a
  have hE (ψ : QState P.n) :
      runFrom (party next accept) Q (some [true]) P.steps.length rounds history
        (appendZeroState ψ (cvqcPrivate13_work M P gates reports rounds)) =
        (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
    change runFrom (adaptiveParty next decide) Q (some [true]) P.steps.length rounds history
      (appendZeroState ψ (cvqcPrivate13_work M P gates reports rounds)) = _
    rw [hMass ψ]
    change _ = ((∑ a, effect a) * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re
    rw [Finset.sum_mul,Matrix.trace_sum,Complex.re_sum]
    apply Finset.sum_congr rfl
    intro a _
    change (if decide (last a) = some [true] then bornWeight ((large a).foldl (fun φ r => sharedEvalCoreStep φ r.2) ψ) else 0) = _
    by_cases h : accept (last a) = true
    · rw [if_pos ((hAccepted (last a)).mpr h)]
      simp only [effect,if_pos h,← List.foldl_map]
      exact sharedEvalCoreFold_placed_marginal e _ _ (hSmall a h) ψ
    · rw [if_neg (fun he => h ((hAccepted (last a)).mp he))]
      simp [effect,h]
  have hPos : E.PosSemidef := Matrix.posSemidef_sum _ fun a _ => by
    by_cases h : accept (last a) = true
    · simpa only [effect,if_pos h] using cvqcPrivate13_pathEffect_posSemidef (small a)
    · simpa only [effect,if_neg h] using (Matrix.PosSemidef.zero : (0 : Matrix (Qubits n) (Qubits n) ℂ).PosSemidef)
  refine ⟨E,⟨hPos,?_⟩,hE⟩
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (Matrix.isHermitian_one.sub hPos.isHermitian)
  intro u
  obtain ⟨ψ,hMarginal,hNorm⟩ := cvqcPrivate13_exists_compactInput e u
  have hBound := cvqcPrivate13_runFrom_bool_le_weight Q next accept P.steps.length rounds history
    (appendZeroState ψ (cvqcPrivate13_work M P gates reports rounds))
  rw [hE,hMarginal,cvqcPrivate13_quad_trace] at hBound
  have hBound' : (quad E u).re ≤ bornWeight u :=
    hBound.trans_eq ((appendZeroState_bornWeight ψ (cvqcPrivate13_work M P gates reports rounds)).trans hNorm)
  have hImag : (quad E u).im = 0 := (Complex.nonneg_iff.mp (hPos.dotProduct_mulVec_nonneg u)).2.symm
  change 0 ≤ quad ((1 : Matrix (Qubits n) (Qubits n) ℂ)-E) u
  rw [cvqcPrivate13_quad_one_sub]
  exact Complex.nonneg_iff.mpr ⟨by simpa only [Complex.sub_re,Complex.ofReal_re] using sub_nonneg.mpr hBound',
    by simp only [Complex.sub_im,Complex.ofReal_im,hImag,sub_zero]⟩

/-- The actual clipped verifier can use the compact effect after any
original preparation and disclosure transcript of the right length. -/
theorem sharedEvalVerifier_continuationEffect {n : ℕ} (e : Fin n ↪ Fin P.n)
    (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit) (tape : Str) (event : Finset Str)
    (history : Transcript) (hHistory : history.length = P.steps.length)
    (hRounds : V.rounds (commonInput lam C) = P.steps.length+rounds)
    (hSpec : ProtocolEvalCommandSpecWith V lam C P.steps.length P.n gates reports
      (fun tape' _ _ cmd => tape' = tape → cmd.PlacedOn e))
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n),
      f (evalProgram n g r E hFit) = rawEvalProgram n g r E hFit) :
    let x := commonInput lam C
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let accept := fun tr => acceptedEvent (V.output (V.view x tape tr)) event
    ∃ E : Matrix (Qubits n) (Qubits n) ℂ, IndependentEnsembleHybrid.IsEffect E ∧
      ∀ ψ : QState P.n,
        runFrom (party next accept) (cvqcPrivate13_fullProver M P gates reports rounds) (some [true]) P.steps.length rounds history
          (appendZeroState ψ (cvqcPrivate13_work M P gates reports rounds)) =
          (E * referenceMarginal e (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  intro x next accept
  apply exists_sharedEvalReducedEffect M P gates reports rounds e next accept history _ hDecoder
  intro a rows last hAccept i
  have hLen : last.length = V.rounds x := by
    change (history++rows.map Prod.snd).length = _
    rw [List.length_append,List.length_map,hHistory,show rows.length = rounds from adaptiveRecords_length ..,hRounds]
  have hSome : (V.output (V.view x tape last)).isSome = true := by
    change acceptedEvent (V.output (V.view x tape last)) event = true at hAccept
    cases h : V.output (V.view x tape last) with
    | none => simp [acceptedEvent,h] at hAccept
    | some s => rfl
  have hIn : P.steps.length+i.val < last.length := by
    rw [hLen,hRounds]
    exact Nat.add_lt_add_left i.isLt _
  obtain ⟨cmd,_,hMessage,hPlaced⟩ := hSpec tape last (P.steps.length+i.val) hLen (Nat.le_add_right ..) hIn hSome
  rw [hHistory]
  exact ⟨cmd,hMessage,hPlaced rfl⟩

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedHonestSourcePaths


set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeRoundSerializer NativeEvalProgram
open scoped Classical

noncomputable section

private theorem cvqcPrivate14_widenPlacedSourceStep {n m l : ℕ} (e : Fin n ↪ Fin m) (h : m ≤ l) (s : RoundStep n) :
    widenPipelinePrefixStep h (remapStep e s) = remapStep (e.trans (Fin.castLEEmb h)) s := by
  rw [← remapStep_trans]
  let cast : Fin m ↪ Fin l := Fin.castLEEmb h
  change (⟨(remapStep e s).inW.map cast,Steane.embedCircuit cast (remapStep e s).circ,
    (remapStep e s).outW.map cast⟩ : RoundStep l) = remapStep cast (remapStep e s)
  have hLayer (c : Layered m) :
      Steane.embedCircuit cast (singletonLayers c) = singletonLayers (Steane.embedCircuit cast (singletonLayers c)) := by
    have hFlat (word : List (Instr m)) :
        (word.map (fun g => [Steane.embedInstr cast g])).flatten = word.map (Steane.embedInstr cast) := by
      induction word with
      | nil => rfl
      | cons g gs ih => simp [ih]
    unfold Steane.embedCircuit singletonLayers
    rw [List.map_map]
    simp only [Function.comp_def,List.map_singleton,hFlat,List.map_map]
  exact congrArg (fun c => (⟨(remapStep e s).inW.map cast,c,(remapStep e s).outW.map cast⟩ : RoundStep l))
    (hLayer (Steane.embedCircuit e s.circ))

private theorem cvqcPrivate14_sourcePaths_after_width (P Q : Prover) (scratch : ℕ) (hWidth : Q.n = P.n+scratch)
    (next : Transcript → Str) (accept : Transcript → Bool) (message : ℕ → Str) (cutoff tail : ℕ)
    (hFixed : ∀ tr : Transcript, tr.length < cutoff → next tr = message tr.length)
    (hSteps : ∀ j < cutoff, Q.steps[j]? = P.steps[j]?.map
      (remapStep (Fin.castLEEmb (hWidth.symm ▸ Nat.le_add_right P.n scratch)))) :
    runParty (party next accept) Q (cutoff+tail) (some [true]) =
      ∑ a : Path P 0 cutoff,
        let history := pathTranscript P message 0 cutoff a
        let ψ := pathState P message 0 cutoff a (zeroState P.n)
        runFrom (party next accept) Q (some [true]) cutoff tail history
          (fun x => appendZeroState ψ scratch (x ∘ Fin.cast hWidth.symm)) := by
  cases Q with
  | mk n steps =>
    change n = P.n+scratch at hWidth
    subst n
    have h := runFrom_prefix_paths_appendZero P scratch steps next accept message cutoff hFixed hSteps
      0 cutoff tail [] rfl (by simp) (zeroState P.n)
    change runParty (party next accept) ⟨P.n+scratch,steps⟩ (cutoff+tail) (some [true]) =
      ∑ a : Path P 0 cutoff, runFrom (party next accept) ⟨P.n+scratch,steps⟩ (some [true]) cutoff tail
        (pathTranscript P message 0 cutoff a) (appendZeroState (pathState P message 0 cutoff a (zeroState P.n)) scratch)
    simpa only [runParty,Nat.zero_add,List.nil_append,appendZeroState_zeroState] using h

variable {r : ℕ} {decode : Str → Str}
variable (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
variable (d : HonestRSPSchedule r) (copies : List MBQCDimensions)
variable (hData : d.attempts*d.tag.stride+mbqcVertexCount copies ≤ d.tag.pipeline.data)
variable (gates reports rounds : ℕ)

private abbrev cvqcPrivate14_sourceProver := d.prover A
private abbrev cvqcPrivate14_prepProver := routedSourceMBQCProver A d copies hData
private abbrev cvqcPrivate14_evalBounds := sharedEvalBounds M (cvqcPrivate14_prepProver A d copies hData).n gates reports
private abbrev cvqcPrivate14_fullProver := appendSharedPipeline M.toTM2ComputableAux (cvqcPrivate14_prepProver A d copies hData).appendDisclosure
  (cvqcPrivate14_evalBounds M A d copies hData gates reports) rfl rounds
private abbrev cvqcPrivate14_mbqcAncillas := mbqcVertexCount copies*7
private abbrev cvqcPrivate14_evalAncillas := rounds*((cvqcPrivate14_evalBounds M A d copies hData gates reports).width M.toTM2ComputableAux-
  (cvqcPrivate14_evalBounds M A d copies hData gates reports).data)

/-- The full honest prover through the target still begins with the same
source attempt instruments. Each original grouped source outcome enters
its actual remaining verifier continuation with the unnormalized product
state and the fresh physical workspaces. -/
theorem HonestRSPSchedule.sharedEval_sourcePaths (next : Transcript → Str) (accept : Transcript → Bool)
    (message : ℕ → Str) (hFixed : ∀ tr : Transcript, tr.length < 2*d.attempts → next tr = message tr.length)
    (remaining : ℕ) :
    let P := cvqcPrivate14_sourceProver A d
    let Q := cvqcPrivate14_fullProver M A d copies hData gates reports rounds
    let scratch := cvqcPrivate14_mbqcAncillas copies+cvqcPrivate14_evalAncillas M A d copies hData gates reports rounds
    let width : Q.n = P.n+scratch := Nat.add_assoc ..
    runParty (party next accept) Q (2*d.attempts+remaining) (some [true]) =
      ∑ a : Fin d.attempts → d.AttemptOutcome,
        let tr := pathTranscript P message 0 (2*d.attempts) (d.sourcePaths A a)
        let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
        runFrom (party next accept) Q (some [true]) (2*d.attempts) remaining tr
          (fun x => appendZeroState (d.bankState A states) scratch (x ∘ Fin.cast width.symm)) := by
  intro P Q scratch width
  let prep := cvqcPrivate14_prepProver A d copies hData
  let work := cvqcPrivate14_mbqcAncillas copies
  let eval := cvqcPrivate14_evalAncillas M A d copies hData gates reports rounds
  let e : Fin P.n ↪ Fin prep.n := Fin.castLEEmb (Nat.le_add_right P.n work)
  let emb : Fin prep.n ↪ Fin Q.n := Fin.castLEEmb (Nat.le_add_right prep.n eval)
  have hLen : 2*d.attempts ≤ P.steps.length := by
    change 2*d.attempts ≤ (d.sourceSteps A ++ [d.tag.step A]).length
    rw [List.length_append,d.sourceSteps_length A,List.length_singleton]
    omega
  have hPrep (j : ℕ) (hj : j < 2*d.attempts) : prep.steps[j]? = P.steps[j]?.map (remapStep e) := by
    have hj' : j < P.steps.length := hj.trans_le hLen
    change (P.steps.map (remapStep e) ++ _)[j]? = _
    rw [List.getElem?_append_left (by simpa only [List.length_map] using hj'),List.getElem?_map]
  have hPrepLen : P.steps.length ≤ prep.steps.length := by
    change P.steps.length ≤ (P.steps.map (remapStep e) ++ _).length
    rw [List.length_append,List.length_map]
    exact Nat.le_add_right ..
  have hSteps (j : ℕ) (hj : j < 2*d.attempts) : Q.steps[j]? = P.steps[j]?.map
      (remapStep (Fin.castLEEmb (width.symm ▸ Nat.le_add_right P.n scratch))) := by
    have hj' : j < prep.steps.length := hj.trans_le (hLen.trans hPrepLen)
    have hjD : j < prep.appendDisclosure.steps.length := by rw [Prover.appendDisclosure_rounds]; omega
    have hHere := appendSharedPipeline_prefix_step M.toTM2ComputableAux prep.appendDisclosure
      (cvqcPrivate14_evalBounds M A d copies hData gates reports) rfl rounds j hjD
    change Q.steps[j]? = prep.appendDisclosure.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right prep.n eval)) at hHere
    rw [show prep.appendDisclosure.steps[j]? = prep.steps[j]? from List.getElem?_append_left hj',hPrep j hj,Option.map_map] at hHere
    rw [hHere]
    apply congrArg (fun map => P.steps[j]?.map map)
    funext s
    rw [Function.comp_apply,cvqcPrivate14_widenPlacedSourceStep]
    rfl
  rw [cvqcPrivate14_sourcePaths_after_width P Q scratch width next accept message (2*d.attempts) remaining hFixed hSteps]
  let output (a : Path P 0 (2*d.attempts)) :=
    runFrom (party next accept) Q (some [true]) (2*d.attempts) remaining (pathTranscript P message 0 (2*d.attempts) a)
      (fun x => appendZeroState (pathState P message 0 (2*d.attempts) a (zeroState P.n)) scratch (x ∘ Fin.cast width.symm))
  change (∑ a, output a) = _
  rw [← (d.sourcePaths A).sum_comp output]
  apply Finset.sum_congr rfl
  intro a _
  let N := d.attempts
  let states := fun i => d.attemptState message a i (zeroState d.attempt.n)
  have hState : pathState P message 0 (2*N) (d.sourcePaths A a) (zeroState P.n) = d.bankState A states := by
    rw [show zeroState P.n = d.bankState A (fun _ => zeroState d.attempt.n) from (d.bankState_zero A).symm]
    change pathState (d.prover A) message (2*0) (2*N) (d.sourcePath A a 0 N (by omega))
      (d.bankState A (fun _ => zeroState d.attempt.n)) = _
    refine (d.sourcePath_state A message a 0 N (by omega) (fun _ => zeroState d.attempt.n)).trans ?_
    apply congrArg (d.bankState A)
    funext i
    have hi : 0 ≤ i.val ∧ i.val < 0+N := by simpa only [Nat.zero_le,Nat.zero_add,true_and,N] using i.isLt
    rw [if_pos hi]
  change output (d.sourcePaths A a) = _
  unfold output
  rw [hState]

end

end QSampVerif.HNTest.NativeMeasurement

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedPipelineHorizon


set_option autoImplicit false
set_option maxRecDepth 7700
set_option maxHeartbeats 2600000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeRoundSerializer
open NativeFixedTranscript HNTest.NativeMeasurement
open scoped Classical

private theorem cvqcPrivate15_embedInstr_embed {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (g : Instr a) :
    Steane.embedInstr f (Steane.embedInstr e g) = Steane.embedInstr (e.trans f) g := by cases g <;> rfl

private theorem cvqcPrivate15_embedCircuit_embed {a b c : ℕ} (e : Fin a ↪ Fin b) (f : Fin b ↪ Fin c) (C : Layered a) :
    Steane.embedCircuit f (Steane.embedCircuit e C) = Steane.embedCircuit (e.trans f) C := by
  simp only [Steane.embedCircuit,List.map_map]
  apply List.map_congr_left
  intro layer _
  simp only [Function.comp_apply,List.map_map]
  exact List.map_congr_left fun g _ => cvqcPrivate15_embedInstr_embed e f g

private theorem cvqcPrivate15_flatten_embedCircuit {a b : ℕ} (e : Fin a ↪ Fin b) (C : Layered a) :
    (Steane.embedCircuit e C).flatten = C.flatten.map (Steane.embedInstr e) := by
  induction C with
  | nil => rfl
  | cons layer rest ih =>
    change layer.map (Steane.embedInstr e) ++ (Steane.embedCircuit e rest).flatten = _
    rw [ih,List.flatten_cons,List.map_append]

private theorem cvqcPrivate15_embedCircuit_singletonLayers {a b : ℕ} (e : Fin a ↪ Fin b) (C : Layered a) :
    Steane.embedCircuit e (singletonLayers C) = singletonLayers (Steane.embedCircuit e C) := by
  simp only [Steane.embedCircuit,singletonLayers,List.map_map]
  rw [show (List.map (List.map (Steane.embedInstr e)) C).flatten = (Steane.embedCircuit e C).flatten from rfl,
    cvqcPrivate15_flatten_embedCircuit,List.map_map]
  rfl

private theorem cvqcPrivate15_widenTwice {a b c : ℕ} (h₁ : a ≤ b) (h₂ : b ≤ c) (s : RoundStep a) :
    widenPipelinePrefixStep h₂ (widenPipelinePrefixStep h₁ s) = widenPipelinePrefixStep (h₁.trans h₂) s := by
  have he : (Fin.castLEEmb h₁).trans (Fin.castLEEmb h₂) = Fin.castLEEmb (h₁.trans h₂) :=
    Function.Embedding.ext fun _ => rfl
  simp only [widenPipelinePrefixStep,List.map_map,cvqcPrivate15_embedCircuit_embed,← Function.Embedding.coe_trans,he]

private theorem cvqcPrivate15_widen_remap {a b c : ℕ} (e : Fin a ↪ Fin b) (h : b ≤ c) (s : RoundStep a) :
    widenPipelinePrefixStep h (remapStep e s) = remapStep (e.trans (Fin.castLEEmb h)) s := by
  simp only [widenPipelinePrefixStep,remapStep,List.map_map,cvqcPrivate15_embedCircuit_singletonLayers,cvqcPrivate15_embedCircuit_embed,
    Function.Embedding.coe_trans]

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- Extending the public Eval horizon leaves every earlier command's
physical wire addresses and layers the same, up to widening the ambient
register to include the later disjoint workspace intervals. -/
theorem appendSharedPipeline_extend_horizon (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    {short long : ℕ} (h : short ≤ long) (i : ℕ) (hi : i < P.steps.length+short) :
    let first := appendSharedPipeline A P d hData short
    let later := appendSharedPipeline A P d hData long
    let fit : first.n ≤ later.n := Nat.add_le_add_left (Nat.mul_le_mul_right (d.width A-d.data) h) P.n
    later.steps[i]? = first.steps[i]?.map (widenPipelinePrefixStep fit) := by
  intro first later fit
  let widen : RoundStep first.n → RoundStep later.n := widenPipelinePrefixStep fit
  by_cases hPrep : i < P.steps.length
  · let firstFit : P.n ≤ first.n := Nat.le_add_right ..
    let laterFit : P.n ≤ later.n := Nat.le_add_right ..
    have hLater : later.steps[i]? = P.steps[i]?.map (widenPipelinePrefixStep laterFit) :=
      appendSharedPipeline_prefix_step A P d hData long i hPrep
    have hFirst : first.steps[i]? = P.steps[i]?.map (widenPipelinePrefixStep firstFit) :=
      appendSharedPipeline_prefix_step A P d hData short i hPrep
    calc
      _ = P.steps[i]?.map (widenPipelinePrefixStep laterFit) := hLater
      _ = (P.steps[i]?.map (widenPipelinePrefixStep firstFit)).map widen := by
        cases P.steps[i]? with
        | none => rfl
        | some s => exact congrArg some (cvqcPrivate15_widenTwice firstFit fit s).symm
      _ = _ := congrArg (Option.map widen) hFirst.symm
  · let j : Fin short := ⟨i-P.steps.length,by omega⟩
    let k : Fin long := ⟨j.val,j.isLt.trans_le h⟩
    have hIndex : i = P.steps.length+j.val := by dsimp only [j]; omega
    have hNew : later.steps[i]? = some ((sharedPipelineAt A P d hData long k).step A) :=
      hIndex.symm ▸ appendSharedPipeline_step_at A P d hData long k
    have hOld : first.steps[i]? = some ((sharedPipelineAt A P d hData short j).step A) :=
      hIndex.symm ▸ appendSharedPipeline_step_at A P d hData short j
    let oldWires : Fin (d.width A) ↪ Fin first.n := (sharedPipelineAt A P d hData short j).wires A
    let newWires : Fin (d.width A) ↪ Fin later.n := (sharedPipelineAt A P d hData long k).wires A
    have hw : oldWires.trans (Fin.castLEEmb fit) = newWires := Function.Embedding.ext fun _ => rfl
    have hs : remapStep newWires (d.roundStep A) = widen (remapStep oldWires (d.roundStep A)) :=
      (congrArg (fun wires => remapStep wires (d.roundStep A)) hw.symm).trans (cvqcPrivate15_widen_remap oldWires fit _).symm
    exact hNew.trans ((congrArg some hs).trans (congrArg (Option.map widen) hOld.symm))

private theorem cvqcPrivate15_runFrom_ambientPrefix (P Q : Prover) (scratch : ℕ) (hWidth : Q.n = P.n+scratch)
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str) (start count remaining : ℕ)
    (hProgram : ∀ j, start ≤ j → j < start+count →
      Q.steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep ((Nat.le_add_right P.n scratch).trans_eq hWidth.symm)))
    (history : Transcript) (ψ : QState P.n) :
    let lift (u : QState P.n) : QState Q.n := hWidth.symm ▸ appendZeroState u scratch
    runFrom (adaptiveParty next decision) Q z start (count+remaining) history (lift ψ) =
      ∑ a : Path P start count,
        let leaf := adaptivePath P next start count a history ψ
        runFrom (adaptiveParty next decision) Q z (start+count) remaining leaf.1 (lift leaf.2) := by
  rcases Q with ⟨n,steps⟩
  change n = P.n+scratch at hWidth
  subst n
  exact runFrom_adaptivePrefix_appendZero P scratch steps next decision z start count remaining hProgram history ψ

/-- A longer shared evaluator has the same literal earlier paths as the
shorter evaluator, extended by zero states on all later private work.
The remaining verifier can inspect each original chronological history. -/
theorem runFrom_appendSharedPipeline_horizon (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    {short long : ℕ} (h : short ≤ long) (start count remaining : ℕ) (hCount : start+count ≤ P.steps.length+short)
    (next : Transcript → Str) (decision : Transcript → Option Str) (z : Option Str)
    (history : Transcript) (ψ : QState (appendSharedPipeline A P d hData short).n) :
    let first := appendSharedPipeline A P d hData short
    let later := appendSharedPipeline A P d hData long
    let fresh := (long-short)*(d.width A-d.data)
    let width : later.n = first.n+fresh := by
      change P.n+long*(d.width A-d.data) = P.n+short*(d.width A-d.data)+(long-short)*(d.width A-d.data)
      rw [Nat.add_assoc,← Nat.add_mul,Nat.add_comm short,Nat.sub_add_cancel h]
    let lift (u : QState first.n) : QState later.n := width.symm ▸ appendZeroState u fresh
    runFrom (adaptiveParty next decision) later z start (count+remaining) history (lift ψ) =
      ∑ a : Path first start count,
        let leaf := adaptivePath first next start count a history ψ
        runFrom (adaptiveParty next decision) later z (start+count) remaining leaf.1 (lift leaf.2) := by
  intro first later fresh width lift
  exact cvqcPrivate15_runFrom_ambientPrefix first later fresh width next decision z start count remaining
    (fun i _ hi => appendSharedPipeline_extend_horizon A P d hData h i (hi.trans_le hCount)) history ψ

/-- Two consecutive allocations of clean trailing workspace equal one
clean allocation on the full physical prefix, with the same wire indices. -/
theorem appendZeroState_appendZeroState {n : ℕ} (ψ : QState n) (p q : ℕ) (h : n+p+q = n+(p+q)) :
    appendZeroState (appendZeroState ψ p) q = fun x =>
      appendZeroState ψ (p+q) (x ∘ (finCongr h.symm)) := by
  funext x
  let y : Qubits (n+(p+q)) := x ∘ (finCongr h.symm)
  let pre : Qubits (n+p) := x ∘ Fin.castAdd q
  have hData : pre ∘ Fin.castAdd p = y ∘ Fin.castAdd (p+q) := by
    funext i
    exact congrArg x (Fin.ext rfl)
  have hSplit : y ∘ Fin.natAdd n = (fun _ => false) ↔
      pre ∘ Fin.natAdd n = (fun _ => false) ∧ x ∘ Fin.natAdd (n+p) = (fun _ => false) := by
    have hLeft (i : Fin p) : y (Fin.natAdd n (Fin.castAdd q i)) = pre (Fin.natAdd n i) :=
      congrArg x (Fin.ext rfl)
    have hRight (i : Fin q) : y (Fin.natAdd n (Fin.natAdd p i)) = x (Fin.natAdd (n+p) i) :=
      congrArg x (Fin.ext (Nat.add_assoc n p i.val).symm)
    constructor
    · intro hz
      exact ⟨funext (fun i => (hLeft i).symm.trans (congrFun hz (Fin.castAdd q i))),
        funext (fun i => (hRight i).symm.trans (congrFun hz (Fin.natAdd p i)))⟩
    · rintro ⟨hp,hq⟩
      funext i
      exact Fin.addCases (motive := fun i => y (Fin.natAdd n i) = false)
        (fun a => (hLeft a).trans (congrFun hp a)) (fun a => (hRight a).trans (congrFun hq a)) i
  change ψ (pre ∘ Fin.castAdd p) * zeroState p (pre ∘ Fin.natAdd n) * zeroState q (x ∘ Fin.natAdd (n+p)) =
    ψ (y ∘ Fin.castAdd (p+q)) * zeroState (p+q) (y ∘ Fin.natAdd n)
  rw [hData]
  unfold zeroState
  by_cases hp : pre ∘ Fin.natAdd n = (fun _ => false)
  · by_cases hq : x ∘ Fin.natAdd (n+p) = (fun _ => false)
    · rw [if_pos hp,if_pos hq,if_pos (hSplit.2 ⟨hp,hq⟩),mul_one,mul_one]
    · rw [if_pos hp,if_neg hq,if_neg (fun he => hq (hSplit.1 he).2),mul_zero,mul_zero]
  · simp only [if_neg hp,if_neg (fun he => hp (hSplit.1 he).1),mul_zero,zero_mul]

/-- Retained workspace XORs extend by false on all as-yet unallocated
physical Eval scratch for the next protocol stage. -/
theorem appendZeroState_xorBits {n : ℕ} (ψ : QState n) (mask : Qubits n) (scratch : ℕ) :
    let enlarged : Qubits (n+scratch) := Fin.addCases mask (fun _ => false)
    appendZeroState (ψ ∘ xorBits mask) scratch = appendZeroState ψ scratch ∘ xorBits enlarged := by
  intro enlarged
  funext x
  have hData : xorBits mask (x ∘ Fin.castAdd scratch) = xorBits enlarged x ∘ Fin.castAdd scratch := by
    funext i
    change xor (x (Fin.castAdd scratch i)) (mask i) = xor (x (Fin.castAdd scratch i)) (enlarged (Fin.castAdd scratch i))
    rw [show enlarged (Fin.castAdd scratch i) = mask i from Fin.addCases_left i]
  have hScratch : xorBits enlarged x ∘ Fin.natAdd n = x ∘ Fin.natAdd n := by
    funext i
    change xor (x (Fin.natAdd n i)) (enlarged (Fin.natAdd n i)) = x (Fin.natAdd n i)
    rw [show enlarged (Fin.natAdd n i) = false from Fin.addCases_right i,Bool.xor_false]
  change ψ (xorBits mask (x ∘ Fin.castAdd scratch)) * zeroState scratch (x ∘ Fin.natAdd n) =
    ψ (xorBits enlarged x ∘ Fin.castAdd scratch) * zeroState scratch (xorBits enlarged x ∘ Fin.natAdd n)
  rw [hData,hScratch]

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedTerminalPrefix


set_option autoImplicit false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeFixedTranscript NativeRoundSerializer
open HNTest.NativeMeasurement IndependentEnsembleHybrid
open scoped Classical Matrix

noncomputable section

variable (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]

/-- The original disclosure round produces the empty reply and carries
the exact conditioned preparation state into the shared evaluation. -/
theorem runFrom_shared_disclosure (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (next : Transcript → Str) (accept : Transcript → Bool) (history : Transcript)
    (ψ : QState (appendSharedPipeline A P.appendDisclosure d hData rounds).n) :
    let Q := appendSharedPipeline A P.appendDisclosure d hData rounds
    runFrom (party next accept) Q (some [true]) P.steps.length (rounds+1) history ψ =
      runFrom (party next accept) Q (some [true]) (P.steps.length+1) rounds
        (history ++ [(next history,[])]) ψ := by
  intro Q
  let idle : RoundStep Q.n := ⟨[],[],[]⟩
  have hOld : P.appendDisclosure.steps[P.steps.length]? = some ⟨[],[],[]⟩ := by
    change (P.steps ++ [⟨[],[],[]⟩])[P.steps.length]? = _
    rw [List.getElem?_append_right le_rfl,Nat.sub_self]
    rfl
  have hStep : Q.steps[P.steps.length]? = some idle := by
    have h := appendSharedPipeline_prefix_step A P.appendDisclosure d hData rounds P.steps.length
      (by rw [Prover.appendDisclosure_rounds]; omega)
    rw [hOld] at h
    exact h
  have hReply (a : Qubits idle.outW.length) : List.ofFn a = [] := rfl
  have hIdle : rawResponse (some idle) (next history) [] ψ = ψ := by
    funext y
    change loadX ([] : List (Fin Q.n)) (padEnc (next history)) ψ y = ψ y
    simp only [loadX,show xmask ([] : List (Fin Q.n)) (padEnc (next history)) = (fun _ => false) from rfl,Bool.xor_false]
  rw [runFrom_some_rawReports Q next accept P.steps.length rounds history ψ idle hStep]
  simp_rw [hReply,hIdle]
  change (∑ _ : Qubits 0, _) = _
  simp

/-- Replace all rounds after the original preparation by their exact
terminal effect at the preparation boundary. The original disclosure
message is included before applying the finish law. -/
theorem runFrom_shared_preparationEffect (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    (rounds : ℕ) (next : Transcript → Str) (accept : Transcript → Bool)
    (i k : ℕ) (hTime : i+k = P.steps.length) (history : Transcript) (hLen : history.length = i)
    (ψ : QState P.n) (finish : Transcript → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let Q := appendSharedPipeline A P.appendDisclosure d hData rounds
    let work := rounds*(d.width A-d.data)
    (∀ tr : Transcript, tr.length = P.steps.length → ∀ φ : QState P.n,
      runFrom (party next accept) Q (some [true]) (P.steps.length+1) rounds
        (tr ++ [(next tr,[])]) (appendZeroState φ work) = (quad (finish tr) φ).re) →
    runFrom (party next accept) Q (some [true]) i (k+(rounds+1)) history (appendZeroState ψ work) =
      (quad (adaptiveTerminalEffect P next finish i k history) ψ).re := by
  intro Q work hFinish
  let answer (tr : Transcript) : Option Str := some [accept tr]
  have hProgram (j : ℕ) (_ : i ≤ j) (hj : j < i+k) :
      Q.steps[j]? = P.steps[j]?.map (widenPipelinePrefixStep (Nat.le_add_right P.n work)) := by
    have hJ := hTime ▸ hj
    have hOld : j < P.appendDisclosure.steps.length := by rw [Prover.appendDisclosure_rounds]; omega
    have h := appendSharedPipeline_prefix_step A P.appendDisclosure d hData rounds j hOld
    rw [show P.appendDisclosure.steps[j]? = P.steps[j]? from List.getElem?_append_left hJ] at h
    exact h
  have hPrefix := runFrom_adaptivePrefix_appendZero P work Q.steps next answer (some [true])
    i k (rounds+1) hProgram history ψ
  have hStart : runFrom (party next accept) Q (some [true]) i (k+(rounds+1)) history (appendZeroState ψ work) =
      ∑ a : Path P i k,
        let leaf := adaptivePath P next i k a history ψ
        runFrom (party next accept) Q (some [true]) (i+k) (rounds+1) leaf.1 (appendZeroState leaf.2 work) := hPrefix
  refine hStart.trans ?_
  rw [adaptiveTerminalEffect_quad,Complex.re_sum]
  apply Finset.sum_congr rfl
  intro a _
  let leaf := adaptivePath P next i k a history ψ
  change runFrom (party next accept) Q (some [true]) (i+k) (rounds+1) leaf.1 (appendZeroState leaf.2 work) =
    (quad (finish leaf.1) leaf.2).re
  have hLeaf : leaf.1.length = P.steps.length := by
    change (adaptivePath P next i k a history ψ).1.length = _
    rw [adaptivePath_eq_replay,List.length_append,List.length_map,adaptiveRecords_length,hLen,hTime]
  calc
    _ = runFrom (party next accept) Q (some [true]) P.steps.length (rounds+1) leaf.1
      (appendZeroState leaf.2 work) := congrArg (fun j => runFrom (party next accept) Q (some [true]) j
        (rounds+1) leaf.1 (appendZeroState leaf.2 work)) hTime
    _ = _ := (runFrom_shared_disclosure A P d hData rounds next accept leaf.1
      (appendZeroState leaf.2 work)).trans (hFinish _ hLeaf _)

end

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSharedContinuationMass


set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 3600000

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity Turing NativeRoundSerializer NativeFixedTranscript HNTest.NativeMeasurement
open scoped Classical

/-- A verified set of earlier native physical paths supplies a mass
lower bound for the actual later continuation on the same private tape.
The certificate can depend on each original history and quantum branch. -/
theorem runFrom_sharedPipeline_of_pathFamily (A : TM2ComputableAux Bool Bool) [∀ k, Fintype (A.tm.Γ k)]
    (P : Prover) (d : PipelineBounds) (hData : d.data = P.n)
    {short long : ℕ} (h : short ≤ long) (start count remaining : ℕ) (hCount : start+count ≤ P.steps.length+short)
    (before next : Transcript → Str) (decide : Transcript → Option Str) (output : Option Str)
    (history : Transcript) (ψ : QState (appendSharedPipeline A P d hData short).n)
    (hNext : ∀ tail : Transcript, tail.length < count → before (history++tail) = next (history++tail))
    {Raw : Type} [Fintype Raw]
    (paths : Raw ↪ Path (appendSharedPipeline A P d hData short) start count) (mass : Raw → ℝ) :
    let first := appendSharedPipeline A P d hData short
    let later := appendSharedPipeline A P d hData long
    let fresh := (long-short)*(d.width A-d.data)
    let width : later.n = first.n+fresh := by
      change P.n+long*(d.width A-d.data) = P.n+short*(d.width A-d.data)+(long-short)*(d.width A-d.data)
      rw [Nat.add_assoc,← Nat.add_mul,Nat.add_comm short,Nat.sub_add_cancel h]
    let lift (u : QState first.n) : QState later.n := width.symm ▸ appendZeroState u fresh
    (∀ raw : Raw, let leaf := adaptivePath first before start count (paths raw) history ψ
      mass raw ≤ runFrom (adaptiveParty next decide) later output (start+count) remaining leaf.1 (lift leaf.2)) →
    (∑ raw : Raw, mass raw) ≤ runFrom (adaptiveParty next decide) later output start (count+remaining) history (lift ψ) := by
  intro first later fresh width lift hContinue
  let term (path : Path first start count) : ℝ :=
    let leaf := adaptivePath first next start count path history ψ
    runFrom (adaptiveParty next decide) later output (start+count) remaining leaf.1 (lift leaf.2)
  have hFormula : runFrom (adaptiveParty next decide) later output start (count+remaining) history (lift ψ) = ∑ a, term a :=
    runFrom_appendSharedPipeline_horizon A P d hData h start count remaining hCount next decide output history ψ
  have hBranch (raw : Raw) : mass raw ≤ term (paths raw) := by
    obtain ⟨tail,u,_,hBefore,hAfter⟩ := adaptivePath_sharedSuffix first before next start count history history (paths raw) ψ hNext
    have he := hContinue raw
    change mass raw ≤ runFrom (adaptiveParty next decide) later output (start+count) remaining
      (adaptivePath first before start count (paths raw) history ψ).1
      (lift (adaptivePath first before start count (paths raw) history ψ).2) at he
    change mass raw ≤ runFrom (adaptiveParty next decide) later output (start+count) remaining
      (adaptivePath first next start count (paths raw) history ψ).1
      (lift (adaptivePath first next start count (paths raw) history ψ).2)
    rw [hBefore] at he
    rw [hAfter]
    exact he
  rw [hFormula]
  calc
    _ ≤ ∑ raw, term (paths raw) := Finset.sum_le_sum (fun raw _ => hBranch raw)
    _ = ∑ path ∈ Finset.univ.map paths, term path := by rw [Finset.sum_map]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => runFrom_nonneg ..)

end QSampVerif.NativeEvalProgram

end


