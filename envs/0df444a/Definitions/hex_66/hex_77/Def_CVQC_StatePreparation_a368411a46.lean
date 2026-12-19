-- Prove2me | Definitions.hex_66.hex_77.Def_CVQC_StatePreparation_a368411a46
-- name    : CVQC_StatePreparation_a368411a46
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-19T04:36:03.213071+00:00
-- url     : https://prove2.me/theorems/6677bc7f-95a3-5998-9b15-6e578b9f0e64
-- title:
--   Source Challenge Protected Tests
-- statement:
--   - **Source Challenge Protected Tests.** A challenge in an original preparation leaves all original test votes available at the same protected terminal ports.
--   - **Source Terminal Resources.** One polynomial bounds all numeric inputs needed by the actual terminal compiler, including the protected Bell header and suffix input.
--   - **Source Pristine Low Parts.** Sum the original exact private-tag chart while retaining each raw path together with the proof that all kept source sites are present.
--   - **Source Pristine Computation Fold.** The literal original private-tag fold can average the first computation answers last. Each inner sum uses one original retained raw background, tag record, and unretained tail.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeSourceChallengeProtectedTests](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceChallengeProtectedTests.lean), [Lem_QSampVerif_NativeSourceTerminalResources](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceTerminalResources.lean), [Lem_QSampVerif_NativeSourcePristineLowParts](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePristineLowParts.lean), [Lem_QSampVerif_NativeSourcePristineComputationFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePristineComputationFold.lean), [Lem_QSampVerif_NativeSourcePristineMixedReferenceFold](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourcePristineMixedReferenceFold.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeSourceChallengeProtectedTests.lean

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

import Definitions.hex_56.hex_35.Def_CVQC_Protocol_bf612aacf4
import Definitions.hex_ab.hex_4a.Def_CVQC_StatePreparation_4d3c822c75
import Definitions.hex_5e.hex_93.Def_CVQC_StatePreparation_e8164a8c07


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceChallengeProtectedTests


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeMeasurement
open scoped Classical

/-- A challenge in an original preparation leaves all original test
votes available at the same protected terminal ports. -/
theorem nativeSourceChallengeProtectedTests {S : QFHEScheme} {κ L bits N : ℕ}
    (live : ℕ → ℕ) (size : Fin N → ℕ)
    (T : ∀ i : Fin N, NativeSourceLoggedCall (live i.val) (live (i.val+1)) (size i))
    (coins : ℕ → RSPAttemptCoins S κ L bits) (request : ℕ → RSPAttemptRequest)
    (cut : Fin N) (U : NativeSourceLoggedCall (live cut.val) (live (cut.val+1)) (size cut))
    (hCut : ∃ axes, request cut.val = .prepare axes)
    (hTests : ∀ (i : Fin N) (trial : Trial 9), i ≠ cut → request i.val = .test trial →
      ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (T i).call.Report,
        ∀ a b, (T i).label ((T i).call.record (e (a,b))) 0 =
          trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
            (coins i.val) (List.ofFn a)) (List.ofFn b)) :
    let R := Function.update T cut U
    ∀ (i : Fin N) (trial : Trial 9), request i.val = .test trial →
      ∃ r s : ℕ, ∃ e : (Qubits r × Qubits s) ≃ (R i).call.Report,
        ∀ a b, (R i).label ((R i).call.record (e (a,b))) 0 =
          trial.acceptsReport (rspAttemptDecode (sourceFirstDecoder sourceCircuit.code) (.test trial)
            (coins i.val) (List.ofFn a)) (List.ofFn b) := by
  intro R i trial hRequest
  have hi : i ≠ cut := by
    intro he
    subst i
    obtain ⟨axes,hAxes⟩ := hCut
    exact RSPAttemptRequest.noConfusion (hAxes.symm.trans hRequest)
  rw [show R i = T i from Function.update_of_ne hi _ _]
  exact hTests i trial hi hRequest

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourceTerminalResources


set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 7900

namespace QSampVerif.HNTest.NativeLabel

open QAlgorithms QAlgorithms.Complexity NativeMeasurement HonestSourceEval NativePacket NativeFixedTranscript
open NativeTapeTemplate

private theorem cvqcPrivate2_sourceTerminalCut_size_le (P : Prover) (i : ℕ) :
    let step := markedOriginalStep P i
    P.n+numInstr step.circ+step.outW.length ≤ P.size := by
  intro step
  let cost (s : RoundStep P.n) := s.inW.length+numInstr s.circ+s.outW.length
  change P.n+numInstr step.circ+step.outW.length ≤ P.n+(P.steps.map cost).sum
  by_cases hi : i < P.steps.length
  · have hStep : step = P.steps[i] := by simp only [step,markedOriginalStep,List.getElem?_eq_getElem hi,Option.getD_some]
    have hCost : cost step ≤ (P.steps.map cost).sum := by
      rw [hStep]
      exact List.le_sum_of_mem (List.mem_map.mpr ⟨P.steps[i],List.getElem_mem hi,rfl⟩)
    have hActual : numInstr step.circ+step.outW.length ≤ cost step := by dsimp only [cost]; omega
    simpa only [Nat.add_assoc] using Nat.add_le_add_left (hActual.trans hCost) P.n
  · simp only [step,markedOriginalStep,List.getElem?_eq_none (Nat.le_of_not_gt hi),Option.getD_none]
    change P.n+0+0 ≤ P.n+(P.steps.map cost).sum
    omega

private theorem cvqcPrivate2_sourceTerminalRemaining_size_le (P : Prover) (start rounds : ℕ) :
    (boundedRelativeProver P start rounds).size ≤ P.size := by
  let cost (s : RoundStep P.n) := s.inW.length+numInstr s.circ+s.outW.length
  let costs := P.steps.map cost
  change P.n+(((P.steps.drop start).take rounds).map cost).sum ≤ P.n+costs.sum
  rw [List.map_take,List.map_drop]
  have hTake : ((costs.drop start).take rounds).sum ≤ (costs.drop start).sum := by
    have h := congrArg List.sum (List.take_append_drop rounds (costs.drop start))
    rw [List.sum_append] at h
    omega
  have hDrop : (costs.drop start).sum ≤ costs.sum := by
    have h := congrArg List.sum (List.take_append_drop start costs)
    rw [List.sum_append] at h
    omega
  exact Nat.add_le_add_left (hTake.trans hDrop) _

/-- One polynomial bounds all numeric inputs needed by the actual
terminal compiler, including the protected Bell header and suffix input. -/
theorem nativeSourceTerminalInputs_polynomial :
    ∃ p : Polynomial ℕ, ∀ {S : QFHEScheme} {κ L bits cap size : ℕ}
      (A : RSPPreparedSourceAdvice S κ L cap) (seed : Qubits bits)
      (P : Prover) (D : QDistinguisher) (x later : Str) (C₀ d K N side stop after B : ℕ) [NeZero side]
      (request : ℕ → RSPAttemptRequest) (label : ℕ → Fin 9 → Fin size),
      max (max (max (max P.size D.size) cap) after) size ≤ B →
      max (max (max C₀ d) (max K N)) side ≤ B →
      max (max x.length later.length) (rspAttemptCoinWidth S κ L bits) ≤ B →
      let Q := boundedRelativeProver P (stop+1) after
      let step := markedOriginalStep P stop
      let raw := nativeSourceBellRawTemplate (packetWire size step.outW.length) cap
      let input := nativeSourceLoggedBellGuardTemplate C₀ d K side N request
        (fun i j => coreWire size step.outW.length (label i j)) raw
      B ≤ p.eval B ∧ input.length ≤ p.eval B ∧ size+step.outW.length ≤ p.eval B ∧
        P.n+numInstr step.circ+step.outW.length ≤ p.eval B ∧ Q.size ≤ p.eval B ∧ D.size ≤ p.eval B ∧ after ≤ p.eval B ∧
        cap ≤ p.eval B ∧ nativeSourceSuffixInputLength A seed x later K N request Q step.outW.length ≤ p.eval B := by
  let X : Polynomial ℕ := Polynomial.X
  let table := 5^9*2^9
  let row := 8*X+5
  let guard := 100*(6*X+667*(X*X)+1)
  let suffix := 2*X+4*(2*X+2*Polynomial.C table*row+1+163*X+row*X+X)+14
  let p := 2*X+guard+suffix
  refine ⟨p,?_⟩
  intro S κ L bits cap size A seed P D x later C₀ d K N side stop after B hSide request label hResources hPublic hEncoded
    Q step raw input
  let _ : NeZero side := hSide
  have hp : P.size ≤ B := by omega
  have hCap : cap ≤ B := by omega
  have hs : P.n+numInstr step.circ+step.outW.length ≤ B := (cvqcPrivate2_sourceTerminalCut_size_le P stop).trans hp
  have hSub : Q.size ≤ B := (cvqcPrivate2_sourceTerminalRemaining_size_le P (stop+1) after).trans hp
  have hRaw : raw.length ≤ cap := by
    unfold raw nativeSourceBellRawTemplate
    rw [List.length_take]
    exact Nat.min_le_left _ _
  have hCounts := (max_le_iff.mp (max_le_iff.mp hPublic).1)
  have hC₀ := (max_le_iff.mp hCounts.1).1
  have hd := (max_le_iff.mp hCounts.1).2
  have hK := (max_le_iff.mp hCounts.2).1
  have hN := (max_le_iff.mp hCounts.2).2
  have hSideBound := (max_le_iff.mp hPublic).2
  have hSquare : side*side ≤ B*B := Nat.mul_le_mul hSideBound hSideBound
  have hGuard : input.length ≤ guard.eval B := by
    have h := nativeSourceLoggedBellGuardTemplate_length_le C₀ d K side N request
      (fun i j => coreWire size step.outW.length (label i j)) raw
    change input.length ≤ _ at h
    simp only [guard,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X,Polynomial.eval_one]
    omega
  let sizeRow := rspAttemptCoinWidth S κ L bits+cap
  have hRow : 4*sizeRow+5 ≤ 8*B+5 := by unfold sizeRow; omega
  have hTable := Nat.mul_le_mul_left table hRow
  have hPadding : (4*sizeRow+5)*N ≤ (8*B+5)*B := Nat.mul_le_mul hRow hN
  have hx := (max_le_iff.mp (max_le_iff.mp hEncoded).1).1
  have hLater := (max_le_iff.mp (max_le_iff.mp hEncoded).1).2
  have hSuffix : nativeSourceSuffixInputLength A seed x later K N request Q step.outW.length ≤ suffix.eval B := by
    have h := nativeSourceSuffixInputLength_le A seed x later K N request Q step.outW.length
    change _ ≤ 2*cap+4*(x.length+later.length+2*(table*(4*sizeRow+5))+1+163*K+(4*sizeRow+5)*N+cap)+14 at h
    simp only [suffix,row,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_ofNat,
      Polynomial.eval_X,Polynomial.eval_one]
    omega
  simp only [p,X,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_ofNat,Polynomial.eval_X]
  omega

end QSampVerif.HNTest.NativeLabel

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePristineLowParts


set_option autoImplicit false
set_option maxRecDepth 11000
set_option maxHeartbeats 3900000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- Sum the original exact private-tag chart while retaining each raw
path together with the proof that all kept source sites are present. -/
noncomputable def nativeSourcePristineLowFold {r N : ℕ} [NeZero r]
    {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let count := windows.before.length
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin count → Option SourceDefectFamily)
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks),
    (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) →
    (∀ p : NativeSourceLowFixedPath P S κ L windows family, r*r ≤ (p.log (r*r)).retained.length → B) → B := by
  intro windows count order family hMarked initial f
  let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
  let chart := nativeSourcePristineLabelEquiv r marks
  let tickets := nativeSourceExactTagTicketSplit e
  let split := nativeSourceLowWindowLabelsSplit P S κ L windows reference family
  let pristine := nativeSourceLowFreshLabelsPristineOfOrder marks order family hMarked
  let Background (i : Fin count) := NativeSourceLowWindowBackgroundRaw P S κ L i.val
    (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
    reference (windows.before.get i).1 (family i)
  let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P count j false) (nativeOriginalSourceStep P count j true)) windows.after
  let Cell := (∀ i, Background i) × ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis) ×
    (NativeSourcePristineSite r marks → Bool) × (NativeSourcePristineUncheckedPort r marks → Axis × Bool) × Tail
  let cells : Finset Cell := (Finset.univ : Finset (∀ i, Background i)).product
    ((Finset.univ : Finset ({j : Fin N // j ∉ Set.range e} → Fin 8 → Axis)).product
      ((Finset.univ : Finset (NativeSourcePristineSite r marks → Bool)).product
        ((Finset.univ : Finset (NativeSourcePristineUncheckedPort r marks → Axis × Bool)).product
          (Finset.univ : Finset Tail))))
  let axes (cell : Cell) :=
    let z := chart.symm ((initial,cell.2.2.2.1),cell.2.2.1)
    tickets.symm ((fun v => (z v).1),cell.2.1)
  let path (cell : Cell) : NativeSourceLowFixedPath P S κ L windows family :=
    let z := chart.symm ((initial,cell.2.2.2.1),cell.2.2.1)
    ⟨request (axes cell),decode,anchor,reference,
      split.symm (cell.1,pristine.symm (fun v => (z v).2)),cell.2.2.2.2⟩
  have hKeep (cell : Cell) : r*r ≤ ((path cell).log (r*r)).retained.length := by
    have hWindows : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (path cell).request) (r*r) N := by
      change windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (request (axes cell))) (r*r) N
      rw [hRequest]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    exact (((path cell).retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hWindows).trans hLen).ge
  let coeff := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
  exact ∑ cell ∈ cells, coeff • f (path cell) (hKeep cell)

/-- The two signed orientation contributions on the original exact
private tag law use the same physical chart. -/
noncomputable def nativeSourcePristineLowParts {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (t : ℝ)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let count := windows.before.length
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin count → Option SourceDefectFamily)
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks),
    (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) → ℝ × ℝ :=
  fun family hMarked initial =>
    let fold := nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest
      family hMarked initial
    (fold fun p hKeep => (p.checkedOrientationPayoffs hLen hKeep input hInput marks t effect).1,
     fold fun p hKeep => (p.checkedOrientationPayoffs hLen hKeep input hInput marks t effect).2)

theorem nativeSourcePristineLowFold_map {r N : ℕ} [NeZero r] {B D : Type*}
    [AddCommMonoid B] [Module ℝ B] [AddCommMonoid D] [Module ℝ D]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (f : ∀ p : NativeSourceLowFixedPath P S κ L windows family, r*r ≤ (p.log (r*r)).retained.length → B)
      (g : B →ₗ[ℝ] D),
    g (nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked initial f) =
      nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked initial
        (fun p hKeep => g (f p hKeep)) := by
  intros
  simp only [nativeSourcePristineLowFold, map_sum, map_smul]

/-- The real canonical payoff is the real part of the same sum taken
over the complete complex signed source terms. -/
theorem nativeSourcePristineLowParts_re {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (t : ℝ)
    (effect : RSPAttemptLog → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (initial : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    (nativeSourcePristineLowParts P S κ L pick reference marks hLen decode anchor request hRequest input hInput t effect
      family hMarked initial).2 =
    (nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked initial
      (fun p hKeep => p.smallOrientationFold hLen hKeep input hInput marks t (fun _ _ log ρ => (effect log * ρ).trace))).re := by
  intro windows order family hMarked initial
  change _ = Complex.reLm _
  rw [nativeSourcePristineLowFold_map]
  simp only [nativeSourcePristineLowParts, NativeSourceLowFixedPath.checkedOrientationPayoffs,
    NativeSourceLowFixedPath.smallOrientationFold_map]
  rfl

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePristineComputationFold


set_option autoImplicit false
set_option maxHeartbeats 5300000
set_option maxRecDepth 12800

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical

/-- The literal original private-tag fold can average the first
computation answers last. Each inner sum uses one original retained
raw background, tag record, and unretained tail. -/
theorem nativeSourcePristineLowFold_computationLast {r N : ℕ} [NeZero r]
    {B : Type*} [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (f : ∀ p : NativeSourceLowFixedPath P S κ L windows family, r*r ≤ (p.log (r*r)).retained.length → B),
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let Comp := NativeSourcePristineSite r marks → Bool
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked checked f =
      w • ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail, ∑ comp : Comp,
        let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
          family hMarked raw tail other unchecked checked comp
        have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
          have h := hRequest ((nativeSourceExactTagTicketSplit e).symm
            ((fun v => ((nativeSourcePristineLabelEquiv r marks).symm ((checked,unchecked),comp) v).1),other))
          change sourceRequestPrepares p.request = pick at h
          rw [h]
          exact (rspSourceKeepWindows_spec pick (r*r) N).1
        let hKeep := (((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen)).ge
        f p hKeep := by
  intro windows order e family hMarked checked f Background Tail Other Unchecked Comp w
  let Cell := (∀ i, Background i) × Other × Comp × Unchecked × Tail
  let cells : Finset Cell := (Finset.univ : Finset (∀ i, Background i)).product
    ((Finset.univ : Finset Other).product ((Finset.univ : Finset Comp).product
      ((Finset.univ : Finset Unchecked).product (Finset.univ : Finset Tail))))
  let pay (raw : ∀ i, Background i) (other : Other) (comp : Comp) (unchecked : Unchecked) (tail : Tail) :=
    let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail other unchecked checked comp
    have hPrep : sourceRequestPrepares p.request = pick := hRequest _
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N :=
      (congrArg (fun b => rspKeptIndices b (r*r) N) hPrep).symm ▸ (rspSourceKeepWindows_spec pick (r*r) N).1
    f p (((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen).ge)
  change (∑ u ∈ cells, w • pay u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2) =
    w • ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail, ∑ comp : Comp,
      pay raw other comp unchecked tail
  rw [← Finset.smul_sum]
  apply congrArg (w • ·)
  refine (Finset.sum_product _ _ (fun u : Cell => pay u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2)).trans ?_
  refine Finset.sum_congr rfl fun raw _ => ?_
  refine (Finset.sum_product _ _ (fun u : Other × Comp × Unchecked × Tail => pay raw u.1 u.2.1 u.2.2.1 u.2.2.2)).trans ?_
  refine Finset.sum_congr rfl fun other _ => ?_
  refine (Finset.sum_product _ _ (fun u : Comp × Unchecked × Tail => pay raw other u.1 u.2.1 u.2.2)).trans ?_
  have hTail (comp : Comp) : (∑ u ∈ (Finset.univ : Finset Unchecked).product (Finset.univ : Finset Tail),
      pay raw other comp u.1 u.2) = ∑ unchecked : Unchecked, ∑ tail : Tail, pay raw other comp unchecked tail :=
    Finset.sum_product _ _ _
  simp only [hTail]
  rw [Finset.sum_comm (f := fun (c : Comp) (u : Unchecked) => ∑ t : Tail, pay raw other c u t)]
  exact Finset.sum_congr rfl fun unchecked _ =>
    Finset.sum_comm (f := fun (c : Comp) (t : Tail) => pay raw other c unchecked t)

/-- The actual first-axis average for the original graph prefix can
be taken in the same fixed raw source cell as the independent pristine
computation replies, with all tag and trailing coordinates outside it. -/
theorem nativeSourcePristineLowFold_axisAndComputationLast {r N : ℕ} [NeZero r]
    {A B : Type*} [Fintype A] [AddCommMonoid B] [Module ℝ B]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : A → (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ x axes, sourceRequestPrepares (request x axes) = pick) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel)
      (f : A → ∀ p : NativeSourceLowFixedPath P S κ L windows family, r*r ≤ (p.log (r*r)).retained.length → B),
    let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S κ L i.val
      (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
      reference (windows.before.get i).1 (family i)
    let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
      (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
    let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
    let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
    let Comp := NativeSourcePristineSite r marks → Bool
    let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
    let aWeight := (Fintype.card A : ℝ)⁻¹
    aWeight • (∑ x : A, nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor (request x)
      (hRequest x) family hMarked checked (f x)) =
      w • ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
        aWeight • ∑ x : A, ∑ comp : Comp,
          let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor (request x)
            family hMarked raw tail other unchecked checked comp
          have hPrep : sourceRequestPrepares p.request = pick := hRequest x _
          have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
            rw [hPrep]
            exact (rspSourceKeepWindows_spec pick (r*r) N).1
          let hKeep := (((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen)).ge
          f x p hKeep := by
  intro windows order e family hMarked checked f Background Tail Other Unchecked Comp w aWeight
  let pay (x : A) (raw : ∀ i, Background i) (other : Other) (unchecked : Unchecked) (tail : Tail) (comp : Comp) :=
    let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor (request x)
      family hMarked raw tail other unchecked checked comp
    have hPrep : sourceRequestPrepares p.request = pick := hRequest x _
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
      rw [hPrep]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    f x p (((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen).ge)
  have hEach (x : A) : nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor (request x)
      (hRequest x) family hMarked checked (f x) =
      w • ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail, ∑ comp : Comp,
        pay x raw other unchecked tail comp :=
    nativeSourcePristineLowFold_computationLast P S κ L pick reference marks hLen decode anchor (request x)
      (hRequest x) family hMarked checked (f x)
  simp only [hEach,← Finset.smul_sum]
  rw [smul_comm aWeight w]
  apply congrArg (w • ·)
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  simp only [Finset.smul_sum]
  refine Finset.sum_congr rfl fun raw _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl fun other _ => ?_
  rw [Finset.sum_comm (s := (Finset.univ : Finset A))]
  refine Finset.sum_congr rfl fun u _ => ?_
  exact Finset.sum_comm

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeSourcePristineMixedReferenceFold


set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 13000

namespace QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

open QAlgorithms QAlgorithms.Complexity NativeMeasurement
open scoped Classical Matrix MatrixOrder ComplexOrder

/-- On the original scored reference fold, the first computation
answers have been averaged into the live reference of each raw cell. -/
noncomputable def nativeSourcePristineMixedReferenceFold {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (calibration defect : ℕ) (side : Bool) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (_hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks),
    (Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel) → ℝ := by
  intro windows order family hMarked checked
  let e := nativeSourcePristineAttemptEmbedding marks pick N hLen
  let Background (i : Fin windows.before.length) := NativeSourceLowWindowBackgroundRaw P S κ L i.val
    (nativeOriginalRetainedStep P windows false i.val) (nativeOriginalRetainedStep P windows true i.val)
    reference (windows.before.get i).1 (family i)
  let Tail := NativeSourceRawWindow (fun j => NativeUnretainedAttemptRecord S κ L
    (nativeOriginalSourceStep P windows.before.length j false) (nativeOriginalSourceStep P windows.before.length j true)) windows.after
  let Other := {j : Fin N // j ∉ Set.range e} → Fin 8 → Axis
  let Unchecked := NativeSourcePristineUncheckedPort r marks → Axis × Bool
  let Comp := NativeSourcePristineSite r marks → Bool
  let base : Comp := fun _ => false
  let w := ((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N
  exact w * Fintype.card Comp * ∑ raw : ∀ i, Background i, ∑ other : Other, ∑ unchecked : Unchecked, ∑ tail : Tail,
    let p := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
      family hMarked raw tail other unchecked checked base
    have hPrep : sourceRequestPrepares p.request = pick := hRequest _
    have hSchedule : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares p.request) (r*r) N := by
      rw [hPrep]
      exact (rspSourceKeepWindows_spec pick (r*r) N).1
    let hKeep := ((p.retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 hSchedule).trans hLen).ge
    nativeSourceScoredMixedComputationReferenceMass p hLen hKeep input hInput marks calibration defect side

/-- Compute the original positive source reference using its actual
mixed computation operator on each raw cell. The exact source score
and copied orientation weights are kept in every term. -/
theorem nativeSourcePristineLowFold_scoredMixedReference {r N : ℕ} [NeZero r]
    (P : Prover) (S : QFHEScheme) (κ L : ℕ) (pick : ℕ → Bool) (reference : Question 9)
    (marks : Finset (RSPTagVertex r)) (hLen : (rspSourceKeepWindows pick (r*r) N).before.length = r*r)
    (decode : RSPFirstDecoder) (anchor : ℕ → Fin 9)
    (request : (Fin N → Fin 8 → Axis) → ℕ → RSPAttemptRequest)
    (hRequest : ∀ axes, sourceRequestPrepares (request axes) = pick)
    (input : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hInput : 0 ≤ input) (calibration defect : ℕ) (side : Bool) :
    let windows := rspSourceKeepWindows pick (r*r) N
    let order := nativeSourcePristineRetainedOrder pick hLen
    ∀ (family : Fin windows.before.length → Option SourceDefectFamily)
      (hMarked : ∀ i, (family i).isSome = true ↔ order.symm i ∈ marks)
      (checked : Fin (NativeSourceCheckedCount r marks) → RSPTagPairLabel),
    nativeSourcePristineLowFold P S κ L pick reference marks hLen decode anchor request hRequest family hMarked checked
      (fun p hKeep => p.scoredSourceReferenceMass hLen hKeep input hInput marks calibration defect (r*r) side) =
    nativeSourcePristineMixedReferenceFold P S κ L pick reference marks hLen decode anchor request hRequest input hInput
      calibration defect side family hMarked checked := by
  intro windows order family hMarked checked
  have hFold := nativeSourcePristineLowFold_computationLast P S κ L pick reference marks hLen decode anchor request hRequest
    family hMarked checked (fun p hKeep => p.scoredSourceReferenceMass hLen hKeep input hInput marks calibration defect (r*r) side)
  refine hFold.trans ?_
  unfold nativeSourcePristineMixedReferenceFold
  dsimp only
  rw [mul_assoc]
  simp only [smul_eq_mul]
  apply congrArg (((1 : ℝ)/Fintype.card (Fin 8 → Axis))^N * ·)
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun raw _ => Finset.sum_congr rfl fun other _ =>
    Finset.sum_congr rfl fun unchecked _ => Finset.sum_congr rfl fun tail _ => ?_
  let C := NativeSourcePristineSite r marks → Bool
  let path := nativeSourcePristineComputationCell P pick reference marks hLen decode anchor request
    family hMarked raw tail other unchecked checked
  have hPrepares (w : C) : sourceRequestPrepares (path w).request = pick := hRequest _
  have hSchedule (w : C) : windows.before.map Prod.snd = rspKeptIndices (sourceRequestPrepares (path w).request) (r*r) N := by
    rw [hPrepares w]
    exact (rspSourceKeepWindows_spec pick (r*r) N).1
  let hKeep (w : C) := (((path w).retained_length (r*r) N (rspSourceKeepWindows_spec pick (r*r) N).2 (hSchedule w)).trans hLen).ge
  have h := nativeSourcePristineLowCell_averageScoredReference (S := S) (κ := κ) (L := L)
    P pick reference marks hLen decode anchor request family hMarked raw tail other unchecked checked
    (hPrepares (fun _ => false)) hKeep input hInput calibration defect side
  have hn : (Fintype.card C : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hScale := congrArg (fun y : ℝ => (Fintype.card C : ℝ)*y) h
  simpa only [C,← mul_assoc,mul_inv_cancel₀ hn,one_mul] using hScale

end QSampVerif.HNTest.NativeLabel.MarkedSourcePrepass

end


