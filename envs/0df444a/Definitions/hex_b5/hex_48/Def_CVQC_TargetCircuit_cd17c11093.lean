-- Prove2me | Definitions.hex_b5.hex_48.Def_CVQC_TargetCircuit_cd17c11093
-- name    : CVQC_TargetCircuit_cd17c11093
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-18T17:20:32.010854+00:00
-- url     : https://prove2.me/theorems/b5482b6a-6d50-588e-bd4a-45dda8f97273
-- title:
--   Target Compiled Continuation
-- statement:
--   - **Target Compiled Continuation.** Logical state of the literal compiled word at each completed gate.
--   - **Target CCZ Bare Trajectory.** Follow the actual original ten grouped reads after supplying each active fresh resource at its own cut. All unchanged packets are kept on the same native reference as the bare matrices.
--   - **Target Grouped Positive Output.** The same original grouped native continuation reads the clean resource density and the residual positive inflow. Its private target weights are independent of the outer source and resource histories.
--   - **Target Terminal Continuation.** Ordered terminal records on the actual shared interpreter clock.
--
--   The corresponding formal source files are [Lem_QSampVerif_ProtocolTargetCompiledContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCompiledContinuation.lean), [Lem_QSampVerif_ProtocolTargetCCZBareTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCCZBareTrajectory.lean), [Lem_QSampVerif_ProtocolTargetGroupedPositiveOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetGroupedPositiveOutput.lean), [Lem_QSampVerif_ProtocolTargetTerminalContinuation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetTerminalContinuation.lean), [Lem_QSampVerif_ProtocolTargetHonestEvent](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetHonestEvent.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_ProtocolTargetCompiledContinuation.lean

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

import Definitions.hex_52.hex_e3.Def_CVQC_TargetCircuit_dbf5398667
import Definitions.hex_86.hex_b3.Def_CVQC_QuantumCircuits_d5ded99746
import Definitions.hex_41.hex_b4.Def_CVQC_CCZ_1e1a013635
import Definitions.hex_39.hex_f6.Def_CVQC_Authentication_631afe3e63
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_f9.hex_64.Def_CVQC_QuantumCircuits_20253a0c3d
import Definitions.hex_37.hex_b0.Def_CVQC_QuantumCircuits_77b0325815
import Definitions.hex_ba.hex_ea.Def_CVQC_Protocol_c597aab93d


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCompiledContinuation


set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 7400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity HonestSourceEval NativeFixedTranscript RealCompilerLayout
open TrapCode HNTest.NativeMeasurement
open scoped BigOperators Classical

/-- Logical state of the literal compiled word at each completed gate. -/
noncomputable def targetLogicalStateAt (lam : ℕ) (C : TargetCircuit) (i : ℕ) :
    QState (ambientWidth C.n (targetTicketBits lam C)) :=
  fun x => (RealInstr.run ((compiledTargetWord lam C).take i) (fun _ => false) x : ℂ)

theorem targetLogicalStateAt_zero (lam : ℕ) (C : TargetCircuit) :
    targetLogicalStateAt lam C 0 = zeroState (ambientWidth C.n (targetTicketBits lam C)) := by
  funext x
  by_cases hx : x = fun _ => false <;> simp [targetLogicalStateAt,RealInstr.run,zeroState,hx]

theorem targetLogicalStateAt_succ (lam : ℕ) (C : TargetCircuit) (i : Fin (compiledTargetWord lam C).length) (x : Qubits _) :
    targetLogicalStateAt lam C (i.val+1) x =
      logicalInstruction (compiledTargetWord lam C)[i] (fun b (_ : Unit) => targetLogicalStateAt lam C i.val b) x () := by
  unfold targetLogicalStateAt
  rw [logicalInstruction_real,List.take_succ_eq_append_getElem i.isLt]
  simp only [RealInstr.run,List.foldl_append,List.foldl_cons,List.foldl_nil]
  rfl

theorem targetLogicalStateAt_weight (lam : ℕ) (C : TargetCircuit) (i : ℕ) :
    bornWeight (targetLogicalStateAt lam C i) = 1 := by
  let word := (compiledTargetWord lam C).take i
  let n := ambientWidth C.n (targetTicketBits lam C)
  let initial (x : Qubits n) : ℝ := if x = (fun _ => false) then 1 else 0
  have hNorm (w : List (RealInstr n)) (ψ : Qubits n → ℝ) :
      (∑ x, (w.foldl (fun u g => g.apply u) ψ x)^2) = ∑ x, (ψ x)^2 := by
    induction w generalizing ψ with
    | nil => rfl
    | cons g tail ih => exact (ih (g.apply ψ)).trans (RealInstr.sum_sq_apply g ψ)
  unfold bornWeight targetLogicalStateAt RealInstr.run
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  change (∑ x, (word.foldl (fun u g => g.apply u) initial x)^2) = 1
  rw [hNorm]
  simp [initial]

theorem targetLogicalStateAt_end (lam : ℕ) (C : TargetCircuit) (x : Qubits _) :
    targetLogicalStateAt lam C (compiledTargetWord lam C).length x =
      (RealInstr.run (compiledTargetWord lam C) (fun _ => false) x : ℂ) := by
  simp only [targetLogicalStateAt,List.take_length]

/-- A lower bound containing the full compiled law verifies every output
of the actual fixed-tape continuation, including its rejection atom. -/
theorem targetContinuation_eq_of_lower (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (start remaining : ℕ) (past : Transcript) (ψ : QState P.n)
    (hLower : ∀ sample : Str, bornWeight ψ * compiledTargetLaw lam C (some sample) ≤
      runFrom (adaptiveParty next output) P (some sample) start remaining past ψ) :
    ∀ sample : Option Str, runFrom (adaptiveParty next output) P sample start remaining past ψ =
      bornWeight ψ * compiledTargetLaw lam C sample := by
  let expected (z : Option Str) := bornWeight ψ * compiledTargetLaw lam C z
  let actual (z : Option Str) := runFrom (adaptiveParty next output) P z start remaining past ψ
  have hExpected : HasSum expected (bornWeight ψ) := by
    have h := hasSum_option_real (compiledTargetLaw lam C) (compiledTargetLaw_hasSum_some lam C)
    rw [compiledTargetLaw_none,add_zero] at h
    simpa only [mul_one] using h.mul_left (bornWeight ψ)
  have hActual : HasSum actual (bornWeight ψ) := runFrom_hasSum _ _ _ _ _ _
  have hLe : expected ≤ actual := by
    intro z
    cases z with
    | none =>
      change bornWeight ψ * compiledTargetLaw lam C none ≤ _
      rw [compiledTargetLaw_none,mul_zero]
      exact runFrom_nonneg _ _ _ _ _ _ _
    | some s => exact hLower s
  intro z
  change actual z = expected z
  apply le_antisymm _ (hLe z)
  by_contra! h
  have hSum := Summable.tsum_lt_tsum hLe h hExpected.summable hActual.summable
  rw [hExpected.tsum_eq,hActual.tsum_eq] at hSum
  exact lt_irrefl _ hSum

/-- Compose the literal target commands at their actual gate boundaries.
The supplied invariant only needs to cover branches carrying the full
incoming mass. At the terminal boundary it certifies the fixed padded
readout law. This result holds for the original fixed-tape verifier and
prover and arbitrary previously accumulated states and history. -/
theorem targetContinuation_compiledLaw (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (start : ℕ)
    (Good : Fin ((compiledTargetWord lam C).length+1) → Transcript → QState P.n → Prop) :
    let atGate (i : Fin ((compiledTargetWord lam C).length+1)) := start+targetReadGateStart lam C i.val
    (∀ (i : Fin (compiledTargetWord lam C).length) past ψ, Good i.castSucc past ψ →
      let cut := atGate i.castSucc
      let count := atGate i.succ-cut
      bornWeight ψ ≤ ∑ path : Path P cut count,
        let leaf := adaptivePath P next cut count path past ψ
        if Good i.succ leaf.1 leaf.2 then bornWeight leaf.2 else 0) →
    (∀ past ψ, Good (Fin.last (compiledTargetWord lam C).length) past ψ → ∀ sample : Str,
      bornWeight ψ * compiledTargetLaw lam C (some sample) ≤
        runFrom (adaptiveParty next output) P (some sample) (start+targetReadGateStart lam C (compiledTargetWord lam C).length)
          (targetTerminalWires lam C).length past ψ) →
    ∀ past ψ, Good 0 past ψ → ∀ sample : Option Str,
      runFrom (adaptiveParty next output) P sample start (targetReadRounds lam C).length past ψ =
        bornWeight ψ * compiledTargetLaw lam C sample := by
  intro atGate hGate hTerminal past ψ hGood
  let stop := start+(targetReadRounds lam C).length
  refine targetContinuation_eq_of_lower P next output lam C start _ past ψ ?_
  have hStop (i : Fin ((compiledTargetWord lam C).length+1)) : atGate i ≤ stop := by
    have h := targetReadGateStart_mono lam C (Nat.lt_succ_iff.mp i.isLt)
    unfold atGate stop
    rw [targetReadRounds_length_eq]
    omega
  have hInd (i : Fin ((compiledTargetWord lam C).length+1)) (past : Transcript) (ψ : QState P.n)
      (h : Good i past ψ) (sample : Str) : bornWeight ψ * compiledTargetLaw lam C (some sample) ≤
        runFrom (adaptiveParty next output) P (some sample) (atGate i) (stop-atGate i) past ψ := by
    induction i using Fin.reverseInduction generalizing past ψ with
    | last =>
      have hLen : stop-atGate (Fin.last (compiledTargetWord lam C).length) = (targetTerminalWires lam C).length := by
        dsimp only [stop,atGate,Fin.val_last]
        rw [targetReadRounds_length_eq]
        omega
      rw [hLen]
      exact hTerminal past ψ h sample
    | cast i ih =>
      let cut := atGate i.castSucc
      let count := atGate i.succ-cut
      let rem := stop-atGate i.succ
      have hLe : cut ≤ atGate i.succ :=
        Nat.add_le_add_left (targetReadGateStart_mono lam C (Nat.le_succ i.val)) _
      have hNext : cut+count = atGate i.succ := Nat.add_sub_of_le hLe
      have hRemaining : stop-atGate i.castSucc = count+rem := by
        have hFit := hStop i.succ
        dsimp only [count,rem,cut]
        omega
      rw [hRemaining,runFrom_adaptive_splice]
      calc
        _ ≤ (∑ path : Path P cut count,
            let leaf := adaptivePath P next cut count path past ψ
            if Good i.succ leaf.1 leaf.2 then bornWeight leaf.2 else 0) * compiledTargetLaw lam C (some sample) :=
          mul_le_mul_of_nonneg_right (hGate i past ψ h) (compiledTargetLaw_nonneg lam C _)
        _ ≤ _ := by
          rw [Finset.sum_mul]
          apply Finset.sum_le_sum
          intro path _
          let leaf := adaptivePath P next cut count path past ψ
          change (if Good i.succ leaf.1 leaf.2 then bornWeight leaf.2 else 0)*compiledTargetLaw lam C (some sample) ≤
            runFrom (adaptiveParty next output) P (some sample) (cut+count) rem leaf.1 leaf.2
          rw [hNext]
          by_cases hLeaf : Good i.succ leaf.1 leaf.2
          · rw [if_pos hLeaf]
            exact ih leaf.1 leaf.2 hLeaf
          · rw [if_neg hLeaf,zero_mul]
            exact runFrom_nonneg _ _ _ _ _ _ _
  have hZero : atGate 0 = start := Nat.add_zero start
  simpa only [hZero,stop,Nat.add_sub_cancel_left] using hInd 0 past ψ hGood

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetCCZBareTrajectory


set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 2400000
set_option maxRecDepth 9500
set_option backward.isDefEq.respectTransparency false

namespace QSampVerif

open TrapCode CCZInjection Distillation NativeFixedTranscript
open scoped Classical Matrix

private abbrev cvqcPrivate2_Word (v : ℕ) (s : Fin 10) := NativeMeasuredWord ((nativeUseLayerGroup s).width v)

/-- Follow the actual original ten grouped reads after supplying each
active fresh resource at its own cut. All unchanged packets are kept
on the same native reference as the bare matrices. -/
noncomputable def targetCCZBareTrajectory {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord)
    (word : ∀ s : Fin 10, cvqcPrivate2_Word v s) (ψ : NativeUseBareRegister v 0 R → ℂ) :
    (s : Fin 11) → NativeUseBareRegister v s R → ℂ :=
  Fin.induction (motive := fun s => NativeUseBareRegister v s R → ℂ) ψ (fun s prior =>
    (nativeUseBareFrame v split tracks b s)ᴴ *ᵥ
      (measuredWordSlice (word s) *ᵥ (nativeUseBarePrepare v split tracks π b s *ᵥ prior)))

theorem targetCCZBareTrajectory_succ {R : Type*} [Fintype R] [DecidableEq R]
    (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (word : ∀ s : Fin 10, cvqcPrivate2_Word v s)
    (ψ : NativeUseBareRegister v 0 R → ℂ) (s : Fin 10) :
    targetCCZBareTrajectory v split tracks π b word ψ s.succ =
      (nativeUseBareFrame v split tracks b s)ᴴ *ᵥ (measuredWordSlice (word s) *ᵥ
        (nativeUseBarePrepare v split tracks π b s *ᵥ
          targetCCZBareTrajectory v split tracks π b word ψ s.castSucc)) := by
  unfold targetCCZBareTrajectory
  rw [Fin.induction_succ]

theorem targetCCZBareTrajectory_mulRef {R S : Type*} [Fintype R] [Fintype S]
    [DecidableEq R] [DecidableEq S] (v : ℕ) (split : Fin 8 ≃ Fin 4 ⊕ Fin 4) (tracks : Fin 4 ≃ Bool × Fin 2)
    (π : Equiv.Perm (Positions v)) (b : UseDecodedRecord) (word : ∀ s : Fin 10, cvqcPrivate2_Word v s)
    (project : R → S) (f : R → ℂ) (ψ : NativeUseBareRegister v 0 S → ℂ) (s : Fin 11) :
    targetCCZBareTrajectory v split tracks π b word
      (fun x => f x.2.2 * ψ (nativeUseBareMapRef v 0 project x)) s =
      fun x => f x.2.2 * targetCCZBareTrajectory v split tracks π b word ψ s
        (nativeUseBareMapRef v s project x) := by
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    rw [targetCCZBareTrajectory_succ,targetCCZBareTrajectory_succ,ih]
    funext x
    exact nativeUseBareDecoded_mulRef v split tracks π b s project f
      (targetCCZBareTrajectory v split tracks π b word ψ s.castSucc) (word s) x

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetGroupedPositiveOutput


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical Matrix ComplexOrder

/-- The same original grouped native continuation reads the clean
resource density and the residual positive inflow. Its private target
weights are independent of the outer source and resource histories. -/
theorem nativeGroupedPositiveOutput_decompose {I K O : Type*}
    [Fintype I] [Fintype K] [Fintype O] [DecidableEq O]
    (P : Prover) (weight : I → ℝ) (secretWeight : K → ℝ)
    (hWeight : ∀ i, 0 ≤ weight i) (hSecret : ∀ k, 0 ≤ secretWeight k)
    (next : I → K → Transcript → Str) (decision : I → K → Transcript → Option O)
    (start count : ℕ) (history : I → K → Transcript)
    (resource bad : I → K → Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hResource : ∀ i k, (resource i k).PosSemidef) (hBad : ∀ i k, (bad i k).PosSemidef)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (authBudget : I → ℝ) (prepBudget totalAuth : ℝ)
    (hAuth : ∑ i, weight i * authBudget i ≤ totalAuth)
    (hPrep : ∑ i, weight i * ∑ k, secretWeight k * (bad i k).trace.re ≤ prepBudget) :
    let read (i : I) (k : K) := nativeAcceptedOutput P (next i k) (decision i k) start count (history i k)
    let clean (i : I) (o : O) := ∑ k, secretWeight k * (read i k (resource i k) o).re
    let Y (o : O) := ∑ i, (weight i : ℂ) * ∑ k, (secretWeight k : ℂ) * read i k (resource i k + bad i k) o
    (∀ i, ∃ q : ℝ, 0 ≤ q ∧ ∃ auth : O → ℝ, (∀ o, 0 ≤ auth o ∧ clean i o = q*target o+auth o) ∧
      (∑ o, auth o) ≤ authBudget i) →
    (∃ q : ℝ, 0 ≤ q ∧ ∃ prep auth : O → ℝ,
      (∀ o, 0 ≤ prep o ∧ 0 ≤ auth o ∧ Y o = ((q*target o+prep o+auth o : ℝ) : ℂ)) ∧
      (∑ o, prep o) ≤ prepBudget ∧ (∑ o, auth o) ≤ totalAuth) ∧
    acceptedL1 (centerAccepted (fun o => (target o : ℂ)) Y) ≤ 2 * (prepBudget+totalAuth) := by
  intro read clean Y hClean
  choose coeff hCoeff auth hLaw hMass using hClean
  let prep (i : I) (o : O) := ∑ k, secretWeight k * (read i k (bad i k) o).re
  let q := ∑ i, weight i * coeff i
  let badLaw (o : O) := ∑ i, weight i * prep i o
  let authLaw (o : O) := ∑ i, weight i * auth i o
  have hPrepPos (o : O) : 0 ≤ badLaw o := Finset.sum_nonneg fun i _ =>
    mul_nonneg (hWeight i) (Finset.sum_nonneg fun k _ =>
      mul_nonneg (hSecret k) (nativeAcceptedOutput_nonneg P (next i k) (decision i k) start count (history i k) _ (hBad i k) o))
  have hAuthPos (o : O) : 0 ≤ authLaw o :=
    Finset.sum_nonneg fun i _ => mul_nonneg (hWeight i) (hLaw i o).1
  have hAuthTotal : (∑ o, authLaw o) ≤ totalAuth := by
    unfold authLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hMass i) (hWeight i)).trans hAuth
  have hPrepTotal : (∑ o, badLaw o) ≤ prepBudget := by
    unfold badLaw
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    refine (Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hWeight i)).trans hPrep
    unfold prep
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ =>
      mul_le_mul_of_nonneg_left (nativeAcceptedOutput_total_le P (next i k) (decision i k) start count (history i k) _ (hBad i k)) (hSecret k)
  have hRow (i : I) (k : K) (o : O) : read i k (resource i k + bad i k) o =
      (((read i k (resource i k) o).re+(read i k (bad i k) o).re : ℝ) : ℂ) := by
    rw [map_add,Pi.add_apply,Complex.ofReal_add]
    exact congrArg₂ (· + ·)
      (nativeAcceptedOutput_positive_real P (next i k) (decision i k) start count (history i k) _ (hResource i k) o)
      (nativeAcceptedOutput_positive_real P (next i k) (decision i k) start count (history i k) _ (hBad i k) o)
  have hReal (o : O) : Y o = ((q*target o+badLaw o+authLaw o : ℝ) : ℂ) := by
    unfold Y
    simp_rw [hRow,← Complex.ofReal_mul,← Complex.ofReal_sum]
    simp only [← Complex.ofReal_mul,← Complex.ofReal_sum]
    apply congrArg Complex.ofReal
    simp only [mul_add,Finset.sum_add_distrib]
    change (∑ i, weight i * clean i o) + (∑ i, weight i * prep i o) = _
    simp only [(hLaw _ o).2,mul_add,Finset.sum_add_distrib]
    unfold q badLaw authLaw
    simp only [← mul_assoc,← Finset.sum_mul]
    ring
  refine ⟨⟨q,Finset.sum_nonneg (fun i _ => mul_nonneg (hWeight i) (hCoeff i)),badLaw,authLaw,
    fun o => ⟨hPrepPos o,hAuthPos o,hReal o⟩,hPrepTotal,hAuthTotal⟩,?_⟩
  rw [funext hReal]
  have hRealSum : (fun o => ((q*target o+badLaw o+authLaw o : ℝ) : ℂ)) =
      fun o => ((q*target o+(badLaw o+authLaw o) : ℝ) : ℂ) := by
    funext o
    rw [add_assoc]
  rw [hRealSum]
  apply (centeredAccepted_le_bad_mass target (fun o => badLaw o+authLaw o) q hTarget hNorm
    (fun o => add_nonneg (hPrepPos o) (hAuthPos o))).trans
  rw [Finset.sum_add_distrib]
  gcongr

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetTerminalContinuation


set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 10400

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity Turing HonestSourceEval NativeFixedTranscript NativeEvalProgram NativeProgramEncoding
open TrapCode TriorthogonalCCZ RealCompilerLayout HNTest.NativeMeasurement
open scoped BigOperators Classical

noncomputable section

/-- Ordered terminal records on the actual shared interpreter clock. -/
def targetIndexedTerminalRecords {v logical ambient gates reports rounds : ℕ}
    (place : Fin logical × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin logical))
    (raw : Fin wires.length → Qubits reports) (first : ℕ) (hFit : first+wires.length ≤ rounds) :
    List (Fin rounds × SharedEvalRecord ambient gates reports) :=
  let records := targetTerminalEvalRecords (gates := gates) place wires raw
  List.ofFn fun i : Fin wires.length => (⟨first+i.val,by have := i.isLt; omega⟩,records[i.val]'(by
    simpa only [records,targetTerminalEvalRecords,List.length_ofFn] using i.isLt))

theorem targetIndexedTerminalRecords_snd {v logical ambient gates reports rounds : ℕ}
    (place : Fin logical × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin logical))
    (raw : Fin wires.length → Qubits reports) (first : ℕ) (hFit : first+wires.length ≤ rounds) :
    (targetIndexedTerminalRecords (gates := gates) place wires raw first hFit).map Prod.snd =
      targetTerminalEvalRecords place wires raw := by
  apply List.ext_getElem
  · simp only [targetIndexedTerminalRecords,targetTerminalEvalRecords,List.length_map,List.length_ofFn]
  · intro j hj hj'
    simp only [targetIndexedTerminalRecords,List.getElem_map,List.getElem_ofFn]

theorem targetIndexedTerminalRecords_order {v logical ambient gates reports rounds : ℕ}
    (place : Fin logical × Fin (3*7^v) ↪ Fin ambient) (wires : List (Fin logical))
    (raw : Fin wires.length → Qubits reports) (first : ℕ) (hFit : first+wires.length ≤ rounds) :
    (targetIndexedTerminalRecords (gates := gates) place wires raw first hFit).Pairwise (fun a b => a.1 < b.1) := by
  apply List.pairwise_ofFn.mpr
  intro i j h
  exact Nat.add_lt_add_left h first

/-- Sending the actual terminal Z command at each prefix of a raw reply
array gives the exact indexed terminal record list. -/
theorem targetIndexedTerminalRecords_adaptive {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds first : ℕ) (next : Transcript → Str) (past : Transcript)
    {v logical : ℕ} (place : Fin logical × Fin (3*7^v) ↪ Fin P.n) (wires : List (Fin logical))
    (hFit : first+wires.length ≤ rounds) (raw : Fin wires.length → Qubits reports) :
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let words := sharedEvalReplyWords M P gates reports rounds first wires.length hFit
    let actual := adaptiveRecords Q next (P.steps.length+first) wires.length (words.symm raw) past
    let terminal := past++actual.map Prod.snd
    (∀ j : Fin wires.length, next (terminal.take (past.length+j.val)) =
      evalProgram P.n gates reports (nativePacketReadEval .z (targetTerminalPacketPlace place wires[j])) le_rfl) →
    actual = (targetIndexedTerminalRecords (gates := gates) place wires raw first hFit).map
      (sharedEvalLiteralRecord M P gates reports rounds) := by
  intro Q words actual terminal hNext
  let records := targetTerminalEvalRecords (gates := gates) place wires raw
  let recordAt (i : Fin wires.length) := records[i.val]'(by simpa only [records,targetTerminalEvalRecords,List.length_ofFn] using i.isLt)
  have hAt (i : Fin wires.length) : recordAt i = ⟨nativePacketReadEval .z (targetTerminalPacketPlace place wires[i]),
    le_rfl,Nat.zero_le gates,raw i⟩ := by simp only [recordAt,records,targetTerminalEvalRecords,List.getElem_ofFn]; rfl
  exact sharedEvalAdaptiveRecords_of_next M P gates reports rounds next first wires.length hFit past raw recordAt
    (fun i => congrArg SharedEvalRecord.reply (hAt i)) (fun i => by rw [hAt]; exact hNext i)

/-- Read the compiled Born law through the actual terminal shared Eval
suffix, starting from the same original authenticated live packets.
Already used workspaces may retain every previous classical byte. -/
theorem targetTerminalContinuation_compiledLaw {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds first : ℕ) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (past : Transcript) (v : ℕ) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin P.n)
    (ξ : AmbientPacketReference place → ℂ)
    (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (hCount : 3*7^v ≤ reports)
    (hFit : first+(targetTerminalWires lam C).length ≤ rounds)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let wires := targetTerminalWires lam C
    let x := commonInput lam C
    let atRead := P.steps.length+first
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let words := sharedEvalReplyWords M P gates reports rounds first wires.length hFit
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    let records (raw : Fin wires.length → Qubits reports) :=
      targetIndexedTerminalRecords (gates := gates) place wires raw first hFit
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let logical (y : Qubits (ambientWidth C.n (targetTicketBits lam C))) := RealInstr.run (compiledTargetWord lam C) (fun _ => false) y
    let input := ambientPacketState place (encodeRegister v _ π keys (fun y r => (logical y : ℂ) * ξ r))
    let state : QState Q.n := appendZeroState input work ∘ xorBits carried
    (∀ raw r, r ∈ records raw → (sharedEvalPlacement M P gates reports rounds r.1).WorkspaceZero M.toTM2ComputableAux state) →
    (∀ raw, adaptiveRecords Q next atRead wires.length (words.symm raw) past =
      (records raw).map (sharedEvalLiteralRecord M P gates reports rounds)) →
    (∀ raw, answer (past ++ ((records raw).map (sharedEvalLiteralRecord M P gates reports rounds)).map Prod.snd) =
      targetTerminalReplyOutput π keys wires raw) →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample atRead wires.length past state =
      (∑ ref : AmbientPacketReference place, ‖ξ ref‖ ^ 2) * compiledTargetLaw lam C sample := by
  intro wires x atRead Q words next answer records work logical input state hClean hRecords hAnswer sample
  rw [runFrom_eq_adaptivePaths]
  let weight (path : Path Q atRead wires.length) :=
    let leaf := adaptivePath Q next atRead wires.length path past state
    if answer leaf.1 = sample then bornWeight leaf.2 else 0
  change ∑ path, weight path = _
  rw [← Equiv.sum_comp words.symm weight]
  refine Eq.trans ?_ (targetTerminalEvalRecords_compiledBorn (gates := gates) lam C π keys place hCount ξ sample)
  apply Finset.sum_congr rfl
  intro raw _
  let leaf := adaptivePath Q next atRead wires.length (words.symm raw) past state
  obtain ⟨hTr,mask,_,hState⟩ := sharedEvalAdaptivePath_coreState M P gates reports rounds next atRead wires.length
    (words.symm raw) past input carried hCore (records raw) (hRecords raw)
    (targetIndexedTerminalRecords_order place wires raw first hFit) (hClean raw) hDecoder
  change leaf.1 = _ at hTr
  change leaf.2 = _ at hState
  have hRecordsCore : (records raw).map Prod.snd = targetTerminalEvalRecords (gates := gates) place wires raw :=
    targetIndexedTerminalRecords_snd place wires raw first hFit
  have hMass : bornWeight leaf.2 =
      bornWeight ((targetTerminalEvalRecords (gates := gates) place wires raw).foldl sharedEvalCoreStep input) := by
    rw [hState]
    let core := (records raw).foldl (fun φ r => sharedEvalCoreStep φ r.2) input
    have hChange : bornWeight (appendZeroState core work ∘ xorBits mask) = bornWeight (appendZeroState core work) := by
      unfold bornWeight
      exact Fintype.sum_equiv (xorMask_involutive mask).toPerm _ _ (fun _ => rfl)
    change bornWeight (appendZeroState core work ∘ xorBits mask) = _
    rw [hChange,appendZeroState_bornWeight,← hRecordsCore,List.foldl_map]
  change (if answer leaf.1 = sample then bornWeight leaf.2 else 0) = _
  rw [hTr,hAnswer,hMass]

/-- The verifier's actual terminal callbacks need only certify their
native Z program and strict decoder on extensions of the final live
chart. The complete original transcript supplies every padded report. -/
theorem targetTerminalContinuation_ofView {decode : Str → Str}
    (M : TM2ComputableInPolyTime (id : Str → Str) id decode) [∀ k, Fintype (M.tm.Γ k)]
    (P : Prover) (gates reports rounds first : ℕ) (V : ClassicalVerifier) (lam : ℕ) (C : TargetCircuit)
    (tape : Str) (past : Transcript) (v : ℕ) (π : Equiv.Perm (Positions v))
    (keys : RegisterKeys v (ambientWidth C.n (targetTicketBits lam C)))
    (place : Fin (ambientWidth C.n (targetTicketBits lam C)) × Fin (3*7^v) ↪ Fin P.n)
    (ξ : AmbientPacketReference place → ℂ) (carried : Qubits (sharedEvalWidth M P gates reports rounds))
    (hCore : ∀ j : Fin (sharedEvalWidth M P gates reports rounds), j.val < P.n → carried j = false)
    (hCount : 3*7^v ≤ reports) (hFit : first+(targetTerminalWires lam C).length ≤ rounds)
    (hDecoder : ∀ (n g r : ℕ) (E : EvalCircuit) (h : E.N ≤ n),
      decode (evalProgram n g r E h) = rawEvalProgram n g r E h) :
    let wires := targetTerminalWires lam C
    let x := commonInput lam C
    let Q := appendSharedPipeline M.toTM2ComputableAux P (sharedEvalBounds M P.n gates reports) rfl rounds
    let next (tr : Transcript) := (V.next (V.view x tape tr)).take (V.msgBound x)
    let answer (tr : Transcript) := V.output (V.view x tape tr)
    let work := rounds*((sharedEvalBounds M P.n gates reports).width M.toTM2ComputableAux-P.n)
    let logical (y : Qubits (ambientWidth C.n (targetTicketBits lam C))) := RealInstr.run (compiledTargetWord lam C) (fun _ => false) y
    let input := ambientPacketState place (encodeRegister v _ π keys (fun y r => (logical y : ℂ) * ξ r))
    let state : QState Q.n := appendZeroState input work ∘ xorBits carried
    reports ≤ V.msgBound x →
    (∀ j : Fin rounds, first ≤ j.val → (sharedEvalPlacement M P gates reports rounds j).WorkspaceZero M.toTM2ComputableAux state) →
    (∀ (tr : Transcript) (i : Fin wires.length), past <+: tr → tr.length = past.length+i.val →
      next tr = evalProgram P.n gates reports (nativePacketReadEval .z (targetTerminalPacketPlace place wires[i])) le_rfl) →
    (∀ (tr : Transcript) (hRound : past.length+wires.length ≤ tr.length), past <+: tr →
      tr.length = past.length+wires.length →
      answer tr = targetTerminalOutput (List.ofFn fun i : Fin wires.length =>
        let word := (tr[past.length+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x)
        if 3*7^v ≤ word.length then MeasurementBasis.z.decode v π (keys wires[i])
          (nativeRawPacket (reports := 1) (fun j => word.getD j.val false) 0) else none)) →
    ∀ sample : Option Str, runFrom (adaptiveParty next answer) Q sample (P.steps.length+first) wires.length past state =
      (∑ ref : AmbientPacketReference place, ‖ξ ref‖ ^ 2) * compiledTargetLaw lam C sample := by
  intro wires x Q next answer work logical input state hCap hClean hNext hOutput
  let records (raw : Fin wires.length → Qubits reports) := targetIndexedTerminalRecords (gates := gates) place wires raw first hFit
  let words := sharedEvalReplyWords M P gates reports rounds first wires.length hFit
  let actual (raw : Fin wires.length → Qubits reports) := adaptiveRecords Q next (P.steps.length+first) wires.length (words.symm raw) past
  let terminal (raw : Fin wires.length → Qubits reports) := past++(actual raw).map Prod.snd
  have hShape (raw : Fin wires.length → Qubits reports) :
      (terminal raw).length = past.length+wires.length ∧
      ∀ i : Fin wires.length, ((terminal raw)[past.length+i.val]?).map Prod.snd = some (List.ofFn (raw i)) :=
    sharedEvalReplyWords_terminal M P gates reports rounds next first wires.length hFit past raw
  have hRecords (raw : Fin wires.length → Qubits reports) : actual raw =
      (records raw).map (sharedEvalLiteralRecord M P gates reports rounds) := by
    apply targetIndexedTerminalRecords_adaptive M P gates reports rounds first next past place wires hFit raw
    intro j
    apply hNext _ j
    · change past <+: (past++(actual raw).map Prod.snd).take (past.length+j.val)
      rw [List.take_append,List.take_of_length_le (Nat.le_add_right ..)]
      exact List.prefix_append ..
    · change ((terminal raw).take (past.length+j.val)).length = _
      rw [List.length_take,(hShape raw).1,Nat.min_eq_left (by have := j.isLt; omega)]
  refine targetTerminalContinuation_compiledLaw M P gates reports rounds first V lam C tape past v π keys place ξ carried
    hCore hCount hFit hDecoder ?_ hRecords ?_
  · intro raw r hr
    obtain ⟨j,hj⟩ := List.mem_ofFn.mp (show r ∈ List.ofFn _ from hr)
    rw [← hj]
    exact hClean _ (Nat.le_add_right ..)
  · intro raw
    have hSame : past++((records raw).map (sharedEvalLiteralRecord M P gates reports rounds)).map Prod.snd = terminal raw := by
      rw [← hRecords raw]
    rw [hSame]
    have hLen := (hShape raw).1
    have hBound : past.length+wires.length ≤ (terminal raw).length := hLen.ge
    have hPrefix : past <+: terminal raw := List.prefix_append ..
    have hRaw (i : Fin wires.length) : ((terminal raw)[past.length+i.val]'(by have := i.isLt; omega)).2.take (V.msgBound x) =
        List.ofFn (raw i) := by
      have h := (hShape raw).2 i
      rw [List.getElem?_eq_getElem (show past.length+i.val < (terminal raw).length by have := i.isLt; omega),Option.map_some] at h
      rw [Option.some.inj h,List.take_of_length_le (by simpa only [List.length_ofFn] using hCap)]
    exact (hOutput _ hBound hPrefix hLen).trans
      (targetTerminalReplyOutput_ofTranscript π keys wires raw (terminal raw) past.length (V.msgBound x) hBound hCount hRaw)

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_ProtocolTargetHonestEvent


set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace QSampVerif.HNTest.NativeMeasurement

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HonestSourceEval RealCompilerLayout IndependentEnsembleHybrid NativeEvalProgram
open scoped Classical

/-- The exact target law implies its finite accepted-event law on the
literal adaptive continuation from the same unnormalized branch. -/
theorem runFrom_compiledTargetEvent_of_law
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (start tail : ℕ) (history : Transcript)
    (ψ : QState P.n) (event : Finset Str)
    (hLaw : ∀ sample : Option Str, runFrom (adaptiveParty next output) P sample start tail history ψ =
      bornWeight ψ * compiledTargetLaw lam C sample) :
    runFrom (party next (fun tr => acceptedEvent (output tr) event)) P (some [true]) start tail history ψ =
      bornWeight ψ * ∑ s ∈ event, compiledTargetLaw lam C (some s) := by
  unfold acceptedEvent
  rw [runFrom_event_eq_sum]
  simp only [hLaw,Finset.mul_sum]

/-- Any family of genuine accepted prefixes with the complete target
law contributes its physical mass times the ideal finite event law.
Other transcripts contribute nonnegative mass. -/
theorem runFrom_compiledTargetEvent_lower
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option Str)
    (lam : ℕ) (C : TargetCircuit) (first count tail : ℕ) (history : Transcript)
    (ψ : QState P.n) (event : Finset Str) (good : Transcript → QState P.n → Prop)
    (hLaw : ∀ tr ξ, good tr ξ → ∀ sample : Option Str,
      runFrom (adaptiveParty next output) P sample (first+count) tail tr ξ =
        bornWeight ξ * compiledTargetLaw lam C sample) :
    (∑ path : Path P first count,
      let branch := adaptivePath P next first count path history ψ
      if good branch.1 branch.2 then bornWeight branch.2 else 0) *
        (∑ s ∈ event, compiledTargetLaw lam C (some s)) ≤
      runFrom (party next (fun tr => acceptedEvent (output tr) event)) P (some [true]) first (count+tail) history ψ := by
  let accepts (tr : Transcript) := acceptedEvent (output tr) event
  let p := ∑ s ∈ event, compiledTargetLaw lam C (some s)
  change _ ≤ runFrom (adaptiveParty next (fun tr => some [accepts tr])) P (some [true]) first (count+tail) history ψ
  rw [runFrom_adaptive_splice,Finset.sum_mul]
  apply Finset.sum_le_sum
  intro path _
  let branch := adaptivePath P next first count path history ψ
  change (if good branch.1 branch.2 then bornWeight branch.2 else 0)*p ≤
    runFrom (party next accepts) P (some [true]) (first+count) tail branch.1 branch.2
  by_cases h : good branch.1 branch.2
  · rw [if_pos h]
    exact (runFrom_compiledTargetEvent_of_law P next output lam C (first+count) tail branch.1 branch.2 event
      (hLaw branch.1 branch.2 h)).ge
  · rw [if_neg h,zero_mul]
    exact runFrom_nonneg _ _ _ _ _ _ _

end QSampVerif.HNTest.NativeMeasurement

end


