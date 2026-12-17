-- Prove2me | Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba
-- name    : CVQC_QuantumCircuits_02429dc8ba
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:34:09.821845+00:00
-- url     : https://prove2.me/theorems/e7238aa2-8669-5507-bc0a-6c34ba5cc0e5
-- title:
--   QPIP Accepted Output
-- statement:
--   - **QPIP Accepted Output.** The physical remaining verifier and prover rounds pulled back to the prefix density, keeping each accepted output in its own component.
--   - **Gadget Physical Correlated.** The common-frame outer history preserves the shared whole-leaf support.
--   - **QPIP Weighted Effect.** Observable of any bounded test of the actual accepted output symbol. Rejected transcripts carry zero weight.
--   - **QPIP Weighted Effect Congruence.** The actual accepted weighted output test factors through any classical quotient that preserves all future messages and terminal output symbols. The effect equality holds before any input is chosen.
--
--   The corresponding formal source files are [Lem_QSampVerif_NativeQPIPAcceptedOutput](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPAcceptedOutput.lean), [Lem_QSampVerif_GadgetPhysicalCorrelated](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_GadgetPhysicalCorrelated.lean), [Lem_QSampVerif_NativeQPIPWeightedEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPWeightedEffect.lean), [Lem_QSampVerif_NativeQPIPWeightedEffectCongruence](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPWeightedEffectCongruence.lean), [Lem_QSampVerif_NativeAcceptingSuffixCongruence](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAcceptingSuffixCongruence.lean), [Lem_QSampVerif_NativeQPIPFiniteReadout](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPFiniteReadout.lean), [Lem_QSampVerif_NativeAcceptedWeightedEffectStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAcceptedWeightedEffectStep.lean), [Lem_QSampVerif_NativeAdaptiveResourceCut](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptiveResourceCut.lean), [Lem_QSampVerif_NativeAcceptedGuardedPaths](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAcceptedGuardedPaths.lean), [Lem_QSampVerif_NativeProverConjugatedEffect](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeProverConjugatedEffect.lean), [Lem_QSampVerif_NativeQPIPTensorAcceptance](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPTensorAcceptance.lean), [Lem_QSampVerif_NativeQPIPRecordedPadMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPRecordedPadMass.lean), [Lem_QSampVerif_NativeQPIPSecretAverage](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPSecretAverage.lean), [Lem_QSampVerif_NativeQPIPPreparationTail](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPPreparationTail.lean), [Lem_QSampVerif_NativeAdaptivePrefixShift](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeAdaptivePrefixShift.lean), [Lem_QSampVerif_NativeQPIPTensorFusion](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPTensorFusion.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeQPIPAcceptedOutput.lean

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

import Definitions.hex_fd.hex_eb.Def_CVQC_QuantumCircuits_949a55f791
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_51.hex_cd.Def_CVQC_QuantumCircuits_6600a8c027
import Definitions.hex_4c.hex_25.Def_CVQC_Compiler_4613863376
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_f7.hex_a6.Def_CVQC_Cryptography_3b64088586


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPAcceptedOutput


set_option autoImplicit false
set_option maxRecDepth 4300
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- The physical remaining verifier and prover rounds pulled back to the
prefix density, keeping each accepted output in its own component. -/
def nativeAcceptedOutput {O : Type*} [DecidableEq O] (P : Prover) (next : Transcript → Str)
    (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ o := (adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history * ρ).trace
  map_add' ρ τ := by
    funext o
    simp only [Matrix.mul_add, Matrix.trace_add, Pi.add_apply]
  map_smul' z ρ := by
    funext o
    simp only [Matrix.mul_smul, Matrix.trace_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]

/-- The accepted classical output at an individual symbol is the actual
literal suffix mass for an incoming pure state. -/
theorem nativeAcceptedOutput_dyad {O : Type*} [DecidableEq O] (P : Prover) (next : Transcript → Str)
    (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) (ψ : QState P.n) (o : O) :
    (nativeAcceptedOutput P next output start rounds history (Matrix.vecMulVec ψ (star ψ)) o).re =
      runFrom (party next (fun h => decide (output h = some o))) P (some [true]) start rounds history ψ := by
  rw [runFrom_eq_adaptiveEffect]
  change ((adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history *
    Matrix.vecMulVec ψ (star ψ)).trace).re = _
  rw [Matrix.mul_vecMulVec, Matrix.trace_vecMulVec, dotProduct_comm]
  rfl

private theorem cvqcPrivate1_runFrom_verifier_output_eq_predicate (V : ClassicalVerifier) (P : Prover) (input seed symbol : Str)
    (start rounds : ℕ) (history : Transcript) (ψ : QState P.n) :
    runFrom (V.party input seed) P (some symbol) start rounds history ψ =
      runFrom (party (fun h => (V.next (V.view input seed h)).take (V.msgBound input))
        (fun h => decide (V.output (V.view input seed h) = some symbol))) P (some [true]) start rounds history ψ := by
  induction rounds generalizing start history ψ with
  | zero =>
    by_cases h : V.output (V.view input seed history) = some symbol <;>
      simp [runFrom, ClassicalVerifier.party, NativeFixedTranscript.party, h]
  | succ rounds ih =>
    simp only [runFrom, ClassicalVerifier.party, NativeFixedTranscript.party, pow_zero, inv_one, one_mul]
    apply Finset.sum_congr rfl
    intro r _
    cases h : P.steps[start]? with
    | none => exact ih _ _ _
    | some s => exact Finset.sum_congr rfl (fun _ _ => ih _ _ _)

/-- The Section 13 accepted suffix on the literal fixed verifier tape and
clipped transcript. The stored outcome remains its actual output string. -/
def verifierAcceptedSuffix (V : ClassicalVerifier) (P : Prover) (input seed : Str)
    (start rounds : ℕ) (history : Transcript) : Matrix (Qubits P.n) (Qubits P.n) ℂ →ₗ[ℂ] (Str → ℂ) :=
  nativeAcceptedOutput P (fun tr => (V.next (V.view input seed tr)).take (V.msgBound input))
    (fun tr => V.output (V.view input seed tr)) start rounds history

theorem verifierAcceptedSuffix_dyad (V : ClassicalVerifier) (P : Prover) (input seed symbol : Str)
    (start rounds : ℕ) (history : Transcript) (ψ : QState P.n) :
    (verifierAcceptedSuffix V P input seed start rounds history (Matrix.vecMulVec ψ (star ψ)) symbol).re =
      runFrom (V.party input seed) P (some symbol) start rounds history ψ := by
  rw [cvqcPrivate1_runFrom_verifier_output_eq_predicate]
  exact nativeAcceptedOutput_dyad P _ _ start rounds history ψ symbol

/-- Outcome-resolved probabilities stay nonnegative on every positive
incoming density even when the original prover state is mixed. -/
theorem nativeAcceptedOutput_nonneg {O : Type*} [DecidableEq O] (P : Prover) (next : Transcript → Str)
    (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef) (o : O) :
    0 ≤ (nativeAcceptedOutput P next output start rounds history ρ o).re := by
  have hE := (adaptiveEffect_bounded P next (fun h => decide (output h = some o)) start rounds history).1
  simpa only [nativeAcceptedOutput, LinearMap.coe_mk, AddHom.coe_mk, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    using physicalCrossTerm_self_nonneg _ ρ hE hρ (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)

/-- A positive incoming density produces a real output, before taking any
real-part projection used by the classical-string interpretation. -/
theorem nativeAcceptedOutput_positive_real {O : Type*} [DecidableEq O] (P : Prover) (next : Transcript → Str)
    (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef) (o : O) :
    nativeAcceptedOutput P next output start rounds history ρ o =
      ((nativeAcceptedOutput P next output start rounds history ρ o).re : ℂ) := by
  let E := adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history
  have hE : E.PosSemidef := (adaptiveEffect_bounded P next _ start rounds history).1
  change (E * ρ).trace = ((E * ρ).trace.re : ℂ)
  have hTrace : star ((E * ρ).trace) = (E * ρ).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hE.1.eq, hρ.1.eq, Matrix.trace_mul_comm]
  have hImag := congrArg Complex.im hTrace
  simp only [Complex.star_def, Complex.conj_im] at hImag
  apply Complex.ext
  · simp only [Complex.ofReal_re]
  · rw [Complex.ofReal_im]
    linarith only [hImag]

private theorem cvqcPrivate1_runFrom_fixed_prefix_splice (V : ClassicalVerifier) (P : Prover) (input seed symbol : Str)
    (messages : ℕ → Str) (cutoff : ℕ)
    (hMessage : ∀ tr : Transcript, tr.length < cutoff →
      (V.next (V.view input seed tr)).take (V.msgBound input) = messages tr.length)
    (start frontRounds suffix : ℕ) (history : Transcript) (hHistory : history.length = start)
    (hCut : start + frontRounds ≤ cutoff) (ψ : QState P.n) :
    runFrom (V.party input seed) P (some symbol) start (frontRounds + suffix) history ψ =
      ∑ path : Path P start frontRounds,
        runFrom (V.party input seed) P (some symbol) (start + frontRounds) suffix
          (history ++ pathTranscript P messages start frontRounds path) (pathState P messages start frontRounds path ψ) := by
  induction frontRounds generalizing start history ψ with
  | zero =>
    change _ = ∑ _ : Unit, runFrom (V.party input seed) P (some symbol) start suffix (history ++ []) ψ
    simp
  | succ frontRounds ih =>
    have hMsg : (V.next (V.view input seed history)).take (V.msgBound input) = messages start :=
      (hMessage history (by omega)).trans (congrArg messages hHistory)
    let cont (a : Str) (φ : QState P.n) :=
      runFrom (V.party input seed) P (some symbol) (start + 1) (frontRounds + suffix) (history ++ [(messages start, a)]) φ
    rw [Nat.succ_add]
    change ((2 : ℝ)^0)⁻¹ * (∑ _ : Qubits 0, match P.steps[start]? with
      | none => runFrom (V.party input seed) P (some symbol) (start + 1) (frontRounds + suffix)
          (history ++ [((V.next (V.view input seed history)).take (V.msgBound input), [])]) ψ
      | some s => ∑ a : Qubits s.outW.length,
          runFrom (V.party input seed) P (some symbol) (start + 1) (frontRounds + suffix)
            (history ++ [((V.next (V.view input seed history)).take (V.msgBound input), List.ofFn a)])
            (project s.outW a (runLayered s.circ (loadX s.inW
              (padEnc ((V.next (V.view input seed history)).take (V.msgBound input))) ψ)))) = _
    simp only [pow_zero, inv_one, one_mul, Fintype.sum_unique, hMsg]
    trans (∑ a : Outcome P.steps[start]?, cont (reply P.steps[start]? a) (response P.steps[start]? (messages start) ψ a))
    · generalize h : P.steps[start]? = stepped
      cases stepped with
      | none => change cont [] ψ = ∑ _ : Unit, cont [] ψ; simp
      | some s => rfl
    change _ = ∑ a : Outcome P.steps[start]? × Path P (start + 1) frontRounds,
      runFrom (V.party input seed) P (some symbol) (start + (frontRounds + 1)) suffix
        (history ++ ((messages start, reply P.steps[start]? a.1) :: pathTranscript P messages (start+1) frontRounds a.2))
        (pathState P messages (start + 1) frontRounds a.2 (response P.steps[start]? (messages start) ψ a.1))
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    have hHist : (history ++ [(messages start, reply P.steps[start]? a)]).length = start + 1 := by simp [hHistory]
    have hBody := ih _ _ hHist (by omega) (response P.steps[start]? (messages start) ψ a)
    simpa only [cont, List.append_assoc, List.singleton_append, show start + 1 + frontRounds = start + (frontRounds + 1) by omega] using hBody

/-- The actual source prefix and the subsequent adaptive QPIP judgment
use the same raw transcript on each branch. The complex-linear backend
therefore applies directly to a signed representation of that prefix. -/
theorem verifierAcceptedSuffix_after_fixed_prefix (V : ClassicalVerifier) (P : Prover) (input seed symbol : Str)
    (messages : ℕ → Str) (cutoff : ℕ)
    (hMessage : ∀ tr : Transcript, tr.length < cutoff →
      (V.next (V.view input seed tr)).take (V.msgBound input) = messages tr.length)
    (start frontRounds suffix : ℕ) (history : Transcript) (hHistory : history.length = start)
    (hCut : start + frontRounds ≤ cutoff) (ψ : QState P.n) :
    runFrom (V.party input seed) P (some symbol) start (frontRounds + suffix) history ψ =
      (∑ path : Path P start frontRounds,
        let τ := history ++ pathTranscript P messages start frontRounds path
        let φ := pathState P messages start frontRounds path ψ
        verifierAcceptedSuffix V P input seed (start + frontRounds) suffix τ (Matrix.vecMulVec φ (star φ)) symbol).re := by
  rw [cvqcPrivate1_runFrom_fixed_prefix_splice V P input seed symbol messages cutoff hMessage start frontRounds suffix history hHistory hCut,
    Complex.re_sum]
  exact Finset.sum_congr rfl (fun path _ => (verifierAcceptedSuffix_dyad V P input seed symbol (start+frontRounds) suffix
    (history ++ pathTranscript P messages start frontRounds path) (pathState P messages start frontRounds path ψ)).symm)

/-- The literal benchmark distribution is the uniform hidden-tape average
of the accepted source-prefix dyads sent through the native QPIP suffix.
The operator sum is exact on every original output string. -/
theorem outDist_eq_nativeAcceptedSuffix (V : ClassicalVerifier) (P : Prover) (lam : ℕ) (C : TargetCircuit)
    (frontRounds : ℕ) (hRounds : frontRounds ≤ V.rounds (commonInput lam C))
    (messages : Str → ℕ → Str)
    (hMessage : ∀ seed : Qubits (V.coinLen (commonInput lam C)), ∀ tr : Transcript, tr.length < frontRounds →
      let x := commonInput lam C
      (V.next (V.view x (List.ofFn seed) tr)).take (V.msgBound x) = messages (List.ofFn seed) tr.length)
    (symbol : Str) :
    let x := commonInput lam C
    let suffix := V.rounds x - frontRounds
    let w : ℝ := ((2 : ℝ) ^ V.coinLen x)⁻¹
    let Y : Str → ℂ := (w : ℂ) • ∑ seed : Qubits (V.coinLen x), ∑ path : Path P 0 frontRounds,
      let msg := messages (List.ofFn seed)
      let τ := pathTranscript P msg 0 frontRounds path
      let φ := pathState P msg 0 frontRounds path (zeroState P.n)
      verifierAcceptedSuffix V P x (List.ofFn seed) frontRounds suffix τ (Matrix.vecMulVec φ (star φ))
    outDist V P lam C (some symbol) = (Y symbol).re := by
  dsimp only
  let x := commonInput lam C
  let suffix := V.rounds x - frontRounds
  simp only [outDist, runParty, Pi.smul_apply, smul_eq_mul, Complex.re_ofReal_mul, Finset.sum_apply, Complex.re_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro seed _
  have hCount : V.rounds x = frontRounds + suffix := by
    change frontRounds ≤ V.rounds x at hRounds
    unfold suffix
    omega
  rw [show V.rounds (commonInput lam C) = frontRounds + suffix from hCount]
  have hSplice := verifierAcceptedSuffix_after_fixed_prefix V P x (List.ofFn seed) symbol (messages (List.ofFn seed))
    frontRounds (hMessage seed) 0 frontRounds suffix [] rfl (by simp) (zeroState P.n)
  simpa only [zero_add, List.nil_append, Complex.re_sum, Nat.add_sub_cancel_left] using hSplice

theorem adaptiveEffect_output_sum {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    (∑ o, adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history) =
      adaptiveEffect P next (fun h => (output h).isSome) start rounds history := by
  induction rounds generalizing start history with
  | zero =>
    cases h : output history with
    | none => simp [adaptiveEffect, h]
    | some a =>
      simp only [adaptiveEffect, h, Option.isSome_some, if_true, Option.some.injEq, decide_eq_true_eq]
      rw [Finset.sum_eq_single a]
      · rw [if_pos rfl]
      · intro o _ ho
        rw [if_neg ho.symm]
      · simp
  | succ rounds ih =>
    simp only [adaptiveEffect]
    cases h : P.steps[start]? with
    | none => exact ih _ _
    | some s =>
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [ih]

/-- Forgetting the accepted output symbol yields the effect of the actual
non-rejecting transcript event. -/
theorem nativeAcceptedOutput_sum {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (∑ o, nativeAcceptedOutput P next output start rounds history ρ o) =
      (adaptiveEffect P next (fun h => (output h).isSome) start rounds history * ρ).trace := by
  change (∑ o, (adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history * ρ).trace) = _
  rw [← Matrix.trace_sum, ← Matrix.sum_mul, adaptiveEffect_output_sum P next output]

/-- The remaining adaptive verifier checks cannot increase the trace of
an already subnormalized retained state. -/
theorem nativeAcceptedOutput_total_le {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef) :
    (∑ o, (nativeAcceptedOutput P next output start rounds history ρ o).re) ≤ ρ.trace.re := by
  rw [← Complex.re_sum, nativeAcceptedOutput_sum]
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  let E := adaptiveEffect P next (fun h => (output h).isSome) start rounds history
  have hE := (adaptiveEffect_bounded P next (fun h => (output h).isSome) start rounds history).2
  have h := physicalCrossTerm_self_nonneg (1 - E) ρ hE hρ (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)
  simp only [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re] at h
  exact sub_nonneg.mp h

/-- The same suffix reads a terminal symbol or any additional public or
private test on its transcript. The effect of a union of disjoint trace
classes is the sum of the separate effects. -/
theorem adaptiveEffect_partition {C : Type*} [Fintype C] [DecidableEq C]
    (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool) (kind : Transcript → C)
    (start rounds : ℕ) (history : Transcript) :
    adaptiveEffect P next accept start rounds history =
      ∑ c, adaptiveEffect P next (fun h => accept h && decide (kind h = c)) start rounds history := by
  induction rounds generalizing start history with
  | zero =>
    by_cases h : accept history = true
    · simp only [adaptiveEffect, h, Bool.true_and, decide_eq_true_eq, if_true]
      symm
      rw [Finset.sum_eq_single (kind history)]
      · rw [if_pos rfl]
      · intro c _ hc
        rw [if_neg hc.symm]
      · simp
    · have h' : accept history = false := Bool.eq_false_of_not_eq_true h
      simp [adaptiveEffect, h']
  | succ rounds ih =>
    simp only [adaptiveEffect]
    cases h : P.steps[start]? with
    | none => exact ih _ _
    | some s =>
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
      rw [← ih]

/-- Classify native accepted transcripts by their first preparation failure,
first authentication failure, or successful decoded continuation. Their
physical output weights add without changing the prefix state. -/
theorem nativeAcceptedOutput_partition {O C : Type*} [DecidableEq O] [Fintype C] [DecidableEq C]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (kind : Transcript → C)
    (start rounds : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    nativeAcceptedOutput P next output start rounds history ρ =
      ∑ c, nativeAcceptedOutput P next (fun h => if kind h = c then output h else none) start rounds history ρ := by
  funext o
  let accept := fun h => decide (output h = some o)
  have hPred (c : C) : (fun h => decide ((if kind h = c then output h else none) = some o)) =
      fun h => accept h && decide (kind h = c) := by
    funext h
    by_cases hc : kind h = c <;> simp [hc, accept]
  change (adaptiveEffect P next accept start rounds history * ρ).trace = _
  rw [adaptiveEffect_partition P next accept kind, Matrix.sum_mul, Matrix.trace_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro c _
  change _ = (adaptiveEffect P next (fun h => decide ((if kind h = c then output h else none) = some o)) _ _ _ * ρ).trace
  rw [hPred]

/-- The literal real output of the accepted QPIP backend is centered by
its own acceptance mass. Prefix-dependent measured exceptional histories
are bounded using their own reference mass, with no renormalization of
accepted branches. -/
theorem nativeAcceptedOutput_positive_bound {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (kind : Transcript → Fin 3)
    (start rounds : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (hρ : ρ.PosSemidef)
    (J M distance : ℕ) (h μ q : ℝ) (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hGood : ∀ o, (nativeAcceptedOutput P next (fun tr => if kind tr = 0 then output tr else none)
      start rounds history ρ o).re = q * target o)
    (hPrep : (∑ o, (nativeAcceptedOutput P next (fun tr => if kind tr = 1 then output tr else none)
      start rounds history ρ o).re) ≤ (2 * J * Real.exp (-h / 16)) * μ)
    (hAuth : (∑ o, (nativeAcceptedOutput P next (fun tr => if kind tr = 2 then output tr else none)
      start rounds history ρ o).re) ≤ (M * (2 / 3 : ℝ)^distance) * μ) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (nativeAcceptedOutput P next output start rounds history ρ)) ≤ 2 * nativeFactorizableError J M distance h * μ := by
  let a (i : Fin 3) (o : O) := (nativeAcceptedOutput P next (fun tr => if kind tr = i then output tr else none)
    start rounds history ρ o).re
  have hSum (o : O) : (nativeAcceptedOutput P next output start rounds history ρ o).re = a 0 o + a 1 o + a 2 o := by
    have hSpl := congrArg (fun mass : O → ℂ => (mass o).re)
      (nativeAcceptedOutput_partition P next output kind start rounds history ρ)
    simpa only [Finset.sum_apply, Fin.sum_univ_three, Complex.add_re, a] using hSpl
  have hReal : nativeAcceptedOutput P next output start rounds history ρ =
      fun o => ((nativeAcceptedOutput P next output start rounds history ρ o).re : ℂ) :=
    funext (nativeAcceptedOutput_positive_real P next output start rounds history ρ hρ)
  rw [hReal]
  simp only [hSum]
  exact factorizableNative_positive_bound J M distance h μ q target (a 0) (a 1) (a 2) hTarget hNorm hGood
    (fun o => nativeAcceptedOutput_nonneg P next _ start rounds history ρ hρ o)
    (fun o => nativeAcceptedOutput_nonneg P next _ start rounds history ρ hρ o) hPrep hAuth

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_GadgetPhysicalCorrelated


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix MatrixOrder ComplexOrder

private abbrev cvqcPrivate2_Word (w : ℕ) := Fin w → ZMod 2
private abbrev cvqcPrivate2_Block (v : ℕ) := 3 * 7 ^ v

/-- The common-frame outer history preserves the shared whole-leaf support. -/
noncomputable def gadgetOuterCommon {w : ℕ} (pattern : Fin w → Bool) :
    {h : ℕ} → CSSOuterTree w h → CSSOuterTree w h
  | _, .leaf bad => .leaf bad
  | _, .node Q children => .node (commonFramePaulis pattern Q) (fun j => gadgetOuterCommon pattern (children j))

private theorem cvqcPrivate2_gadgetOuterCommon_support {w h : ℕ} (pattern : Fin w → Bool) (H : CSSOuterTree w h) :
    (gadgetOuterCommon pattern H).supportTree = H.supportTree := by
  induction H with
  | leaf _ => rfl
  | node Q children ih => simp only [gadgetOuterCommon, CSSOuterTree.supportTree, ih]

private theorem cvqcPrivate2_gadgetOuterCommon_root {w h : ℕ} (pattern : Fin w → Bool) (H : CSSOuterTree w h)
    (ideal : cvqcPrivate2_Word w → ℂ) (K : LeafOperators w h) :
    rootReplacement (gadgetTreeCommon pattern (H.instantiate ideal K)) = (gadgetOuterCommon pattern H).rootReplacement := by
  cases H with
  | leaf _ => rfl
  | node Q children =>
    simp only [CSSOuterTree.instantiate, gadgetTreeCommon, rootReplacement, CSSOuterTree.rootReplacement,
      gadgetTreeCommon_support, CSSOuterTree.instantiate_support, gadgetOuterCommon, cvqcPrivate2_gadgetOuterCommon_support]

/-- The single physical byproduct on the whole gadget. It uses neither the
secret endpoint order nor the trap permutation. -/
noncomputable def gadgetOuterByproduct {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate2_Block v) ≃ Fin w) (targetH : Bool) (H : CSSOuterTree w h) :
    cvqcPrivate2_Word w × cvqcPrivate2_Word w :=
  let pattern := gadgetPublicPattern layout targetH
  let q := (gadgetOuterCommon pattern H).rootReplacement
  publicFrameMaskSwap pattern q.1 q.2

theorem gadgetOuterByproduct_permuteEndpoints {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate2_Block v) ≃ Fin w) (π : Equiv.Perm (Fin (cvqcPrivate2_Block v)))
    (targetH : Bool) (H : CSSOuterTree w h) :
    gadgetOuterByproduct (gadgetPermuteEndpoints layout π) targetH H = gadgetOuterByproduct layout targetH H := by
  simp only [gadgetOuterByproduct, gadgetPublicPattern_permuteEndpoints]

theorem gadgetWholePairPhysical_normalized {v m w : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate2_Block v) ≃ Fin w) (secret targetH : Bool) :
    vectorWeight (gadgetWholePairPhysicalAmplitudes layout secret targetH) = 1 := by
  let e := publicFrameSplit (gadgetPublicPattern layout targetH)
  let physical := gadgetWholePairPhysicalAmplitudes layout secret targetH
  change vectorWeight physical = 1
  rw [← mixedSingleWalsh_weight e physical]
  have he : mixedSingleWalsh e physical = gadgetWholePairAmplitudes layout secret targetH :=
    funext fun x => gadgetWholePairPhysical_to_common layout secret targetH x
  rw [he, gadgetWholePair_normalized]

private theorem cvqcPrivate2_physicalLeafWeight_joint {v m w h : ℕ}
    (layout : GadgetEndpoint m × Fin (cvqcPrivate2_Block v) ≃ Fin w) (secret targetH : Bool)
    (H : CSSOuterTree w h) (K : LeafOperators w h) :
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
    gadgetTreeLeafWeight layout secret targetH (H.instantiate ideal K) =
      ∑ x : LeafBasis w h, ‖(H.jointOperator K *ᵥ idealLeafTensor ideal h) x‖ ^ 2 := by
  dsimp only
  let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
  induction H with
  | leaf bad =>
    cases bad
    · change vectorWeight ideal = (∑ x : cvqcPrivate2_Word w, ‖((1 : Matrix (cvqcPrivate2_Word w) (cvqcPrivate2_Word w) ℂ) *ᵥ ideal) x‖ ^ 2)
      rw [Matrix.one_mulVec]
      rfl
    · rfl
  | @node h Q children ih =>
    change (∏ j : Fin 4, gadgetTreeLeafWeight layout secret targetH
      ((children j).instantiate ideal (K j))) = _
    simp only [CSSOuterTree.jointOperator_apply_node, norm_prod, ← Finset.prod_pow]
    calc
      _ = ∏ j : Fin 4, ∑ x : LeafBasis w h,
          ‖((children j).jointOperator (K j) *ᵥ idealLeafTensor ideal h) x‖ ^ 2 :=
        Finset.prod_congr rfl fun j _ => ih j (K j)
      _ = _ := Fintype.prod_sum fun j x =>
        ‖((children j).jointOperator (K j) *ᵥ idealLeafTensor ideal h) x‖ ^ 2

open Classical in
/-- The physical output of an accepted whole-gadget tree below the fault
threshold is one fixed joint Pauli translate of its ideal root. The single
joint Kraus hypothesis permits arbitrary correlations among the plaintext
refinements and all bad leaves. Its total accepted mass is at most one. -/
theorem physicalGadgetTree_correlated_density {v m w h : ℕ} {J : Type*} [Fintype J]
    (layout : GadgetEndpoint m × Fin (cvqcPrivate2_Block v) ≃ Fin w) (secret targetH : Bool)
    (H : CSSOuterTree w h) (hCount : H.supportTree.badLeafCount < 2 ^ h)
    (K : J → LeafOperators w h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1) :
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
    let T := fun a => H.instantiate ideal (K a)
    let out := fun a r => rawGadgetTreeRoot layout secret targetH (T a) r
    let kept := wordPadMatrix (gadgetOuterByproduct layout targetH H) *ᵥ ideal
    let mass := ∑ a, ∑ r : TreeReports w h, vectorWeight (out a r)
    (∀ x y, (∑ a, ∑ r : TreeReports w h, out a r x * star (out a r y)) =
      (kept x * star (kept y)) * (mass : ℂ)) ∧ 0 ≤ mass ∧ mass ≤ 1 := by
  dsimp only
  let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let T := fun a => H.instantiate ideal (K a)
  let out := fun a r => rawGadgetTreeRoot layout secret targetH (T a) r
  let mass := fun a => ∑ r : TreeReports w h, vectorWeight (out a r)
  have hIdeal : vectorWeight ideal = 1 := gadgetWholePairPhysical_normalized layout secret targetH
  have hSmall (a : J) : (T a).supportTree.badLeafCount < 2 ^ h := by
    change (H.instantiate ideal (K a)).supportTree.badLeafCount < 2 ^ h
    rw [CSSOuterTree.instantiate_support]
    exact hCount
  have hDyad (a : J) := (rawGadgetTreeRoot_density_below_threshold layout secret targetH (T a) (hSmall a)).1
  have hNorm := kraus_Born_contract (fun a => H.jointOperator (K a)) hKraus (idealLeafTensor ideal h)
  rw [idealLeafTensor_normalized ideal hIdeal h] at hNorm
  have hLeaf : (∑ a, gadgetTreeLeafWeight layout secret targetH (T a)) ≤ 1 :=
    (le_of_eq (Finset.sum_congr rfl fun a _ => cvqcPrivate2_physicalLeafWeight_joint layout secret targetH H (K a))).trans hNorm
  refine ⟨fun x y => ?_, Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun r _ => vectorWeight_nonneg _)), ?_⟩
  · rw [Complex.ofReal_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    have he := hDyad a x y
    simpa only [T, cvqcPrivate2_gadgetOuterCommon_root, gadgetOuterByproduct] using he
  · exact (Finset.sum_le_sum fun a _ =>
      (rawGadgetTreeRoot_density_below_threshold layout secret targetH (T a) (hSmall a)).2.2).trans hLeaf

open Classical in
/-- The fixed outer history acts by one joint ciphertext operator on the
ideal physical gadget and its auxiliary state, for every retained pad key.
The shared operator is independent of the hidden order and trap permutation
whenever the incoming outer history and residual are. -/
theorem physicalGadgetTree_correlated_ciphertext {v m w h : ℕ} {J S B : Type*}
    [Fintype J] [Fintype S] [Fintype B]
    (layout : GadgetEndpoint m × Fin (cvqcPrivate2_Block v) ≃ Fin w) (secret targetH : Bool)
    (H : CSSOuterTree w h) (hCount : H.supportTree.badLeafCount < 2 ^ h)
    (K : J → LeafOperators w h)
    (hKraus : (∑ a, (H.jointOperator (K a))ᴴ * H.jointOperator (K a)) ≤ 1)
    (A : Matrix B (cvqcPrivate2_Word w × S) ℂ)
    (hA : ∀ ψ, (∑ b, ‖(A *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) (aux : S → ℂ) :
    let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
    let T := fun a => H.instantiate ideal (K a)
    let out := fun a r => rawGadgetTreeRoot layout secret targetH (T a) r
    let q := gadgetOuterByproduct layout targetH H
    let Aout := residualWithRootPauli A q
    let mass := ∑ a, ∑ r : TreeReports w h, vectorWeight (out a r)
    (∀ ψ, (∑ b, ‖(Aout *ᵥ ψ) b‖ ^ 2) ≤ ∑ x, ‖ψ x‖ ^ 2) ∧ 0 ≤ mass ∧ mass ≤ 1 ∧
      ∀ p : cvqcPrivate2_Word w × cvqcPrivate2_Word w,
        let branch := fun a r => A *ᵥ rootPad p (fun x => out a r x.1 * aux x.2)
        let target := Aout *ᵥ rootPad p (fun x => ideal x.1 * aux x.2)
        (∑ a, ∑ r : TreeReports w h, amplitudeDensity (branch a r)) =
          (mass : ℂ) • amplitudeDensity target := by
  dsimp only
  let ideal := gadgetWholePairPhysicalAmplitudes layout secret targetH
  let T := fun a => H.instantiate ideal (K a)
  let out := fun a r => rawGadgetTreeRoot layout secret targetH (T a) r
  let q := gadgetOuterByproduct layout targetH H
  let kept := wordPadMatrix q *ᵥ ideal
  let Aout := residualWithRootPauli A q
  let mass := ∑ a, ∑ r : TreeReports w h, vectorWeight (out a r)
  obtain ⟨hD, hLow, hHigh⟩ := physicalGadgetTree_correlated_density layout secret targetH H hCount K hKraus
  refine ⟨residualWithRootPauli_contract A q hA, hLow, hHigh, fun p => ?_⟩
  let μ := fun r : J × TreeReports w h => out r.1 r.2
  have hDensity (x y : cvqcPrivate2_Word w) :
      (∑ r, μ r x * star (μ r y)) = (kept x * star (kept y)) * (mass : ℂ) := by
    rw [Fintype.sum_prod_type]
    exact hD x y
  have hMap := rootPad_density_map A p aux μ kept (mass : ℂ) hDensity
  dsimp only [μ] at hMap
  rw [Fintype.sum_prod_type] at hMap
  have hFrame : (fun x : cvqcPrivate2_Word w × S => kept x.1 * aux x.2) =
      rootPad q (fun x : cvqcPrivate2_Word w × S => ideal x.1 * aux x.2) := by
    funext x
    simp only [kept, rootPad, wordPadMatrix_apply]
    ring
  rw [hFrame, rootPad_commute, Matrix.mulVec_smul, ← residualWithRootPauli_apply] at hMap
  let target := Aout *ᵥ rootPad p (fun x : cvqcPrivate2_Word w × S => ideal x.1 * aux x.2)
  change (∑ a, ∑ r : TreeReports w h, amplitudeDensity (A *ᵥ rootPad p (fun x => out a r x.1 * aux x.2))) =
      (mass : ℂ) • amplitudeDensity (padCharacter q p • target) at hMap
  rw [padCharacter, amplitudeDensity_sign] at hMap
  exact hMap

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPWeightedEffect


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Matrix MatrixOrder ComplexOrder Classical

noncomputable section

/-- Observable of any bounded test of the actual accepted output symbol.
Rejected transcripts carry zero weight. -/
def nativeAcceptedWeightedEffect {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) : Matrix (Qubits P.n) (Qubits P.n) ℂ :=
  ∑ o, (weight o : ℂ) • adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history

/-- The source comparison may use the literal weighted acceptance
observable. It is an effect on every incoming source density, including
mixed states and any spectator workspace. -/
theorem nativeAcceptedWeightedEffect_isEffect {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) :
    IndependentEnsembleHybrid.IsEffect (nativeAcceptedWeightedEffect P next output start rounds history weight) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  let E (o : O) := adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history
  let F := nativeAcceptedWeightedEffect P next output start rounds history weight
  have hE (o : O) : (E o).PosSemidef := (adaptiveEffect_bounded P next _ start rounds history).1
  have hAll : ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - ∑ o, E o).PosSemidef := by
    change ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) -
      ∑ o, adaptiveEffect P next (fun h => decide (output h = some o)) start rounds history).PosSemidef
    rw [adaptiveEffect_output_sum P next output]
    exact (adaptiveEffect_bounded P next _ start rounds history).2
  have hPos : F.PosSemidef := by
    unfold F nativeAcceptedWeightedEffect
    apply Matrix.posSemidef_sum
    intro o _
    exact (hE o).smul (Complex.nonneg_iff.mpr ⟨(hWeight o).1,rfl⟩)
  have hRest : (∑ o, (((1 - weight o : ℝ) : ℂ)) • E o).PosSemidef := by
    apply Matrix.posSemidef_sum
    intro o _
    exact (hE o).smul (Complex.nonneg_iff.mpr ⟨sub_nonneg.mpr (hWeight o).2,rfl⟩)
  refine ⟨hPos,?_⟩
  have hEq : (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - F =
      (1 - ∑ o, E o) + ∑ o, (((1 - weight o : ℝ) : ℂ)) • E o := by
    simp only [Complex.ofReal_sub,Complex.ofReal_one,sub_smul,one_smul,Finset.sum_sub_distrib]
    change _ = (1 - ∑ o, E o) + ((∑ o, E o) - F)
    abel
  change ((1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) - F).PosSemidef
  rw [hEq]
  exact hAll.add hRest

/-- The weighted accepted histogram is exactly the trace pairing against
the native effect before any real or imaginary parts are discarded. -/
theorem nativeAcceptedWeightedEffect_trace {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (nativeAcceptedWeightedEffect P next output start rounds history weight * ρ).trace =
      ∑ o, (weight o : ℂ) * nativeAcceptedOutput P next output start rounds history ρ o := by
  unfold nativeAcceptedWeightedEffect
  simp only [Matrix.sum_mul,Matrix.smul_mul,Matrix.trace_sum,Matrix.trace_smul,smul_eq_mul]
  rfl

private theorem cvqcPrivate3_blockDiagonal_pos {A Θ : Type*} [Fintype A] [Fintype Θ] [DecidableEq Θ]
    (E : Θ → Matrix A A ℂ) (hE : ∀ θ, (E θ).PosSemidef) : (Matrix.blockDiagonal E).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_,?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.blockDiagonal_conjTranspose]
    exact congrArg Matrix.blockDiagonal (funext fun θ => (hE θ).isHermitian.eq)
  · intro u
    have h (p : A × Θ) : (Matrix.blockDiagonal E *ᵥ u) p = (E p.2 *ᵥ fun a => u (a,p.2)) p.1 := by
      rcases p with ⟨a,θ⟩
      simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Matrix.blockDiagonal_apply]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_eq_single θ]
      · simp
      · intro s _ hs
        simp [Ne.symm hs]
      · simp
    simp only [dotProduct,h,Pi.star_apply,Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    apply Finset.sum_nonneg
    intro θ _
    exact (hE θ).dotProduct_mulVec_nonneg (fun a => u (a,θ))

/-- The literal private verifier tape may stay in a classical register.
The combined effect uses the original adaptive continuation in each
sector, without averaging or conditioning the quantum input first. -/
theorem nativeAcceptedWeightedEffect_privateTape_isEffect {Θ O : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype O] [DecidableEq O] (P : Prover) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (weight : O → ℝ)
    (hWeight : ∀ o, 0 ≤ weight o ∧ weight o ≤ 1) :
    IndependentEnsembleHybrid.IsEffect (Matrix.blockDiagonal (fun θ =>
      nativeAcceptedWeightedEffect P (next θ) (output θ) start rounds (history θ) weight)) := by
  let _ : DecidableEq (Qubits P.n) := Classical.decEq _
  let _ : DecidableEq (Qubits P.n × Θ) := Classical.decEq _
  let E (θ : Θ) := nativeAcceptedWeightedEffect P (next θ) (output θ) start rounds (history θ) weight
  have h (θ : Θ) : IndependentEnsembleHybrid.IsEffect (E θ) :=
    nativeAcceptedWeightedEffect_isEffect P (next θ) (output θ) start rounds (history θ) weight hWeight
  refine ⟨cvqcPrivate3_blockDiagonal_pos E (fun θ => (h θ).1),?_⟩
  change ((1 : Matrix (Qubits P.n × Θ) (Qubits P.n × Θ) ℂ) - Matrix.blockDiagonal E).PosSemidef
  have hOne : Matrix.blockDiagonal (fun _ : Θ => (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)) =
      (1 : Matrix (Qubits P.n × Θ) (Qubits P.n × Θ) ℂ) := by
    ext ⟨i,θ⟩ ⟨j,η⟩
    by_cases hθη : θ = η <;> simp [Matrix.blockDiagonal_apply,Matrix.one_apply,hθη]
  rw [← hOne,← Matrix.blockDiagonal_sub]
  exact cvqcPrivate3_blockDiagonal_pos _ (fun θ => (h θ).2)

/-- The exact histogram average pairs the original classical tape
blocks with the correct verifier-dependent continuation. -/
theorem nativeAcceptedWeightedEffect_privateTape_trace {Θ O : Type*} [Fintype Θ] [DecidableEq Θ]
    [Fintype O] [DecidableEq O] (P : Prover) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (weight : O → ℝ)
    (ρ : Θ → Matrix (Qubits P.n) (Qubits P.n) ℂ) :
    (Matrix.blockDiagonal (fun θ => nativeAcceptedWeightedEffect P (next θ) (output θ) start rounds (history θ) weight) *
      Matrix.blockDiagonal ρ).trace = ∑ θ, ∑ o, (weight o : ℂ) *
        nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o := by
  rw [← Matrix.blockDiagonal_mul,Matrix.trace_blockDiagonal]
  simp only [nativeAcceptedWeightedEffect_trace]

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPWeightedEffectCongruence


set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 320000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity

/-- The actual accepted weighted output test factors through any
classical quotient that preserves all future messages and terminal
output symbols. The effect equality holds before any input is chosen. -/
theorem nativeAcceptedWeightedEffect_eq_of_suffix {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next₀ next₁ : Transcript → Str) (out₀ out₁ : Transcript → Option O)
    (start rounds : ℕ) (left right : Transcript) (weight : O → ℝ)
    (hNext : ∀ tail : Transcript, tail.length < rounds → next₀ (left ++ tail) = next₁ (right ++ tail))
    (hOut : ∀ tail : Transcript, tail.length = rounds → out₀ (left ++ tail) = out₁ (right ++ tail)) :
    nativeAcceptedWeightedEffect P next₀ out₀ start rounds left weight =
      nativeAcceptedWeightedEffect P next₁ out₁ start rounds right weight := by
  unfold nativeAcceptedWeightedEffect
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  apply adaptiveEffect_congr_prefix P _ _ _ _ _ _ _ _ hNext
  intro tail hLen
  rw [hOut tail hLen]

/-- A rejected source prefix has zero accepted effect when every
completion of its remaining chronological rounds rejects. -/
theorem nativeAcceptedWeightedEffect_zero_of_suffix {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (out : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ)
    (hOut : ∀ tail : Transcript, tail.length = rounds → out (history ++ tail) = none) :
    nativeAcceptedWeightedEffect P next out start rounds history weight = 0 := by
  unfold nativeAcceptedWeightedEffect
  apply Finset.sum_eq_zero
  intro o _
  have hReject (tail : Transcript) (hLen : tail.length = rounds) :
      decide (out (history ++ tail) = some o) = false := by rw [hOut tail hLen]; rfl
  rw [adaptiveEffect_zero_of_terminal_rejection _ _ _ _ _ _ hReject,smul_zero]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAcceptingSuffixCongruence


set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Classical

/-- Commands only need to agree on prefixes with a possible accepted
completion. Every other branch contributes zero to the accepted effect. -/
theorem adaptiveEffect_congr_accepting_suffix (P : Prover) (A B : Transcript → Str)
    (okA okB : Transcript → Bool) (i k : ℕ) (left right : Transcript)
    (hSend : ∀ tail : Transcript, tail.length < k →
      (∃ extra : Transcript, (tail++extra).length = k ∧ okA (left++tail++extra) = true) →
      A (left++tail) = B (right++tail))
    (hAccept : ∀ tail : Transcript, tail.length = k → okA (left++tail) = okB (right++tail)) :
    adaptiveEffect P A okA i k left = adaptiveEffect P B okB i k right := by
  induction k generalizing i left right with
  | zero =>
    have h : okA left = okB right := by simpa only [List.append_nil] using hAccept [] rfl
    simp only [adaptiveEffect,h]
  | succ k ih =>
    by_cases hLive : ∃ tail : Transcript, tail.length = k+1 ∧ okA (left++tail) = true
    · have hWord : A left = B right := by
        simpa only [List.append_nil,List.nil_append] using hSend [] (Nat.zero_lt_succ k) (by simpa only [List.append_nil,List.nil_append] using hLive)
      have hRest (raw : Str) : adaptiveEffect P A okA (i+1) k (left ++ [(A left,raw)]) =
          adaptiveEffect P B okB (i+1) k (right ++ [(B right,raw)]) := by
        rw [← hWord]
        apply ih
        · intro tail hLen hWitness
          obtain ⟨extra,hLength,hPass⟩ := hWitness
          let pre := [(A left,raw)] ++ tail
          have hPre : pre.length < k+1 := by simp only [pre,List.length_append,List.length_singleton]; omega
          have hTotal : (pre++extra).length = k+1 := by
            simp only [pre,List.append_assoc,List.length_append,List.length_singleton]
            simp only [List.length_append] at hLength
            omega
          have hGood : okA (left++pre++extra) = true := by simpa only [pre,List.append_assoc] using hPass
          simpa only [pre,List.append_assoc] using hSend pre hPre ⟨extra,hTotal,hGood⟩
        · intro tail h
          simpa only [List.append_assoc] using
            hAccept ([(A left,raw)] ++ tail) (by simp only [List.length_append,List.length_singleton]; omega)
      rw [adaptiveEffect,adaptiveEffect]
      cases hStep : P.steps[i]? with
      | none => exact hRest []
      | some s =>
        apply Finset.sum_congr rfl
        intro a _
        rw [hRest (List.ofFn a),hWord]
    · have hReject (tail : Transcript) (hLen : tail.length = k+1) : okA (left++tail) = false :=
        Bool.eq_false_of_not_eq_true (fun h => hLive ⟨tail,hLen,h⟩)
      have hReject' (tail : Transcript) (hLen : tail.length = k+1) : okB (right++tail) = false :=
        (hAccept tail hLen).symm.trans (hReject tail hLen)
      rw [adaptiveEffect_zero_of_terminal_rejection P A okA i (k+1) left hReject,
        adaptiveEffect_zero_of_terminal_rejection P B okB i (k+1) right hReject']

/-- Two suffixes have the same weighted accepted-output effect if their
terminal symbols coincide and their messages coincide on all prefixes
that can lead to an accepted terminal symbol. -/
theorem nativeAcceptedWeightedEffect_congr_accepting_suffix {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (A B : Transcript → Str) (outA outB : Transcript → Option O)
    (i k : ℕ) (left right : Transcript) (weight : O → ℝ)
    (hSend : ∀ tail : Transcript, tail.length < k →
      (∃ extra : Transcript, (tail++extra).length = k ∧ (outA (left++tail++extra)).isSome = true) →
      A (left++tail) = B (right++tail))
    (hAccept : ∀ tail : Transcript, tail.length = k → outA (left++tail) = outB (right++tail)) :
    nativeAcceptedWeightedEffect P A outA i k left weight = nativeAcceptedWeightedEffect P B outB i k right weight := by
  unfold nativeAcceptedWeightedEffect
  apply Finset.sum_congr rfl
  intro o _
  congr 1
  apply adaptiveEffect_congr_accepting_suffix P A B _ _ i k left right
  · intro tail hLen hLive
    obtain ⟨extra,hExtra,hOut⟩ := hLive
    exact hSend tail hLen ⟨extra,hExtra,by rw [of_decide_eq_true hOut]; rfl⟩
  · intro tail hLen
    simp only [hAccept tail hLen]

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPFiniteReadout


set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity RealCompilerLayout
open scoped Classical

noncomputable section

/-- The finite terminal alphabet embeds in strings in physical read order. -/
def nativeOutputBits (n : ℕ) : Qubits n ↪ Str where
  toFun := List.ofFn
  inj' := List.ofFn_injective

private theorem cvqcPrivate6_nativeOutputBits_getD (s : Str) (n : ℕ) (h : s.length = n) :
    nativeOutputBits n (fun j => s.getD j.val false) = s := by
  change List.ofFn (fun i : Fin n => s.getD i.val false) = s
  apply List.ext_getElem
  · exact List.length_ofFn.trans h.symm
  · intro j hj hk
    rw [List.getElem_ofFn,List.getD_eq_getElem _ _ hk]

/-- Read the native output as a fixed length word. The option retains
the actual rejection flag. -/
def nativeOutputWord (n : ℕ) (z : Option Str) : Option (Qubits n) :=
  z.bind fun s => if s.length = n then some (fun i => s.getD i.val false) else none

theorem nativeOutputWord_some (n : ℕ) (z : Option Str) (w : Qubits n) :
    nativeOutputWord n z = some w ↔ z = some (nativeOutputBits n w) := by
  cases z with
  | none => simp [nativeOutputWord]
  | some s =>
    by_cases h : s.length = n
    · simp only [nativeOutputWord,Option.bind_some,if_pos h,Option.some.injEq]
      have hEncode := cvqcPrivate6_nativeOutputBits_getD s n h
      exact ⟨fun hw => hEncode.symm.trans (congrArg (nativeOutputBits n) hw),
        fun hw => (nativeOutputBits n).injective (hEncode.trans hw)⟩
    · simp only [nativeOutputWord,Option.bind_some,if_neg h,reduceCtorEq,Option.some.injEq,false_iff]
      intro he
      exact h (by rw [he]; exact List.length_ofFn)

/-- Taking the original accepted output as a finite word preserves each
physical effect, also on signed or entangled prefix operators. -/
theorem verifierAcceptedSuffix_nativeOutput (V : ClassicalVerifier) (P : Prover) (x tape : Str)
    (start rounds n : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (w : Qubits n) :
    verifierAcceptedSuffix V P x tape start rounds history ρ (nativeOutputBits n w) =
      nativeAcceptedOutput P (fun tr => (V.next (V.view x tape tr)).take (V.msgBound x))
        (fun tr => nativeOutputWord n (V.output (V.view x tape tr))) start rounds history ρ w := by
  let output (tr : Transcript) := V.output (V.view x tape tr)
  have hPred : (fun tr => decide (output tr = some (nativeOutputBits n w))) =
      fun tr => decide (nativeOutputWord n (output tr) = some w) := by
    funext tr
    simp only [nativeOutputWord_some]
  unfold verifierAcceptedSuffix nativeAcceptedOutput
  change (_ * ρ).trace = (_ * ρ).trace
  change (adaptiveEffect P _ (fun tr => decide (output tr = some (nativeOutputBits n w))) start rounds history * ρ).trace =
    (adaptiveEffect P _ (fun tr => decide (nativeOutputWord n (output tr) = some w)) start rounds history * ρ).trace
  rw [hPred]

/-- A physical suffix with a fixed-width readout has no other accepted
symbols. The identity holds before taking the real part of any signed
prefix matrix. -/
theorem verifierAcceptedSuffix_nativeOutput_finite (V : ClassicalVerifier) (P : Prover) (x tape : Str)
    (start rounds n : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hWidth : ∀ tail : Transcript, tail.length = rounds → ∀ s,
      V.output (V.view x tape (history++tail)) = some s → s.length = n) (s : Str) :
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let output := fun tr => nativeOutputWord n (V.output (V.view x tape tr))
    (verifierAcceptedSuffix V P x tape start rounds history ρ s).re =
      finiteNativeOutput (nativeOutputBits n) (fun o => (nativeAcceptedOutput P next output start rounds history ρ o).re) s := by
  intro next output
  by_cases h : s.length = n
  · obtain ⟨w, rfl⟩ : ∃ w : Qubits n, nativeOutputBits n w = s :=
      ⟨fun i => s.getD i.val false,cvqcPrivate6_nativeOutputBits_getD s n h⟩
    rw [finiteNativeOutput_encode,verifierAcceptedSuffix_nativeOutput]
  · have hZero : adaptiveEffect P next (fun tr => decide (V.output (V.view x tape tr) = some s)) start rounds history = 0 :=
      adaptiveEffect_zero_of_terminal_rejection _ _ _ _ _ _ (fun tail hTail => decide_eq_false (fun he => h (hWidth tail hTail s he)))
    change (adaptiveEffect P next (fun tr => decide (V.output (V.view x tape tr) = some s)) start rounds history * ρ).trace.re = _
    rw [hZero,Matrix.zero_mul,Matrix.trace_zero,Complex.zero_re]
    symm
    unfold finiteNativeOutput
    apply Finset.sum_eq_zero
    intro o _
    exact if_neg (fun he : nativeOutputBits n o = s =>
      h ((congrArg List.length he.symm).trans List.length_ofFn))

/-- Applying the distinguisher to a finite accepted histogram is a
finite weighted sum over exactly the native readout words. -/
theorem acceptedExpectation_nativeOutput (D : QDistinguisher) (n : ℕ) (mass : Qubits n → ℝ) :
    acceptedExpectation D (finiteNativeOutput (nativeOutputBits n) mass) =
      ∑ o, D.accept (some (nativeOutputBits n o))*mass o := by
  unfold acceptedExpectation
  rw [tsum_eq_sum (s := Finset.univ.map (nativeOutputBits n))]
  · rw [Finset.sum_map]
    exact Finset.sum_congr rfl (fun o _ => by rw [finiteNativeOutput_encode,mul_comm])
  · intro s hs
    have hZero : finiteNativeOutput (nativeOutputBits n) mass s = 0 := by
      unfold finiteNativeOutput
      apply Finset.sum_eq_zero
      intro o _
      exact if_neg (fun he => hs (Finset.mem_map.mpr ⟨o,Finset.mem_univ o,he⟩))
    rw [hZero,zero_mul]

/-- The actual accepted string test is precisely the weighted physical
effect on the literal prefix matrix. -/
theorem acceptedExpectation_verifierAcceptedSuffix (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover) (x tape : Str)
    (start rounds n : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ)
    (hWidth : ∀ tail : Transcript, tail.length = rounds → ∀ s,
      V.output (V.view x tape (history++tail)) = some s → s.length = n) :
    let next := fun tr => (V.next (V.view x tape tr)).take (V.msgBound x)
    let out := fun tr => nativeOutputWord n (V.output (V.view x tape tr))
    let weight := fun o => D.accept (some (nativeOutputBits n o))
    acceptedExpectation D (fun s => (verifierAcceptedSuffix V P x tape start rounds history ρ s).re) =
      (nativeAcceptedWeightedEffect P next out start rounds history weight * ρ).trace.re := by
  intro next out weight
  rw [show (fun s => (verifierAcceptedSuffix V P x tape start rounds history ρ s).re) =
      finiteNativeOutput (nativeOutputBits n) (fun o => (nativeAcceptedOutput P next out start rounds history ρ o).re) from
      funext (verifierAcceptedSuffix_nativeOutput_finite V P x tape start rounds n history ρ hWidth),
    acceptedExpectation_nativeOutput,nativeAcceptedWeightedEffect_trace,Complex.re_sum]
  exact Finset.sum_congr rfl (fun o _ => (Complex.re_ofReal_mul _ _).symm)

/-- The original fixed-prefix experiment gives the actual accepted
distinguisher expectation after averaging the exact physical suffix test
over literal private tapes and projected source paths. -/
theorem acceptedExpectation_outDist_after_fixedPrefix (D : QDistinguisher) (V : ClassicalVerifier) (P : Prover)
    (lam : ℕ) (C : TargetCircuit) (frontRounds n : ℕ) (hRounds : frontRounds ≤ V.rounds (commonInput lam C))
    (messages : Str → ℕ → Str)
    (hMessage : ∀ seed : Qubits (V.coinLen (commonInput lam C)), ∀ tr : Transcript, tr.length < frontRounds →
      let x := commonInput lam C
      (V.next (V.view x (List.ofFn seed) tr)).take (V.msgBound x) = messages (List.ofFn seed) tr.length)
    (hWidth : ∀ (seed : Qubits (V.coinLen (commonInput lam C))) (tr : Transcript),
      let x := commonInput lam C
      tr.length = V.rounds x → ∀ s, V.output (V.view x (List.ofFn seed) tr) = some s → s.length = n) :
    let x := commonInput lam C
    let count := V.rounds x-frontRounds
    let weight := fun o => D.accept (some (nativeOutputBits n o))
    acceptedExpectation D (fun s => outDist V P lam C (some s)) = ((2 : ℝ)^V.coinLen x)⁻¹ *
      ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 frontRounds,
        let tape := List.ofFn seed
        let msg := messages tape
        let tr := pathTranscript P msg 0 frontRounds a
        let ψ := pathState P msg 0 frontRounds a (zeroState P.n)
        let next := fun h => (V.next (V.view x tape h)).take (V.msgBound x)
        let out := fun h => nativeOutputWord n (V.output (V.view x tape h))
        (nativeAcceptedWeightedEffect P next out frontRounds count tr weight * (Matrix.vecMulVec ψ (star ψ))).trace.re := by
  intro x count weight
  let w := ((2 : ℝ)^V.coinLen x)⁻¹
  let phase (seed : Qubits (V.coinLen x)) (a : Path P 0 frontRounds) :=
    let tape := List.ofFn seed
    let msg := messages tape
    let tr := pathTranscript P msg 0 frontRounds a
    let ψ := pathState P msg 0 frontRounds a (zeroState P.n)
    verifierAcceptedSuffix V P x tape frontRounds count tr (Matrix.vecMulVec ψ (star ψ))
  have hTerminal (seed : Qubits (V.coinLen x)) (a : Path P 0 frontRounds) (tail : Transcript) (hTail : tail.length = count) :
      let tape := List.ofFn seed
      let tr := pathTranscript P (messages tape) 0 frontRounds a ++ tail
      ∀ s, V.output (V.view x tape tr) = some s → s.length = n := by
    intro tape tr
    apply hWidth seed tr
    change (pathTranscript P (messages tape) 0 frontRounds a ++ tail).length = V.rounds x
    rw [List.length_append,pathTranscript_length,hTail]
    exact Nat.add_sub_of_le hRounds
  have hOut (s : Str) : outDist V P lam C (some s) =
      w * ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 frontRounds, (phase seed a s).re := by
    have h := outDist_eq_nativeAcceptedSuffix V P lam C frontRounds hRounds messages hMessage s
    simpa only [phase,w,count,x,Pi.smul_apply,smul_eq_mul,Complex.re_ofReal_mul,Finset.sum_apply,Complex.re_sum] using h
  have hPhase (seed : Qubits (V.coinLen x)) (a : Path P 0 frontRounds) (s : Str) :
      (phase seed a s).re = finiteNativeOutput (nativeOutputBits n) (fun o => (phase seed a (nativeOutputBits n o)).re) s := by
    dsimp only [phase]
    rw [verifierAcceptedSuffix_nativeOutput_finite V P x (List.ofFn seed) frontRounds count n _ _ (hTerminal seed a)]
    simp only [verifierAcceptedSuffix_nativeOutput]
  have hFinite : (fun s => outDist V P lam C (some s)) = finiteNativeOutput (nativeOutputBits n)
      (fun o => outDist V P lam C (some (nativeOutputBits n o))) := by
    funext s
    by_cases hs : s.length = n
    · obtain ⟨o,rfl⟩ : ∃ o : Qubits n, nativeOutputBits n o = s :=
        ⟨fun i => s.getD i.val false,cvqcPrivate6_nativeOutputBits_getD s n hs⟩
      rw [finiteNativeOutput_encode]
    · have hFalse (o : Qubits n) : nativeOutputBits n o ≠ s := fun he =>
        hs ((congrArg List.length he.symm).trans List.length_ofFn)
      have hZero (law : Qubits n → ℝ) : finiteNativeOutput (nativeOutputBits n) law s = 0 := by
        unfold finiteNativeOutput
        exact Finset.sum_eq_zero (fun o _ => if_neg (hFalse o))
      rw [hOut,hZero]
      simp only [hPhase _ _ s,hZero,Finset.sum_const_zero,mul_zero]
  rw [hFinite,acceptedExpectation_nativeOutput]
  change (∑ o, weight o*outDist V P lam C (some (nativeOutputBits n o))) = _
  simp only [hOut]
  calc
    _ = w * ∑ o, ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 frontRounds,
        weight o * (phase seed a (nativeOutputBits n o)).re := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro o _
      rw [mul_left_comm (weight o) w]
      simp only [Finset.mul_sum]
    _ = w * ∑ seed : Qubits (V.coinLen x), ∑ a : Path P 0 frontRounds,
        acceptedExpectation D (fun s => (phase seed a s).re) := by
      rw [Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro seed _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [show (fun s => (phase seed a s).re) = _ from funext (hPhase seed a),acceptedExpectation_nativeOutput]
    _ = _ := by
      congr 1
      apply Finset.sum_congr rfl
      intro seed _
      apply Finset.sum_congr rfl
      intro a _
      exact acceptedExpectation_verifierAcceptedSuffix D V P x (List.ofFn seed) frontRounds count n _ _ (hTerminal seed a)

theorem compiledTarget_finiteNativeOutput (lam : ℕ) (C : TargetCircuit) :
    let compiled := compiledTargetCircuit lam C
    finiteNativeOutput (nativeOutputBits compiled.outW.length) compiled.outputDist = fun s => compiled.pushSome (some s) := by
  intro compiled
  rfl

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAcceptedWeightedEffectStep


set_option autoImplicit false
set_option maxRecDepth 7200
set_option maxHeartbeats 1900000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity IndependentEnsembleHybrid
open scoped Classical Matrix MatrixOrder ComplexOrder BigOperators

/-- Resolve the first raw instrument in a weighted accepted suffix.
Each outcome uses the original continuation at the appended raw row. -/
theorem nativeAcceptedWeightedEffect_succ {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) :
    let msg := next history
    nativeAcceptedWeightedEffect P next output start (rounds+1) history weight =
      match P.steps[start]? with
      | none => nativeAcceptedWeightedEffect P next output (start+1) rounds (history++[(msg,[])]) weight
      | some step => ∑ a : Qubits step.outW.length,
          let op := answerOperator step msg a
          opᴴ * nativeAcceptedWeightedEffect P next output (start+1) rounds
            (history++[(msg,List.ofFn a)]) weight * op := by
  intro msg
  cases h : P.steps[start]? with
  | none => simp only [nativeAcceptedWeightedEffect,adaptiveEffect,h,msg]
  | some step =>
    simp only [nativeAcceptedWeightedEffect,adaptiveEffect,h,msg,Finset.smul_sum,Matrix.mul_sum,Matrix.sum_mul,
      Matrix.mul_smul,Matrix.smul_mul]
    exact Finset.sum_comm

/-- A complete raw instrument with any bounded continuation at each
outcome is a positive contraction on the incoming physical state. -/
theorem answerOperator_weightedContinuation_isEffect {n : ℕ} (step : RoundStep n) (msg : Str)
    (E : Qubits step.outW.length → Matrix (Qubits n) (Qubits n) ℂ)
    (hE : ∀ a, (E a).PosSemidef ∧ (1-E a).PosSemidef) :
    let M a := answerOperator step msg a
    let Q := ∑ a, (M a)ᴴ * E a * M a
    Q.PosSemidef ∧ (1-Q).PosSemidef := by
  intro M Q
  refine ⟨Matrix.posSemidef_sum _ (fun a _ => (hE a).1.conjTranspose_mul_mul_same _),?_⟩
  have he : 1-Q = ∑ a, (M a)ᴴ * (1-E a) * M a := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Finset.sum_sub_distrib]
    exact congrArg (fun X => X-Q) (answerOperator_gram step msg).symm
  rw [he]
  exact Matrix.posSemidef_sum _ fun a _ => (hE a).2.conjTranspose_mul_mul_same _

/-- Use the native outcome type even when the selected round of the
original prover is absent and has only the empty reply. -/
theorem nativeAcceptedWeightedEffect_succ_response {O : Type*} [Fintype O] [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (weight : O → ℝ) :
    let s := P.steps[start]?
    let msg := next history
    nativeAcceptedWeightedEffect P next output start (rounds+1) history weight =
      ∑ a : Outcome s, let K := responseKraus s msg a
        Kᴴ * nativeAcceptedWeightedEffect P next output (start+1) rounds
          (history++[(msg,reply s a)]) weight * K := by
  intro s msg
  rw [nativeAcceptedWeightedEffect_succ]
  change (match s with
    | none => nativeAcceptedWeightedEffect P next output (start+1) rounds (history++[(msg,[])]) weight
    | some t => ∑ a : Qubits t.outW.length,
        (answerOperator t msg a)ᴴ * nativeAcceptedWeightedEffect P next output (start+1) rounds
          (history++[(msg,List.ofFn a)]) weight * answerOperator t msg a) = _
  revert s
  intro s
  cases s with
  | none =>
    let M := nativeAcceptedWeightedEffect P next output (start+1) rounds (history++[(msg,[])]) weight
    change M = ∑ _ : Unit, (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)ᴴ * M * 1
    simp only [Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Finset.sum_const,Finset.card_univ,
      Fintype.card_unit,one_nsmul]
  | some t => rfl

/-- All raw replies of the common Bell round, with one physical effect
after each reply, have total pullback bounded by the identity. -/
theorem responseKraus_weightedContinuation_isEffect {n : ℕ} (s : Option (RoundStep n)) (msg : Str)
    (E : Outcome s → Matrix (Qubits n) (Qubits n) ℂ) (hE : ∀ a, IndependentEnsembleHybrid.IsEffect (E a)) :
    IndependentEnsembleHybrid.IsEffect (∑ a : Outcome s, let K := responseKraus s msg a; Kᴴ * E a * K) := by
  let _ : DecidableEq (Qubits n) := Classical.decEq _
  let M := responseKraus s msg
  let Q := ∑ a, (M a)ᴴ * E a * M a
  change Q.PosSemidef ∧ (1-Q).PosSemidef
  refine ⟨Matrix.posSemidef_sum _ (fun a _ => (hE a).1.conjTranspose_mul_mul_same _),?_⟩
  have hGram : (∑ a, (M a)ᴴ * M a) = (1 : Matrix (Qubits n) (Qubits n) ℂ) := by
    unfold M
    rw [responseKraus_gram]
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply,h]
  have he : 1-Q = ∑ a, (M a)ᴴ * (1-E a) * M a := by
    simp only [Matrix.mul_sub,Matrix.sub_mul,Matrix.mul_one,Finset.sum_sub_distrib]
    exact congrArg (fun X => X-Q) hGram.symm
  rw [he]
  exact Matrix.posSemidef_sum _ fun a _ => (hE a).2.conjTranspose_mul_mul_same _

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptiveResourceCut


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 6800

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical

/-- The exact original transcript at a resource cut contains every
response, including empty rounds and replies longer than the view. -/
def adaptiveResourceHistory (P : Prover) (next : Transcript → Str) (start count : ℕ) (raw : Path P start count)
    (history : Transcript) : Transcript :=
  history ++ (adaptiveRecords P next start count raw history).map Prod.snd

theorem adaptiveResourceHistory_length (P : Prover) (next : Transcript → Str) (start count : ℕ)
    (raw : Path P start count) (history : Transcript) :
    (adaptiveResourceHistory P next start count raw history).length = history.length + count := by
  simp only [adaptiveResourceHistory,List.length_append,List.length_map,adaptiveRecords_length]

private theorem cvqcPrivate8_adaptiveEffect_with_native_response (P : Prover) (next : Transcript → Str)
    (accept : Transcript → Bool) (start count : ℕ) (history : Transcript) :
    let s := P.steps[start]?
    let msg := next history
    adaptiveEffect P next accept start (count+1) history = ∑ a : Outcome s,
      (responseKraus s msg a)ᴴ * adaptiveEffect P next accept (start+1) count (history++[(msg,reply s a)]) *
        responseKraus s msg a := by
  dsimp only
  rw [adaptiveEffect]
  cases P.steps[start]? with
  | none =>
    change adaptiveEffect P next accept (start+1) count (history++[(next history,[])]) =
      ∑ _ : Unit, (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ)ᴴ *
        adaptiveEffect P next accept (start+1) count (history++[(next history,[])]) * 1
    simp only [Fintype.sum_unique,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one]
  | some s => rfl

/-- Exact operator splicing at an arbitrary original adaptive round.
It applies to the actual prover without any honest-layout premise. -/
theorem adaptiveEffect_resourceCut (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start count remaining : ℕ) (history : Transcript) :
    adaptiveEffect P next accept start (count+remaining) history =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        Kᴴ * adaptiveEffect P next accept (start+count) remaining t * K := by
  induction count generalizing start history with
  | zero =>
    have hCard : Fintype.card (Path P start 0) = 1 :=
      (Fintype.card_congr (show Path P start 0 ≃ Unit from Equiv.refl Unit)).trans Fintype.card_unit
    simp only [Nat.zero_add,Nat.add_zero,adaptivePathKraus,adaptiveResourceHistory,adaptiveRecords,
      List.map_nil,List.append_nil,Matrix.conjTranspose_one,Matrix.one_mul,Matrix.mul_one,Finset.sum_const,
      Finset.card_univ,hCard,one_nsmul]
  | succ count ih =>
    rw [Nat.succ_add,cvqcPrivate8_adaptiveEffect_with_native_response]
    change _ = ∑ a : Outcome P.steps[start]? × Path P (start+1) count, _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro a _
    let s := P.steps[start]?
    let K := responseKraus s (next history) a
    let tr := history ++ [(next history,reply s a)]
    rw [ih (start+1) tr,Matrix.mul_sum,Matrix.sum_mul]
    apply Finset.sum_congr rfl
    intro tail _
    simp only [adaptiveResourceHistory,adaptiveRecords,List.map_cons,List.append_assoc,List.singleton_append,
      adaptivePathKraus,Matrix.conjTranspose_mul,Matrix.mul_assoc,tr,s,
      show start+1+count = start+(count+1) by omega]

/-- A rejected adaptive cut has no accepted continuation if the final
verdict is determined to reject on every extension of that transcript. -/
theorem adaptiveEffect_zero_of_no_extension (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start rounds : ℕ) (history : Transcript) (h : ∀ tr, history <+: tr → accept tr = false) :
    adaptiveEffect P next accept start rounds history = 0 := by
  induction rounds generalizing start history with
  | zero => rw [adaptiveEffect,h history (List.prefix_refl _)]; rfl
  | succ k ih =>
    rw [cvqcPrivate8_adaptiveEffect_with_native_response]
    have hTail (a : Outcome P.steps[start]?) :
        adaptiveEffect P next accept (start+1) k (history++[(next history,reply P.steps[start]? a)]) = 0 :=
      ih (start+1) _ (fun tr ht => h tr ((show history <+: history++[(next history,reply P.steps[start]? a)] from ⟨_,rfl⟩).trans ht))
    simp only [hTail,Matrix.mul_zero,Matrix.zero_mul,Finset.sum_const_zero]

/-- The original accepted output acts on every original resource
branch separately. A failed resource branch vanishes before the
target effect, and the density is never renormalized. -/
theorem nativeAcceptedOutput_resourceCut {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (admit : Transcript → Bool)
    (start count remaining : ℕ) (history : Transcript)
    (hReject : ∀ a : Path P start count,
      let t := adaptiveResourceHistory P next start count a history
      admit t = false → ∀ τ, t <+: τ → output τ = none)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    nativeAcceptedOutput P next output start (count+remaining) history ρ o =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if admit t then nativeAcceptedOutput P next output (start+count) remaining t (K * ρ * Kᴴ) o else 0 := by
  let accept (tr : Transcript) := decide (output tr = some o)
  change (adaptiveEffect P next accept start (count+remaining) history * ρ).trace = _
  rw [adaptiveEffect_resourceCut,Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  let t := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  let E := adaptiveEffect P next accept (start+count) remaining t
  change ((Kᴴ * E * K) * ρ).trace =
    if admit t then (E * (K * ρ * Kᴴ)).trace else 0
  have hTrace : ((Kᴴ * E * K) * ρ).trace = (E * (K * ρ * Kᴴ)).trace := by
    calc
      _ = (Kᴴ * (E * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
      _ = ((E * (K * ρ)) * Kᴴ).trace := Matrix.trace_mul_comm _ _
      _ = _ := by simp only [Matrix.mul_assoc]
  cases h : admit t with
  | false =>
    have hE : E = 0 := adaptiveEffect_zero_of_no_extension P next accept (start+count) remaining t
      (fun tr ht => by simp only [accept,hReject a h tr ht,reduceCtorEq,decide_false])
    rw [hTrace,hE]
    simp
  | true => simpa only [h,if_true] using hTrace

/-- The accepted original raw resource branches obey the incoming
operator budget collectively, even when the prover replies adaptively. -/
theorem adaptiveResourceCut_jointKraus (P : Prover) (next : Transcript → Str) (admit : Transcript → Bool)
    (start count : ℕ) (history : Transcript) :
    (∑ a : Path P start count,
      let K := adaptivePathKraus P next start count a history
      if admit (adaptiveResourceHistory P next start count a history) then Kᴴ * K else 0) ≤ 1 := by
  rw [← adaptivePathKraus_gram P next start count history]
  apply Finset.sum_le_sum
  intro a _
  split
  · exact le_rfl
  · exact Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_conjTranspose_mul_self _)

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAcceptedGuardedPaths


set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 8200

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

/-- The complete raw reply path determines its original output effect
on every input matrix. Each admitted path contributes its full trace. -/
theorem nativeAcceptedOutput_pathTrace {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start count : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    nativeAcceptedOutput P next output start count history ρ o =
      ∑ a : Path P start count,
        let t := adaptiveResourceHistory P next start count a history
        let K := adaptivePathKraus P next start count a history
        if output t = some o then (K * ρ * Kᴴ).trace else 0 := by
  let accept (tr : Transcript) := decide (output tr = some o)
  have hCut := adaptiveEffect_resourceCut P next accept start count 0 history
  rw [Nat.add_zero] at hCut
  change (adaptiveEffect P next accept start count history * ρ).trace = _
  rw [hCut,Matrix.sum_mul,Matrix.trace_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  let t := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  change ((Kᴴ * adaptiveEffect P next accept (start+count) 0 t * K) * ρ).trace =
    if output t = some o then (K * ρ * Kᴴ).trace else 0
  by_cases h : output t = some o
  · simp only [adaptiveEffect,accept,h,decide_true,if_true]
    let _ : DecidableEq (Qubits P.n) := Classical.decEq _
    change ((Kᴴ * 1 * K) * ρ).trace = (K * ρ * Kᴴ).trace
    rw [Matrix.mul_one,Matrix.mul_assoc (Kᴴ) K ρ,Matrix.trace_mul_comm]
  · simp only [adaptiveEffect,accept,h,decide_false,Bool.false_eq_true,if_false,Matrix.mul_zero,
      Matrix.zero_mul,Matrix.trace_zero]

/-- The original fixed raw path has the same Kraus operator if the two
callbacks agree on that path's own chronological prefixes. -/
theorem adaptivePathKraus_eq_of_prefixCommand (P : Prover) (left right : Transcript → Str)
    (start count : ℕ) (a : Path P start count) (history : Transcript) :
    let full := adaptiveResourceHistory P left start count a history
    (∀ j < count, left (full.take (history.length+j)) = right (full.take (history.length+j))) →
    adaptivePathKraus P left start count a history = adaptivePathKraus P right start count a history := by
  intro full hCommand
  ext i j
  let ψ : QState P.n := Pi.single j 1
  have hPath := adaptivePath_eq_of_prefixCommand P left right start count a history ψ hCommand
  have hVec := ((adaptivePathKraus_apply P left start count a history ψ).trans (congrArg Prod.snd hPath)).trans
    (adaptivePathKraus_apply P right start count a history ψ).symm
  exact congrFun (by simpa only [ψ,Matrix.mulVec_single_one] using hVec :
    (adaptivePathKraus P left start count a history).col j =
    (adaptivePathKraus P right start count a history).col j) i

/-- A clock-indexed callback induces the same Kraus map from any two
prefixes at that clock, including on a completely unused raw suffix. -/
theorem adaptivePathKraus_eq_of_clock (P : Prover) (send : ℕ → Str)
    (start count : ℕ) (a : Path P start count) (left right : Transcript) (hLen : left.length = right.length) :
    adaptivePathKraus P (send ∘ List.length) start count a left =
      adaptivePathKraus P (send ∘ List.length) start count a right := by
  induction count generalizing start left right with
  | zero => rfl
  | succ k ih =>
    obtain ⟨raw,tail⟩ := a
    let msg := send left.length
    let row := (msg,reply P.steps[start]? raw)
    have hMessage : send right.length = msg := congrArg send hLen.symm
    have hLater : (left++[row]).length = (right++[row]).length := by simp only [List.length_append,hLen]
    simp only [adaptivePathKraus,Function.comp_apply,hMessage]
    exact congrArg (fun K => K * responseKraus P.steps[start]? msg raw)
      (ih (start+1) tail (left++[row]) (right++[row]) hLater)

/-- Refine an actual output by its unique admitted guard row and use
the selected physically equivalent callback on those raw paths. The
matrix trace identity also applies to signed and cross densities. -/
theorem nativeAcceptedOutput_guardedPaths {O D : Type*} [DecidableEq O] [Fintype D]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start count : ℕ) (history : Transcript) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O)
    (selected : D → Transcript → Str) (guard : Path P start count → D → Prop)
    (hUnique : ∀ a, output (adaptiveResourceHistory P next start count a history) = some o → ∃! d, guard a d)
    (hAccept : ∀ a d, guard a d → output (adaptiveResourceHistory P next start count a history) = some o)
    (hCommand : ∀ a d, guard a d → let full := adaptiveResourceHistory P next start count a history
      ∀ j < count, next (full.take (history.length+j)) = selected d (full.take (history.length+j))) :
    nativeAcceptedOutput P next output start count history ρ o =
      ∑ d : D, ∑ a : Path P start count,
        let K := adaptivePathKraus P (selected d) start count a history
        if guard a d then (K * ρ * Kᴴ).trace else 0 := by
  rw [nativeAcceptedOutput_pathTrace,Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  let t := adaptiveResourceHistory P next start count a history
  let K := adaptivePathKraus P next start count a history
  let F (d : D) := adaptivePathKraus P (selected d) start count a history
  change (if output t = some o then (K * ρ * Kᴴ).trace else 0) =
    ∑ d : D, if guard a d then (F d * ρ * (F d)ᴴ).trace else 0
  by_cases h : output t = some o
  · obtain ⟨d,hd,hOnly⟩ := hUnique a h
    rw [if_pos h,Finset.sum_eq_single d,if_pos hd]
    · exact congrArg (fun R => (R * ρ * Rᴴ).trace)
        (adaptivePathKraus_eq_of_prefixCommand P next (selected d) start count a history (hCommand a d hd))
    · intro e _ he
      exact if_neg (fun heGuard => he (hOnly e heGuard))
    · exact fun hdMem => (hdMem (Finset.mem_univ d)).elim
  · rw [if_neg h]
    exact (Finset.sum_eq_zero fun d _ => if_neg (fun hd => h (hAccept a d hd))).symm

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeProverConjugatedEffect


set_option autoImplicit false
set_option maxHeartbeats 4400000
set_option maxRecDepth 11200

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity NativeFixedTranscript HNTest
open scoped Matrix Classical

noncomputable section

/-- The conjugated native round reads and writes the same classical
wires, implementing the conjugate of every original gate in order. -/
@[reducible] def RoundStep.conjugated {n : ℕ} (s : RoundStep n) : RoundStep n :=
  {s with circ := conjugateNativeCircuit s.circ}

/-- The original prover with every quantum gate conjugated in the
computational basis. Its messages, raw replies and clock stay fixed. -/
@[reducible] def Prover.conjugated (P : Prover) : Prover :=
  ⟨P.n,P.steps.map RoundStep.conjugated⟩

theorem Prover.conjugated_valid (P : Prover) (hP : P.Valid) : P.conjugated.Valid := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  exact ⟨(hP a ha).1,(hP a ha).2.1,conjugateNativeCircuit_valid a.circ⟩

/-- At each exact raw reply the conjugated prover applies the entrywise
conjugate of the original rectangular response. -/
theorem RoundStep.conjugated_answerOperator {n : ℕ} (s : RoundStep n) (msg : Str)
    (raw : Qubits s.outW.length) :
    answerOperator s.conjugated msg raw = (answerOperator s msg raw).map star := by
  have hKet (ψ : QState n) : answerOperator s.conjugated msg raw *ᵥ (fun y => star (ψ y)) =
      fun y => star ((answerOperator s msg raw *ᵥ ψ) y) := by
    rw [answerOperator_apply,answerOperator_apply]
    change project s.outW raw (runLayered (conjugateNativeCircuit s.circ)
      (fun y => star (loadX s.inW (padEnc msg) ψ y))) =
        fun y => star (project s.outW raw (runLayered s.circ (loadX s.inW (padEnc msg) ψ)) y)
    rw [conjugateNativeCircuit_run]
    funext y
    unfold project
    split <;> simp only [star_zero]
  ext x y
  have h := hKet (Pi.single y 1)
  have hBasis : (fun z => star ((Pi.single y 1 : QState n) z)) = Pi.single y 1 := by
    funext z
    by_cases h : z = y <;> simp [h]
  rw [hBasis,Matrix.mulVec_single_one,Matrix.mulVec_single_one] at h
  exact congrFun h x

theorem nativeMatrix_mapStar_sum {A B I : Type*} [Fintype I] (F : I → Matrix A B ℂ) :
    (∑ i, F i).map star = ∑ i, (F i).map star := by
  ext x y
  simp only [Matrix.map_apply,Matrix.sum_apply]
  exact map_sum (starRingEnd ℂ) (fun i => F i x y) Finset.univ

theorem nativeMatrix_mapStar_mul {A B C : Type*} [Fintype B]
    (F : Matrix A B ℂ) (G : Matrix B C ℂ) : (F*G).map star = F.map star * G.map star :=
  Matrix.map_mul (f := starRingEnd ℂ)

theorem nativeMatrix_mapStar_adjoint {A B : Type*} (M : Matrix A B ℂ) :
    Mᴴ.map star = (M.map star)ᴴ := rfl

/-- Every actual accepted native continuation has the conjugate
effect for the conjugated strategy, with the same literal classical
verifier callbacks, complete raw replies, and accepted output event. -/
theorem adaptiveEffect_conjugated (P : Prover) (next : Transcript → Str) (accept : Transcript → Bool)
    (start count : ℕ) (history : Transcript) :
    adaptiveEffect P.conjugated next accept start count history =
      (adaptiveEffect P next accept start count history).map star := by
  induction count generalizing start history with
  | zero =>
    ext a b
    unfold adaptiveEffect
    split
    · let _ : DecidableEq (Qubits P.n) := Classical.decEq _
      change (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ) a b =
        (1 : Matrix (Qubits P.n) (Qubits P.n) ℂ).map star a b
      by_cases h : a = b <;> simp [Matrix.map_apply,Matrix.one_apply,h]
    · simp only [Matrix.map_apply,Matrix.zero_apply,star_zero]
  | succ count ih =>
    have hStep : P.conjugated.steps[start]? = (P.steps[start]?).map RoundStep.conjugated := List.getElem?_map
    rw [adaptiveEffect,adaptiveEffect,hStep]
    cases h : P.steps[start]? with
    | none =>
      exact ih _ _
    | some s =>
      change (∑ a : Qubits s.outW.length, (answerOperator s.conjugated (next history) a)ᴴ *
        adaptiveEffect P.conjugated next accept (start+1) count (history++[(next history,List.ofFn a)]) *
        answerOperator s.conjugated (next history) a) = _
      rw [nativeMatrix_mapStar_sum]
      apply Finset.sum_congr rfl
      intro a _
      simp only [RoundStep.conjugated_answerOperator,ih,nativeMatrix_mapStar_mul,nativeMatrix_mapStar_adjoint]

/-- The entrywise conjugation of an original quantum effect and source
density preserves the real payoff, including signed cross terms. -/
theorem nativeMatrix_mapStar_payoff {A : Type*} [Fintype A] (E ρ : Matrix A A ℂ) :
    (E.map star * ρ.map star).trace.re = (E*ρ).trace.re := by
  rw [← nativeMatrix_mapStar_mul]
  have h (X : Matrix A A ℂ) : (X.map star).trace = star X.trace := by
    change ∑ i, (starRingEnd ℂ) (X i i) = (starRingEnd ℂ) (∑ i, X i i)
    rw [map_sum]
  rw [h]
  rfl

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPTensorAcceptance


set_option autoImplicit false
set_option maxRecDepth 4800
set_option maxHeartbeats 1050000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

/-- Fuse the copy product and ciphertext residual in their common input
coordinates before running the actual adaptive verifier suffix. -/
def nativeTensorDensity {A B C : Type*} [Fintype A] [Fintype B]
    (fuse : Matrix C (A × B) ℂ) (copy : Matrix A A ℂ) (cipher : Matrix B B ℂ) : Matrix C C ℂ :=
  fuse * (copy ⊗ₖ cipher) * fuseᴴ

/-- The fusion of the copy and ciphertext densities is bilinear. -/
def nativeTensorDensityBilinear {A B C : Type*} [Fintype A] [Fintype B]
    (fuse : Matrix C (A × B) ℂ) : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ →ₗ[ℂ] Matrix C C ℂ :=
  let transform : Matrix (A × B) (A × B) ℂ →ₗ[ℂ] Matrix C C ℂ := {
    toFun ρ := fuse * ρ * fuseᴴ
    map_add' ρ τ := by simp only [Matrix.mul_add, Matrix.add_mul]
    map_smul' c ρ := by simp only [Matrix.mul_smul, Matrix.smul_mul, RingHom.id_apply]
  }
  ((LinearMap.llcomp ℂ (Matrix B B ℂ) (Matrix (A × B) (A × B) ℂ) (Matrix C C ℂ)) transform).comp
    Matrix.kroneckerBilinear

theorem nativeTensorDensityBilinear_apply {A B C : Type*} [Fintype A] [Fintype B]
    (fuse : Matrix C (A × B) ℂ) (copy : Matrix A A ℂ) (cipher : Matrix B B ℂ) :
    nativeTensorDensityBilinear fuse copy cipher = nativeTensorDensity fuse copy cipher := rfl

/-- The exact physical accepted output, viewed as a bilinear map on the
product of copy densities and the retained ciphertext density. -/
def nativeAcceptedOnTensor {O A B : Type*} [DecidableEq O] [Fintype A] [Fintype B]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (fuse : Matrix (Qubits P.n) (A × B) ℂ) :
    Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ →ₗ[ℂ] (O → ℂ) :=
  ((LinearMap.llcomp ℂ (Matrix B B ℂ) (Matrix (Qubits P.n) (Qubits P.n) ℂ) (O → ℂ))
    (nativeAcceptedOutput P next output start rounds history)).comp (nativeTensorDensityBilinear fuse)

theorem nativeAcceptedOnTensor_apply {O A B : Type*} [DecidableEq O] [Fintype A] [Fintype B]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (fuse : Matrix (Qubits P.n) (A × B) ℂ)
    (copy : Matrix A A ℂ) (cipher : Matrix B B ℂ) :
    nativeAcceptedOnTensor P next output start rounds history fuse copy cipher =
      nativeAcceptedOutput P next output start rounds history (nativeTensorDensity fuse copy cipher) := rfl

theorem copywiseOuterProduct_self_positive {I : Type*} [Fintype I] {R : I → Type*} [∀ i, Fintype (R i)]
    (u : ∀ i, EuclideanSpace ℂ (R i)) : (copywiseOuterProduct u u).PosSemidef := by
  let v (x : ∀ i, R i) : ℂ := ∏ i, (u i).ofLp (x i)
  convert Matrix.posSemidef_vecMulVec_self_star v using 1
  ext x y
  simp only [copywiseOuterProduct, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, v, star_prod, Finset.prod_mul_distrib]

private theorem cvqcPrivate11_nativeTensorDensity_pos {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (fuse : Matrix C (A × B) ℂ) (copy : Matrix A A ℂ) (cipher : Matrix B B ℂ)
    (hCopy : copy.PosSemidef) (hCipher : cipher.PosSemidef) : (nativeTensorDensity fuse copy cipher).PosSemidef :=
  (hCopy.kronecker hCipher).mul_mul_conjTranspose_same fuse

/-- The physical adaptive QPIP suffix satisfies the Section 13 signed
cross-term estimate after the measured good, preparation and authentication
classes have their corresponding native trace budgets. The accepted
partition used for polarization is the literal suffix histogram. -/
theorem nativeAcceptedOnTensor_cross_le {O I A B : Type*}
    [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {R : I → Type*} [∀ i, Fintype (R i)]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (kind : Transcript → Fin 3)
    (start rounds : ℕ) (history : Transcript) (fuse : Matrix (Qubits P.n) ((∀ i, R i) × B) ℂ)
    (S U : Finset I) (d J M distance : ℕ) (h : ℝ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ i, ‖a i‖ ≤ 1) (hb : ∀ i, ‖b i‖ ≤ 1)
    (hAgree : ∀ i, i ∉ S ∪ U → a i = b i) (F X : Matrix A A ℂ) (hX : X.PosSemidef) (K L : Matrix B A ℂ)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hChecked : ∀ u : ∀ i, EuclideanSpace ℂ (R i), (∀ i, ‖u i‖ ≤ 1) →
      (∀ i, i ∉ S ∪ U → u i = a i) → ∀ N : Matrix B A ℂ,
      let ρ := nativeTensorDensity fuse (copywiseOuterProduct u u) (N * (Fᴴ * X * F) * Nᴴ)
      let Q (j : Fin 3) (o : O) := (nativeAcceptedOutput P next (fun tr => if kind tr = j then output tr else none)
        start rounds history ρ o).re
      ∃ q : ℝ, (∀ o, Q 0 o = q * target o) ∧
        (∑ o, Q 1 o ≤ (2 * J * Real.exp (-h / 16)) * refMass (Fᴴ * F) N) ∧
        (∑ o, Q 2 o ≤ (M * (2 / 3 : ℝ)^distance) * refMass (Fᴴ * F) N)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (nativeAcceptedOnTensor P next output start rounds history fuse (copywiseOuterProduct a b)
        (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  apply factorizableNative_cross_bound S U d J M distance h hS hU a b ha hb hAgree F X K L target hTarget hNorm
  intro u hu hOuter N
  let ρ := nativeTensorDensity fuse (copywiseOuterProduct u u) (N * (Fᴴ * X * F) * Nᴴ)
  have hρ : ρ.PosSemidef := cvqcPrivate11_nativeTensorDensity_pos _ _ _ (copywiseOuterProduct_self_positive u)
    ((hX.conjTranspose_mul_mul_same F).mul_mul_conjTranspose_same N)
  let Q (j : Fin 3) := nativeAcceptedOutput P next (fun tr => if kind tr = j then output tr else none) start rounds history ρ
  obtain ⟨q, hGood, hPrep, hAuth⟩ := hChecked u hu hOuter N
  have hNonneg (j : Fin 3) (o : O) : 0 ≤ (Q j o).re :=
    nativeAcceptedOutput_nonneg P next _ start rounds history ρ hρ o
  refine ⟨q, (fun o => (Q 0 o).re), (fun o => (Q 1 o).re), (fun o => (Q 2 o).re), ?_, hGood,
    hNonneg 1, hNonneg 2, hPrep, hAuth⟩
  rw [nativeAcceptedOnTensor_apply]
  change nativeAcceptedOutput P next output start rounds history ρ = _
  rw [nativeAcceptedOutput_partition P next output kind]
  funext o
  have hReal (j : Fin 3) : Q j o = ((Q j o).re : ℂ) :=
    nativeAcceptedOutput_positive_real P next _ start rounds history ρ hρ o
  change (∑ j, Q j o) = _
  rw [Fin.sum_univ_three, hReal 0, hReal 1, hReal 2, ← Complex.ofReal_add, ← Complex.ofReal_add]

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPRecordedPadMass


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

private abbrev cvqcPrivate12_Plain (n : ℕ) := Fin n → ZMod 2

private def cvqcPrivate12_recordedCiphertextVector {n : ℕ} {E R B : Type*} [Fintype R]
    (u : E × cvqcPrivate12_Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (cvqcPrivate12_Plain n × R) ℂ) (x z : cvqcPrivate12_Plain n) (e : E) : B → ℂ :=
  (K * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))) *ᵥ (fun p : cvqcPrivate12_Plain n × R => u (e,p.1) * aux p.2)

/-- The post-preparation input retains the actual amplitudes of the private
copy records until tracing them, and the subsequent attack may act jointly
on all encrypted outputs and auxiliary memory. -/
def recordedCiphertextInput {n : ℕ} {E R B : Type*} [Fintype E] [Fintype R]
    (u : E × cvqcPrivate12_Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (cvqcPrivate12_Plain n × R) ℂ) (x z : cvqcPrivate12_Plain n) : Matrix B B ℂ :=
  ∑ e, let v := cvqcPrivate12_recordedCiphertextVector u aux K x z e
       Matrix.vecMulVec v (star v)

theorem recordedCiphertextInput_positive {n : ℕ} {E R B : Type*} [Fintype E] [Fintype R] [Fintype B]
    (u : E × cvqcPrivate12_Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (cvqcPrivate12_Plain n × R) ℂ) (x z : cvqcPrivate12_Plain n) :
    (recordedCiphertextInput u aux K x z).PosSemidef := by
  unfold recordedCiphertextInput
  apply Matrix.posSemidef_sum
  intro e _
  exact Matrix.posSemidef_vecMulVec_self_star _

private theorem cvqcPrivate12_trace_dyad_re {B : Type*} [Fintype B] (v : B → ℂ) :
    (Matrix.vecMulVec v (star v)).trace.re = bornWeight v := by
  simp only [Matrix.trace,Matrix.diag_apply,Matrix.vecMulVec_apply,Pi.star_apply,
    Complex.star_def,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.ofReal_re,bornWeight]

/-- Averaging the surviving Pauli keys gives the exact live reference mass
for a joint state with private copy records. Arbitrary dependence of the
plaintext ket on earlier preparation secrets stays in its Born weight. -/
theorem recordedCiphertextInput_pad_average {n : ℕ} {E R B : Type*} [Fintype E] [Fintype R] [Fintype B]
    (u : E × cvqcPrivate12_Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (cvqcPrivate12_Plain n × R) ℂ) :
    let W := cvqcPrivate12_Plain n
    let Ω := ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)
    (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W, (recordedCiphertextInput u aux K x z).trace.re =
      refMass Ω K * bornWeight u := by
  intro W Ω
  let f (x z : W) (e : E) : ℝ := bornWeight (cvqcPrivate12_recordedCiphertextVector u aux K x z e)
  have hTrace (x z : W) : (recordedCiphertextInput u aux K x z).trace.re = ∑ e, f x z e := by
    simp only [recordedCiphertextInput, Matrix.trace_sum, Complex.re_sum, cvqcPrivate12_trace_dyad_re, f]
  have hSum : (∑ x, ∑ z, ∑ e, f x z e) = ∑ e, ∑ x, ∑ z, f x z e := by
    calc
      _ = ∑ x, ∑ e, ∑ z, f x z e := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = _ := Finset.sum_comm
  have hBorn : bornWeight u = ∑ e : E, bornWeight (fun p : W => u (e,p)) :=
    Fintype.sum_prod_type (fun p => ‖u p‖ ^ 2)
  rw [show (∑ x : W, ∑ z : W, (recordedCiphertextInput u aux K x z).trace.re) = ∑ e, ∑ x, ∑ z, f x z e by
    simp only [hTrace, hSum], hBorn, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simpa only [f, cvqcPrivate12_recordedCiphertextVector, bornWeight] using
    factorizableInputMass_pad_average (fun p => u (e,p)) aux K

/-- The actual accepted adaptive suffix, including policies that depend on
the secret surviving Pauli keys, uses at most the post-preparation live
mass after the same private key average. -/
theorem nativeAccepted_recordedCiphertext_pad_total_le {n : ℕ} {O E R B : Type*}
    [Fintype O] [DecidableEq O] [Fintype E] [Fintype R] [Fintype B] [DecidableEq B]
    (P : Prover) (next : cvqcPrivate12_Plain n → cvqcPrivate12_Plain n → Transcript → Str)
    (output : cvqcPrivate12_Plain n → cvqcPrivate12_Plain n → Transcript → Option O) (start rounds : ℕ)
    (history : cvqcPrivate12_Plain n → cvqcPrivate12_Plain n → Transcript) (place : Matrix (Qubits P.n) B ℂ) (hPlace : placeᴴ * place = 1)
    (u : E × cvqcPrivate12_Plain n → ℂ) (aux : R → ℂ) (K : Matrix B (cvqcPrivate12_Plain n × R) ℂ) :
    let W := cvqcPrivate12_Plain n
    let Ω := ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)
    let ρ (x z : W) := place * recordedCiphertextInput u aux K x z * placeᴴ
    (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W, ∑ o,
      (nativeAcceptedOutput P (next x z) (output x z) start rounds (history x z) (ρ x z) o).re ≤
      refMass Ω K * bornWeight u := by
  dsimp only
  rw [← recordedCiphertextInput_pad_average u aux K]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Finset.sum_le_sum
  intro x _
  apply Finset.sum_le_sum
  intro z _
  let σ := recordedCiphertextInput u aux K x z
  have hσ : σ.PosSemidef := recordedCiphertextInput_positive u aux K x z
  have hρ : (place * σ * placeᴴ).PosSemidef := hσ.mul_mul_conjTranspose_same place
  have hTrace : (place * σ * placeᴴ).trace.re = σ.trace.re := by
    rw [Matrix.trace_mul_cycle, hPlace, Matrix.one_mul]
  exact (nativeAcceptedOutput_total_le P _ _ start rounds (history x z) _ hρ).trans_eq hTrace

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPSecretAverage


set_option autoImplicit false
set_option maxRecDepth 5200
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

/-- Physical terminal policies, private histories and wire placement can
depend on the secret tape. Only the ciphertext density is shared across
these sectors. -/
def nativeAcceptedOnTensorAverage {Θ O A B : Type*} [Fintype Θ] [DecidableEq O] [Fintype A] [Fintype B]
    (P : Prover) (weight : Θ → ℝ) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (fuse : Θ → Matrix (Qubits P.n) (A × B) ℂ) :
    (Θ → Matrix A A ℂ) →ₗ[ℂ] Matrix B B ℂ →ₗ[ℂ] (O → ℂ) where
  toFun copy := ∑ θ, (weight θ : ℂ) • nativeAcceptedOnTensor P (next θ) (output θ) start rounds (history θ) (fuse θ) (copy θ)
  map_add' copy other := by
    simp only [Pi.add_apply, map_add, smul_add, Finset.sum_add_distrib]
  map_smul' z copy := by
    simp only [Pi.smul_apply, map_smul, RingHom.id_apply, Finset.smul_sum]
    refine Finset.sum_congr rfl fun θ _ => ?_
    rw [smul_smul, smul_smul, mul_comm]

theorem nativeAcceptedOnTensorAverage_apply {Θ O A B : Type*} [Fintype Θ] [DecidableEq O] [Fintype A] [Fintype B]
    (P : Prover) (weight : Θ → ℝ) (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O)
    (start rounds : ℕ) (history : Θ → Transcript) (fuse : Θ → Matrix (Qubits P.n) (A × B) ℂ)
    (copy : Θ → Matrix A A ℂ) (cipher : Matrix B B ℂ) :
    nativeAcceptedOnTensorAverage P weight next output start rounds history fuse copy cipher =
      ∑ θ, (weight θ : ℂ) • nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ)
        (nativeTensorDensity (fuse θ) (copy θ) cipher) := by
  simp only [nativeAcceptedOnTensorAverage, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.sum_apply, LinearMap.smul_apply,
    nativeAcceptedOnTensor_apply]

/-- Section 13's polarization applies to the actual secret-dependent QPIP
continuation. The preparation and authentication budgets need to hold
after the original secret average, and the local preparation states can
vary with those same secrets. -/
theorem nativeAcceptedOnTensorAverage_cross_le {Θ O I A B : Type*}
    [Fintype Θ] [Fintype O] [DecidableEq O] [Fintype I] [DecidableEq I] [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    {R : I → Type*} [∀ i, Fintype (R i)]
    (P : Prover) (weight : Θ → ℝ) (hWeight : ∀ θ, 0 ≤ weight θ)
    (next : Θ → Transcript → Str) (output : Θ → Transcript → Option O) (kind : Θ → Transcript → Fin 3)
    (start rounds : ℕ) (history : Θ → Transcript) (fuse : Θ → Matrix (Qubits P.n) ((∀ i, R i) × B) ℂ)
    (S U : Finset I) (d J M distance : ℕ) (h : ℝ) (hS : S.card ≤ d) (hU : U.card ≤ d)
    (a b : Θ → ∀ i, EuclideanSpace ℂ (R i)) (ha : ∀ θ i, ‖a θ i‖ ≤ 1) (hb : ∀ θ i, ‖b θ i‖ ≤ 1)
    (hAgree : ∀ θ i, i ∉ S ∪ U → a θ i = b θ i) (F X : Matrix A A ℂ) (hX : X.PosSemidef) (K L : Matrix B A ℂ)
    (target : O → ℝ) (hTarget : ∀ o, 0 ≤ target o) (hNorm : ∑ o, target o = 1)
    (hChecked : ∀ u : Θ → ∀ i, EuclideanSpace ℂ (R i), (∀ θ i, ‖u θ i‖ ≤ 1) →
      (∀ θ i, i ∉ S ∪ U → u θ i = a θ i) → ∀ N : Matrix B A ℂ,
      let ρ θ := nativeTensorDensity (fuse θ) (copywiseOuterProduct (u θ) (u θ)) (N * (Fᴴ * X * F) * Nᴴ)
      let Q (j : Fin 3) (o : O) := ∑ θ, weight θ * (nativeAcceptedOutput P (next θ)
        (fun tr => if kind θ tr = j then output θ tr else none) start rounds (history θ) (ρ θ) o).re
      ∃ q : ℝ, (∀ o, Q 0 o = q * target o) ∧
        (∑ o, Q 1 o ≤ (2 * J * Real.exp (-h / 16)) * refMass (Fᴴ * F) N) ∧
        (∑ o, Q 2 o ≤ (M * (2 / 3 : ℝ)^distance) * refMass (Fᴴ * F) N)) :
    acceptedL1 (centerAccepted (fun o => (target o : ℂ))
      (nativeAcceptedOnTensorAverage P weight next output start rounds history fuse
        (fun θ => copywiseOuterProduct (a θ) (b θ)) (K * (Fᴴ * X * F) * Lᴴ))) ≤
      4 * 16 ^ d * nativeFactorizableError J M distance h * Real.sqrt (refMass (Fᴴ * F) K * refMass (Fᴴ * F) L) := by
  apply acceptedPreparationCross_varyingSecrets_le S U d hS hU a b ha hb hAgree F X K L _ _
    (nativeFactorizableError J M distance h) (nativeFactorizableError_nonneg J M distance h)
  intro u hu hOuter N
  let cipher := N * (Fᴴ * X * F) * Nᴴ
  let ρ (θ : Θ) := nativeTensorDensity (fuse θ) (copywiseOuterProduct (u θ) (u θ)) cipher
  have hCipher : cipher.PosSemidef := (hX.conjTranspose_mul_mul_same F).mul_mul_conjTranspose_same N
  have hρ (θ : Θ) : (ρ θ).PosSemidef := ((copywiseOuterProduct_self_positive (u θ)).kronecker hCipher).mul_mul_conjTranspose_same (fuse θ)
  let raw (θ : Θ) (j : Fin 3) := nativeAcceptedOutput P (next θ)
    (fun tr => if kind θ tr = j then output θ tr else none) start rounds (history θ) (ρ θ)
  let Q (j : Fin 3) (o : O) : ℝ := ∑ θ, weight θ * (raw θ j o).re
  obtain ⟨q, hGood, hPrep, hAuth⟩ := hChecked u hu hOuter N
  have hNonneg (j : Fin 3) (o : O) : 0 ≤ Q j o := by
    apply Finset.sum_nonneg
    intro θ _
    exact mul_nonneg (hWeight θ) (nativeAcceptedOutput_nonneg P _ _ start rounds (history θ) (ρ θ) (hρ θ) o)
  have hOne (θ : Θ) (o : O) :
      nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o =
        (((raw θ 0 o).re + (raw θ 1 o).re + (raw θ 2 o).re : ℝ) : ℂ) := by
    have hSum := congrFun (nativeAcceptedOutput_partition P (next θ) (output θ) (kind θ) start rounds (history θ) (ρ θ)) o
    change _ = (∑ j, raw θ j) o at hSum
    rw [hSum, Finset.sum_apply, Fin.sum_univ_three]
    have hReal (j : Fin 3) : raw θ j o = ((raw θ j o).re : ℂ) :=
      nativeAcceptedOutput_positive_real P _ _ start rounds (history θ) (ρ θ) (hρ θ) o
    rw [hReal 0, hReal 1, hReal 2, ← Complex.ofReal_add, ← Complex.ofReal_add]
    simp only [Complex.ofReal_re]
  have hOut : nativeAcceptedOnTensorAverage P weight next output start rounds history fuse
      (fun θ => copywiseOuterProduct (u θ) (u θ)) cipher = fun o => ((Q 0 o + Q 1 o + Q 2 o : ℝ) : ℂ) := by
    rw [nativeAcceptedOnTensorAverage_apply]
    funext o
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    change (∑ θ, (weight θ : ℂ) *
      nativeAcceptedOutput P (next θ) (output θ) start rounds (history θ) (ρ θ) o) = _
    simp only [hOne, ← Complex.ofReal_mul, ← Complex.ofReal_sum, mul_add, Finset.sum_add_distrib, Q]
  change acceptedL1 (centerAccepted (fun o => (target o : ℂ))
    (nativeAcceptedOnTensorAverage P weight next output start rounds history fuse (fun θ => copywiseOuterProduct (u θ) (u θ)) cipher)) ≤ _
  rw [hOut]
  exact factorizableNative_positive_bound J M distance h _ q target (Q 0) (Q 1) (Q 2) hTarget hNorm hGood
    (hNonneg 1) (hNonneg 2) hPrep hAuth

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPPreparationTail


set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix MatrixOrder ComplexOrder Classical Kronecker

noncomputable section

/-- Put the separate output/private-record coordinates of each copy into
live ciphertext and private-record registers. -/
def factoredRecordedVector {I E W : Type*} [Fintype I] {A : I → Type*}
    (coords : E × W ≃ (∀ i, A i)) (u : ∀ i, EuclideanSpace ℂ (A i)) : E × W → ℂ :=
  fun p => ∏ i, (u i).ofLp (coords p i)

theorem bornWeight_factoredRecordedVector {I E W : Type*} [Fintype I] [DecidableEq I] [Fintype E] [Fintype W]
    {A : I → Type*} [∀ i, Fintype (A i)]
    (coords : E × W ≃ (∀ i, A i)) (u : ∀ i, EuclideanSpace ℂ (A i)) :
    bornWeight (factoredRecordedVector coords u) = ∏ i, ‖u i‖ ^ 2 := by
  unfold bornWeight factoredRecordedVector
  rw [coords.sum_comp (fun x => ‖∏ i, (u i).ofLp (x i)‖ ^ 2)]
  exact tensorPreparation_normSq u

private theorem cvqcPrivate14_bornWeight_factoredRecordedVector_trapGate_le {I E W : Type*}
    [Fintype I] [DecidableEq I] [Fintype E] [Fintype W] {A : I → Type*} [∀ i, Fintype (A i)]
    (coords : E × W ≃ (∀ i, A i)) (u : ∀ i, EuclideanSpace ℂ (A i)) (hU : ∀ i, ‖u i‖ ≤ 1)
    (tested : Finset I) (passes : I → Bool → Bool) (colors : I → Bool)
    (hZero : ∀ i ∈ tested, passes i (colors i) = false → u i = 0) :
    bornWeight (factoredRecordedVector coords u) ≤ if ∀ i ∈ tested, passes i (colors i) = true then 1 else 0 := by
  rw [bornWeight_factoredRecordedVector]
  split_ifs with h
  · exact Finset.prod_le_one (fun i _ => sq_nonneg ‖u i‖)
      (fun i _ => by nlinarith [norm_nonneg (u i), hU i])
  · push Not at h
    obtain ⟨i,hi,hBad⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hZero i hi (Bool.eq_false_of_not_eq_true hBad)])]

/-- The literal adaptive continuation cannot increase the contribution of a
high-preparation-fault bank. The bound averages the same real subset and
independent trap colors as the private verifier, and is measured against
the original ciphertext reference. -/
theorem nativeAccepted_preparationBank_le {I E R B O : Type*} {n : ℕ} [Fintype I] [DecidableEq I] [Fintype E]
    [Fintype R] [Fintype B] [DecidableEq B] [Fintype O] [DecidableEq O]
    {A : I → Type*} [∀ i,Fintype (A i)]
    (bank support : Finset I) (size : ℕ) (hBank : bank.card = 2 * size) (hSupport : support ⊆ bank)
    (passes : I → Bool → Bool) (hDetect : ∀ i ∈ support, ∃ d, passes i d = false)
    (P : Prover) (start rounds : ℕ)
    (next : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript → Str)
    (output : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript → Option O)
    (history : Finset I → (I → Bool) → (Fin n → ZMod 2) → (Fin n → ZMod 2) → Transcript)
    (place : Matrix (Qubits P.n) B ℂ) (hPlace : placeᴴ * place = 1)
    (coords : (E × (Fin n → ZMod 2)) ≃ (∀ i, A i))
    (u : Finset I → (I → Bool) → ∀ i, EuclideanSpace ℂ (A i))
    (hU : ∀ real colors i, ‖u real colors i‖ ≤ 1)
    (hZero : ∀ real colors i, i ∈ bank \ real → passes i (colors i) = false → u real colors i = 0)
    (aux : R → ℂ) (K : Matrix B ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    let Ω := ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux)
    let ρ (real : Finset I) (colors : I → Bool) (x z : W) :=
      place * recordedCiphertextInput (factoredRecordedVector coords (u real colors)) aux K x z * placeᴴ
    let mass (real : Finset I) (colors : I → Bool) := (1 / (Fintype.card W : ℝ)^2) * ∑ x : W, ∑ z : W, ∑ o,
      (nativeAcceptedOutput P (next real colors x z) (output real colors x z) start rounds
        (history real colors x z) (ρ real colors x z) o).re
    (∑ real ∈ bank.powersetCard size, (((2 : ℝ)^Fintype.card I)⁻¹ * ∑ colors : I → Bool, mass real colors)) /
      (bank.powersetCard size).card ≤ refMass Ω K * (3 / 4 : ℝ)^support.card := by
  intro W Ω ρ mass
  have hΩ : Ω.PosSemidef := by
    apply Matrix.PosSemidef.kronecker
    · have h : (0 : ℝ) ≤ 1 / (Fintype.card W : ℝ) := by positivity
      have hc : (1 / (Fintype.card W : ℂ)) = ((1 / (Fintype.card W : ℝ) : ℝ) : ℂ) := by push_cast; rfl
      rw [hc]
      exact Matrix.PosSemidef.smul Matrix.PosSemidef.one (Complex.nonneg_iff.mpr ⟨h,rfl⟩)
    · exact Matrix.posSemidef_vecMulVec_self_star _
  have hRef : 0 ≤ refMass Ω K := (Complex.nonneg_iff.mp (hΩ.mul_mul_conjTranspose_same K).trace_nonneg).1
  have hOne (real : Finset I) (colors : I → Bool) :
      mass real colors ≤ refMass Ω K * if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0 := by
    apply (nativeAccepted_recordedCiphertext_pad_total_le P (next real colors) (output real colors) start rounds
      (history real colors) place hPlace (factoredRecordedVector coords (u real colors)) aux K).trans
    exact mul_le_mul_of_nonneg_left (cvqcPrivate14_bornWeight_factoredRecordedVector_trapGate_le
      coords (u real colors) (hU real colors) (bank \ real) passes colors (hZero real colors)) hRef
  have hColors (real : Finset I) :
      ((2 : ℝ)^Fintype.card I)⁻¹ * (∑ colors : I → Bool, mass real colors) ≤
        refMass Ω K * trapColorsAllPass (bank \ real) passes := by
    unfold trapColorsAllPass
    calc
      _ ≤ ((2 : ℝ)^Fintype.card I)⁻¹ * ∑ colors : I → Bool,
          refMass Ω K * (if ∀ i ∈ bank \ real, passes i (colors i) = true then 1 else 0) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun colors _ => hOne real colors) (by positivity)
      _ = _ := by rw [← Finset.mul_sum, mul_left_comm]
  calc
    _ ≤ (∑ real ∈ bank.powersetCard size, refMass Ω K * trapColorsAllPass (bank \ real) passes) /
        (bank.powersetCard size).card := by
      exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun real _ => hColors real) (by positivity)
    _ = refMass Ω K * ((∑ real ∈ bank.powersetCard size, trapColorsAllPass (bank \ real) passes) /
        (bank.powersetCard size).card) := by rw [← Finset.mul_sum, mul_div_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (cutAndChoose_trapColors_accept_le bank support size hBank hSupport passes hDetect) hRef

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeAdaptivePrefixShift


set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

/-- A fixed actual transcript prefix can be removed from the message
policy while keeping each original prover clock and reported row, and
its complete matrix product on arbitrary entangled inputs. -/
theorem adaptiveRecordsKraus_prefixShift (P : Prover) (original retained : Transcript → Str)
    (initial : Transcript) (countLimit : ℕ)
    (hNext : ∀ tail : Transcript, tail.length < countLimit → original (initial++tail) = retained tail)
    (start count : ℕ) (path : Path P start count) (past : Transcript) (hTime : past.length + count ≤ countLimit) :
    adaptiveRecords P original start count path (initial++past) = adaptiveRecords P retained start count path past ∧
      adaptivePathKraus P original start count path (initial++past) = adaptivePathKraus P retained start count path past := by
  induction count generalizing start past with
  | zero => exact ⟨rfl,rfl⟩
  | succ count ih =>
    obtain ⟨a,tail⟩ := path
    let msg := retained past
    let row := (msg,reply P.steps[start]? a)
    have hLen : past.length < countLimit := by omega
    have hMsg : original (initial++past) = msg := hNext past hLen
    have hTime' : (past++[row]).length + count ≤ countLimit := by
      simp only [List.length_append,List.length_singleton]
      omega
    obtain ⟨hr,hK⟩ := ih (start+1) tail (past++[row]) hTime'
    constructor
    · simp only [adaptiveRecords,hMsg,msg,row,hr,List.append_assoc]
    · simp only [adaptivePathKraus,hMsg,msg,row,hK,List.append_assoc]

/-- The same native path, regarded as a retained suffix, appends
exactly its original observed records after the fixed source history. -/
theorem adaptiveResourceHistoryKraus_prefixShift (P : Prover) (original retained : Transcript → Str)
    (initial : Transcript) (count : ℕ)
    (hNext : ∀ tail : Transcript, tail.length < count → original (initial++tail) = retained tail)
    (start : ℕ) (path : Path P start count) :
    adaptiveResourceHistory P original start count path initial = initial++adaptiveResourceHistory P retained start count path [] ∧
      adaptivePathKraus P original start count path initial = adaptivePathKraus P retained start count path [] := by
  have h := adaptiveRecordsKraus_prefixShift P original retained initial count hNext start count path [] (by simp)
  simp only [List.append_nil] at h
  exact ⟨congrArg (fun records => initial++records.map Prod.snd) h.1,h.2⟩

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeQPIPTensorFusion


set_option autoImplicit false
set_option maxRecDepth 4700
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical Kronecker

noncomputable section

/-- Computational coordinates of a ciphertext operator, with the input
column carried in its own register. -/
def ciphertextCoefficients {A B : Type*} (K : Matrix B A ℂ) : (B × A) → ℂ :=
  fun x => K x.1 x.2

/-- Match the input column of the ciphertext operator with the prepared
ciphertext coordinate. The preparation record is carried untouched. -/
def ciphertextFusion (A B E : Type*) : Matrix (B × E) ((A × E) × (B × A)) ℂ :=
  Matrix.of fun out x => if x.2 = (out.1, x.1.1) ∧ x.1.2 = out.2 then 1 else 0

/-- The reshaped matrix acts on exactly the live ciphertext register.
This represents a local operation even for entangled preparation records. -/
theorem ciphertextFusion_mulVec {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    (K : Matrix B A ℂ) (u : (A × E) → ℂ) :
    ciphertextFusion A B E *ᵥ (fun x => u x.1 * ciphertextCoefficients K x.2) =
      (K ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ u := by
  funext out
  simp only [Matrix.mulVec, dotProduct, ciphertextFusion, Matrix.of_apply, ciphertextCoefficients]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  rintro ⟨a, e⟩ _
  rcases out with ⟨b, f⟩
  by_cases he : e = f
  · subst e
    simp [mul_comm]
  · have hd : f ≠ e := Ne.symm he
    simp [hd, he]

private theorem cvqcPrivate16_tensorDyad {A B : Type*} (u v : A → ℂ) (x y : B → ℂ) :
    (Matrix.vecMulVec u (star v) ⊗ₖ Matrix.vecMulVec x (star y)) =
      Matrix.vecMulVec (fun z => u z.1 * x z.2) (star (fun z => v z.1 * y z.2)) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_mul]
  ring

/-- The tensor representation used for the physical suffix is exactly the
coherent ciphertext attack on both sides of a prepared cross term. -/
theorem ciphertextFusion_cross {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    (K L : Matrix B A ℂ) (u v : (A × E) → ℂ) :
    nativeTensorDensity (ciphertextFusion A B E) (Matrix.vecMulVec u (star v))
      (Matrix.vecMulVec (ciphertextCoefficients K) (star (ciphertextCoefficients L))) =
      Matrix.vecMulVec ((K ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ u) (star ((L ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v)) := by
  rw [nativeTensorDensity, cvqcPrivate16_tensorDyad, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec,
    ciphertextFusion_mulVec, ciphertextFusion_mulVec]

/-- The reference mass of the ciphertext attack is the squared norm of
its coefficient vector on the same normalized reference support. -/
theorem ciphertextCoefficients_reference_bornWeight {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (F : Matrix A A ℂ) (K : Matrix B A ℂ) :
    bornWeight (ciphertextCoefficients (K * Fᴴ)) = refMass (Fᴴ * F) K := by
  let G := K * Fᴴ
  have hTrace : bornWeight (ciphertextCoefficients G) = (G * Gᴴ).trace.re := by
    simp only [bornWeight, Fintype.sum_prod_type, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Complex.re_sum, ciphertextCoefficients]
    apply Finset.sum_congr rfl
    intro b _
    apply Finset.sum_congr rfl
    intro a _
    rw [Complex.star_def, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  rw [hTrace, refMass]
  simp only [G, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
/-- The auxiliary ket stays fixed on every ciphertext input coordinate. -/
def ciphertextAuxAttach (A : Type*) [DecidableEq A] {R : Type*} (aux : R → ℂ) : Matrix (A × R) A ℂ :=
  Matrix.of fun x a => if x.1 = a then aux x.2 else 0

theorem ciphertextAuxAttach_gram {A R : Type*} [Fintype A] [DecidableEq A] (aux : R → ℂ) :
    ciphertextAuxAttach A aux * (ciphertextAuxAttach A aux)ᴴ =
      (1 : Matrix A A ℂ) ⊗ₖ Matrix.vecMulVec aux (star aux) := by
  ext ⟨a, x⟩ ⟨b, y⟩
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, ciphertextAuxAttach, Matrix.of_apply,
    Matrix.kronecker_apply, Matrix.one_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [Finset.sum_eq_single a]
  · by_cases h : a = b
    · subst b
      simp
    · have h' : b ≠ a := Ne.symm h
      simp [h, h']
  · intro i _ hi
    rw [if_neg (Ne.symm hi), zero_mul]
  · simp

/-- The vectorized ciphertext attack has the same mass as its Section 13
reference state. This normalization retains the physical auxiliary state
and the exact dimension of the maximally mixed encrypted input. -/
theorem ciphertextCoefficients_aux_reference {A B R : Type*} [Fintype A] [DecidableEq A] [Fintype B] [Fintype R]
    (K : Matrix B (A × R) ℂ) (aux : R → ℂ) :
    let η := (Fintype.card A : ℝ)⁻¹
    bornWeight (((Real.sqrt η : ℝ) : ℂ) • ciphertextCoefficients (K * ciphertextAuxAttach A aux)) =
      refMass ((((η : ℂ) • (1 : Matrix A A ℂ)) ⊗ₖ Matrix.vecMulVec aux (star aux))) K := by
  let η := (Fintype.card A : ℝ)⁻¹
  dsimp only
  have hη : 0 ≤ η := by unfold η; positivity
  change bornWeight (((Real.sqrt η : ℝ) : ℂ) • ciphertextCoefficients (K * ciphertextAuxAttach A aux)) = _
  rw [bornWeight_scaleSqrt η hη, Matrix.smul_kronecker, refMass_realScale]
  congr 1
  rw [← ciphertextAuxAttach_gram]
  let G := K * ciphertextAuxAttach A aux
  let F : Matrix A A ℂ := 1
  have h := ciphertextCoefficients_reference_bornWeight F G
  simp only [F, Matrix.conjTranspose_one, Matrix.mul_one] at h
  rw [h, refMass, refMass]
  simp only [G, Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.one_mul]

private theorem cvqcPrivate16_scaledCiphertextFusion_mulVec {A B E : Type*} [Fintype A] [Fintype B] [Fintype E] [DecidableEq E]
    (η : ℝ) (hη : 0 < η) (K : Matrix B A ℂ) (u : (A × E) → ℂ) :
    let w : ℂ := Real.sqrt η
    (w⁻¹ • ciphertextFusion A B E) *ᵥ (fun x => u x.1 * ((w • ciphertextCoefficients K) x.2)) =
      (K ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ u := by
  dsimp only
  let w : ℂ := Real.sqrt η
  have hW : w ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos hη).ne'
  have hScale : (fun x : (A × E) × (B × A) => u x.1 * ((w • ciphertextCoefficients K) x.2)) =
      w • (fun x : (A × E) × (B × A) => u x.1 * ciphertextCoefficients K x.2) := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  rw [hScale, Matrix.smul_mulVec, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hW,
    one_smul, ciphertextFusion_mulVec]

/-- The physical coefficient normalization costs no factor in the final
accepted comparison. The inverse weighting in the fixed fusion matrix
restores the exact amplitude after an arbitrary ciphertext attack. -/
theorem nativeAcceptedOnTensor_ciphertext_cross {O A B E R : Type*} [DecidableEq O]
    [Fintype A] [Nonempty A] [DecidableEq A] [Fintype B] [Fintype E] [DecidableEq E] [Fintype R]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript)
    (place : Matrix (Qubits P.n) (B × E) ℂ) (K L : Matrix B (A × R) ℂ) (aux : R → ℂ) (u v : (A × E) → ℂ) :
    let η := (Fintype.card A : ℝ)⁻¹
    let w : ℂ := Real.sqrt η
    let embed := ciphertextAuxAttach A aux
    let qK := w • ciphertextCoefficients (K * embed)
    let qL := w • ciphertextCoefficients (L * embed)
    let fuse := place * (w⁻¹ • ciphertextFusion A B E)
    let zK := place *ᵥ (((K * embed) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ u)
    let zL := place *ᵥ (((L * embed) ⊗ₖ (1 : Matrix E E ℂ)) *ᵥ v)
    nativeAcceptedOnTensor P next output start rounds history fuse
      (Matrix.vecMulVec u (star v)) (Matrix.vecMulVec qK (star qL)) =
      nativeAcceptedOutput P next output start rounds history (Matrix.vecMulVec zK (star zL)) := by
  dsimp only
  let η := (Fintype.card A : ℝ)⁻¹
  have hη : 0 < η := by unfold η; positivity
  rw [nativeAcceptedOnTensor_apply, nativeTensorDensity, cvqcPrivate16_tensorDyad, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul,
    ← Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    cvqcPrivate16_scaledCiphertextFusion_mulVec η hη, cvqcPrivate16_scaledCiphertextFusion_mulVec η hη]


end

end QSampVerif.NativeFixedTranscript

end


