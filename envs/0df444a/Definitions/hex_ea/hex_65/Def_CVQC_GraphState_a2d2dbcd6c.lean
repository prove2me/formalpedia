-- Prove2me | Definitions.hex_ea.hex_65.Def_CVQC_GraphState_a2d2dbcd6c
-- name    : CVQC_GraphState_a2d2dbcd6c
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-17T01:47:09.645778+00:00
-- url     : https://prove2.me/theorems/ea657217-5d47-5fbe-9a77-c23a68297fd1
-- title:
--   MBQC Physical Responses
-- statement:
--   - **MBQC Physical Responses.** Native honest horizontal operation on the full joint state. The exact matrix rule includes all message and ancillary support, with no assumption that the two data wires are unentangled.
--   - **MBQC Trap Product.** Product amplitudes indexed by the physical wires, including both encrypted data and the computational-basis message workspace.
--   - **MBQC Real Physical Step.** The fresh successor carries its original X/T ciphertext while the active register already holds its incoming, possibly entangled, ciphertext.
--   - **MBQC Trap Brickwork.** The checked raw branch of the literal grid horizontal round carries the next-column entering key computed by the verifier's complete replay.
--
--   The corresponding formal source files are [Lem_QSampVerif_MBQCPhysicalResponses](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPhysicalResponses.lean), [Lem_QSampVerif_MBQCTrapProduct](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapProduct.lean), [Lem_QSampVerif_MBQCRealPhysicalStep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealPhysicalStep.lean), [Lem_QSampVerif_MBQCTrapBrickwork](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapBrickwork.lean), [Lem_QSampVerif_MBQCByRowMatrix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCByRowMatrix.lean), [Lem_QSampVerif_MBQCRealMovingRegister](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealMovingRegister.lean), [Lem_QSampVerif_MBQCTrapHorizontalSweep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapHorizontalSweep.lean), [Lem_QSampVerif_MBQCTrapVerticalSweep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapVerticalSweep.lean), [Lem_QSampVerif_MBQCRealHorizontalSweep](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCRealHorizontalSweep.lean), [Lem_QSampVerif_MBQCTrapColumn](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapColumn.lean), [Lem_QSampVerif_MBQCTrapTrajectory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapTrajectory.lean), [Lem_QSampVerif_MBQCTerminalEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTerminalEncoding.lean), [Lem_QSampVerif_MBQCCopyReplayPrefix](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCCopyReplayPrefix.lean), [Lem_QSampVerif_MBQCPrivateRecordFactors](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPrivateRecordFactors.lean), [Lem_QSampVerif_MBQCTrapPauliRecords](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCTrapPauliRecords.lean), [Lem_QSampVerif_NativeMBQCMeasuredPauli](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCMeasuredPauli.lean), [Lem_QSampVerif_NativeMBQCPauliHistory](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCPauliHistory.lean), [Lem_QSampVerif_MBQCMeasuredKeyReindex](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCMeasuredKeyReindex.lean), [Lem_QSampVerif_NativeMBQCCarriedRound](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeMBQCCarriedRound.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MBQCPhysicalResponses.lean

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

import Definitions.hex_9c.hex_e1.Def_CVQC_GraphState_d8709bdef0
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_0d.hex_28.Def_CVQC_QuantumCircuits_9e0cbfc7d6
import Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
import Definitions.hex_60.hex_31.Def_CVQC_QuantumCircuits_0d10a08110
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_3b.hex_56.Def_CVQC_QuantumCircuits_2b9cc2fa15
import Definitions.hex_f5.hex_cf.Def_CVQC_QuantumCircuits_0911e200bc
import Definitions.hex_e7.hex_23.Def_CVQC_QuantumCircuits_02429dc8ba


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCPhysicalResponses


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord NativeControlledGates BoundedStackExecution
open scoped Matrix Classical Kronecker

noncomputable section

private theorem cvqcPrivate1_state_eq_of_support_and_mass {X : Type*} [Fintype X] (real expected : X → ℂ)
    (hMass : bornWeight real = bornWeight expected)
    (hSupport : ∀ x, expected x ≠ 0 → real x = expected x) : real = expected := by
  let d (x : X) := ‖real x‖ ^ 2 - ‖expected x‖ ^ 2
  have hPos (x : X) : 0 ≤ d x := by
    by_cases hx : expected x = 0
    · simp [d, hx]
    · simp [d, hSupport x hx]
  have hSum : ∑ x, d x = 0 := by
    change ∑ x, (‖real x‖ ^ 2 - ‖expected x‖ ^ 2) = 0
    rw [Finset.sum_sub_distrib]
    exact sub_eq_zero.mpr hMass
  have hZero := (Finset.sum_eq_zero_iff_of_nonneg (fun x _ => hPos x)).mp hSum
  funext x
  by_cases hx : expected x = 0
  · have h := hZero x (Finset.mem_univ x)
    have hSq : ‖real x‖ ^ 2 = 0 := by simpa only [d, hx, norm_zero, zero_pow (by decide : 2 ≠ 0), sub_zero] using h
    exact (norm_eq_zero.mp (by nlinarith [sq_nonneg ‖real x‖])).trans hx.symm
  · exact hSupport x hx

private theorem cvqcPrivate1_hMat_eq_hadamard : hMat = hadamard := by
  ext a b
  cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv]

private theorem cvqcPrivate1_tMat_eq_gateT : tMat = gateT := by
  ext a b
  cases a <;> cases b <;> simp [tMat, gateT]

private theorem cvqcPrivate1_apply1_comp {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 A i (apply1 B i ψ) = apply1 (A * B) i ψ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem cvqcPrivate1_phase_bornWeight {n : ℕ} (q : Fin n) (k : ℕ) (ψ : QState n) :
    bornWeight (apply1 (gateT ^ k) q ψ) = bornWeight ψ := by
  rw [← repeatedOneWire (.t q) gateT q (by funext u; simp only [Instr.apply, cvqcPrivate1_tMat_eq_gateT])]
  exact runLayered_preserves_born_weight [List.replicate k (.t q)] ψ

private theorem cvqcPrivate1_hPhase_bornWeight {n : ℕ} (q : Fin n) (k : ℕ) (ψ : QState n) :
    bornWeight (apply1 (hadamard * gateT ^ k) q ψ) = bornWeight ψ := by
  rw [← cvqcPrivate1_apply1_comp, ← cvqcPrivate1_hMat_eq_hadamard]
  calc
    _ = bornWeight (apply1 (gateT ^ k) q ψ) :=
      runLayered_preserves_born_weight [[.h q]] _
    _ = _ := cvqcPrivate1_phase_bornWeight q k ψ

/-- Native honest horizontal operation on the full joint state. The exact
matrix rule includes all message and ancillary support, with no assumption
that the two data wires are unentangled. -/
theorem MBQCHorizontalPorts.step_run_full {n : ℕ} (P : MBQCHorizontalPorts n) (δ : ZMod 8)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false) :
    let packet := padEnc (List.ofFn (phaseBits δ))
    let loaded := loadX P.step.inW packet ψ
    runLayered P.step.circ loaded =
      apply1 (hadamard * gateT ^ δ.val) P.left (runLayer (controlledZ P.left P.right P.leftRight) loaded) := by
  let packet := padEnc (List.ofFn (phaseBits δ))
  let mask := xmask P.step.inW packet
  let loaded := loadX P.step.inW packet ψ
  let turned := runLayer (controlledZ P.left P.right P.leftRight) loaded
  let expected := apply1 (hadamard * gateT ^ δ.val) P.left turned
  let actual := runLayered P.step.circ loaded
  let ready (x : Qubits n) := x P.scratch = false ∧ ∀ j, x (P.message j) = mask (P.message j)
  have hMask : mask P.scratch = false := by
    change xmask (List.ofFn P.message) packet P.scratch = false
    rw [Padded.xmask_ofFn]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j, hj⟩ => P.messageScratch j hj)
  have hLoaded (x : Qubits n) (hx : loaded x ≠ 0) : ready x := by
    let y : Qubits n := fun i => xor (x i) (mask i)
    have hy : ψ y ≠ 0 := hx
    obtain ⟨hs, hBits⟩ := hFresh y hy
    refine ⟨?_, ?_⟩
    · change xor (x P.scratch) (mask P.scratch) = false at hs
      rwa [hMask, Bool.xor_false] at hs
    · intro j
      have hu := hBits j
      change xor (x (P.message j)) (mask (P.message j)) = false at hu
      have hXor : ∀ a b : Bool, xor a b = false → a = b := by decide
      exact hXor _ _ hu
  have hExpected (x : Qubits n) (hx : expected x ≠ 0) : ready x := by
    by_contra hn
    apply hx
    unfold expected apply1
    apply Finset.sum_eq_zero
    intro c _
    let y := Function.update x P.left c
    have hRead : ready y ↔ ready x := by
      unfold ready
      change (Function.update x P.left c P.scratch = false ∧ _) ↔ _
      rw [Function.update_of_ne P.leftScratch.symm]
      apply and_congr_right
      intro _
      constructor <;> intro h j
      · simpa only [y, Function.update_of_ne (P.messageLeft j)] using h j
      · simpa only [y, Function.update_of_ne (P.messageLeft j)] using h j
    have hZero : loaded y = 0 := by
      by_contra h
      exact hn (hRead.mp (hLoaded y h))
    change _ * turned y = 0
    simp [turned, run_controlledZ, hZero]
  have hMass : bornWeight actual = bornWeight expected := by
    calc
      _ = bornWeight loaded := runLayered_preserves_born_weight _ _
      _ = bornWeight turned := (runLayered_preserves_born_weight [controlledZ P.left P.right P.leftRight] loaded).symm
      _ = _ := (cvqcPrivate1_hPhase_bornWeight P.left δ.val turned).symm
  apply cvqcPrivate1_state_eq_of_support_and_mass actual expected hMass
  intro x hx
  obtain ⟨hS, hBits⟩ := hExpected x hx
  have hBits' (j : Fin 3) : x (P.angle.command j) = phaseBits δ j :=
    (hBits (payloadWire 3 j)).trans (P.command_mask δ j)
  exact P.step_run δ ψ x hBits' hS

private theorem cvqcPrivate1_cz_pair (v : Bool × Bool → ℂ) (a b : Bool) :
    (controlled pauliZ *ᵥ v) (a, b) = if a && b then -v (a, b) else v (a, b) := by
  cases a <;> cases b <;>
    simp [controlled, pauliZ, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]

private theorem cvqcPrivate1_left_tensor_mulVec (U : Matrix Bool Bool ℂ) (v : Bool × Bool → ℂ) (a b : Bool) :
    ((U ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ v) (a, b) = ∑ c : Bool, U a c * v (c, b) := by
  simp only [Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro c _
  rw [Finset.sum_eq_single b]
  · simp
  · intro d _ hd
    simp [Matrix.one_apply_ne hd.symm]
  · simp

/-- At each physical basis assignment the horizontal data operator is the
literal two-qubit matrix used by encrypted teleportation. The input slice
may vary with all the unmeasured reference and workspace coordinates. -/
theorem MBQCHorizontalPorts.step_run_fiber {n : ℕ} (P : MBQCHorizontalPorts n) (δ : ZMod 8)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false)
    (x : Qubits n) (v : Bool × Bool → ℂ)
    (hInput : ∀ a : Bool, loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ (Function.update x P.left a) =
      v (a, x P.right)) :
    runLayered P.step.circ (loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ) x =
      (((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ (controlled pauliZ *ᵥ v))
        (x P.left, x P.right) := by
  rw [P.step_run_full δ ψ hFresh, cvqcPrivate1_left_tensor_mulVec]
  unfold apply1
  apply Finset.sum_congr rfl
  intro a _
  rw [run_controlledZ, Function.update_self, Function.update_of_ne P.leftRight.symm, hInput, cvqcPrivate1_cz_pair]

/-- Binding the native port and the actual verifier command to the
encrypted teleportation formula, the observed branch moves the logical
wire into its padded successor with amplitude of magnitude (1/√2). -/
theorem MBQCHorizontalPorts.realReply_fiber {n : ℕ} (P : MBQCHorizontalPorts n) (γ : ZMod 8)
    (left right : MBQCPadWord.Key) (mask report : Bool)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false) :
    let δ := mbqcHorizontalInstruction (.real γ) left right mask
    let φ := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    let updated := (mbqcHorizontalResult (.real γ) left right mask report).1
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (x : Qubits n) (logical : Bool → ℂ), x P.left = report →
      (∀ a : Bool, φ (Function.update x P.left a) =
        ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ
          (fun p : Bool × Bool => logical p.1 * equatorialState 0 p.2)) (a, x P.right)) →
      runLayered P.step.circ φ x =
        (z * (Real.sqrt 2 : ℂ)⁻¹) *
          ((padXT updated.1 updated.2 * (hadamard * gateT ^ γ.val)) *ᵥ logical) (x P.right) := by
  obtain ⟨z, hNorm, hz⟩ := encryptedRealTeleport_branch γ left.1 right.1 (mask.toNat : ZMod 2) left.2 right.2 report
  refine ⟨z, hNorm, ?_⟩
  intro x logical hReport hInput
  have h := P.step_run_fiber (mbqcHorizontalInstruction (.real γ) left right mask) ψ hFresh x
    ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ (fun p : Bool × Bool => logical p.1 * equatorialState 0 p.2)) hInput
  rw [hReport] at h
  exact h.trans (hz logical (x P.right))

/-- In the literal physical horizontal round the rejecting checked trap
reply has zero amplitude, also in the presence of arbitrary spectators
carrying a branch-dependent scalar. -/
theorem MBQCHorizontalPorts.trapReject_zero {n : ℕ} (P : MBQCHorizontalPorts n)
    (left right : MBQCPadWord.Key) (mask : Bool)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false)
    (x : Qubits n) (factor : ℂ) (hReject : (mbqcHorizontalResult (.trap true) left right mask (x P.left)).2 = false)
    (hInput : ∀ a : Bool,
      loadX P.step.inW (padEnc (List.ofFn (phaseBits (mbqcHorizontalInstruction (.trap true) left right mask)))) ψ
          (Function.update x P.left a) =
        factor * ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ TrapCopy.edgeKet true) (a, x P.right)) :
    runLayered P.step.circ
      (loadX P.step.inW (padEnc (List.ofFn (phaseBits (mbqcHorizontalInstruction (.trap true) left right mask)))) ψ) x =
      0 := by
  let δ := mbqcHorizontalInstruction (.trap true) left right mask
  let v := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ TrapCopy.edgeKet true
  have h := P.step_run_fiber δ ψ hFresh x (factor • v) hInput
  change _ = (((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
    (controlled pauliZ *ᵥ (factor • v))) (x P.left, x P.right) at h
  rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at h
  have hZero := mbqcTrapEdge_rejected_zero left right mask (x P.left) (x P.right) hReject
  change _ = factor * TrapCopy.horizontalCiphertext true left.1 right.1 (mask.toNat : ZMod 2)
    left.2 right.2 (x P.left, x P.right) at h
  rw [hZero, mul_zero] at h
  exact h

/-- An honest trap or dummy measurement contributes a scalar, and the
surviving wire keeps its original plaintext under the verifier's new pad. -/
theorem MBQCHorizontalPorts.trapReply_fiber {n : ℕ} (P : MBQCHorizontalPorts n)
    (checked : Bool) (left right : MBQCPadWord.Key) (mask report : Bool)
    (ψ : QState n) (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false) :
    let δ := mbqcHorizontalInstruction (.trap checked) left right mask
    let φ := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    let updated := (mbqcHorizontalResult (.trap checked) left right mask report).1
    ∃ c : ℂ, ((mbqcHorizontalResult (.trap checked) left right mask report).2 = false → c = 0) ∧
      ∀ (x : Qubits n) (factor : ℂ), x P.left = report →
        (∀ a : Bool, φ (Function.update x P.left a) =
          factor * ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ TrapCopy.edgeKet checked) (a, x P.right)) →
        runLayered P.step.circ φ x =
          factor * c * (padXT updated.1 updated.2 *ᵥ TrapCopy.vertexKet (!checked)) (x P.right) := by
  let r : ZMod 2 := (mask.toNat : ZMod 2)
  let k := updateCZ left.1 left.2 right.1 right.2
  let b := ((pauliX ^ r.val * pauliZ ^ k.1.val * hadamard) *ᵥ TrapCopy.vertexKet checked) report
  obtain ⟨z, _, hz⟩ := TrapCopy.horizontalCiphertext_branch checked left.1 right.1 r left.2 right.2
  refine ⟨z * b, ?_, ?_⟩
  · intro hReject
    cases checked with
    | false => simp [mbqcHorizontalResult] at hReject
    | true =>
      have hRaw := mbqcTrapEdge_rejected_zero left right mask report (decide (k.2.2.1 = 1)) hReject
      rw [hz] at hRaw
      have hKet : (padXT k.2.2.1 k.2.2.2 *ᵥ TrapCopy.vertexKet false) (decide (k.2.2.1 = 1)) = 1 := by
        have hEq : TrapCopy.vertexKet false = Pi.single false (1 : ℂ) := by
          funext x
          cases x <;> simp [TrapCopy.vertexKet]
        rw [hEq, padXT_apply_basis_zero]
        simp
      change (z * b) * (padXT k.2.2.1 k.2.2.2 *ᵥ TrapCopy.vertexKet false) (decide (k.2.2.1 = 1)) = 0 at hRaw
      rwa [hKet, mul_one] at hRaw
  · intro x factor hReport hInput
    let δ := mbqcHorizontalInstruction (.trap checked) left right mask
    let v := (padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ TrapCopy.edgeKet checked
    have h := P.step_run_fiber δ ψ hFresh x (factor • v) hInput
    change _ = (((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
      (controlled pauliZ *ᵥ (factor • v))) (x P.left, x P.right) at h
    rw [Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, hReport] at h
    change _ = factor * TrapCopy.horizontalCiphertext checked left.1 right.1 r left.2 right.2 (report, x P.right) at h
    rw [hz] at h
    apply h.trans
    let out := (padXT k.2.2.1 k.2.2.2 *ᵥ TrapCopy.vertexKet (!checked)) (x P.right)
    change factor * ((z * b) * out) = (factor * (z * b)) * out
    ring

namespace MBQCDowngradePorts

/-- The native terminal round applies the advertised phase on its entire
joint input, including arbitrary entanglement on the terminal data wire. -/
theorem run_of_loaded {n : ℕ} (P : MBQCDowngradePorts n) (τ : ZMod 4) (ψ : QState n)
    (hLoaded : ∀ x, loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ x ≠ 0 →
      x (P.angle.command 0) = false ∧ (∀ j : Fin 2, x (P.angle.command j.succ) = correctionBits τ j) ∧
      x P.angle.scratch = false) :
    let φ := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
    runLayered P.step.circ φ = apply1 (gateT ^ τ.val) P.angle.target φ := by
  let φ := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
  let expected := apply1 (gateT ^ τ.val) P.angle.target φ
  let ready (x : Qubits n) := x (P.angle.command 0) = false ∧
    (∀ j : Fin 2, x (P.angle.command j.succ) = correctionBits τ j) ∧ x P.angle.scratch = false
  have hMass := (runLayered_preserves_born_weight P.step.circ φ).trans (cvqcPrivate1_phase_bornWeight P.angle.target τ.val φ).symm
  apply cvqcPrivate1_state_eq_of_support_and_mass _ expected hMass
  intro x hx
  have hReady : ready x := by
    by_contra hn
    apply hx
    unfold expected apply1
    apply Finset.sum_eq_zero
    intro a _
    have hZero : φ (Function.update x P.angle.target a) = 0 := by
      by_contra ht
      apply hn
      simpa only [ready, Function.update_of_ne (P.angle.commandTarget _),
        Function.update_of_ne P.angle.targetScratch.symm] using hLoaded _ ht
    rw [hZero, mul_zero]
  obtain ⟨hHigh, hCommand, hScratch⟩ := hReady
  exact P.step_run τ ψ x hHigh hCommand hScratch

theorem step_run_full {n : ℕ} (P : MBQCDowngradePorts n) (τ : ZMod 4) (ψ : QState n)
    (hHighWire : ∀ j, P.message j ≠ P.angle.command 0)
    (hScratchWire : ∀ j, P.message j ≠ P.angle.scratch)
    (hFresh : ∀ x, ψ x ≠ 0 → x (P.angle.command 0) = false ∧
      x P.angle.scratch = false ∧ ∀ j, x (P.message j) = false) :
    let φ := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
    runLayered P.step.circ φ = apply1 (gateT ^ τ.val) P.angle.target φ := by
  apply P.run_of_loaded
  let mask := xmask P.step.inW (padEnc (List.ofFn (correctionBits τ)))
  have hOutside (q : Fin n) (h : ∀ j, P.message j ≠ q) : mask q = false := by
    change xmask (List.ofFn P.message) _ q = false
    rw [Padded.xmask_ofFn]
    exact Steane.replaceBits_outside _ _ _ _ (fun ⟨j,hj⟩ => h j hj)
  intro x hx
  let y : Qubits n := fun i => xor (x i) (mask i)
  have hy : ψ y ≠ 0 := hx
  obtain ⟨hHigh, hScratch, hMsg⟩ := hFresh y hy
  have hRead (q : Fin n) (hq : y q = false) : x q = mask q := by
    have hXor : ∀ a b : Bool, xor a b = false → a = b := by decide
    exact hXor _ _ hq
  refine ⟨(hRead _ hHigh).trans (hOutside _ hHighWire), ?_,
    (hRead _ hScratch).trans (hOutside _ hScratchWire)⟩
  intro j
  exact (hRead _ (P.fits j ▸ hMsg (payloadWire 2 j))).trans (P.command_mask τ j)

/-- Native terminal conversion on a ciphertext fiber produces precisely
the paper's retained Pauli pad with a unit-modulus factor. -/
theorem downgradeReply_fiber {n : ℕ} (P : MBQCDowngradePorts n) (key : MBQCPadWord.Key) (ψ : QState n)
    (hLoaded : ∀ x, loadX P.step.inW (padEnc (List.ofFn (correctionBits (downgradeCommand key.1 key.2)))) ψ x ≠ 0 →
      x (P.angle.command 0) = false ∧
      (∀ j : Fin 2, x (P.angle.command j.succ) = correctionBits (downgradeCommand key.1 key.2) j) ∧
      x P.angle.scratch = false) :
    let τ := downgradeCommand key.1 key.2
    let φ := loadX P.step.inW (padEnc (List.ofFn (correctionBits τ))) ψ
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (x : Qubits n) (logical : Bool → ℂ),
      (∀ a : Bool, φ (Function.update x P.angle.target a) = (padXT key.1 key.2 *ᵥ logical) a) →
      runLayered P.step.circ φ x =
        z * ((pauliX ^ key.1.val * pauliZ ^ (downgradePhase key.1 key.2).val) *ᵥ logical) (x P.angle.target) := by
  obtain ⟨z, hNorm, hz⟩ := padDowngrade key.1 key.2
  refine ⟨z, hNorm, ?_⟩
  intro x logical hInput
  rw [P.run_of_loaded _ ψ hLoaded]
  calc
    _ = (gateT ^ (downgradeCommand key.1 key.2).val *ᵥ (padXT key.1 key.2 *ᵥ logical)) (x P.angle.target) := by
      simp only [apply1, hInput, Matrix.mulVec, dotProduct]
    _ = _ := by rw [Matrix.mulVec_mulVec, hz, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]

end MBQCDowngradePorts

/-- Actual terminal grid work uses the four packet wires and the two
untouched command and Toffoli wires of its own work cell. -/
theorem MBQCQuantumGrid.downgrade_run_full {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (row : Fin rows) (out : Fin cols) (τ : ZMod 4) (ψ : QState n)
    (hFresh : ∀ x, ψ x ≠ 0 → ∀ j : Fin 7, x (L.work ((row,out),j)) = false) :
    let P := L.downgradePorts row out
    let φ := loadX P.step.inW (padEnc (List.ofFn (MBQCDowngradePorts.correctionBits τ))) ψ
    runLayered P.step.circ φ = apply1 (gateT ^ τ.val) (L.data (row,out)) φ := by
  let P := L.downgradePorts row out
  apply P.step_run_full τ ψ
  · intro j hj
    have he := congrArg (fun p => p.2.val) (L.work.injective hj)
    change j.val = 4 at he
    omega
  · intro j hj
    have he := congrArg (fun p => p.2.val) (L.work.injective hj)
    change j.val = 6 at he
    omega
  · intro x hx
    exact ⟨hFresh x hx 4,hFresh x hx 6,fun j => hFresh x hx (Fin.castLE (by decide : 4 ≤ 7) j)⟩

/-- The literal vertical trap CZ updates the two live pads and preserves
the two plaintexts. The spectator factor is allowed to depend on the
entire basis assignment outside the edge. -/
theorem mbqcVerticalRound_trapFiber {n : ℕ} (a b : Fin n) (hne : a ≠ b)
    (checked : Bool) (left right : MBQCPadWord.Key) (ψ : QState n) :
    let keys := mbqcCZKeys left right
    ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ (x : Qubits n) (factor : ℂ),
      ψ x = factor * ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ
        TrapCopy.edgeKet checked) (x a, x b) →
      runLayered (mbqcVerticalRound a b hne).circ ψ x =
        factor * z * ((padXT keys.1.1 keys.1.2 ⊗ₖ padXT keys.2.1 keys.2.2) *ᵥ
          TrapCopy.edgeKet checked) (x a, x b) := by
  obtain ⟨z, hz, hEq⟩ := TrapCopy.encryptedCZ_edgeKet checked left.1 right.1 left.2 right.2
  refine ⟨z, hz, ?_⟩
  intro x factor hInput
  rw [mbqcVerticalRound_run, hInput]
  have hv := congrFun hEq (x a, x b)
  rw [cvqcPrivate1_cz_pair, Pi.smul_apply, smul_eq_mul] at hv
  let keys := updateCZ left.1 left.2 right.1 right.2
  let v := ((padXT keys.1 keys.2.1 ⊗ₖ padXT keys.2.2.1 keys.2.2.2) *ᵥ TrapCopy.edgeKet checked) (x a, x b)
  change _ = factor * z * v
  change _ = z * v at hv
  rw [mul_assoc, ← hv]
  cases x a <;> cases x b <;> simp

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapProduct


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

namespace TrapCopy

/-- Product amplitudes indexed by the physical wires, including both
encrypted data and the computational-basis message workspace. -/
def wireProduct {n : ℕ} (ket : Fin n → Bool → ℂ) : QState n :=
  fun x => ∏ q, ket q (x q)

private def cvqcPrivate2_outsidePair {n : ℕ} (ket : Fin n → Bool → ℂ) (a b : Fin n) (x : Qubits n) : ℂ :=
  ∏ q ∈ ((Finset.univ : Finset (Fin n)).erase a).erase b, ket q (x q)

private theorem cvqcPrivate2_wireProduct_pair {n : ℕ} (ket : Fin n → Bool → ℂ) {a b : Fin n} (hne : a ≠ b)
    (x : Qubits n) : wireProduct ket x = cvqcPrivate2_outsidePair ket a b x * (ket a (x a) * ket b (x b)) := by
  unfold wireProduct cvqcPrivate2_outsidePair
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ a),
    ← Finset.prod_erase_mul _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ b⟩)]
  ring

private theorem cvqcPrivate2_outsidePair_update {n : ℕ} (ket : Fin n → Bool → ℂ) (a b : Fin n)
    (u v : Bool → ℂ) (x : Qubits n) (d : Bool) :
    cvqcPrivate2_outsidePair (Function.update (Function.update ket b v) a u) a b (Function.update x a d) =
      cvqcPrivate2_outsidePair ket a b x := by
  unfold cvqcPrivate2_outsidePair
  apply Finset.prod_congr rfl
  intro q hq
  have ha := (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1
  have hb := (Finset.mem_erase.mp hq).1
  simp only [Function.update_of_ne ha, Function.update_of_ne hb]

private theorem cvqcPrivate2_outsidePair_update_left {n : ℕ} (ket : Fin n → Bool → ℂ) (a b : Fin n)
    (x : Qubits n) (d : Bool) : cvqcPrivate2_outsidePair ket a b (Function.update x a d) = cvqcPrivate2_outsidePair ket a b x := by
  unfold cvqcPrivate2_outsidePair
  apply Finset.prod_congr rfl
  intro q hq
  exact congrArg (ket q) (Function.update_of_ne (Finset.mem_erase.mp (Finset.mem_erase.mp hq).2).1 d x)

private theorem cvqcPrivate2_outsidePair_update_kets {n : ℕ} (ket : Fin n → Bool → ℂ) (a b : Fin n)
    (u v : Bool → ℂ) (x : Qubits n) :
    cvqcPrivate2_outsidePair (Function.update (Function.update ket b v) a u) a b x = cvqcPrivate2_outsidePair ket a b x := by
  have hx : Function.update x a (x a) = x := by simp
  simpa only [hx] using cvqcPrivate2_outsidePair_update ket a b u v x (x a)

def encryptedVertex (key : MBQCPadWord.Key) (checked : Bool) : Bool → ℂ :=
  padXT key.1 key.2 *ᵥ vertexKet checked

private theorem cvqcPrivate2_encryptedEdge_pair (checked : Bool) (left right : MBQCPadWord.Key) (a b : Bool) :
    ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ edgeKet checked) (a,b) =
      encryptedVertex left checked a * encryptedVertex right (!checked) b := by
  simp only [Matrix.mulVec, dotProduct, encryptedVertex, edgeKet, pairKet, Matrix.kronecker_apply,
    Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Loading a packet into a product state rewrites only its listed wire
factors, allowing independent fresh workspaces to be tracked locally. -/
def loadKets {n : ℕ} (w : List (Fin n)) (packet : Str) (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  fun q b => ket q (xor b (xmask w (padEnc packet) q))

theorem loadX_wireProduct {n : ℕ} (w : List (Fin n)) (packet : Str) (ket : Fin n → Bool → ℂ) :
    loadX w (padEnc packet) (wireProduct ket) = wireProduct (loadKets w packet ket) := rfl

theorem loadKets_outside {n : ℕ} (w : List (Fin n)) (packet : Str) (ket : Fin n → Bool → ℂ)
    {q : Fin n} (h : q ∉ w) : loadKets w packet ket q = ket q := by
  have hm : xmask w (padEnc packet) q = false := by
    simp only [xmask, List.any_eq_false]
    intro j _
    have hGet : w.get j ≠ q := fun he => h (he ▸ List.get_mem w j)
    simpa only [decide_eq_false hGet, Bool.false_and] using Bool.false_ne_true
  funext b
  simp [loadKets, hm]

private theorem cvqcPrivate2_zero_of_basisFactor {n : ℕ} (ket : Fin n → Bool → ℂ) (x : Qubits n) (q : Fin n)
    (hKet : ket q = Pi.single false (1 : ℂ)) (hψ : wireProduct ket x ≠ 0) : x q = false := by
  by_contra hn
  apply hψ
  unfold wireProduct
  rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ q), hKet, Pi.single_apply, if_neg hn, mul_zero]

private theorem cvqcPrivate2_project_singleton_apply {n : ℕ} (q : Fin n) (report : Bool) (ψ : QState n) (x : Qubits n) :
    project [q] (fun _ => report) ψ x = if x q = report then ψ x else 0 := by
  unfold project
  congr 1
  apply propext
  constructor
  · intro h
    exact h 0
  · intro h j
    fin_cases j
    exact h

/-- A fixed raw horizontal report leaves a product across the whole
physical register. A rejected trap report annihilates that branch. -/
theorem horizontalProduct {n : ℕ} (P : MBQCHorizontalPorts n) (checked : Bool)
    (left right : MBQCPadWord.Key) (mask report : Bool) (ket : Fin n → Bool → ℂ)
    (hLeft : ket P.left = encryptedVertex left checked)
    (hRight : ket P.right = encryptedVertex right (!checked))
    (hScratch : ket P.scratch = Pi.single false (1 : ℂ))
    (hMessage : ∀ j, ket (P.message j) = Pi.single false (1 : ℂ)) :
    let result := mbqcHorizontalResult (.trap checked) left right mask report
    let packet := List.ofFn (phaseBits (mbqcHorizontalInstruction (.trap checked) left right mask))
    let loaded := loadKets P.step.inW packet ket
    let next := Function.update (Function.update loaded P.right (encryptedVertex result.1 (!checked)))
      P.left (Pi.single report (1 : ℂ))
    ∃ c : ℂ, (result.2 = false → c = 0) ∧
      project [P.left] (fun _ => report)
          (runLayered P.step.circ (loadX P.step.inW (padEnc packet) (wireProduct ket))) = c • wireProduct next := by
  let result := mbqcHorizontalResult (.trap checked) left right mask report
  let packet := List.ofFn (phaseBits (mbqcHorizontalInstruction (.trap checked) left right mask))
  let loaded := loadKets P.step.inW packet ket
  let next := Function.update (Function.update loaded P.right (encryptedVertex result.1 (!checked)))
    P.left (Pi.single report (1 : ℂ))
  have hFresh (x : Qubits n) (hx : wireProduct ket x ≠ 0) :
      x P.scratch = false ∧ ∀ j, x (P.message j) = false :=
    ⟨cvqcPrivate2_zero_of_basisFactor ket x _ hScratch hx, fun j => cvqcPrivate2_zero_of_basisFactor ket x _ (hMessage j) hx⟩
  obtain ⟨c,hReject,hFiber⟩ := P.trapReply_fiber checked left right mask report (wireProduct ket) hFresh
  have hData (q : Fin n) (hq : ∀ j, P.message j ≠ q) : loaded q = ket q := by
    apply loadKets_outside
    change q ∉ List.ofFn P.message
    rw [List.mem_ofFn]
    exact fun ⟨j,he⟩ => hq j he
  refine ⟨c,hReject,?_⟩
  funext x
  rw [cvqcPrivate2_project_singleton_apply, Pi.smul_apply, smul_eq_mul,
    cvqcPrivate2_wireProduct_pair next P.leftRight, show next P.left = Pi.single report (1 : ℂ) by simp [next],
    show next P.right = encryptedVertex result.1 (!checked) by simp [next, Function.update_of_ne P.leftRight.symm],
    cvqcPrivate2_outsidePair_update_kets, Pi.single_apply]
  by_cases hReport : x P.left = report
  · rw [if_pos hReport, if_pos hReport, one_mul]
    have hIn (a : Bool) : loadX P.step.inW (padEnc packet) (wireProduct ket) (Function.update x P.left a) =
        cvqcPrivate2_outsidePair loaded P.left P.right x *
          ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ edgeKet checked) (a, x P.right) := by
      rw [loadX_wireProduct, cvqcPrivate2_wireProduct_pair loaded P.leftRight, cvqcPrivate2_outsidePair_update_left, Function.update_self,
        Function.update_of_ne P.leftRight.symm, hData _ P.messageLeft, hData _ P.messageRight, hLeft, hRight,
        cvqcPrivate2_encryptedEdge_pair]
    rw [hFiber x _ hReport hIn]
    change (cvqcPrivate2_outsidePair loaded P.left P.right x * c) * encryptedVertex result.1 (!checked) (x P.right) =
      c * (cvqcPrivate2_outsidePair loaded P.left P.right x * encryptedVertex result.1 (!checked) (x P.right))
    ring
  · simp [hReport]

/-- The literal vertical edge preserves all product factors other than the
two encrypted endpoints, whose keys follow the public matching update. -/
theorem verticalProduct {n : ℕ} (a b : Fin n) (hne : a ≠ b) (checked : Bool)
    (left right : MBQCPadWord.Key) (ket : Fin n → Bool → ℂ)
    (hLeft : ket a = encryptedVertex left checked) (hRight : ket b = encryptedVertex right (!checked)) :
    let keys := mbqcCZKeys left right
    let next := Function.update (Function.update ket b (encryptedVertex keys.2 (!checked))) a
      (encryptedVertex keys.1 checked)
    ∃ z : ℂ, ‖z‖ = 1 ∧ runLayered (mbqcVerticalRound a b hne).circ (wireProduct ket) =
      z • wireProduct next := by
  let keys := mbqcCZKeys left right
  let next := Function.update (Function.update ket b (encryptedVertex keys.2 (!checked))) a
    (encryptedVertex keys.1 checked)
  obtain ⟨z,hz,hFiber⟩ := mbqcVerticalRound_trapFiber a b hne checked left right (wireProduct ket)
  refine ⟨z,hz,?_⟩
  funext x
  have hIn : wireProduct ket x =
      cvqcPrivate2_outsidePair ket a b x * ((padXT left.1 left.2 ⊗ₖ padXT right.1 right.2) *ᵥ edgeKet checked) (x a, x b) := by
    rw [cvqcPrivate2_wireProduct_pair ket hne, hLeft, hRight, cvqcPrivate2_encryptedEdge_pair]
  rw [hFiber x _ hIn, Pi.smul_apply, smul_eq_mul, cvqcPrivate2_wireProduct_pair next hne, cvqcPrivate2_encryptedEdge_pair,
    show next a = encryptedVertex keys.1 checked by simp [next],
    show next b = encryptedVertex keys.2 (!checked) by simp [next, Function.update_of_ne hne.symm],
    cvqcPrivate2_outsidePair_update_kets]
  ring

end TrapCopy

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealPhysicalStep


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Kronecker Classical

noncomputable section

namespace RealTeleportSite

/-- The fresh successor carries its original X/T ciphertext while the
active register already holds its incoming, possibly entangled, ciphertext. -/
def freshCiphertext (site : RealTeleportSite) : Bool → ℂ :=
  padXT site.rightBit site.rightPhase *ᵥ equatorialState 0

private theorem cvqcPrivate3_successor_apply (φ : Bool → ℂ) (a b : Bool) :
    (withSuccessor *ᵥ φ) (a,b) = φ a * equatorialState 0 b := by
  simp [withSuccessor, Matrix.mulVec, dotProduct, mul_comm]

private theorem cvqcPrivate3_rightTensor_successor (U : Matrix Bool Bool ℂ) (φ : Bool → ℂ) (a b : Bool) :
    (((1 : Matrix Bool Bool ℂ) ⊗ₖ U) *ᵥ (withSuccessor *ᵥ φ)) (a,b) =
      φ a * (U *ᵥ equatorialState 0) b := by
  change (∑ p : Bool × Bool, ((1 : Matrix Bool Bool ℂ) a p.1 * U b p.2) * (withSuccessor *ᵥ φ) p) =
    φ a * ∑ y : Bool, U b y * equatorialState 0 y
  simp only [Fintype.sum_prod_type, cvqcPrivate3_successor_apply]
  rw [Finset.sum_eq_single a]
  · simp only [Matrix.one_apply_eq, one_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    change U b y * (φ a * equatorialState 0 y) = φ a * (U b y * equatorialState 0 y)
    ring
  · intro a' _ ha
    simp [Matrix.one_apply_ne ha.symm]
  · simp

/-- The ciphertext branch matrix is precisely the two-wire amplitude
obtained by taking the physical raw report from the already padded input. -/
theorem ciphertextBranch_fiber (site : RealTeleportSite) (φ : Bool → ℂ) (q : Bool) :
    let k := updateCZ site.leftBit site.leftPhase site.rightBit site.rightPhase
    let δ := teleportInstruction site.angle k.1 k.2.1 site.mask
    (site.ciphertextBranch *ᵥ φ) q =
      (((hadamard * gateT ^ δ.val) ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
        (controlled pauliZ *ᵥ (fun p : Bool × Bool => φ p.1 * site.freshCiphertext p.2))) (site.report,q) := by
  have hInput :
      (((1 : Matrix Bool Bool ℂ) ⊗ₖ padXT site.rightBit site.rightPhase) *ᵥ (withSuccessor *ᵥ φ)) =
        fun p : Bool × Bool => φ p.1 * site.freshCiphertext p.2 := by
    funext p
    exact cvqcPrivate3_rightTensor_successor _ φ p.1 p.2
  rw [ciphertextBranch, ciphertextGate]
  simp only [← Matrix.mulVec_mulVec, hInput]
  simp only [readLeft, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

end RealTeleportSite

namespace MBQCHorizontalPorts

/-- The literal physical reply applies the established real-copy
ciphertext branch matrix on its input fiber. -/
theorem ciphertextReply_fiber {n : ℕ} (P : MBQCHorizontalPorts n) (site : RealTeleportSite)
    (mask : Bool) (hm : site.mask = (mask.toNat : ZMod 2)) (ψ : QState n)
    (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false)
    (x : Qubits n) (hReport : x P.left = site.report) (φ : Bool → ℂ) :
    let δ := mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase) (site.rightBit,site.rightPhase) mask
    let loaded := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    (∀ a, loaded (Function.update x P.left a) = φ a * site.freshCiphertext (x P.right)) →
      runLayered P.step.circ loaded x = (site.ciphertextBranch *ᵥ φ) (x P.right) := by
  intro δ loaded hInput
  have h := P.step_run_fiber δ ψ hFresh x (fun p : Bool × Bool => φ p.1 * site.freshCiphertext p.2) hInput
  rw [hReport] at h
  rw [site.ciphertextBranch_fiber]
  have hδ := mbqcRealEdge_instruction site mask hm
  exact h.trans (by rw [show δ = _ from hδ])

private theorem cvqcPrivate3_update_composition {rows n : ℕ} (addr : Fin rows ↪ Fin n) (row : Fin rows)
    (x : Qubits n) (a : Bool) :
    Function.update x (addr row) a ∘ addr = Function.update (x ∘ addr) row a := by
  funext i
  by_cases hi : i = row
  · subst i
    simp
  · have hne : addr i ≠ addr row := fun h => hi (addr.injective h)
    simp only [Function.comp_apply, Function.update_of_ne hne, Function.update_of_ne hi]

private theorem cvqcPrivate3_update_outgoing {rows n : ℕ} (addr : Fin rows ↪ Fin n) (row : Fin rows)
    (q : Fin n) (x : Qubits n) (a : Bool) :
    Function.update (x ∘ Function.update (fun j => addr j) row q) row a =
      Function.update (x ∘ addr) row a := by
  funext i
  by_cases hi : i = row
  · subst i
    simp
  · simp only [Function.comp_apply, Function.update_of_ne hi]

/-- A single native report moves the addressed logical row into its
physical successor. All other ciphertext rows and the spectator fiber
keep their coordinates, so the statement allows entanglement of live rows. -/
theorem ciphertextReply_move {rows n : ℕ} (P : MBQCHorizontalPorts n) (site : RealTeleportSite)
    (mask : Bool) (hm : site.mask = (mask.toNat : ZMod 2)) (ψ : QState n)
    (hFresh : ∀ x, ψ x ≠ 0 → x P.scratch = false ∧ ∀ j, x (P.message j) = false)
    (addr : Fin rows ↪ Fin n) (row : Fin rows) (hLeft : addr row = P.left) (u : QState rows)
    (spectator : QState n)
    (hFreeze : ∀ x a, spectator (Function.update x P.left a) = spectator x) :
    let δ := mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase) (site.rightBit,site.rightPhase) mask
    let loaded := loadX P.step.inW (padEnc (List.ofFn (phaseBits δ))) ψ
    let nextAddr := Function.update (fun i => addr i) row P.right
    (∀ x, loaded x = (spectator x * u (x ∘ addr)) * site.freshCiphertext (x P.right)) →
      ∀ x, x P.left = site.report →
        runLayered P.step.circ loaded x =
          spectator x * (apply1 site.ciphertextBranch row u) (x ∘ nextAddr) := by
  intro δ loaded nextAddr hInput x hReport
  let φ : Bool → ℂ := fun a => spectator x * u (Function.update (x ∘ nextAddr) row a)
  have hin (a : Bool) : loaded (Function.update x P.left a) = φ a * site.freshCiphertext (x P.right) := by
    rw [hInput, hFreeze, Function.update_of_ne P.leftRight.symm]
    change _ = (spectator x * u (Function.update (x ∘ nextAddr) row a)) * _
    rw [show Function.update x P.left a ∘ addr = Function.update (x ∘ addr) row a from
      hLeft ▸ cvqcPrivate3_update_composition addr row x a, cvqcPrivate3_update_outgoing]
  rw [P.ciphertextReply_fiber site mask hm ψ hFresh x hReport φ hin]
  change (site.ciphertextBranch *ᵥ (spectator x • fun a => u (Function.update (x ∘ nextAddr) row a))) (x P.right) = _
  rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul]
  change _ = spectator x * ∑ a, site.ciphertextBranch ((x ∘ nextAddr) row) a * u (Function.update (x ∘ nextAddr) row a)
  have hAt : (x ∘ nextAddr) row = x P.right := by simp [nextAddr]
  rw [hAt]
  rfl

end MBQCHorizontalPorts

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapBrickwork


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

noncomputable section

namespace TrapCopy

def checkedVertex {rows cols : ℕ} (color : Bool) (vertex : Fin rows × Fin cols) : Bool :=
  brickColor vertex == color

private theorem cvqcPrivate4_checkedNeighbor {rows cols : ℕ} (color : Bool) (a b : Fin rows × Fin cols)
    (h : (a.1 = b.1 ∧ a.2.val + 1 = b.2.val) ∨ (a.2 = b.2 ∧ a.1.val + 1 = b.1.val)) :
    checkedVertex color b = !checkedVertex color a := by
  have hd := brickColor_neighbor a b h
  unfold checkedVertex
  cases color <;> cases ha : brickColor a <;> cases hb : brickColor b <;> simp_all

/-- The checked raw branch of the literal grid horizontal round carries
the next-column entering key computed by the verifier's complete replay. -/
theorem brickworkHorizontalProduct {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (B : MBQCCopyReplay) (color : Bool) (hChoice : B.choice = .trap color)
    {row column : ℕ} (hr : row < rows) (hc : column + 1 < cols)
    (ket : Fin n → Bool → ℂ)
    (hLeft : ket (L.data (⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩)) =
      encryptedVertex (B.horizontalKey row column) (checkedVertex color (⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩)))
    (hRight : ket (L.data (⟨row,hr⟩,⟨column+1,hc⟩)) =
      encryptedVertex (B.initial row (column+1)) (checkedVertex color (⟨row,hr⟩,⟨column+1,hc⟩)))
    (hWork : ∀ j : Fin 7, ket (L.work ((⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩),j)) = Pi.single false (1 : ℂ)) :
    let a : Fin rows × Fin cols := (⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩)
    let b : Fin rows × Fin cols := (⟨row,hr⟩,⟨column+1,hc⟩)
    let hFit : (BrickworkEdge.horizontal row column).inGrid rows cols := ⟨hr,Nat.lt_of_succ_lt hc,hr,hc⟩
    let round := L.edgeStep (.horizontal row column) hFit
    let message := List.ofFn (phaseBits (B.horizontalMessage row column))
    let report := B.report row column
    let next := Function.update
      (Function.update (loadKets round.inW message ket) (L.data b)
        (encryptedVertex (B.enteringKey row (column+1)) (checkedVertex color b)))
      (L.data a) (Pi.single report (1 : ℂ))
    let passed := (mbqcHorizontalResult (B.choice.mode row column) (B.horizontalKey row column)
      (B.initial row (column+1)) (B.mask row column) report).2
    ∃ c : ℂ, (passed = false → c = 0) ∧
      project round.outW (fun _ => report) (runLayered round.circ (loadX round.inW (padEnc message) (wireProduct ket))) =
        c • wireProduct next := by
  let a : Fin rows × Fin cols := (⟨row,hr⟩,⟨column,Nat.lt_of_succ_lt hc⟩)
  let b : Fin rows × Fin cols := (⟨row,hr⟩,⟨column+1,hc⟩)
  let P := L.horizontalPorts a.1 a.2 b.2 (by
    intro he
    have h := congrArg Fin.val he
    change column = column+1 at h
    omega)
  have hNeighbor : checkedVertex color b = !checkedVertex color a := cvqcPrivate4_checkedNeighbor color a b (Or.inl ⟨rfl,rfl⟩)
  have hMode : B.choice.mode row column = .trap (checkedVertex color a) := by
    rw [hChoice]
    rfl
  have hKey : B.enteringKey row (column+1) =
      (mbqcHorizontalResult (.trap (checkedVertex color a)) (B.horizontalKey row column)
        (B.initial row (column+1)) (B.mask row column) (B.report row column)).1 := by
    rw [B.enteringKey_horizontal, hMode]
  have hKets : ket P.right = encryptedVertex (B.initial row (column+1)) (!checkedVertex color a) := by
    change ket (L.data b) = _
    exact hRight.trans (congrArg (encryptedVertex (B.initial row (column+1))) hNeighbor)
  have hLeftKet : ket P.left = encryptedVertex (B.horizontalKey row column) (checkedVertex color a) := hLeft
  have h := horizontalProduct P (checkedVertex color a) (B.horizontalKey row column) (B.initial row (column+1))
    (B.mask row column) (B.report row column) ket hLeftKet hKets (hWork 6)
    (fun j => hWork (Fin.castLE (by decide : 6 ≤ 7) j))
  dsimp only at h
  rw [← hKey, ← hMode, ← hNeighbor] at h
  exact h

/-- A physical matched vertical round applies the same two key changes as
the verifier's per-column replay, preserving the trap and dummy factors. -/
theorem brickworkVerticalProduct {rows cols n : ℕ} (L : MBQCQuantumGrid rows cols n)
    (B : MBQCCopyReplay) (hRows : B.rows = rows) (color : Bool)
    {row column : ℕ} (hr : row+1 < rows) (hc : column < cols)
    (hEdge : brickworkVertical row column = true) (ket : Fin n → Bool → ℂ)
    (hLeft : ket (L.data (⟨row,Nat.lt_of_succ_lt hr⟩,⟨column,hc⟩)) =
      encryptedVertex (B.enteringKey row column) (checkedVertex color (⟨row,Nat.lt_of_succ_lt hr⟩,⟨column,hc⟩)))
    (hRight : ket (L.data (⟨row+1,hr⟩,⟨column,hc⟩)) =
      encryptedVertex (B.enteringKey (row+1) column) (checkedVertex color (⟨row+1,hr⟩,⟨column,hc⟩))) :
    let a : Fin rows × Fin cols := (⟨row,Nat.lt_of_succ_lt hr⟩,⟨column,hc⟩)
    let b : Fin rows × Fin cols := (⟨row+1,hr⟩,⟨column,hc⟩)
    let hFit : (BrickworkEdge.vertical row column).inGrid rows cols := ⟨Nat.lt_of_succ_lt hr,hc,hr,hc⟩
    let round := L.edgeStep (.vertical row column) hFit
    let next := Function.update
      (Function.update ket (L.data b) (encryptedVertex (B.horizontalKey (row+1) column) (checkedVertex color b)))
      (L.data a) (encryptedVertex (B.horizontalKey row column) (checkedVertex color a))
    ∃ z : ℂ, ‖z‖ = 1 ∧ runLayered round.circ (wireProduct ket) = z • wireProduct next := by
  let a : Fin rows × Fin cols := (⟨row,Nat.lt_of_succ_lt hr⟩,⟨column,hc⟩)
  let b : Fin rows × Fin cols := (⟨row+1,hr⟩,⟨column,hc⟩)
  have hAB : L.data a ≠ L.data b := by
    intro he
    have h := congrArg (fun p => p.1.val) (L.data.injective he)
    change row = row+1 at h
    omega
  have hNeighbor : checkedVertex color b = !checkedVertex color a := cvqcPrivate4_checkedNeighbor color a b (Or.inr ⟨rfl,rfl⟩)
  have hKey := B.horizontalKey_pair (hRows ▸ hr) hEdge
  have h := verticalProduct (L.data a) (L.data b) hAB (checkedVertex color a)
    (B.enteringKey row column) (B.enteringKey (row+1) column) ket hLeft
    (hRight.trans (congrArg (encryptedVertex (B.enteringKey (row+1) column)) hNeighbor))
  have hLeftKey : B.horizontalKey row column = (mbqcCZKeys (B.enteringKey row column)
      (B.enteringKey (row+1) column)).1 := congrArg Prod.fst hKey
  have hRightKey : B.horizontalKey (row+1) column = (mbqcCZKeys (B.enteringKey row column)
      (B.enteringKey (row+1) column)).2 := congrArg Prod.snd hKey
  dsimp only at h
  rw [← hNeighbor, ← hLeftKey, ← hRightKey] at h
  exact h

end TrapCopy

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCByRowMatrix


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix Classical

noncomputable section

private def cvqcPrivate5_onlyRow {rows : ℕ} (r : Fin rows) (M : Matrix Bool Bool ℂ) : Fin rows → Matrix Bool Bool ℂ :=
  Function.update (fun _ => 1) r M

private theorem cvqcPrivate5_onlyRow_entry {rows : ℕ} (r : Fin rows) (M : Matrix Bool Bool ℂ) (x y : Qubits rows) :
    rowTensor (cvqcPrivate5_onlyRow r M) x y = if ∀ i, i ≠ r → y i = x i then M (x r) (y r) else 0 := by
  rw [rowTensor, Matrix.of_apply, ← Finset.prod_erase_mul _ _ (Finset.mem_univ r)]
  simp only [cvqcPrivate5_onlyRow, Function.update_self]
  by_cases h : ∀ i, i ≠ r → y i = x i
  · have hOne : ∏ i ∈ (Finset.univ : Finset (Fin rows)).erase r,
      Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) r M i (x i) (y i) = 1 := by
      apply Finset.prod_eq_one
      intro i hi
      have hne := (Finset.mem_erase.mp hi).1
      rw [Function.update_of_ne hne, h i hne, Matrix.one_apply_eq]
    rw [hOne, one_mul, if_pos h]
  · push Not at h
    obtain ⟨i,hi,he⟩ := h
    have hZero : ∏ i ∈ (Finset.univ : Finset (Fin rows)).erase r,
        Function.update (fun _ => (1 : Matrix Bool Bool ℂ)) r M i (x i) (y i) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hi,Finset.mem_univ i⟩)
      rw [Function.update_of_ne hi, Matrix.one_apply_ne he.symm]
    rw [hZero, zero_mul, if_neg (fun h => he (h i hi))]

/-- A matrix on one native coordinate is the corresponding row tensor
with identity matrices on all the other coordinates. -/
theorem apply1_rowTensor {rows : ℕ} (r : Fin rows) (M : Matrix Bool Bool ℂ) (u : QState rows) :
    apply1 M r u = rowTensor (cvqcPrivate5_onlyRow r M) *ᵥ u := by
  funext x
  let e : Bool ↪ Qubits rows := ⟨Function.update x r, fun a b h => by simpa only [Function.update_self] using congrFun h r⟩
  let good (y : Qubits rows) := ∀ i, i ≠ r → y i = x i
  have hCover : (Finset.univ : Finset Bool).map e = Finset.univ.filter good := by
    ext y
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a,rfl⟩ i hi
      exact Function.update_of_ne hi a x
    · intro h
      refine ⟨y r,funext fun i => ?_⟩
      by_cases hi : i = r
      · subst i
        exact Function.update_self _ _ _
      · exact (Function.update_of_ne hi _ _).trans (h i hi).symm
  let f (y : Qubits rows) := M (x r) (y r) * u y
  calc
    _ = ∑ y ∈ (Finset.univ : Finset Bool).map e, f y := by
      rw [Finset.sum_map]
      change (∑ a : Bool, M (x r) a * u (Function.update x r a)) =
        ∑ a : Bool, M (x r) ((Function.update x r a) r) * u (Function.update x r a)
      simp only [Function.update_self]
    _ = _ := by
      rw [hCover, Finset.sum_filter, Matrix.mulVec, dotProduct]
      apply Finset.sum_congr rfl
      intro y _
      rw [cvqcPrivate5_onlyRow_entry]
      by_cases h : good y <;> simp [good, f, h]

/-- Applying the designated local matrices once each, in the stated row
order, gives the tensor of those matrices on all processed rows. -/
theorem rowSweep_eq_rowTensor {rows : ℕ} (M : Fin rows → Matrix Bool Bool ℂ)
    (rs : List (Fin rows)) (hRows : rs.Nodup) (u : QState rows) :
    rs.foldl (fun φ r => apply1 (M r) r φ) u =
      rowTensor (fun i => if i ∈ rs then M i else 1) *ᵥ u := by
  induction rs using List.reverseRecOn with
  | nil => simp [rowTensor_one]
  | append_singleton xs r ih =>
    have hs := List.nodup_append.mp hRows
    have hr : r ∉ xs := fun h => hs.2.2 r h r List.mem_cons_self rfl
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, ih hs.1, apply1_rowTensor, Matrix.mulVec_mulVec, rowTensor_mul]
    congr 2
    funext j
    by_cases he : j = r
    · subst j
      simp [cvqcPrivate5_onlyRow, hr]
    · simp [cvqcPrivate5_onlyRow, he]

theorem allRows_eq_rowTensor {rows : ℕ} (M : Fin rows → Matrix Bool Bool ℂ) (u : QState rows) :
    (List.finRange rows).foldl (fun φ r => apply1 (M r) r φ) u = rowTensor M *ᵥ u := by
  rw [rowSweep_eq_rowTensor M _ (List.nodup_finRange _)]
  simp only [List.mem_finRange, if_true]

/-- The terminal command leaves the original X bit and the computed
Pauli Z bit in the actual ordered output rows. -/
def terminalPauli {rows : ℕ} (keys : Fin rows → RealCopyWireKey) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  rowTensor fun i => pauliX ^ (keys i).1.val * pauliZ ^ (downgradePhase (keys i).1 (keys i).2).val

def terminalPhase {rows : ℕ} (keys : Fin rows → RealCopyWireKey) : Matrix (Qubits rows) (Qubits rows) ℂ :=
  rowTensor fun i => gateT ^ (downgradeCommand (keys i).1 (keys i).2).val

theorem terminalPhase_transport {rows : ℕ} (keys : Fin rows → RealCopyWireKey) :
    ∃ a : ℂ, ‖a‖ = 1 ∧ terminalPhase keys * realCopyRowPad keys = a • terminalPauli keys := by
  choose c hC hKey using fun i => padDowngrade (keys i).1 (keys i).2
  refine ⟨∏ i, c i, by simp only [Complex.norm_prod,hC,Finset.prod_const_one],?_⟩
  simp only [terminalPhase, realCopyRowPad, realCopyWirePad, terminalPauli, rowTensor_mul, hKey, rowTensor_smul]

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealMovingRegister


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

noncomputable section

namespace MBQCRegister

variable {rows n : ℕ}

/-- Unused graph wires and past message and measurement coordinates
surround the current, possibly entangled, live column. -/
def outside (addr : Fin rows ↪ Fin n) : Finset (Fin n) := Finset.univ.filter (fun q => q ∉ Set.range addr)

@[simp] theorem mem_outside (addr : Fin rows ↪ Fin n) (q : Fin n) :
    q ∈ outside addr ↔ q ∉ Set.range addr := by simp [outside]

def state (addr : Fin rows ↪ Fin n) (u : QState rows) (ket : Fin n → Bool → ℂ) : QState n :=
  fun x => u (x ∘ addr) * ∏ q ∈ outside addr, ket q (x q)

def move (addr : Fin rows ↪ Fin n) (row : Fin rows) (right : Fin n) (hRight : right ∈ outside addr) :
    Fin rows ↪ Fin n where
  toFun := Function.update (fun i => addr i) row right
  inj' := by
    intro i j h
    have hOut := (mem_outside addr right).mp hRight
    by_cases hi : i = row <;> by_cases hj : j = row
    · exact hi.trans hj.symm
    · subst i
      simp only [Function.update_self, Function.update_of_ne hj] at h
      exact False.elim (hOut ⟨j,h.symm⟩)
    · subst j
      simp only [Function.update_self, Function.update_of_ne hi] at h
      exact False.elim (hOut ⟨i,h⟩)
    · exact addr.injective (by simpa only [Function.update_of_ne hi, Function.update_of_ne hj] using h)

private theorem cvqcPrivate6_outside_move (addr : Fin rows ↪ Fin n) (row : Fin rows) (right : Fin n) (hRight : right ∈ outside addr) :
    outside (move addr row right hRight) = insert (addr row) ((outside addr).erase right) := by
  have hOut := (mem_outside addr right).mp hRight
  ext q
  simp only [mem_outside, Finset.mem_insert, Finset.mem_erase]
  by_cases hq : q = addr row
  · subst q
    change ¬ (∃ i, Function.update (fun i => addr i) row right i = addr row) ↔ _
    rw [eq_self_iff_true, true_or]
    refine iff_true_intro (fun ⟨i,hi⟩ => ?_)
    by_cases hr : i = row
    · subst i
      rw [Function.update_self] at hi
      exact hOut ⟨row,hi.symm⟩
    · rw [Function.update_of_ne hr] at hi
      exact hr (addr.injective hi)
  · constructor
    · intro h
      refine Or.inr ⟨fun he => h ⟨row,?_⟩,?_⟩
      · change Function.update (fun i => addr i) row right row = q
        simpa only [Function.update_self] using he.symm
      rintro ⟨i,hi⟩
      have hne : i ≠ row := fun he => hq (he ▸ hi.symm)
      apply h
      refine ⟨i,?_⟩
      change Function.update (fun i => addr i) row right i = q
      simpa only [Function.update_of_ne hne] using hi
    · intro h ⟨i,hi⟩
      obtain ⟨hr,hOld⟩ := h.resolve_left hq
      change Function.update (fun i => addr i) row right i = q at hi
      by_cases he : i = row
      · subst i
        rw [Function.update_self] at hi
        exact hr hi.symm
      · rw [Function.update_of_ne he] at hi
        exact hOld ⟨i,hi⟩

private theorem cvqcPrivate6_missing_mask {q : Fin n} (w : List (Fin n)) (packet : Str) (h : q ∉ w) :
    xmask w (padEnc packet) q = false := by
  simp only [xmask, List.any_eq_false]
  intro j _
  have hGet : w.get j ≠ q := fun he => h (he ▸ List.get_mem w j)
  simpa only [decide_eq_false hGet, Bool.false_and] using Bool.false_ne_true

theorem loadX_state (addr : Fin rows ↪ Fin n) (u : QState rows) (ket : Fin n → Bool → ℂ)
    (w : List (Fin n)) (packet : Str) (hOutside : ∀ i, addr i ∉ w) :
    loadX w (padEnc packet) (state addr u ket) = state addr u (TrapCopy.loadKets w packet ket) := by
  funext x
  have h : (fun q => xor (x q) (xmask w (padEnc packet) q)) ∘ addr = x ∘ addr := by
    funext i
    change xor (x (addr i)) (xmask w (padEnc packet) (addr i)) = x (addr i)
    rw [cvqcPrivate6_missing_mask w packet (hOutside i), Bool.xor_false]
  simp only [loadX, state, h, TrapCopy.loadKets]

theorem zero_of_basisFactor (addr : Fin rows ↪ Fin n) (u : QState rows) (ket : Fin n → Bool → ℂ) (x : Qubits n)
    (q : Fin n) (hq : q ∈ outside addr) (hKet : ket q = Pi.single false (1 : ℂ)) (hψ : state addr u ket x ≠ 0) :
    x q = false := by
  by_contra hn
  apply hψ
  unfold state
  rw [← Finset.prod_erase_mul _ _ hq, hKet, Pi.single_apply, if_neg hn, mul_zero, mul_zero]

theorem apply1_state (addr : Fin rows ↪ Fin n) (r : Fin rows) (M : Matrix Bool Bool ℂ)
    (u : QState rows) (ket : Fin n → Bool → ℂ) :
    apply1 M (addr r) (state addr u ket) = state addr (apply1 M r u) ket := by
  funext x
  simp only [apply1,state,Finset.sum_mul,Function.comp_apply]
  apply Finset.sum_congr rfl
  intro a _
  have hAddr : (Function.update x (addr r) a : Qubits n) ∘ addr = Function.update (x ∘ addr) r a := by
    funext i
    by_cases hi : i = r
    · subst i
      simp
    · have h := fun he => hi (addr.injective he)
      simp only [Function.comp_apply,Function.update_of_ne hi,Function.update_of_ne h]
  have hOther : (∏ q ∈ outside addr, ket q (Function.update x (addr r) a q)) =
      ∏ q ∈ outside addr, ket q (x q) := by
    apply Finset.prod_congr rfl
    intro q hq
    rw [Function.update_of_ne (fun h => (mem_outside _ _).mp hq ⟨r,h.symm⟩)]
  rw [hAddr,hOther,mul_assoc]

/-- All vertical gates are diagonal in the live address basis. The
spectator product is literally unchanged under the matching. -/
theorem vertical_state (addr : Fin rows ↪ Fin n) (r s : Fin rows) (h : r ≠ s)
    (u : QState rows) (ket : Fin n → Bool → ℂ) :
    runLayered (mbqcVerticalRound (addr r) (addr s) (fun he => h (addr.injective he))).circ
        (state addr u ket) = state addr (runLayered (mbqcVerticalRound r s h).circ u) ket := by
  funext x
  rw [mbqcVerticalRound_run]
  unfold state
  rw [mbqcVerticalRound_run]
  change _ = (if (x (addr r) && x (addr s)) then -u (x ∘ addr) else u (x ∘ addr)) * _
  split <;> simp

/-- Physical horizontal teleportation on an entangled live column.
It replaces the row address by the successor, applies the exact
ciphertext branch to that row, and saves the old raw result. -/
theorem horizontal_move (P : MBQCHorizontalPorts n) (site : RealTeleportSite) (mask : Bool)
    (hm : site.mask = (mask.toNat : ZMod 2))
    (addr : Fin rows ↪ Fin n) (row : Fin rows) (hLeft : addr row = P.left) (hRight : P.right ∈ outside addr)
    (u : QState rows) (ket : Fin n → Bool → ℂ)
    (hScratch : P.scratch ∈ outside addr) (hScratchZero : ket P.scratch = Pi.single false (1 : ℂ))
    (hMessage : ∀ j, P.message j ∈ outside addr) (hMessageZero : ∀ j, ket (P.message j) = Pi.single false (1 : ℂ))
    (hSuccessor : ket P.right = site.freshCiphertext) :
    let δ := mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase) (site.rightBit,site.rightPhase) mask
    let packet := List.ofFn (phaseBits δ)
    let nextAddr := move addr row P.right hRight
    let next := Function.update (TrapCopy.loadKets P.step.inW packet ket) P.left (Pi.single site.report (1 : ℂ))
    project P.step.outW (fun _ => site.report)
      (runLayered P.step.circ (loadX P.step.inW (padEnc packet) (state addr u ket))) =
      state nextAddr (apply1 site.ciphertextBranch row u) next := by
  let δ := mbqcHorizontalInstruction (.real site.angle) (site.leftBit,site.leftPhase) (site.rightBit,site.rightPhase) mask
  let packet := List.ofFn (phaseBits δ)
  let loaded := TrapCopy.loadKets P.step.inW packet ket
  let nextAddr := move addr row P.right hRight
  let next := Function.update loaded P.left (Pi.single site.report (1 : ℂ))
  let S := (outside addr).erase P.right
  let spectator (x : Qubits n) : ℂ := ∏ q ∈ S, loaded q (x q)
  have hOutside (i : Fin rows) : addr i ∉ P.step.inW := by
    change addr i ∉ List.ofFn P.message
    rw [List.mem_ofFn]
    rintro ⟨j,hj⟩
    exact (mem_outside _ _).mp (hMessage j) ⟨i,hj.symm⟩
  have hFresh (x : Qubits n) (hx : state addr u ket x ≠ 0) :
      x P.scratch = false ∧ ∀ j, x (P.message j) = false :=
    ⟨zero_of_basisFactor addr u ket x _ hScratch hScratchZero hx,
      fun j => zero_of_basisFactor addr u ket x _ (hMessage j) (hMessageZero j) hx⟩
  have hReport (x : Qubits n) :
      (∀ j : Fin P.step.outW.length, x (P.step.outW.get j) = site.report) ↔ x P.left = site.report := by
    change (∀ j : Fin ([P.left] : List (Fin n)).length, x ([P.left].get j) = site.report) ↔ _
    exact ⟨fun h => h 0, fun h j => by fin_cases j; exact h⟩
  have hOld (q : Fin n) (hq : q ∈ S) : q ≠ P.left := fun h => (mem_outside _ _).mp (Finset.mem_erase.mp hq).2
    ⟨row,hLeft.trans h.symm⟩
  have hFreeze (x : Qubits n) (a : Bool) : spectator (Function.update x P.left a) = spectator x := by
    unfold spectator
    apply Finset.prod_congr rfl
    intro q hq
    rw [Function.update_of_ne (hOld q hq)]
  have hRightLoaded : loaded P.right = site.freshCiphertext := by
    refine (TrapCopy.loadKets_outside _ _ _ ?_).trans hSuccessor
    change P.right ∉ List.ofFn P.message
    rw [List.mem_ofFn]
    exact fun ⟨j,hj⟩ => P.messageRight j hj
  have hInput (x : Qubits n) : loadX P.step.inW (padEnc packet) (state addr u ket) x =
      (spectator x * u (x ∘ addr)) * site.freshCiphertext (x P.right) := by
    rw [loadX_state addr u ket P.step.inW packet hOutside]
    unfold state
    rw [← Finset.prod_erase_mul _ _ hRight]
    change u (x ∘ addr) * (spectator x * loaded P.right (x P.right)) = _
    rw [hRightLoaded]
    ring
  have hNext (x : Qubits n) : (∏ q ∈ outside nextAddr, next q (x q)) =
      (if x P.left = site.report then 1 else 0) * spectator x := by
    have hMoved : outside nextAddr = insert P.left S := by
      rw [show nextAddr = move addr row P.right hRight from rfl, cvqcPrivate6_outside_move, hLeft]
    rw [hMoved, Finset.prod_insert (fun hq => hOld P.left hq rfl)]
    have he : (∏ q ∈ S, next q (x q)) = spectator x := by
      apply Finset.prod_congr rfl
      intro q hq
      simp only [next, Function.update_of_ne (hOld q hq)]
    simp only [he, next, Function.update_self, Pi.single_apply]
  funext x
  unfold project
  rw [if_congr (hReport x) rfl rfl]
  change _ = (apply1 site.ciphertextBranch row u) (x ∘ nextAddr) * ∏ q ∈ outside nextAddr, next q (x q)
  rw [hNext]
  by_cases hx : x P.left = site.report
  · rw [if_pos hx, if_pos hx, one_mul]
    exact (P.ciphertextReply_move site mask hm (state addr u ket) hFresh addr row hLeft u spectator hFreeze hInput x hx).trans (mul_comm _ _)
  · rw [if_neg hx, if_neg hx, zero_mul, mul_zero]

end MBQCRegister

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapHorizontalSweep


set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Matrix Classical

noncomputable section

namespace HorizontalSweep

variable {rows cols n : ℕ}

def successor (column : Fin cols) (hNext : column.val + 1 < cols) : Fin cols :=
  ⟨column.val+1,hNext⟩

def ports (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (hNext : column.val+1 < cols)
    (row : Fin rows) : MBQCHorizontalPorts n :=
  L.horizontalPorts row column (successor column hNext) (fun h => by
    have he := congrArg Fin.val h
    change column.val = column.val + 1 at he
    omega)

def message (B : MBQCCopyReplay) (column : Fin cols) (row : Fin rows) : Str :=
  List.ofFn (phaseBits (B.horizontalMessage row.val column.val))

def accepted (B : MBQCCopyReplay) (column : Fin cols) (row : Fin rows) : Bool :=
  (mbqcHorizontalResult (B.choice.mode row.val column.val) (B.horizontalKey row.val column.val)
    (B.initial row.val (column.val+1)) (B.mask row.val column.val) (B.report row.val column.val)).2

def outputKet (B : MBQCCopyReplay) (color : Bool) (column : Fin cols)
    (hNext : column.val+1 < cols) (row : Fin rows) : Bool → ℂ :=
  encryptedVertex (B.enteringKey row.val (column.val+1)) (checkedVertex color (row,successor column hNext))

def nextKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool) (column : Fin cols)
    (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (row : Fin rows) : Fin n → Bool → ℂ :=
  let P := ports L column hNext row
  Function.update (Function.update (loadKets P.step.inW (message B column row) ket) P.right
    (outputKet B color column hNext row)) P.left (Pi.single (B.report row.val column.val) (1 : ℂ))

def response (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (hNext : column.val+1 < cols) (ψ : QState n) (row : Fin rows) : QState n :=
  let P := ports L column hNext row
  project P.step.outW (fun _ => B.report row.val column.val)
    (runLayered P.step.circ (loadX P.step.inW (padEnc (message B column row)) ψ))

theorem response_smul (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (hNext : column.val+1 < cols) (c : ℂ) (ψ : QState n) (row : Fin rows) :
    response L B column hNext (c • ψ) row = c • response L B column hNext ψ row := by
  have hLoad : loadX (ports L column hNext row).step.inW (padEnc (message B column row)) (c • ψ) =
      c • loadX (ports L column hNext row).step.inW (padEnc (message B column row)) ψ := rfl
  dsimp only [response]
  rw [hLoad, ← nativeCircuitLinear_apply, map_smul, nativeCircuitLinear_apply]
  funext x
  simp only [project, Pi.smul_apply, smul_eq_mul]
  split <;> simp

private theorem cvqcPrivate7_nextKets_outside (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    (row : Fin rows) (q : Fin n) (hLeft : q ≠ (ports L column hNext row).left)
    (hRight : q ≠ (ports L column hNext row).right) (hMessage : q ∉ (ports L column hNext row).step.inW) :
    nextKets L B color column hNext ket row q = ket q := by
  simp only [nextKets, Function.update_of_ne hLeft, Function.update_of_ne hRight]
  exact loadKets_outside _ _ _ hMessage

private theorem cvqcPrivate7_nextKets_data_otherRow (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column c : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    {row r : Fin rows} (hRow : r ≠ row) :
    nextKets L B color column hNext ket row (L.data (r,c)) = ket (L.data (r,c)) := by
  apply cvqcPrivate7_nextKets_outside
  · intro h
    exact hRow (congrArg Prod.fst (L.data.injective h))
  · intro h
    exact hRow (congrArg Prod.fst (L.data.injective h))
  · change L.data (r,c) ∉ List.ofFn _
    rw [List.mem_ofFn]
    rintro ⟨j,h⟩
    exact L.separate _ _ h.symm

private theorem cvqcPrivate7_nextKets_work_otherRow (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    {row r : Fin rows} (hRow : r ≠ row) (j : Fin 7) :
    nextKets L B color column hNext ket row (L.work ((r,column),j)) = ket (L.work ((r,column),j)) := by
  apply cvqcPrivate7_nextKets_outside
  · exact (L.separate _ _).symm
  · exact (L.separate _ _).symm
  · change L.work ((r,column),j) ∉ List.ofFn _
    rw [List.mem_ofFn]
    rintro ⟨i,h⟩
    exact hRow ((congrArg (fun p => p.1.1) (L.work.injective h)).symm)

def ready (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool) (column : Fin cols)
    (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (row : Fin rows) : Prop :=
  ket (L.data (row,column)) = encryptedVertex (B.horizontalKey row.val column.val) (checkedVertex color (row,column)) ∧
  ket (L.data (row,successor column hNext)) =
    encryptedVertex (B.initial row.val (column.val+1)) (checkedVertex color (row,successor column hNext)) ∧
  ∀ j : Fin 7, ket (L.work ((row,column),j)) = Pi.single false (1 : ℂ)

private theorem cvqcPrivate7_ready_nextKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    {row r : Fin rows} (hRow : r ≠ row) (hReady : ready L B color column hNext ket r) :
    ready L B color column hNext (nextKets L B color column hNext ket row) r := by
  obtain ⟨hLeft,hRight,hWorkspace⟩ := hReady
  exact ⟨(cvqcPrivate7_nextKets_data_otherRow L B color column column hNext ket hRow).trans hLeft,
    (cvqcPrivate7_nextKets_data_otherRow L B color column (successor column hNext) hNext ket hRow).trans hRight,
    fun j => (cvqcPrivate7_nextKets_work_otherRow L B color column hNext ket hRow j).trans (hWorkspace j)⟩

private theorem cvqcPrivate7_nextKets_output (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (color : Bool) (column : Fin cols) (hNext : column.val+1 < cols) (ket : Fin n → Bool → ℂ)
    (row : Fin rows) : nextKets L B color column hNext ket row (L.data (row,successor column hNext)) =
      outputKet B color column hNext row := by
  let P := ports L column hNext row
  change Function.update (Function.update _ P.right _) P.left _ P.right = _
  rw [Function.update_of_ne P.leftRight.symm, Function.update_self]

/-- Exact fixed-report trajectory for a native horizontal trap sweep.
Each row uses its literal verifier command. Every rejected checked
report sets the common branch factor to zero. -/
theorem run_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (hChoice : B.choice = .trap color) (column : Fin cols) (hNext : column.val+1 < cols)
    (rs : List (Fin rows)) (hRows : rs.Nodup) (ket : Fin n → Bool → ℂ)
    (hReady : ∀ row ∈ rs, ready L B color column hNext ket row) :
    let final := rs.foldl (nextKets L B color column hNext) ket
    ∃ c : ℂ, (∀ row ∈ rs, accepted B column row = false → c = 0) ∧
      rs.foldl (response L B column hNext) (wireProduct ket) = c • wireProduct final ∧
      (∀ row ∈ rs, final (L.data (row,successor column hNext)) = outputKet B color column hNext row) ∧
      ∀ q : Fin n, (∀ row ∈ rs, q ≠ (ports L column hNext row).left ∧
        q ≠ (ports L column hNext row).right ∧ q ∉ (ports L column hNext row).step.inW) → final q = ket q := by
  induction rs generalizing ket with
  | nil => exact ⟨1,by simp,by simp,by simp,by simp⟩
  | cons row rs ih =>
    let next := nextKets L B color column hNext ket row
    have hRow : ∀ j ∈ rs, j ≠ row := fun j hj he => (List.nodup_cons.mp hRows).1 (he ▸ hj)
    obtain ⟨hLeft,hRight,hWork⟩ := hReady row List.mem_cons_self
    obtain ⟨c,hC,hState⟩ := brickworkHorizontalProduct L B color hChoice row.isLt hNext ket hLeft hRight hWork
    have hState' : response L B column hNext (wireProduct ket) row = c • wireProduct next := hState
    have hC' : accepted B column row = false → c = 0 := hC
    obtain ⟨d,hD,hTail,hOut,hOutside⟩ := ih (List.nodup_cons.mp hRows).2 next
      fun j hj => cvqcPrivate7_ready_nextKets L B color column hNext ket (hRow j hj) (hReady j (List.mem_cons_of_mem _ hj))
    refine ⟨c*d,?_,?_,?_,?_⟩
    · intro j hj hReject
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hC' hReject, zero_mul]
      · rw [hD j hj hReject, mul_zero]
    · simp only [List.foldl_cons, hState']
      have hScale (rs : List (Fin rows)) (φ : QState n) :
          rs.foldl (response L B column hNext) (c • φ) = c • rs.foldl (response L B column hNext) φ := by
        induction rs generalizing φ with
        | nil => rfl
        | cons j rs hs => simp only [List.foldl_cons, response_smul, hs]
      rw [hScale, hTail, smul_smul]
    · intro j hj
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hj with rfl | hj
      · rw [hOutside]
        · exact cvqcPrivate7_nextKets_output L B color column hNext ket j
        · intro i hi
          refine ⟨?_,?_,?_⟩
          · intro he
            exact hRow i hi ((congrArg Prod.fst (L.data.injective he)).symm)
          · intro he
            exact hRow i hi ((congrArg Prod.fst (L.data.injective he)).symm)
          · change L.data (j,successor column hNext) ∉ List.ofFn _
            rw [List.mem_ofFn]
            rintro ⟨k,h⟩
            exact L.separate _ _ h.symm
      · exact hOut j hj
    · intro q hq
      rw [List.foldl_cons, hOutside q (fun j hj => hq j (List.mem_cons_of_mem _ hj))]
      obtain ⟨hl,hr,hm⟩ := hq row List.mem_cons_self
      exact cvqcPrivate7_nextKets_outside L B color column hNext ket row q hl hr hm

end HorizontalSweep

end

end QSampVerif.TrapCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapVerticalSweep


set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity MBQCCopyReplay
open scoped Matrix Classical

noncomputable section

namespace VerticalSweep

variable {rows cols n : ℕ}

/-- A matched edge in a single column with its in-bounds lower endpoint. -/
abbrev Pair (rows : ℕ) (column : ℕ) := { row : ℕ // row + 1 < rows ∧ brickworkVertical row column = true }

def upper {column : ℕ} (p : Pair rows column) : Fin rows := ⟨p.val,Nat.lt_of_succ_lt p.property.1⟩

def lower {column : ℕ} (p : Pair rows column) : Fin rows := ⟨p.val+1,p.property.1⟩

private theorem cvqcPrivate8_endpoints_disjoint {column : ℕ} {p q : Pair rows column} (h : p ≠ q) :
    upper p ≠ upper q ∧ upper p ≠ lower q ∧ lower p ≠ upper q ∧ lower p ≠ lower q := by
  refine ⟨?_,?_,?_,?_⟩
  · exact fun he => h (Subtype.ext (congrArg Fin.val he))
  · intro he
    have hVal : p.val = q.val+1 := congrArg Fin.val he
    have hp := verticalMate_upper p.property.1 p.property.2
    have hq := verticalMate_lower (rows := rows) q.property.2
    rw [hVal, hq] at hp
    simp only [Option.some.injEq] at hp
    omega
  · intro he
    have hVal : p.val+1 = q.val := congrArg Fin.val he
    have hp := verticalMate_lower (rows := rows) p.property.2
    have hq := verticalMate_upper q.property.1 q.property.2
    rw [← hVal, hp] at hq
    simp only [Option.some.injEq] at hq
    omega
  · intro he
    apply h
    apply Subtype.ext
    have hVal : p.val+1 = q.val+1 := congrArg Fin.val he
    omega

def round (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (p : Pair rows column.val) : RoundStep n :=
  L.edgeStep (.vertical p.val column.val) ⟨Nat.lt_of_succ_lt p.property.1,column.isLt,p.property.1,column.isLt⟩

def liveKet (B : MBQCCopyReplay) (color : Bool) (column : Fin cols) (row : Fin rows) : Bool → ℂ :=
  encryptedVertex (B.enteringKey row.val column.val) (checkedVertex color (row,column))

def matchedKet (B : MBQCCopyReplay) (color : Bool) (column : Fin cols) (row : Fin rows) : Bool → ℂ :=
  encryptedVertex (B.horizontalKey row.val column.val) (checkedVertex color (row,column))

def nextKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool) (column : Fin cols)
    (ket : Fin n → Bool → ℂ) (p : Pair rows column.val) : Fin n → Bool → ℂ :=
  Function.update
    (Function.update ket (L.data (lower p,column)) (matchedKet B color column (lower p)))
    (L.data (upper p,column)) (matchedKet B color column (upper p))

def response (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (ψ : QState n)
    (p : Pair rows column.val) : QState n :=
  runLayered (round L column p).circ ψ

private theorem cvqcPrivate8_applyOutside (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) (p : Pair rows column.val) (q : Fin n)
    (hu : q ≠ L.data (upper p,column)) (hl : q ≠ L.data (lower p,column)) :
    nextKets L B color column ket p q = ket q := by simp only [nextKets, Function.update_of_ne hu, Function.update_of_ne hl]

private theorem cvqcPrivate8_applyUpper (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) (p : Pair rows column.val) :
    nextKets L B color column ket p (L.data (upper p,column)) = matchedKet B color column (upper p) :=
  Function.update_self _ _ _

private theorem cvqcPrivate8_applyLower (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) (p : Pair rows column.val) :
    nextKets L B color column ket p (L.data (lower p,column)) = matchedKet B color column (lower p) := by
  have hd : L.data (lower p,column) ≠ L.data (upper p,column) := by
    intro he
    have h := congrArg (fun u => u.1.val) (L.data.injective he)
    change p.val+1 = p.val at h
    omega
  simp only [nextKets, Function.update_of_ne hd, Function.update_self]

private theorem cvqcPrivate8_dataOther (L : MBQCQuantumGrid rows cols n) (column : Fin cols) {p q : Pair rows column.val} (h : p ≠ q) :
    (L.data (upper p,column) ≠ L.data (upper q,column) ∧ L.data (upper p,column) ≠ L.data (lower q,column)) ∧
    (L.data (lower p,column) ≠ L.data (upper q,column) ∧ L.data (lower p,column) ≠ L.data (lower q,column)) := by
  obtain ⟨huu,hul,hlu,hll⟩ := cvqcPrivate8_endpoints_disjoint h
  exact ⟨⟨fun he => huu (congrArg Prod.fst (L.data.injective he)),fun he => hul (congrArg Prod.fst (L.data.injective he))⟩,
    ⟨fun he => hlu (congrArg Prod.fst (L.data.injective he)),fun he => hll (congrArg Prod.fst (L.data.injective he))⟩⟩

private theorem cvqcPrivate8_foldResponse_smul (L : MBQCQuantumGrid rows cols n) (column : Fin cols)
    (ps : List (Pair rows column.val)) (c : ℂ) (ψ : QState n) :
    ps.foldl (response L column) (c • ψ) = c • ps.foldl (response L column) ψ := by
  induction ps generalizing ψ with
  | nil => rfl
  | cons p ps ih =>
    have hStep : response L column (c • ψ) p = c • response L column ψ p := by
      simp only [response, ← nativeCircuitLinear_apply, map_smul]
    simp only [List.foldl_cons, hStep, ih]

/-- The complete native vertical matching has unit-modulus product
transport, changing the replay keys on precisely the matched endpoints. -/
theorem run_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (column : Fin cols) (ps : List (Pair rows column.val)) (hp : ps.Nodup)
    (ket : Fin n → Bool → ℂ)
    (hReady : ∀ p ∈ ps, ket (L.data (upper p,column)) = liveKet B color column (upper p) ∧
      ket (L.data (lower p,column)) = liveKet B color column (lower p)) :
    let final := ps.foldl (nextKets L B color column) ket
    ∃ c : ℂ, ‖c‖ = 1 ∧ ps.foldl (response L column) (wireProduct ket) = c • wireProduct final ∧
      (∀ p ∈ ps, final (L.data (upper p,column)) = matchedKet B color column (upper p) ∧
        final (L.data (lower p,column)) = matchedKet B color column (lower p)) ∧
      ∀ q : Fin n, (∀ p ∈ ps, q ≠ L.data (upper p,column) ∧ q ≠ L.data (lower p,column)) → final q = ket q := by
  induction ps generalizing ket with
  | nil => exact ⟨1,by simp,by simp,by simp,by simp⟩
  | cons p ps ih =>
    let next := nextKets L B color column ket p
    have hDifferent (q : Pair rows column.val) (hq : q ∈ ps) : q ≠ p :=
      fun he => (List.nodup_cons.mp hp).1 (he ▸ hq)
    obtain ⟨hu, hl⟩ := hReady p List.mem_cons_self
    obtain ⟨c,hC,hStep⟩ := brickworkVerticalProduct L B hRows color p.property.1 column.isLt p.property.2 ket hu hl
    have hStep' : response L column (wireProduct ket) p = c • wireProduct next := hStep
    obtain ⟨d,hD,hTail,hTouched,hOutside⟩ := ih (List.nodup_cons.mp hp).2 next (fun q hq => by
      obtain ⟨⟨huu,hul⟩,⟨hlu,hll⟩⟩ := cvqcPrivate8_dataOther L column (hDifferent q hq)
      have hr := hReady q (List.mem_cons_of_mem _ hq)
      exact ⟨(cvqcPrivate8_applyOutside L B color column ket p _ huu hul).trans hr.1,
        (cvqcPrivate8_applyOutside L B color column ket p _ hlu hll).trans hr.2⟩)
    refine ⟨c*d,by simp [hC,hD],?_,?_,?_⟩
    · rw [List.foldl_cons, hStep', cvqcPrivate8_foldResponse_smul, hTail, smul_smul]
      rfl
    · intro q hq
      rw [List.foldl_cons]
      rcases List.mem_cons.mp hq with rfl | hq
      · exact ⟨(hOutside _ (fun k hk => (cvqcPrivate8_dataOther L column (hDifferent k hk).symm).1)).trans
          (cvqcPrivate8_applyUpper L B color column ket q),
          (hOutside _ (fun k hk => (cvqcPrivate8_dataOther L column (hDifferent k hk).symm).2)).trans
          (cvqcPrivate8_applyLower L B color column ket q)⟩
      · exact hTouched q hq
    · intro q hq
      rw [List.foldl_cons, hOutside q (fun k hk => hq k (List.mem_cons_of_mem _ hk))]
      exact cvqcPrivate8_applyOutside L B color column ket p q (hq p List.mem_cons_self).1 (hq p List.mem_cons_self).2

end VerticalSweep

end

end QSampVerif.TrapCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCRealHorizontalSweep


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity MBQCPadWord
open scoped Classical

noncomputable section

namespace MBQCRealHorizontal

open TrapCopy.HorizontalSweep (ports successor message response)

variable {rows cols n : ℕ}

def site (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8) (column : Fin cols) (r : Fin rows) : RealTeleportSite where
  angle := angle r.val column.val
  mask := (B.mask r.val column.val).toNat
  leftBit := (B.horizontalKey r.val column.val).1
  leftPhase := (B.horizontalKey r.val column.val).2
  rightBit := (B.initial r.val (column.val+1)).1
  rightPhase := (B.initial r.val (column.val+1)).2
  report := B.report r.val column.val

def address (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols)
    (done : Finset (Fin rows)) : Fin rows ↪ Fin n where
  toFun r := L.data (r,if r ∈ done then successor column h else column)
  inj' := fun _ _ he => congrArg Prod.fst (L.data.injective he)

private theorem cvqcPrivate9_address_work_outside (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols)
    (done : Finset (Fin rows)) (w : (Fin rows × Fin cols) × Fin 7) :
    L.work w ∈ MBQCRegister.outside (address L column h done) := by
  rw [MBQCRegister.mem_outside]
  rintro ⟨r,he⟩
  exact L.separate _ _ he

private theorem cvqcPrivate9_address_successor_outside (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols)
    (done : Finset (Fin rows)) (r : Fin rows) (hr : r ∉ done) :
    L.data (r,successor column h) ∈ MBQCRegister.outside (address L column h done) := by
  rw [MBQCRegister.mem_outside]
  rintro ⟨q,he⟩
  have he' := L.data.injective he
  have hq := congrArg Prod.fst he'
  change q = r at hq
  subst q
  have hc := congrArg (fun x => x.2.val) he'
  change (if r ∈ done then successor column h else column).val = column.val+1 at hc
  rw [if_neg hr] at hc
  omega

private theorem cvqcPrivate9_address_move (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (h : column.val+1 < cols)
    (done : Finset (Fin rows)) (r : Fin rows) (hr : r ∉ done) :
    MBQCRegister.move (address L column h done) r (L.data (r,successor column h))
      (cvqcPrivate9_address_successor_outside L column h done r hr) = address L column h (insert r done) := by
  apply Function.Embedding.ext
  intro i
  change Function.update (fun j => L.data (j,if j ∈ done then successor column h else column)) r
    (L.data (r,successor column h)) i = L.data (i, if i ∈ insert r done then successor column h else column)
  by_cases he : i = r
  · subst i
    simp
  · simp [Finset.mem_insert, he]

def updateKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (r : Fin rows) : Fin n → Bool → ℂ :=
  let P := ports L column h r
  Function.update (TrapCopy.loadKets P.step.inW (message B column r) ket) P.left
    (Pi.single (B.report r.val column.val) (1 : ℂ))

theorem updateKets_untouched (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (r : Fin rows) (q : Fin n)
    (hq : q ≠ (ports L column h r).left) (hw : q ∉ (ports L column h r).step.inW) :
    updateKets L B column h ket r q = ket q := by
  simp only [updateKets, Function.update_of_ne hq]
  exact TrapCopy.loadKets_outside _ _ _ hw

def Ready (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (column : Fin cols) (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) (r : Fin rows) : Prop :=
  ket (L.data (r,successor column h)) = (site B angle column r).freshCiphertext ∧
  ∀ j : Fin 7, ket (L.work ((r,column),j)) = Pi.single false (1 : ℂ)

private theorem cvqcPrivate9_ready_update (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (column : Fin cols) (h : column.val+1 < cols) (ket : Fin n → Bool → ℂ) {r q : Fin rows} (he : q ≠ r)
    (hReady : Ready L B angle column h ket q) : Ready L B angle column h (updateKets L B column h ket r) q := by
  refine ⟨(updateKets_untouched L B column h ket r _ ?_ ?_).trans hReady.1,fun j => ?_⟩
  · intro hEq
    exact he (congrArg Prod.fst (L.data.injective hEq))
  · change L.data (q,successor column h) ∉ List.ofFn _
    rw [List.mem_ofFn]
    exact fun ⟨j,he⟩ => L.separate _ _ he.symm
  · refine (updateKets_untouched L B column h ket r _ (L.separate _ _).symm ?_).trans (hReady.2 j)
    change L.work ((q,column),j) ∉ List.ofFn _
    rw [List.mem_ofFn]
    exact fun ⟨i,hEq⟩ => he ((congrArg (fun a => a.1.1) (L.work.injective hEq)).symm)

theorem response_move (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (hChoice : B.choice = .real angle) (column : Fin cols) (h : column.val+1 < cols) (done : Finset (Fin rows))
    (r : Fin rows) (hr : r ∉ done) (u : QState rows) (ket : Fin n → Bool → ℂ)
    (hReady : Ready L B angle column h ket r) :
    response L B column h (MBQCRegister.state (address L column h done) u ket) r =
      MBQCRegister.state (address L column h (insert r done)) (apply1 (site B angle column r).ciphertextBranch r u)
        (updateKets L B column h ket r) := by
  let P := ports L column h r
  let addr := address L column h done
  let a := site B angle column r
  have hLeft : addr r = P.left := by
    change L.data (r, if r ∈ done then successor column h else column) = L.data (r,column)
    rw [if_neg hr]
  have hRight : P.right ∈ MBQCRegister.outside addr := cvqcPrivate9_address_successor_outside L column h done r hr
  have hRun := MBQCRegister.horizontal_move P a (B.mask r.val column.val) rfl addr r hLeft hRight u ket
    (cvqcPrivate9_address_work_outside L column h done ((r,column),6)) (hReady.2 6)
    (fun j => cvqcPrivate9_address_work_outside L column h done ((r,column),Fin.castLE (by decide : 6 ≤ 7) j))
    (fun j => hReady.2 (Fin.castLE (by decide : 6 ≤ 7) j)) hReady.1
  have hCmd : B.horizontalMessage r.val column.val =
      mbqcHorizontalInstruction (.real a.angle) (a.leftBit,a.leftPhase) (a.rightBit,a.rightPhase)
        (B.mask r.val column.val) := by
    unfold MBQCCopyReplay.horizontalMessage
    rw [hChoice]
    rfl
  simp only [response, updateKets, message, hCmd]
  rw [← cvqcPrivate9_address_move L column h done r hr]
  exact hRun

/-- A whole horizontal row schedule acts on the entangled live column
by its ciphertext branch matrices, in order, and keeps the full raw
report and workspace fibers. -/
theorem run (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (angle : ℕ → ℕ → ZMod 8)
    (hChoice : B.choice = .real angle) (column : Fin cols) (h : column.val+1 < cols)
    (rs : List (Fin rows)) (hn : rs.Nodup) (done : Finset (Fin rows))
    (hDone : ∀ r ∈ rs, r ∉ done) (u : QState rows) (ket : Fin n → Bool → ℂ)
    (hReady : ∀ r ∈ rs, Ready L B angle column h ket r) :
    rs.foldl (response L B column h) (MBQCRegister.state (address L column h done) u ket) =
      MBQCRegister.state (address L column h (done ∪ rs.toFinset))
        (rs.foldl (fun φ r => apply1 (site B angle column r).ciphertextBranch r φ) u)
        (rs.foldl (updateKets L B column h) ket) := by
  induction rs generalizing done u ket with
  | nil => simp
  | cons r rs ih =>
    have hr : r ∉ done := hDone r List.mem_cons_self
    have hDifferent (j : Fin rows) (hj : j ∈ rs) : j ≠ r :=
      fun he => (List.nodup_cons.mp hn).1 (he ▸ hj)
    have hDst : insert r done ∪ rs.toFinset = done ∪ (r::rs).toFinset := by
      ext j
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons]
      tauto
    simp only [List.foldl_cons]
    rw [response_move L B angle hChoice column h done r hr u ket (hReady r List.mem_cons_self),
      ih (List.nodup_cons.mp hn).2 (insert r done) (fun j hj => by
        simp only [Finset.mem_insert, not_or]
        exact ⟨hDifferent j hj,hDone j (List.mem_cons_of_mem _ hj)⟩) _ _
        (fun j hj => cvqcPrivate9_ready_update L B angle column h ket (hDifferent j hj) (hReady j (List.mem_cons_of_mem _ hj))),
      hDst]

end MBQCRealHorizontal

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapColumn


set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity MBQCCopyReplay
open scoped Classical

noncomputable section

namespace Column

variable {rows cols n : ℕ}

def pairs (rows column : ℕ) : List (VerticalSweep.Pair rows column) :=
  let as := (List.range (rows-1)).filter (fun row => brickworkVertical row column)
  as.attach.map fun row =>
    ⟨row.val, by
      obtain ⟨hs,hv⟩ := List.mem_filter.mp row.property
      have hz := List.mem_range.mp hs
      exact ⟨by omega,hv⟩⟩

theorem pairs_mem (column : ℕ) (p : VerticalSweep.Pair rows column) : p ∈ pairs rows column := by
  let as := (List.range (rows-1)).filter (fun row => brickworkVertical row column)
  have h : p.val ∈ as := List.mem_filter.mpr ⟨List.mem_range.mpr (by have := p.property.1; omega),p.property.2⟩
  exact List.mem_map.mpr ⟨⟨p.val,h⟩, List.mem_attach _ _, Subtype.ext rfl⟩

theorem pairs_values (rows column : ℕ) :
    (pairs rows column).map (fun p => p.val) = (List.range (rows-1)).filter (fun row => brickworkVertical row column) := by
  unfold pairs
  dsimp only
  rw [List.map_map]
  simpa only [Function.comp_def, id_eq, List.map_id] using
    (List.attach_map_val (f := id) (l := (List.range (rows-1)).filter (fun row => brickworkVertical row column)))

theorem pairs_nodup (rows column : ℕ) : (pairs rows column).Nodup := by
  apply List.Nodup.of_map (fun p => p.val)
  rw [pairs_values]
  exact (List.nodup_range).filter _

theorem unmatched_none (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (column : Fin cols) (j : Fin rows)
    (h : ∀ p ∈ pairs rows column.val, j ≠ VerticalSweep.upper p ∧ j ≠ VerticalSweep.lower p) :
    verticalMate B.rows j.val column.val = none := by
  rw [hRows]
  unfold verticalMate
  split
  · rename_i hu
    obtain ⟨hj,hv⟩ := Bool.and_eq_true_iff.mp hu
    let p : VerticalSweep.Pair rows column.val := ⟨j.val,of_decide_eq_true hj,hv⟩
    exact False.elim ((h p (pairs_mem column.val p)).1 (Fin.ext rfl))
  · split
    · rename_i hl
      obtain ⟨hj,hv⟩ := Bool.and_eq_true_iff.mp hl
      have hPositive : 0 < j.val := of_decide_eq_true hj
      let p : VerticalSweep.Pair rows column.val := ⟨j.val-1,by have := j.isLt; omega,hv⟩
      exact False.elim ((h p (pairs_mem column.val p)).2 (Fin.ext (by change j.val = j.val-1+1; omega)))
    · rfl

def verticalKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  (pairs rows column.val).foldl (VerticalSweep.nextKets L B color column) ket

def verticalState (L : MBQCQuantumGrid rows cols n) (column : Fin cols) (ψ : QState n) : QState n :=
  (pairs rows column.val).foldl (VerticalSweep.response L column) ψ

/-- Fold the native vertical matching in the literal public row order.
Every wire in the input column has the verifier's post-matching key. -/
theorem vertical_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (column : Fin cols) (ket : Fin n → Bool → ℂ)
    (hLive : ∀ row, ket (L.data (row,column)) = VerticalSweep.liveKet B color column row) :
    let k := verticalKets L B color column ket
    ∃ c : ℂ, ‖c‖ = 1 ∧ verticalState L column (wireProduct ket) = c • wireProduct k ∧
      (∀ row, k (L.data (row,column)) = VerticalSweep.matchedKet B color column row) ∧
      ∀ q : Fin n, (∀ row, q ≠ L.data (row,column)) → k q = ket q := by
  obtain ⟨c,hC,hState,hPair,hOutside⟩ := VerticalSweep.run_product L B hRows color column
    (pairs rows column.val) (pairs_nodup rows column.val) ket (fun p _ => ⟨hLive _,hLive _⟩)
  refine ⟨c,hC,hState,?_,fun q hq => hOutside q (fun p _ => ⟨hq _,hq _⟩)⟩
  intro row
  by_cases hMatched : ∃ p ∈ pairs rows column.val, row = VerticalSweep.upper p ∨ row = VerticalSweep.lower p
  · obtain ⟨p,hp,rfl | rfl⟩ := hMatched
    · exact (hPair p hp).1
    · exact (hPair p hp).2
  · have hUnmatched (p : VerticalSweep.Pair rows column.val) (hp : p ∈ pairs rows column.val) :
        row ≠ VerticalSweep.upper p ∧ row ≠ VerticalSweep.lower p :=
      ⟨fun h => hMatched ⟨p,hp,Or.inl h⟩,fun h => hMatched ⟨p,hp,Or.inr h⟩⟩
    have hSame : B.horizontalKey row.val column.val = B.enteringKey row.val column.val := by
      simp only [MBQCCopyReplay.horizontalKey, unmatched_none B hRows column row hUnmatched]
    have hUnchanged := hOutside (L.data (row,column)) (fun p hp =>
      ⟨fun h => (hUnmatched p hp).1 (congrArg Prod.fst (L.data.injective h)),
        fun h => (hUnmatched p hp).2 (congrArg Prod.fst (L.data.injective h))⟩)
    exact hUnchanged.trans ((hLive row).trans (by rw [VerticalSweep.liveKet, VerticalSweep.matchedKet, hSame]))

def initialKet (B : MBQCCopyReplay) (color : Bool) (row : Fin rows) (column : Fin cols) : Bool → ℂ :=
  encryptedVertex (B.initial row.val column.val) (checkedVertex color (row,column))

/-- Besides the current live column, all future data vertices and the
current and future workspaces still carry their initial amplitudes. -/
def Ready (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) : Prop :=
  (∀ row, ket (L.data (row,column)) = VerticalSweep.liveKet B color column row) ∧
    (∀ (row : Fin rows) (c : Fin cols), column < c → ket (L.data (row,c)) = initialKet B color row c) ∧
    ∀ (row : Fin rows) c (j : Fin 7), column ≤ c → ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ)

def nextKets (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (color : Bool)
    (column : Fin cols) (ket : Fin n → Bool → ℂ) : Fin n → Bool → ℂ :=
  let k := verticalKets L B color column ket
  if h : column.val+1 < cols then
    (List.finRange rows).foldl (HorizontalSweep.nextKets L B color column h) k
  else k

def response (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (ψ : QState n) : QState n :=
  let φ := verticalState L column ψ
  if h : column.val+1 < cols then (List.finRange rows).foldl (HorizontalSweep.response L B column h) φ else φ

private theorem cvqcPrivate10_horizontal_smul (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (hNext : column.val+1 < cols) (rs : List (Fin rows)) (a : ℂ) (φ : QState n) :
    rs.foldl (HorizontalSweep.response L B column hNext) (a • φ) =
      a • rs.foldl (HorizontalSweep.response L B column hNext) φ := by
  induction rs generalizing φ with
  | nil => rfl
  | cons j rs ih => simp only [List.foldl_cons, HorizontalSweep.response_smul, ih]

theorem response_smul (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (column : Fin cols)
    (a : ℂ) (φ : QState n) : response L B column (a • φ) = a • response L B column φ := by
  have hV (ps : List (VerticalSweep.Pair rows column.val)) (φ : QState n) :
      ps.foldl (VerticalSweep.response L column) (a • φ) = a • ps.foldl (VerticalSweep.response L column) φ := by
    induction ps generalizing φ with
    | nil => rfl
    | cons p ps ih =>
      have h : VerticalSweep.response L column (a • φ) p = a • VerticalSweep.response L column φ p := by
        simp only [VerticalSweep.response, ← nativeCircuitLinear_apply, map_smul]
      simp only [List.foldl_cons, h, ih]
  simp only [response, verticalState, hV]
  split
  · exact cvqcPrivate10_horizontal_smul L B column _ _ _ _
  · rfl

/-- A literal trap column transports the whole product branch to the
next live column and kills the branch if any of its checks reject. -/
theorem run_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hChoice : B.choice = .trap color) (column : Fin cols) (ket : Fin n → Bool → ℂ)
    (hReady : Ready L B color column ket) :
    let next := nextKets L B color column ket
    ∃ c : ℂ, response L B column (wireProduct ket) = c • wireProduct next ∧
      (∀ (_ : column.val+1 < cols) (row : Fin rows), HorizontalSweep.accepted B column row = false → c = 0) ∧
      (∀ h : column.val+1 < cols, Ready L B color (HorizontalSweep.successor column h) next) ∧
      (¬ column.val+1 < cols → ∀ row, next (L.data (row,column)) = VerticalSweep.matchedKet B color column row) := by
  obtain ⟨hLive,hFuture,hWork⟩ := hReady
  let k := verticalKets L B color column ket
  obtain ⟨a,hA,hV,hCurrent,hOutside⟩ := vertical_product L B hRows color column ket hLive
  by_cases hNext : column.val+1 < cols
  · let nextCol := HorizontalSweep.successor column hNext
    have hLt : column < nextCol := by change column.val < column.val+1; omega
    have hReady₁ (row : Fin rows) : HorizontalSweep.ready L B color column hNext k row := by
      exact ⟨hCurrent row,
        (hOutside _ (fun j e => (ne_of_gt hLt) (congrArg Prod.snd (L.data.injective e)))).trans
          (hFuture row nextCol hLt),
        fun j => (hOutside _ (fun _ => (L.separate _ _).symm)).trans (hWork row column j le_rfl)⟩
    obtain ⟨b,hB,hHorizontal,hOutputs,hKeep⟩ := HorizontalSweep.run_product L B color hChoice column hNext
      (List.finRange rows) (List.nodup_finRange _) k (fun row _ => hReady₁ row)
    refine ⟨a*b,?_,fun _ row h => by rw [hB row (by simp) h,mul_zero],?_,fun hf => False.elim (hf hNext)⟩
    · simp only [response, nextKets, dif_pos hNext, hV, cvqcPrivate10_horizontal_smul]
      change a • (List.finRange rows).foldl (HorizontalSweep.response L B column hNext) (wireProduct k) = _
      rw [hHorizontal, smul_smul]
    · intro h
      simp only [nextKets, dif_pos hNext]
      refine ⟨fun row => hOutputs row (by simp),?_,?_⟩
      · intro row col hc
        have hc' : column < col := hLt.trans hc
        have hKeepData := hKeep (L.data (row,col)) (fun j _ => by
          refine ⟨?_,?_,?_⟩
          · intro he
            exact (ne_of_gt hc') (congrArg Prod.snd (L.data.injective he))
          · intro he
            exact (ne_of_gt hc) (congrArg Prod.snd (L.data.injective he))
          · change L.data (row,col) ∉ List.ofFn _
            rw [List.mem_ofFn]
            rintro ⟨l,he⟩
            exact L.separate _ _ he.symm)
        exact hKeepData.trans ((hOutside _ (fun j he => (ne_of_gt hc') (congrArg Prod.snd (L.data.injective he)))).trans
          (hFuture row col hc'))
      · intro row col j hc
        have hc' : column < col := hLt.trans_le hc
        have hKeepWork := hKeep (L.work ((row,col),j)) (fun u _ => by
          refine ⟨(L.separate _ _).symm,(L.separate _ _).symm,?_⟩
          change L.work ((row,col),j) ∉ List.ofFn _
          rw [List.mem_ofFn]
          rintro ⟨l,he⟩
          exact (ne_of_lt hc') (congrArg (fun p => p.1.2) (L.work.injective he)))
        exact hKeepWork.trans ((hOutside _ (fun _ => (L.separate _ _).symm)).trans
          (hWork row col j hc'.le))
  · refine ⟨a,?_,fun h => False.elim (hNext h),fun h => False.elim (hNext h),fun _ => ?_⟩
    · simpa only [response, nextKets, dif_neg hNext] using hV
    · simpa only [nextKets, dif_neg hNext] using hCurrent

end Column

end

end QSampVerif.TrapCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapTrajectory


set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms QAlgorithms.Complexity MBQCCopyReplay MBQCPadWord
open scoped Classical

noncomputable section

variable {rows cols n : ℕ}

/-- The actual edge response at the report specified by the verifier's
replay. A vertical round has no classical input or output. -/
def edgeResponse (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (ψ : QState n)
    (edge : BrickworkEdge) : QState n :=
  if h : edge.inGrid rows cols then
    let s := L.edgeStep edge h
    match edge with
    | .vertical .. => runLayered s.circ ψ
    | .horizontal row col =>
      let δ := B.horizontalMessage row col
      project s.outW (fun _ => B.report row col)
        (runLayered s.circ (loadX s.inW (padEnc (List.ofFn (phaseBits δ))) ψ))
  else ψ

theorem edgeResponse_vertical (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (c : Fin cols) (p : VerticalSweep.Pair rows c.val) (ψ : QState n) :
    edgeResponse L B ψ (.vertical p.val c.val) = VerticalSweep.response L c ψ p := by
  have hp : (BrickworkEdge.vertical p.val c.val).inGrid rows cols :=
    ⟨Nat.lt_of_succ_lt p.property.1,c.isLt,p.property.1,c.isLt⟩
  simp only [edgeResponse, dif_pos hp, VerticalSweep.response, VerticalSweep.round]

theorem edgeResponse_horizontal (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (c : Fin cols) (h : c.val+1 < cols) (r : Fin rows) (ψ : QState n) :
    edgeResponse L B ψ (.horizontal r.val c.val) = HorizontalSweep.response L B c h ψ r := by
  have hf : (BrickworkEdge.horizontal r.val c.val).inGrid rows cols := ⟨r.isLt,c.isLt,r.isLt,h⟩
  rw [edgeResponse,dif_pos hf]
  rfl

private theorem cvqcPrivate11_map_finRange_val (k : ℕ) : (List.finRange k).map Fin.val = List.range k := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

/-- The product calculation visits precisely the literal public edge
sequence for a column, including the empty horizontal terminal sequence. -/
theorem column_response_eq (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay)
    (c : Fin cols) (ψ : QState n) :
    (brickworkColumnEdges rows cols c.val).foldl (edgeResponse L B) ψ = Column.response L B c ψ := by
  unfold brickworkColumnEdges Column.response
  have hV : (((List.range (rows-1)).filter fun row => brickworkVertical row c.val).map
      fun row => BrickworkEdge.vertical row c.val).foldl (edgeResponse L B) ψ = Column.verticalState L c ψ := by
    rw [← Column.pairs_values rows c.val, List.map_map, List.foldl_map]
    unfold Column.verticalState
    congr 1
    funext φ p
    exact edgeResponse_vertical L B c p φ
  rw [List.foldl_append, hV]
  by_cases h : c.val+1 < cols
  · rw [if_pos h, dif_pos h, ← cvqcPrivate11_map_finRange_val rows, List.map_map, List.foldl_map]
    congr 1
    funext φ row
    exact edgeResponse_horizontal L B c h row φ
  · simp only [if_neg h, dif_neg h, List.foldl_nil]

/-- The native chronological brickwork path is exactly the column-fold
physical calculation, with every message and branch label from replay. -/
theorem brickwork_response_eq (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (ψ : QState n) :
    (brickworkEdges rows cols).foldl (edgeResponse L B) ψ =
      (List.finRange cols).foldl (fun φ c => Column.response L B c φ) ψ := by
  rw [brickworkEdges, ← cvqcPrivate11_map_finRange_val cols, List.foldl_flatMap, List.foldl_map]
  congr 1
  funext φ c
  exact column_response_eq L B c φ

private theorem cvqcPrivate11_prefix_take_succ (k : ℕ) (hk : k < cols) :
    (List.finRange cols).take (k+1) = (List.finRange cols).take k ++ [⟨k,hk⟩] := by
  rw [List.take_succ_eq_append_getElem (by simpa using hk), List.getElem_finRange]
  rfl

private theorem cvqcPrivate11_prefix_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hChoice : B.choice = .trap color) (ket : Fin n → Bool → ℂ)
    (hInitial : ∀ row c, ket (L.data (row,c)) = Column.initialKet B color row c)
    (hFresh : ∀ row c j, ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ))
    (k : ℕ) (hk : k ≤ cols) :
    let visited := (List.finRange cols).take k
    let out := visited.foldl (fun state col => Column.nextKets L B color col state) ket
    ∃ a : ℂ, visited.foldl (fun φ c => Column.response L B c φ) (wireProduct ket) = a • wireProduct out ∧
      (∀ (c : Fin cols), c.val = k → Column.Ready L B color c out) ∧
      (∀ (c : Fin cols) (row : Fin rows), c.val < k → c.val+1 < cols →
        HorizontalSweep.accepted B c row = false → a = 0) ∧
      (∀ (c : Fin cols), c.val+1 = cols → k = cols →
        ∀ row, out (L.data (row,c)) = VerticalSweep.matchedKet B color c row) := by
  induction k with
  | zero =>
    refine ⟨1,by simp,?_,fun _ _ hc => False.elim (by omega),fun c hc h => False.elim (by have := c.isLt; omega)⟩
    intro c hc
    refine ⟨?_,fun row j _ => hInitial row j,fun row j i _ => hFresh row j i⟩
    intro row
    exact (hInitial row c).trans (by simp [Column.initialKet,VerticalSweep.liveKet,hc,MBQCCopyReplay.enteringKey])
  | succ i ih =>
    have hi : i < cols := by omega
    let c : Fin cols := ⟨i,hi⟩
    let before := (List.finRange cols).take i
    let pre := before.foldl (fun state col => Column.nextKets L B color col state) ket
    obtain ⟨a,hA,hPre,hBad,_⟩ := ih hi.le
    obtain ⟨b,hB,hThisBad,hReady,hTerminal⟩ := Column.run_product L B hRows color hChoice c pre (hPre c rfl)
    refine ⟨a*b,?_,?_,?_,?_⟩
    · rw [cvqcPrivate11_prefix_take_succ i hi, List.foldl_append, List.foldl_append, List.foldl_cons, List.foldl_nil,
        List.foldl_cons, List.foldl_nil, hA, Column.response_smul, hB, smul_smul]
    · intro j hj
      rw [cvqcPrivate11_prefix_take_succ i hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hNext : c.val+1 < cols := by change i+1 < cols; rw [← hj]; exact j.isLt
      have hEq : HorizontalSweep.successor c hNext = j := Fin.ext hj.symm
      exact hEq ▸ hReady hNext
    · intro j row hj hNext hReject
      by_cases hOld : j.val < i
      · rw [hBad j row hOld hNext hReject,zero_mul]
      · have hjEq : j = c := Fin.ext (by change j.val = i; omega)
        subst j
        rw [hThisBad hNext row hReject,mul_zero]
    · intro j hj hDone row
      rw [cvqcPrivate11_prefix_take_succ i hi, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hjEq : j = c := Fin.ext (by change j.val = i; omega)
      subst j
      exact hTerminal (by omega) row

/-- The complete honest trap copy retains the stated terminal encrypted
inputs. Any rejected raw trap check forces the entire native branch to
have zero amplitude. -/
theorem brickwork_product (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hChoice : B.choice = .trap color) (ket : Fin n → Bool → ℂ)
    (hInitial : ∀ row c, ket (L.data (row,c)) = Column.initialKet B color row c)
    (hFresh : ∀ row c j, ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ)) :
    let out := (List.finRange cols).foldl (fun state col => Column.nextKets L B color col state) ket
    ∃ a : ℂ, (B.accepts cols = false → a = 0) ∧
      (brickworkEdges rows cols).foldl (edgeResponse L B) (wireProduct ket) = a • wireProduct out ∧
      ∀ (c : Fin cols), c.val+1 = cols →
        ∀ row, out (L.data (row,c)) = encryptedVertex (B.outputKey cols row.val) (checkedVertex color (row,c)) := by
  obtain ⟨a,hA,_,hBad,hTerminal⟩ := cvqcPrivate11_prefix_product L B hRows color hChoice ket hInitial hFresh cols le_rfl
  have hTake : (List.finRange cols).take cols = List.finRange cols := List.take_of_length_le (by simp)
  rw [hTake] at hA hTerminal
  refine ⟨a,?_,(brickwork_response_eq L B _).trans hA,?_⟩
  · intro hReject
    by_contra hNonzero
    have hAccept : B.accepts cols = true := by
      unfold MBQCCopyReplay.accepts
      rw [List.all_eq_true]
      intro site hSite
      obtain ⟨column,hColumn,hHit⟩ := List.mem_flatMap.mp hSite
      obtain ⟨row,hRow,rfl⟩ := List.mem_map.mp hHit
      have hc : column < cols-1 := List.mem_range.mp hColumn
      have hr : row < rows := hRows ▸ List.mem_range.mp hRow
      let c : Fin cols := ⟨column,by omega⟩
      let r : Fin rows := ⟨row,hr⟩
      change HorizontalSweep.accepted B c r = true
      cases he : HorizontalSweep.accepted B c r with
      | true => rfl
      | false => exact False.elim (hNonzero (hBad c r c.isLt (by change column+1 < cols; omega) he))
    rw [hAccept] at hReject
    contradiction
  · intro c hc row
    have hIndex : c.val = cols-1 := by omega
    have h := hTerminal c hc rfl row
    simpa only [VerticalSweep.matchedKet, MBQCCopyReplay.outputKey, ← hIndex] using h

theorem brickwork_reject_zero (L : MBQCQuantumGrid rows cols n) (B : MBQCCopyReplay) (hRows : B.rows = rows)
    (color : Bool) (hChoice : B.choice = .trap color) (ket : Fin n → Bool → ℂ)
    (hInitial : ∀ row c, ket (L.data (row,c)) = Column.initialKet B color row c)
    (hFresh : ∀ row c j, ket (L.work ((row,c),j)) = Pi.single false (1 : ℂ)) (hReject : B.accepts cols = false) :
    (brickworkEdges rows cols).foldl (edgeResponse L B) (wireProduct ket) = 0 := by
  obtain ⟨a,hA,hState,_⟩ := brickwork_product L B hRows color hChoice ket hInitial hFresh
  rw [hState,hA hReject,zero_smul]

end

end QSampVerif.TrapCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTerminalEncoding


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity NativeRoundSerializer UnaryTupleArithmetic

private def cvqcPrivate12_outIndex (a : Fin 3 → ℕ) : ℕ := a 2 + a 0*(a 1-1)

private theorem cvqcPrivate12_outIndex_program : HasProgram cvqcPrivate12_outIndex :=
  add (argument 2) (mul (argument 0) (sub (argument 1) (constant 1)))

private def cvqcPrivate12_outWork (j : ℕ) (a : Fin 3 → ℕ) : ℕ := a 1*a 0 + (j + 7 * cvqcPrivate12_outIndex a)

private theorem cvqcPrivate12_outWork_program (j : ℕ) : HasProgram (cvqcPrivate12_outWork j) :=
  add (mul (argument 1) (argument 0)) (add (constant j) (mul (constant 7) cvqcPrivate12_outIndex_program))

private def cvqcPrivate12_OutSpec := { p : ℕ × ℕ × ℕ // p.2.2 < p.1 ∧ 0 < p.2.1 }

private def cvqcPrivate12_outPlacement (d : cvqcPrivate12_OutSpec) : Fin 7 ↪ Fin (MBQCQuantumGrid.width d.val.1 d.val.2.1) :=
  (MBQCQuantumGrid.affine d.val.1 d.val.2.1).downgradePlacement ⟨d.val.2.2,d.property.1⟩
    ⟨d.val.2.1-1,by have h := d.property.2; omega⟩

private theorem cvqcPrivate12_outRound_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows cols : ℕ) (row : Fin rows) (h : 0 < cols),
      f (input (![rows,cols,row.val] : Fin 3 → ℕ)) =
        roundCode (((MBQCQuantumGrid.affine rows cols).downgradePorts row ⟨cols-1,by omega⟩).step) := by
  let a (d : cvqcPrivate12_OutSpec) : Fin 3 → ℕ := ![d.val.1,d.val.2.1,d.val.2.2]
  let value : Fin 7 → (Fin 3 → ℕ) → ℕ := ![cvqcPrivate12_outIndex,cvqcPrivate12_outWork 6,cvqcPrivate12_outWork 4,cvqcPrivate12_outWork 0,cvqcPrivate12_outWork 1,cvqcPrivate12_outWork 2,cvqcPrivate12_outWork 3]
  have hP (j : Fin 7) : HasProgram (value j) := by
    fin_cases j
    · exact cvqcPrivate12_outIndex_program
    all_goals apply cvqcPrivate12_outWork_program
  have hAt (d : cvqcPrivate12_OutSpec) (j : Fin 7) : value j (a d) = (cvqcPrivate12_outPlacement d j).val := by
    fin_cases j <;> rfl
  obtain ⟨wires,hWires,hw⟩ := NativeTemplateStream.wireList_polytime a cvqcPrivate12_outPlacement value hP hAt
  obtain ⟨remap,hRemap,hr⟩ := remapRoundCode_polytime
  let code := roundCode MBQCDowngradePorts.standard.step
  let fixed := StringTransducers.rewriteBits code [] (fun _ => [])
  have hFixed : PolyTimeComputable fixed := StringTransducers.rewriteBits_polytime ..
  refine ⟨fun w => remap (tup [wires w,fixed w]),hRemap.comp (hWires.tup2 hFixed),?_⟩
  intro rows cols row h
  let d : cvqcPrivate12_OutSpec := ⟨(rows,cols,row.val),row.isLt,h⟩
  let w := input (a d)
  have hf : fixed w = code := by simp [fixed,StringTransducers.rewriteBits]
  change remap (tup [wires w,fixed w]) = _
  rw [hf,hw d,hr]
  unfold cvqcPrivate12_outPlacement
  rw [MBQCQuantumGrid.downgradePlacement_step]

/-- Generate every terminal downgrade round from the public copy dimensions. -/
theorem affineMBQCDowngradeSchedule_polytime : ∃ f : Str → Str, PolyTimeComputable f ∧
    ∀ (rows cols : ℕ), f (input (![rows,cols] : Fin 2 → ℕ)) =
      tup ((MBQCQuantumGrid.affine rows cols).downgradeSchedule.map roundCode) := by
  obtain ⟨out,hOut,ho⟩ := cvqcPrivate12_outRound_polytime
  have hCount : HasProgram (fun a : Fin 2 → ℕ => if 0 < a 1 then a 0 else 0) :=
    ifLt (constant 0) (argument 1) (argument 0) (constant 0)
  obtain ⟨f,hf,hs⟩ := NativeTemplateStream.indexedTupleRows_polytime
    (StringTransducers.selfDelim_polytime.comp hOut) hCount
  refine ⟨f,hf,?_⟩
  intro rows cols
  rw [hs]
  change ((List.range (if 0 < cols then rows else 0)).flatMap (fun i => selfDelim
    (out (input (Fin.snoc (![rows,cols] : Fin 2 → ℕ) i))))) = _
  by_cases h : 0 < cols
  · let step (r : Fin rows) := ((MBQCQuantumGrid.affine rows cols).downgradePorts r ⟨cols-1,by omega⟩).step
    rw [if_pos h,MBQCQuantumGrid.downgradeSchedule,dif_pos h]
    have hElem (i : ℕ) (hi : i < rows) :
        out (input (Fin.snoc (![rows,cols] : Fin 2 → ℕ) i)) = roundCode (step ⟨i,hi⟩) := by
      have ha : (Fin.snoc (![rows,cols] : Fin 2 → ℕ) i) = ![rows,cols,i] := by
        funext j
        fin_cases j <;> rfl
      rw [ha]
      exact ho rows cols ⟨i,hi⟩ h
    have hList : (List.range rows).map (fun i => out (input (Fin.snoc (![rows,cols] : Fin 2 → ℕ) i))) =
        (List.ofFn step).map roundCode := by
      apply List.ext_getElem
      · simp
      · intro i hi _
        have hI : i < rows := by simpa only [List.length_map,List.length_range] using hi
        rw [List.getElem_map,List.getElem_range,List.getElem_map,List.getElem_ofFn]
        exact hElem i hI
    unfold tup
    rw [← hList,List.flatMap_map]
  · simp [h,MBQCQuantumGrid.downgradeSchedule,tup]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCCopyReplayPrefix


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms.Complexity MBQCPadWord MBQCCopyReplay

namespace MBQCCopyLayout

private theorem cvqcPrivate13_report_take (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (time row c : ℕ)
    (h : L.firstRound + brickworkHorizontalRound L.rows row c < time) :
    (L.replay choice keys mask V x (tr.take time)).report row c = (L.replay choice keys mask V x tr).report row c := by
  have hr : (tr.take time).getD (L.firstRound + brickworkHorizontalRound L.rows row c) ([],[]) =
      tr.getD (L.firstRound + brickworkHorizontalRound L.rows row c) ([],[]) := by
    rw [List.getD_eq_getElem?_getD,List.getD_eq_getElem?_getD,List.getElem?_take_of_lt h]
  simp only [replay,hr]

private theorem cvqcPrivate13_enteringKey_take (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (time row c : ℕ)
    (hPast : ∀ j < c, L.firstRound + brickworkHorizontalRound L.rows row j < time) :
    (L.replay choice keys mask V x (tr.take time)).enteringKey row c =
      (L.replay choice keys mask V x tr).enteringKey row c := by
  cases c with
  | zero => rfl
  | succ c =>
    have h₁ := cvqcPrivate13_report_take L choice keys mask V x tr time row (c+1-1) (hPast _ (by omega))
    have h₂ := cvqcPrivate13_report_take L choice keys mask V x tr time row (c+1-2) (hPast _ (by omega))
    simp only [MBQCCopyReplay.enteringKey_local,h₁,h₂]
    rfl

private theorem cvqcPrivate13_mate_inBounds {rows row column mate : ℕ} (hr : row < rows)
    (h : verticalMate rows row column = some mate) : mate < rows := by
  unfold verticalMate at h
  split at h
  · rename_i he
    have hBound := of_decide_eq_true (Bool.and_eq_true_iff.mp he).1
    have hEq := Option.some.inj h
    omega
  · split at h
    · have hEq := Option.some.inj h
      omega
    · contradiction

theorem horizontalKey_take (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (time row c : ℕ)
    (hr : row < L.rows) (hPast : ∀ r < L.rows, ∀ j < c, L.firstRound + brickworkHorizontalRound L.rows r j < time) :
    (L.replay choice keys mask V x (tr.take time)).horizontalKey row c =
      (L.replay choice keys mask V x tr).horizontalKey row c := by
  let B := L.replay choice keys mask V x (tr.take time)
  let C := L.replay choice keys mask V x tr
  have hEnter (r : ℕ) (hr : r < L.rows) : B.enteringKey r c = C.enteringKey r c :=
    cvqcPrivate13_enteringKey_take L choice keys mask V x tr time r c (hPast r hr)
  change B.horizontalKey row c = C.horizontalKey row c
  unfold MBQCCopyReplay.horizontalKey
  change (match verticalMate L.rows row c with
    | none => B.enteringKey row c
    | some m => (mbqcCZKeys (B.enteringKey row c) (B.enteringKey m c)).1) =
    (match verticalMate L.rows row c with
    | none => C.enteringKey row c
    | some m => (mbqcCZKeys (C.enteringKey row c) (C.enteringKey m c)).1)
  split
  · exact hEnter row hr
  · rename_i m hm
    rw [hEnter row hr,hEnter m (cvqcPrivate13_mate_inBounds hr hm)]

/-- The horizontal command on the full recorded trace is already the
command computed just before that round. Any key on its matching
partner has the same predecessor-column bound. -/
theorem horizontalMessage_take_round (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (row c : ℕ) (hr : row < L.rows) :
    let time := L.firstRound + brickworkHorizontalRound L.rows row c
    (L.replay choice keys mask V x (tr.take time)).horizontalMessage row c =
      (L.replay choice keys mask V x tr).horizontalMessage row c := by
  let time := L.firstRound + brickworkHorizontalRound L.rows row c
  have hPast (r : ℕ) (hR : r < L.rows) (j : ℕ) (hj : j < c) :
      L.firstRound + brickworkHorizontalRound L.rows r j < time := by
    have hRound := brickworkHorizontalRound_before hR hj
    unfold time brickworkHorizontalRound at *
    omega
  have hKey := horizontalKey_take L choice keys mask V x tr time row c hr hPast
  change (L.replay choice keys mask V x (tr.take time)).horizontalMessage row c = _
  simp only [MBQCCopyReplay.horizontalMessage,hKey]
  rfl

/-- The terminal correction and the Pauli key use only the completed
edge reports of this copy, even after other copies or readouts run. -/
theorem outputKey_take_after_edges (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (time row : ℕ) (hr : row < L.rows)
    (hTime : L.firstRound + (brickworkEdges L.rows L.columns).length ≤ time) :
    (L.replay choice keys mask V x (tr.take time)).outputKey L.columns row =
      (L.replay choice keys mask V x tr).outputKey L.columns row := by
  apply horizontalKey_take L choice keys mask V x tr time row (L.columns-1) hr
  intro r hR col hCol
  have hIndex := brickworkHorizontalRound_getElem? hR (show col+1<L.columns by omega)
  have hFits := (List.getElem?_eq_some_iff.mp hIndex).1
  omega

/-- The bounded verifier reads the native single-bit horizontal report
at its original chronological address. -/
theorem report_eq_single (L : MBQCCopyLayout) (choice : MBQCCopyChoice) (keys : List Key)
    (mask : Str) (V : ClassicalVerifier) (x : Str) (tr : List (Str × Str)) (row c : ℕ)
    (msg : Str) (b : Bool) (hCap : 1 ≤ V.msgBound x)
    (hAt : tr[L.firstRound + brickworkHorizontalRound L.rows row c]? = some (msg,[b])) :
    (L.replay choice keys mask V x tr).report row c = b := by
  have hPair : tr.getD (L.firstRound + brickworkHorizontalRound L.rows row c) ([],[]) = (msg,[b]) := by
    rw [List.getD_eq_getElem?_getD,hAt]
    rfl
  change (((tr.getD (L.firstRound + brickworkHorizontalRound L.rows row c) ([],[])).2.take (V.msgBound x)).getD 0 false) = b
  rw [hPair]
  change ([b].take (V.msgBound x)).getD 0 false = b
  rw [List.take_of_length_le (by simpa using hCap)]
  rfl

end MBQCCopyLayout

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCPrivateRecordFactors


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker Classical

noncomputable section

/-- The copy's private decoded record retains an unnormalized amplitude for
all passing outcomes, in a common basis shared across Fourier contributions. -/
def decodedCopyVector {D A : Type*} (pass : D → Bool) (branch : D → A → ℂ) : D × A → ℂ :=
  fun p => if pass p.1 then branch p.1 p.2 else 0

theorem bornWeight_decodedCopyVector {D A : Type*} [Fintype D] [Fintype A]
    (pass : D → Bool) (branch : D → A → ℂ) :
    bornWeight (decodedCopyVector pass branch) = ∑ d, (if pass d then bornWeight (branch d) else 0) := by
  rw [bornWeight, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro d _
  cases h : pass d <;> simp [decodedCopyVector,h,bornWeight]

/-- The decoded record is traced with the same outcome on both sides of
each cross term. A phase specific to a contribution remains in its branch. -/
theorem traceExtracted_decodedCopyVector_cross {D A : Type*} [Fintype D]
    (pass : D → Bool) (a b : D → A → ℂ) :
    traceExtracted (Matrix.vecMulVec (decodedCopyVector pass a) (star (decodedCopyVector pass b))) =
      ∑ d, if pass d then Matrix.vecMulVec (a d) (star (b d)) else 0 := by
  ext x y
  simp only [traceExtracted, Matrix.of_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.star_apply]
  apply Finset.sum_congr rfl
  intro d _
  cases h : pass d <;> simp [decodedCopyVector,h,Matrix.vecMulVec_apply]

/-- Coherent private records are kept copy by copy. For each copy's decoded
record the same pass predicate is used on both sides of the expansion. -/
theorem traceExtracted_copywise_decodedCopyVector_cross {I : Type*} [Fintype I]
    {D A : I → Type*} [∀ i,Fintype (D i)]
    (pass : ∀ i, D i → Bool) (a b : ∀ i, D i → A i → ℂ) :
    let u (x : (∀ i, D i) × (∀ i, A i)) := ∏ i, decodedCopyVector (pass i) (a i) (x.1 i,x.2 i)
    let v (x : (∀ i, D i) × (∀ i, A i)) := ∏ i, decodedCopyVector (pass i) (b i) (x.1 i,x.2 i)
    traceExtracted (Matrix.vecMulVec u (star v)) = Matrix.of (fun x y =>
      ∏ i, (∑ d, if pass i d then a i d (x i) * star (b i d (y i)) else 0)) := by
  classical
  dsimp only
  ext x y
  simp only [traceExtracted, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply, star_prod,
    ← Finset.prod_mul_distrib]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.prod_congr rfl
  intro i _
  cases h : pass i (d i) <;> simp [decodedCopyVector,h]

private abbrev cvqcPrivate14_BitWord := Fin 1 → ZMod 2

/-- The measured Pauli is indexed by its binary X and Z labels, with the
convention used for the native measured-register coefficients. The decoded
feedback stays entirely in the local copy. -/
def teleportCopyBranch {R : Type*} (q : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord) (ψ : cvqcPrivate14_BitWord × (Bool × R) → ℂ)
    (d : cvqcPrivate14_BitWord) (p : Bool × R) : ℂ :=
  PauliBinary.sign (q.2 ⬝ᵥ (d + q.1)) *
    ψ (d + q.1, (xor p.1 (decide (d 0 = 1)), p.2))

private theorem cvqcPrivate14_norm_teleportCopyBranch {R : Type*} (q : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord) (ψ : cvqcPrivate14_BitWord × (Bool × R) → ℂ)
    (d : cvqcPrivate14_BitWord) (p : Bool × R) :
    ‖teleportCopyBranch q ψ d p‖ = ‖ψ (d + q.1, (xor p.1 (decide (d 0 = 1)), p.2))‖ := by
  simp only [teleportCopyBranch, norm_mul]
  have h : ‖PauliBinary.sign (q.2 ⬝ᵥ (d+q.1))‖ = 1 := by
    generalize q.2 ⬝ᵥ (d+q.1) = bit
    by_cases h : bit = 0 <;> simp [PauliBinary.sign,h]
  rw [h, one_mul]

private def cvqcPrivate14_teleportCopyEquiv (R : Type*) (q : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord) :
    (cvqcPrivate14_BitWord × (Bool × R)) ≃ (cvqcPrivate14_BitWord × (Bool × R)) where
  toFun p := (p.1 + q.1,(xor p.2.1 (decide (p.1 0 = 1)), p.2.2))
  invFun p := (p.1 - q.1,(xor p.2.1 (decide ((p.1-q.1) 0 = 1)), p.2.2))
  left_inv := by
    rintro ⟨d,b,r⟩
    simp only [add_sub_cancel_right]
    cases b <;> cases (decide (d 0 = 1)) <;> rfl
  right_inv := by
    rintro ⟨d,b,r⟩
    simp only [sub_add_cancel]
    cases b <;> cases (decide ((d-q.1) 0 = 1)) <;> rfl

/-- Measurement, Pauli insertion and feedback have unit total weight; the
trap check can only remove terms. There is no conditioning on a successful
measurement or trap event in this local norm bound. -/
theorem bornWeight_teleportCopyRecord_le {R : Type*} [Fintype R] (q : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord)
    (ψ : cvqcPrivate14_BitWord × (Bool × R) → ℂ) (pass : cvqcPrivate14_BitWord → Bool) :
    bornWeight (decodedCopyVector pass (teleportCopyBranch q ψ)) ≤ bornWeight ψ := by
  rw [bornWeight, bornWeight]
  calc
    _ ≤ ∑ p : cvqcPrivate14_BitWord × (Bool × R), ‖teleportCopyBranch q ψ p.1 p.2‖ ^ 2 := by
      apply Finset.sum_le_sum
      rintro ⟨d,p⟩ _
      cases h : pass d <;> simp [decodedCopyVector,h]
    _ = _ := by
      simp_rw [cvqcPrivate14_norm_teleportCopyBranch]
      exact (cvqcPrivate14_teleportCopyEquiv R q).sum_comp (fun p => ‖ψ p‖ ^ 2)


/-- The same unnormalized local copy vector satisfies the Hilbert norm
hypothesis of the accepted cross-term comparison. -/
theorem norm_teleportCopyRecord_le {R : Type*} [Fintype R] (q : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord)
    (ψ : cvqcPrivate14_BitWord × (Bool × R) → ℂ) (hψ : bornWeight ψ ≤ 1) (pass : cvqcPrivate14_BitWord → Bool) :
    ‖WithLp.toLp 2 (decodedCopyVector pass (teleportCopyBranch q ψ))‖ ≤ 1 := by
  rw [EuclideanSpace.norm_eq]
  change Real.sqrt (bornWeight (decodedCopyVector pass (teleportCopyBranch q ψ))) ≤ 1
  rw [← Real.sqrt_one]
  apply Real.sqrt_le_sqrt
  exact (bornWeight_teleportCopyRecord_le q ψ pass).trans hψ

/-- A matrix on the live output may be pushed through the private-record
trace. The former plaintext decoded record is never supplied to the attack. -/
theorem traceExtracted_decodedCopyVector_apply_cross {D A B : Type*} [Fintype D] [Fintype A]
    (pass : D → Bool) (a b : D → A → ℂ) (K L : Matrix B A ℂ) :
    traceExtracted (Matrix.vecMulVec (decodedCopyVector pass fun d => K *ᵥ a d)
        (star (decodedCopyVector pass fun d => L *ᵥ b d))) =
      K * traceExtracted (Matrix.vecMulVec (decodedCopyVector pass a) (star (decodedCopyVector pass b))) * Lᴴ := by
  rw [traceExtracted_decodedCopyVector_cross,traceExtracted_decodedCopyVector_cross,Matrix.mul_sum,Matrix.sum_mul]
  apply Finset.sum_congr rfl
  intro d _
  cases pass d <;> simp [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec]

private theorem cvqcPrivate14_teleportFeedback_mulVec {R : Type*} [Fintype R] [DecidableEq R]
    (d : cvqcPrivate14_BitWord) (ψ : Bool × R → ℂ) (p : Bool × R) :
    (((pauliX ^ (d 0).val) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) p =
      ψ (xor p.1 (decide (d 0 = 1)),p.2) := by
  obtain hd | hd := (by decide : ∀ b : ZMod 2, b = 0 ∨ b = 1) (d 0)
  · simp [hd]
  · rcases p with ⟨b,r⟩
    cases b <;> simp [hd,ZMod.val_one,Matrix.mulVec,dotProduct,Fintype.sum_prod_type,
      pauliX,Matrix.one_apply]

theorem identity_kronecker_mulVec_fiber {D A : Type*} [Fintype D] [DecidableEq D] [Fintype A]
    (M : Matrix A A ℂ) (ψ : D × A → ℂ) (d : D) (p : A) :
    (((1 : Matrix D D ℂ) ⊗ₖ M) *ᵥ ψ) (d,p) = (M *ᵥ fun x => ψ (d,x)) p := by
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  rw [Finset.sum_eq_single d]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · simp

theorem retainedDecodedPauliBranch_mulVec {A B : Type*} [Fintype A]
    (C : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord → Matrix B A ℂ) (y : cvqcPrivate14_BitWord) (q : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord)
    (ψ : cvqcPrivate14_BitWord × A → ℂ) :
    Distillation.retainedDecodedPauliBranch C y q *ᵥ ψ =
      PauliBinary.sign (q.2 ⬝ᵥ (y+q.1)) • (C q *ᵥ fun p => ψ (y+q.1,p)) := by
  funext r
  simp only [Matrix.mulVec,dotProduct,Fintype.sum_prod_type,Distillation.retainedDecodedPauliBranch,
    Matrix.of_apply,Pi.smul_apply,smul_eq_mul]
  rw [Finset.sum_eq_single (y+q.1)]
  · simp [Finset.mul_sum,mul_assoc]
  · intro d _ hd
    simp [hd]
  · simp

/-- The measured Pauli coefficient acts on the output ciphertext and live
memory. The decoded output's X correction acts before the surviving pad,
on the local plaintext branch that will carry the private decoded record. -/
theorem teleportation_pauliBranch_factor {R B : Type*} [Fintype R] [DecidableEq R]
    (C : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord → Matrix B (Bool × R) ℂ) (ψ : cvqcPrivate14_BitWord × (Bool × R) → ℂ)
    (s : ZMod 2) (a : ZMod 8) (otherPad : Matrix R R ℂ) (d : cvqcPrivate14_BitWord) (q : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord) :
    let lift := (1 : Matrix cvqcPrivate14_BitWord cvqcPrivate14_BitWord ℂ) ⊗ₖ ((padXT s a * pauliX ^ (d 0).val) ⊗ₖ otherPad)
    Distillation.retainedDecodedPauliBranch C d q *ᵥ (lift *ᵥ ψ) =
      (C q * (padXT s a ⊗ₖ otherPad)) *ᵥ teleportCopyBranch q ψ d := by
  dsimp only
  rw [retainedDecodedPauliBranch_mulVec]
  simp_rw [identity_kronecker_mulVec_fiber]
  rw [show ((padXT s a * pauliX ^ (d 0).val) ⊗ₖ otherPad) =
      (padXT s a ⊗ₖ otherPad) * ((pauliX ^ (d 0).val) ⊗ₖ (1 : Matrix R R ℂ)) by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one],
    ← Matrix.mulVec_mulVec (M := padXT s a ⊗ₖ otherPad)]
  have hFeedback : (((pauliX ^ (d 0).val) ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ fun x => ψ (d+q.1,x)) =
      fun p => ψ (d+q.1,(xor p.1 (decide (d 0 = 1)),p.2)) :=
    funext (cvqcPrivate14_teleportFeedback_mulVec d (fun x => ψ (d+q.1,x)))
  rw [hFeedback, Matrix.mulVec_mulVec]
  change _ = (C q * (padXT s a ⊗ₖ otherPad)) *ᵥ (PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) •
    fun p => ψ (d+q.1,(xor p.1 (decide (d 0 = 1)),p.2)))
  rw [Matrix.mulVec_smul]

/-- The actual original-mask teleported measurement, with the inverse
surviving-key update, equals the partial trace of the factored private
record vectors. The common ciphertext operators retain the raw report. -/
theorem teleportation_retainedReport_copyRecord_cross {R B : Type*} [Fintype R] [DecidableEq R]
    [Fintype B] [DecidableEq B]
    (M N : Matrix (cvqcPrivate14_BitWord × B) (cvqcPrivate14_BitWord × (Bool × R)) ℂ)
    (ψ φ : cvqcPrivate14_BitWord × (Bool × R) → ℂ) (s : ZMod 2) (a : ZMod 8) (otherPad : Matrix R R ℂ)
    (pass : cvqcPrivate14_BitWord → Bool) :
    let accepted := Finset.univ.filter (fun d => pass d)
    let oldPad (d : cvqcPrivate14_BitWord) := (1 : Matrix cvqcPrivate14_BitWord cvqcPrivate14_BitWord ℂ) ⊗ₖ (survivingPadBeforeFeedback s (d 0) a ⊗ₖ otherPad)
    let raw D d p := (Distillation.retainedPaddedBranch D d p * oldPad d)
    let L q := Distillation.measuredPauliCoeff M q * (padXT s a ⊗ₖ otherPad)
    let K q := Distillation.measuredPauliCoeff N q * (padXT s a ⊗ₖ otherPad)
    let u q := decodedCopyVector pass (fun d => L q *ᵥ teleportCopyBranch q ψ d)
    let v q := decodedCopyVector pass (fun d => K q *ᵥ teleportCopyBranch q φ d)
    (Fintype.card (cvqcPrivate14_BitWord × cvqcPrivate14_BitWord) : ℂ)⁻¹ • (∑ p : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord, ∑ d ∈ accepted,
      Matrix.vecMulVec (raw M d p *ᵥ ψ) (star (raw N d p *ᵥ φ))) =
      ∑ q : cvqcPrivate14_BitWord × cvqcPrivate14_BitWord, traceExtracted (Matrix.vecMulVec (u q) (star (v q))) := by
  have h := teleportation_retainedReport_cross M N (Matrix.vecMulVec ψ (star φ)) s a otherPad
    (Finset.univ.filter (fun d => pass d))
  dsimp only at h ⊢
  simp only [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  simp only [traceExtracted_decodedCopyVector_cross, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, teleportation_pauliBranch_factor,
      teleportation_pauliBranch_factor]
  · rfl

end

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCTrapPauliRecords


set_option autoImplicit false

namespace QSampVerif.TrapCopy

open QAlgorithms
open scoped Matrix Kronecker Classical

noncomputable section

/-- The horizontal measured-register Pauli in the binary convention. -/
def measuredTrapPauli (flip sign : Bool) : Matrix Bool Bool ℂ :=
  pauliX ^ flip.toNat * pauliZ ^ sign.toNat

theorem measuredTrapPauli_mulVec {R : Type*} [Fintype R] [DecidableEq R] (flip sign : Bool)
    (ψ : (Bool × R) → ℂ) (b : Bool) (r : R) :
    ((measuredTrapPauli flip sign ⊗ₖ (1 : Matrix R R ℂ)) *ᵥ ψ) (b,r) =
      (if sign && xor b flip then (-1 : ℂ) else 1) * ψ (xor b flip,r) := by
  cases flip <;> cases sign <;> cases b <;>
    simp [measuredTrapPauli, pauliX, pauliZ, Matrix.mul_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.one_apply]

/-- An X component of the isolated measured Pauli flips the honest
checked trap's raw bit, so the original verifier accepts none of this
branch. The reference index and surviving ciphertext are unrestricted. -/
theorem horizontalCiphertext_measuredPauli_trap_zero (left right : MBQCPadWord.Key)
    (mask report sign : Bool) (q : Bool)
    (hAccepted : (mbqcHorizontalResult (.trap true) left right mask report).2 = true) :
    ((measuredTrapPauli true sign ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
      horizontalCiphertext true left.1 right.1 (mask.toNat : ZMod 2) left.2 right.2) (report,q) = 0 := by
  have hReport : report = mask := by simpa [mbqcHorizontalResult] using hAccepted
  subst report
  rw [measuredTrapPauli_mulVec, horizontalCiphertext_trap_wrong_zero, mul_zero]
  cases mask <;> decide

/-- The real verifier's per-copy trap check reads every measured vertex in
its chosen color and tests exactly the corresponding decoded bit. -/
theorem mbqcCopyReplay_accepts_iff_decodedTrapColor (B : MBQCCopyReplay) (cols : ℕ)
    (color : Bool) (hTrap : B.choice = .trap color) :
    B.accepts cols = true ↔ ∀ row < B.rows, ∀ col < cols - 1,
      decide ((row+col)%2 = 1) = color → xor (B.report row col) (B.mask row col) = false := by
  rw [MBQCCopyReplay.accepts, List.all_eq_true]
  constructor
  · intro h row hr col hc hColor
    have hm : (row,col) ∈ (List.range (cols-1)).flatMap
        (fun column => (List.range B.rows).map fun row => (row,column)) :=
      List.mem_flatMap.mpr ⟨col,List.mem_range.mpr hc,List.mem_map.mpr ⟨row,List.mem_range.mpr hr,rfl⟩⟩
    have hRead := h (row,col) hm
    have he : B.report row col = B.mask row col := by
      simpa [hTrap,MBQCCopyChoice.mode,hColor,mbqcHorizontalResult] using hRead
    cases h : B.mask row col <;> simp [he,h]
  · intro h p hp
    obtain ⟨col,hc,hs⟩ := List.mem_flatMap.mp hp
    obtain ⟨row,hr,rfl⟩ := List.mem_map.mp hs
    by_cases hColor : decide ((row+col)%2 = 1) = color
    · have hDec := h row (List.mem_range.mp hr) col (List.mem_range.mp hc) hColor
      have he : B.report row col = B.mask row col := by
        cases hR : B.report row col <;> cases hM : B.mask row col <;> simp_all
      simp [mbqcHorizontalResult,MBQCCopyChoice.mode,hTrap,hColor,he]
    · simp [mbqcHorizontalResult,MBQCCopyChoice.mode,hTrap,hColor]

/-- A local recorded Pauli branch can pass only when every tested vertex's
fixed binary flip passes its actual trap check. Earlier private outcomes
are carried in the record, with the same support condition on both sides. -/
theorem decodedCopyVector_trapColor_zero {V D A : Type*} [DecidableEq V]
    (measured : Finset V) (color flip : V → Bool) (chosen : Bool)
    (read : D → V → Bool) (branch : D → A → ℂ) (pass : D → Bool)
    (hRead : ∀ d a, branch d a ≠ 0 → ∀ v ∈ measured, color v = chosen → read d v = flip v)
    (hPass : ∀ d, pass d = true → ∀ v ∈ measured, color v = chosen → read d v = false)
    (hRejected : ¬ acceptsTrapColor measured color flip chosen) : decodedCopyVector pass branch = 0 := by
  funext p
  rcases p with ⟨d,a⟩
  by_cases hp : pass d = true
  · simp only [decodedCopyVector,hp,if_true,Pi.zero_apply]
    by_contra hNonzero
    apply hRejected
    intro v hv hc
    exact (hRead d a hNonzero v hv hc).symm.trans (hPass d hp v hv hc)
  · simp [decodedCopyVector,hp]

private abbrev cvqcPrivate15_BitWord := Fin 1 → ZMod 2

/-- The trap version has no plaintext X feedback. The decoded record
is the row selected after the isolated Pauli on the measured qubit. -/
def trapDecodedPauliBranch {A : Type*} (q : cvqcPrivate15_BitWord × cvqcPrivate15_BitWord) (u : cvqcPrivate15_BitWord × A → ℂ) (d : cvqcPrivate15_BitWord) (a : A) : ℂ :=
  PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) * u (d+q.1,a)

theorem bornWeight_trapDecodedPauliRecord_le {A : Type*} [Fintype A]
    (q : cvqcPrivate15_BitWord × cvqcPrivate15_BitWord) (u : cvqcPrivate15_BitWord × A → ℂ) (pass : cvqcPrivate15_BitWord → Bool) :
    bornWeight (decodedCopyVector pass (trapDecodedPauliBranch q u)) ≤ bornWeight u := by
  let shift := (Equiv.addRight q.1).prodCongr (Equiv.refl A)
  have hSign (b : ZMod 2) : ‖PauliBinary.sign b‖ = 1 := by
    by_cases hb : b = 0 <;> simp [PauliBinary.sign,hb]
  rw [bornWeight, bornWeight]
  calc
    _ ≤ ∑ p : cvqcPrivate15_BitWord × A, ‖u (shift p)‖ ^ 2 := by
      apply Finset.sum_le_sum
      rintro ⟨d,a⟩ _
      cases h : pass d <;> simp [decodedCopyVector,h,trapDecodedPauliBranch,shift,hSign]
    _ = _ := shift.sum_comp (fun p : cvqcPrivate15_BitWord × A => ‖u p‖ ^ 2)

/-- If the plaintext tested trap was the zero ket in the measured basis,
its accepted decoded record vanishes for every X-like Pauli. -/
theorem trapDecodedPauliBranch_checked_zero {A : Type*} (q : cvqcPrivate15_BitWord × cvqcPrivate15_BitWord)
    (u : cvqcPrivate15_BitWord × A → ℂ) (hPlain : ∀ d a, d ≠ 0 → u (d,a) = 0) (hFlip : q.1 ≠ 0) :
    decodedCopyVector (fun d : cvqcPrivate15_BitWord => decide (d = 0)) (trapDecodedPauliBranch q u) = 0 := by
  funext p
  rcases p with ⟨d,a⟩
  by_cases hd : d = 0
  · subst d
    simp [decodedCopyVector,trapDecodedPauliBranch,hPlain q.1 a hFlip]
  · simp [decodedCopyVector,hd]

private theorem cvqcPrivate15_trapBranch_factor {A B : Type*} [Fintype A]
    (C : cvqcPrivate15_BitWord × cvqcPrivate15_BitWord → Matrix B A ℂ) (P : Matrix A A ℂ) (ψ : cvqcPrivate15_BitWord × A → ℂ)
    (d : cvqcPrivate15_BitWord) (q : cvqcPrivate15_BitWord × cvqcPrivate15_BitWord) :
    Distillation.retainedDecodedPauliBranch C d q *ᵥ (((1 : Matrix cvqcPrivate15_BitWord cvqcPrivate15_BitWord ℂ) ⊗ₖ P) *ᵥ ψ) =
      (C q * P) *ᵥ trapDecodedPauliBranch q ψ d := by
  rw [retainedDecodedPauliBranch_mulVec]
  simp_rw [identity_kronecker_mulVec_fiber]
  change PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) • (C q *ᵥ (P *ᵥ fun x => ψ (d+q.1,x))) =
    (C q * P) *ᵥ (PauliBinary.sign (q.2 ⬝ᵥ (d+q.1)) • fun a => ψ (d+q.1,a))
  rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]

/-- Exact original-mask average for a horizontal trap after its public
basis change. Both cross sides have the same decoded record, and the
ciphertext factors retain any raw report or residual output registers. -/
theorem trap_retainedReport_copyRecord_cross {A B : Type*} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B]
    (M N : Matrix (cvqcPrivate15_BitWord × B) (cvqcPrivate15_BitWord × A) ℂ) (P : Matrix A A ℂ)
    (ψ φ : cvqcPrivate15_BitWord × A → ℂ) (pass : cvqcPrivate15_BitWord → Bool) :
    let raw D d p := Distillation.retainedPaddedBranch D d p * ((1 : Matrix cvqcPrivate15_BitWord cvqcPrivate15_BitWord ℂ) ⊗ₖ P)
    let L q := Distillation.measuredPauliCoeff M q * P
    let K q := Distillation.measuredPauliCoeff N q * P
    let u q := decodedCopyVector pass (trapDecodedPauliBranch q ψ)
    let v q := decodedCopyVector pass (trapDecodedPauliBranch q φ)
    (Fintype.card (cvqcPrivate15_BitWord × cvqcPrivate15_BitWord) : ℂ)⁻¹ • (∑ p : cvqcPrivate15_BitWord × cvqcPrivate15_BitWord, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (raw M d p *ᵥ ψ) (star (raw N d p *ᵥ φ))) =
      ∑ q : cvqcPrivate15_BitWord × cvqcPrivate15_BitWord, L q * traceExtracted (Matrix.vecMulVec (u q) (star (v q))) * (K q)ᴴ := by
  have h := Distillation.retainedReport_cross_feedback M N (Matrix.vecMulVec ψ (star φ)) (fun _ => P)
    (fun _ => 1) (fun _ => norm_one) (Finset.univ.filter (fun d => pass d))
  dsimp only at h ⊢
  simp only [one_smul, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← Matrix.star_mulVec] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  rw [← traceExtracted_decodedCopyVector_apply_cross, traceExtracted_decodedCopyVector_cross, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro d _
  split_ifs
  · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, cvqcPrivate15_trapBranch_factor, cvqcPrivate15_trapBranch_factor]
  · rfl

end

end QSampVerif.TrapCopy

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCMeasuredPauli


set_option autoImplicit false
set_option maxHeartbeats 650000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation HNTest.NativeMeasurement
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev cvqcPrivate16_W := Fin 1 → ZMod 2

/-- Retain the complete raw memory of the arbitrary prover round. Its first
report bit is the verifier's consumed bit, with the actual zero default
for a missing report. The output records every report coordinate. -/
def nativeMBQCReportCopy {n : ℕ} (s : RoundStep n) (cap : ℕ) (x : Qubits n) : cvqcPrivate16_W × (Qubits n × Qubits s.outW.length) :=
  let raw := x ∘ s.outW.get
  (fun _ => ((((List.ofFn raw).take cap).getD 0 false).toNat : ZMod 2),(x,raw))

/-- Secret-free physical round matrix with a first-report bit selected
for Pauli decomposition and all native raw memory visible in its output. -/
def nativeMBQCMeasuredRound {n : ℕ} {A : Type*} (s : RoundStep n) (cap : ℕ) (msg : Str)
    (chart : cvqcPrivate16_W × A ≃ Qubits n) :
    Matrix (cvqcPrivate16_W × (Qubits n × Qubits s.outW.length)) (cvqcPrivate16_W × A) ℂ :=
  Matrix.of fun p q => if nativeMBQCReportCopy s cap p.2.1 = p then s.responseMatrix msg p.2.1 (chart q) else 0

private theorem cvqcPrivate16_nativeMBQCReportCopy_raw {n : ℕ} (s : RoundStep n) (cap : ℕ) (x : Qubits n) :
    List.ofFn (nativeMBQCReportCopy s cap x).2.2 = s.outW.map x := by
  change List.ofFn (x ∘ s.outW.get) = _
  rw [← List.map_ofFn, show List.ofFn s.outW.get = s.outW from List.ofFn_getElem]

/-- Selecting any exact raw word and original first report bit gives the
literal native transcript response on the chart fiber, with no
renormalization. The same equality holds for repeated or empty outputs. -/
theorem nativeMBQCMeasuredRound_mulVec {n : ℕ} {A : Type*} [Fintype A] (s : RoundStep n) (cap : ℕ) (msg : Str)
    (chart : cvqcPrivate16_W × A ≃ Qubits n) (u : cvqcPrivate16_W × A → ℂ) (p : cvqcPrivate16_W × (Qubits n × Qubits s.outW.length)) :
    (nativeMBQCMeasuredRound s cap msg chart *ᵥ u) p =
      if p.1 = (fun _ : Fin 1 => ((((List.ofFn p.2.2).take cap).getD 0 false).toNat : ZMod 2)) then
        rawResponse (some s) msg (List.ofFn p.2.2) (u ∘ chart.symm) p.2.1 else 0 := by
  let x := p.2.1
  have hCopy : nativeMBQCReportCopy s cap x = p ↔
      p.1 = (fun _ : Fin 1 => ((((List.ofFn p.2.2).take cap).getD 0 false).toNat : ZMod 2)) ∧ s.outW.map x = List.ofFn p.2.2 := by
    rw [← cvqcPrivate16_nativeMBQCReportCopy_raw s cap x]
    rcases p with ⟨b,y,a⟩
    dsimp only [x, nativeMBQCReportCopy]
    let first (word : Qubits s.outW.length) : cvqcPrivate16_W := fun _ => ((((List.ofFn word).take cap).getD 0 false).toNat : ZMod 2)
    change (first (y ∘ s.outW.get),y,y ∘ s.outW.get) = (b,y,a) ↔ b = first a ∧ List.ofFn (y ∘ s.outW.get) = List.ofFn a
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      have hWords : y ∘ s.outW.get = a := congrArg Prod.snd h₂
      exact ⟨h₁.symm.trans (congrArg first hWords), congrArg List.ofFn hWords⟩
    · intro h
      have hWords : y ∘ s.outW.get = a := List.ofFn_injective h.2
      exact Prod.ext ((congrArg first hWords).trans h.1.symm) (Prod.ext rfl hWords)
  have hReindex : (∑ j : cvqcPrivate16_W × A, s.responseMatrix msg x (chart j) * u j) =
      ((s.responseMatrix msg) *ᵥ (u ∘ chart.symm)) x := by
    change _ = ∑ y : Qubits n, s.responseMatrix msg x y * (u ∘ chart.symm) y
    exact Fintype.sum_equiv chart _ _ (fun j => by simp)
  unfold rawResponse
  simp only [nativeMBQCMeasuredRound,Matrix.mulVec,dotProduct,Matrix.of_apply]
  change (∑ j, (if nativeMBQCReportCopy s cap x = p then s.responseMatrix msg x (chart j) else 0) * u j) = _
  let first : cvqcPrivate16_W := fun _ => ((((List.ofFn p.2.2).take cap).getD 0 false).toNat : ZMod 2)
  change (∑ j, (if nativeMBQCReportCopy s cap x = p then s.responseMatrix msg x (chart j) else 0) * u j) =
    (if p.1 = first then if s.outW.map x = List.ofFn p.2.2 then
      runLayered s.circ (loadX s.inW (padEnc msg) (u ∘ chart.symm)) x else 0 else 0)
  change nativeMBQCReportCopy s cap x = p ↔ p.1 = first ∧ s.outW.map x = List.ofFn p.2.2 at hCopy
  by_cases hb : p.1 = first
  · by_cases hRaw : s.outW.map x = List.ofFn p.2.2
    · rw [if_pos hb,if_pos hRaw]
      simp only [if_pos (hCopy.mpr ⟨hb,hRaw⟩)]
      rw [hReindex,RoundStep.responseMatrix_mulVec]
    · have hFalse : nativeMBQCReportCopy s cap x ≠ p := fun h => hRaw (hCopy.mp h).2
      simp only [if_pos hb,if_neg hRaw,if_neg hFalse,zero_mul,Finset.sum_const_zero]
  · have hFalse : nativeMBQCReportCopy s cap x ≠ p := fun h => hb (hCopy.mp h).1
    simp only [if_neg hb,if_neg hFalse,zero_mul,Finset.sum_const_zero]

private theorem cvqcPrivate16_nativeMBQCReportCopy_injective {n : ℕ} (s : RoundStep n) (cap : ℕ) : Function.Injective (nativeMBQCReportCopy s cap) := by
  intro x y h
  exact congrArg (fun q => q.2.1) h

/-- Copying all actual reports preserves the input norm. It supplies a
single rectangular matrix, including an empty reply's default first bit. -/
theorem nativeMBQCMeasuredRound_isometry {n : ℕ} {A : Type*} (s : RoundStep n) (cap : ℕ) (msg : Str)
    (chart : cvqcPrivate16_W × A ≃ Qubits n) :
    (nativeMBQCMeasuredRound s cap msg chart)ᴴ * nativeMBQCMeasuredRound s cap msg chart = 1 := by
  classical
  ext i j
  simp only [nativeMBQCMeasuredRound,Matrix.mul_apply,Matrix.conjTranspose_apply,Matrix.of_apply]
  let e : Qubits n ↪ cvqcPrivate16_W × (Qubits n × Qubits s.outW.length) :=
    ⟨nativeMBQCReportCopy s cap,cvqcPrivate16_nativeMBQCReportCopy_injective s cap⟩
  let U := s.responseMatrix msg
  let f (p : cvqcPrivate16_W × (Qubits n × Qubits s.outW.length)) : ℂ :=
    star (if nativeMBQCReportCopy s cap p.2.1 = p then U p.2.1 (chart i) else 0) *
      (if nativeMBQCReportCopy s cap p.2.1 = p then U p.2.1 (chart j) else 0)
  have hOutside : ∀ p ∉ Finset.univ.map e, f p = 0 := by
    intro p hp
    have hn : nativeMBQCReportCopy s cap p.2.1 ≠ p := by
      intro he
      exact hp (Finset.mem_map.mpr ⟨p.2.1,Finset.mem_univ _,he⟩)
    simp [f,hn]
  change (∑ p, f p) = _
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.map e)) (fun p _ hp => hOutside p hp),Finset.sum_map]
  have hOn (x : Qubits n) : f (e x) = star (U x (chart i)) * U x (chart j) := by
    dsimp only [f,e,nativeMBQCReportCopy,Function.Embedding.coeFn_mk]
    simp only [if_true]
  simp only [hOn]
  change (Uᴴ * U) (chart i) (chart j) = _
  rw [RoundStep.responseMatrix_unitary,Matrix.one_apply,Matrix.one_apply]
  simp [chart.injective.eq_iff]

/-- The actual real/ideal continuation retains the measured-Pauli
reference normalization for any residual density from the source.
The same ciphertext coefficient is used for every private source key. -/
theorem nativeMBQCMeasuredRound_pauli_reference {n : ℕ} {A : Type*} [Fintype A] (s : RoundStep n) (cap : ℕ) (msg : Str)
    (chart : cvqcPrivate16_W × A ≃ Qubits n) (Ω : Matrix A A ℂ) :
    ∑ q : cvqcPrivate16_W × cvqcPrivate16_W, refMass Ω (measuredPauliCoeff (nativeMBQCMeasuredRound s cap msg chart) q) = Ω.trace.re := by
  let M := nativeMBQCMeasuredRound s cap msg chart
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  rw [Complex.re_sum,Matrix.trace_mul_cycle, nativeMBQCMeasuredRound_isometry,Matrix.one_mul,
    Matrix.trace_kronecker,Matrix.trace_smul,Matrix.trace_one,smul_eq_mul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),one_mul] at h
  exact h

/-- The measured-Pauli refinement of the actual horizontal round preserves
exactly the reference mass of any carried chronological source operator.
The saved raw report and the remaining quantum workspace are both live. -/
theorem nativeMBQCMeasuredRound_precomposed_reference {n : ℕ} {A C : Type*} [Fintype A] [Fintype C]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (chart : cvqcPrivate16_W × A ≃ Qubits n)
    (K : Matrix (cvqcPrivate16_W × A) (cvqcPrivate16_W × C) ℂ) (Ω : Matrix C C ℂ) :
    let M := nativeMBQCMeasuredRound s cap msg chart * K
    let Ω₀ := (((Fintype.card cvqcPrivate16_W : ℂ)⁻¹) • (1 : Matrix cvqcPrivate16_W cvqcPrivate16_W ℂ)) ⊗ₖ Ω
    ∑ q : cvqcPrivate16_W × cvqcPrivate16_W, refMass Ω (measuredPauliCoeff M q) = refMass Ω₀ K := by
  intro M Ω₀
  have h := congrArg Complex.re (retainedReport_reference_trace M Ω)
  simp only [Complex.re_sum] at h
  simp only [refMass]
  rw [h]
  let U := nativeMBQCMeasuredRound s cap msg chart
  have hNorm : Uᴴ * U = 1 := nativeMBQCMeasuredRound_isometry s cap msg chart
  change (((U * K) * Ω₀ * (U * K)ᴴ).trace).re = _
  have hRotate : (U*K)*Ω₀*(U*K)ᴴ = U*(K*Ω₀*Kᴴ)*Uᴴ := by
    simp only [Matrix.conjTranspose_mul,Matrix.mul_assoc]
  rw [hRotate,Matrix.trace_mul_cycle,hNorm,Matrix.one_mul]

/-- Inverse coordinates of the consumed pad. This is a basis permutation
with the exact Z character on the original, unshifted measured bit. -/
def nativeMBQCIncomingMaskedVector {A : Type*} (pad : cvqcPrivate16_W × cvqcPrivate16_W) (u : cvqcPrivate16_W × A → ℂ) : cvqcPrivate16_W × A → ℂ :=
  fun p => PauliBinary.sign (pad.2 ⬝ᵥ (p.1+pad.1)) * u (p.1+pad.1,p.2)

private theorem cvqcPrivate16_measuredPad_add_add_cancel (p r : cvqcPrivate16_W) : (p+r)+r = p := by
  funext i
  exact (by decide : ∀ b t : ZMod 2, (b+t)+t = b) (p i) (r i)

/-- The shifted measured-row operator is exactly the native copied report
on the original masked input, before taking any average. -/
theorem retainedPaddedBranch_nativeMaskedVector {A B : Type*} [Fintype A]
    (M : Matrix (cvqcPrivate16_W × B) (cvqcPrivate16_W × A) ℂ) (decoded : cvqcPrivate16_W) (pad : cvqcPrivate16_W × cvqcPrivate16_W) (u : cvqcPrivate16_W × A → ℂ) (b : B) :
    (retainedPaddedBranch M decoded pad *ᵥ u) b =
      (M *ᵥ nativeMBQCIncomingMaskedVector pad u) (decoded+pad.1,b) := by
  let e := (Equiv.addRight pad.1).prodCongr (Equiv.refl A)
  simp only [Matrix.mulVec,dotProduct,retainedPaddedBranch,Matrix.of_apply]
  apply Fintype.sum_equiv e
  intro p
  change (M (decoded+pad.1,b) (p.1+pad.1,p.2) * PauliBinary.sign (pad.2 ⬝ᵥ p.1)) * u p =
    M (decoded+pad.1,b) (p.1+pad.1,p.2) *
      (PauliBinary.sign (pad.2 ⬝ᵥ ((p.1+pad.1)+pad.1)) * u ((p.1+pad.1)+pad.1,p.2))
  rw [cvqcPrivate16_measuredPad_add_add_cancel,mul_assoc]

/-- The original native measured-report branch, including the full raw
memory, is the exact branch used by the retained-report Pauli identity. -/
theorem nativeMBQCMeasuredRound_originalPad_branch {n : ℕ} {A : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (chart : cvqcPrivate16_W × A ≃ Qubits n)
    (decoded : cvqcPrivate16_W) (pad : cvqcPrivate16_W × cvqcPrivate16_W) (u : cvqcPrivate16_W × A → ℂ) (x : Qubits n) (a : Qubits s.outW.length) :
    (retainedPaddedBranch (nativeMBQCMeasuredRound s cap msg chart) decoded pad *ᵥ u) (x,a) =
      if decoded+pad.1 = (fun _ : Fin 1 => ((((List.ofFn a).take cap).getD 0 false).toNat : ZMod 2)) then
        rawResponse (some s) msg (List.ofFn a) (nativeMBQCIncomingMaskedVector pad u ∘ chart.symm) x else 0 := by
  rw [retainedPaddedBranch_nativeMaskedVector]
  exact nativeMBQCMeasuredRound_mulVec s cap msg chart _ _

private def cvqcPrivate16_measuredRawCore {n : ℕ} (s : RoundStep n) (msg : Str) (a : Qubits s.outW.length) :
    Matrix (Qubits n) (Qubits n) ℂ :=
  reportRows (s.responseMatrix msg) (fun x => decide ((fun i => x (s.outW.get i)) = a))

/-- The actual accepted suffix on an arbitrary density, including a
signed or unnormalized marked-source density, first reads the exact raw
report and sends the corresponding diagonal sector into the rest. -/
theorem nativeAcceptedOutput_measuredRawCore {O : Type*} [DecidableEq O]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds : ℕ) (history : Transcript) (s : RoundStep P.n) (hStep : P.steps[start]? = some s)
    (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let msg := next history
    nativeAcceptedOutput P next output start (rounds+1) history ρ o =
      ∑ a : Qubits s.outW.length,
        let K := cvqcPrivate16_measuredRawCore s msg a
        nativeAcceptedOutput P next output (start+1) rounds (history ++ [(msg,List.ofFn a)]) (K * ρ * Kᴴ) o := by
  intro msg
  let E (tr : Transcript) := adaptiveEffect P next (fun h => decide (output h = some o)) (start+1) rounds tr
  change (adaptiveEffect P next (fun h => decide (output h = some o)) start (rounds+1) history * ρ).trace = _
  rw [adaptiveEffect,hStep]
  change ((∑ a, (cvqcPrivate16_measuredRawCore s msg a)ᴴ * E (history ++ [(msg,List.ofFn a)]) * cvqcPrivate16_measuredRawCore s msg a) * ρ).trace = _
  rw [Matrix.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  let T := E (history ++ [(msg,List.ofFn a)])
  let K := cvqcPrivate16_measuredRawCore s msg a
  change (Kᴴ * T * K * ρ).trace = (T * (K * ρ * Kᴴ)).trace
  calc
    _ = (Kᴴ * (T * (K * ρ))).trace := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]

/-- The rows of the secret-free measured matrix with fixed first bit and
raw word are the exact physical raw response on the live ciphertext. -/
theorem nativeMBQCMeasuredRound_raw_submatrix {n : ℕ} {A : Type*}
    (s : RoundStep n) (cap : ℕ) (msg : Str) (chart : cvqcPrivate16_W × A ≃ Qubits n)
    (d : cvqcPrivate16_W) (a : Qubits s.outW.length) :
    (nativeMBQCMeasuredRound s cap msg chart).submatrix (fun x => (d,x,a)) id =
      if d = (fun _ : Fin 1 => ((((List.ofFn a).take cap).getD 0 false).toNat : ZMod 2)) then
        (cvqcPrivate16_measuredRawCore s msg a).submatrix id chart else 0 := by
  ext x y
  let first (word : Qubits s.outW.length) : cvqcPrivate16_W := fun _ => ((((List.ofFn word).take cap).getD 0 false).toNat : ZMod 2)
  let actual := x ∘ s.outW.get
  have hCopy : nativeMBQCReportCopy s cap x = (d,x,a) ↔ d = first a ∧ actual = a := by
    change (first actual,x,actual) = (d,x,a) ↔ _
    constructor
    · intro h
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj h
      have hA : actual = a := congrArg Prod.snd h₂
      exact ⟨h₁.symm.trans (congrArg first hA),hA⟩
    · rintro ⟨hd,ha⟩
      exact Prod.ext ((congrArg first ha).trans hd.symm) (Prod.ext rfl ha)
  change (if nativeMBQCReportCopy s cap x = (d,x,a) then s.responseMatrix msg x (chart y) else 0) =
    (if d = first a then (cvqcPrivate16_measuredRawCore s msg a).submatrix id chart else 0) x y
  simp only [hCopy]
  by_cases hd : d = first a
  · simp only [hd,true_and,if_true,Matrix.submatrix_apply,id_eq,cvqcPrivate16_measuredRawCore,reportRows,
      Matrix.of_apply,decide_eq_true_eq]
    rfl
  · simp only [hd,false_and,if_false,Matrix.zero_apply]

/-- The complete copied-report density splits into the original physical
raw-report branches. Select the same report on the left and right. -/
theorem nativeMBQCMeasuredRound_rawDensity {n : ℕ} {A : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (chart : cvqcPrivate16_W × A ≃ Qubits n)
    (ρ : Matrix (Qubits n) (Qubits n) ℂ) (a : Qubits s.outW.length) :
    let K := cvqcPrivate16_measuredRawCore s msg a
    let U := nativeMBQCMeasuredRound s cap msg chart
    let D := U * (ρ.submatrix chart chart) * Uᴴ
    (∑ d : cvqcPrivate16_W, D.submatrix (fun x => (d,x,a)) (fun x => (d,x,a))) = K * ρ * Kᴴ := by
  intro K U D
  let first : cvqcPrivate16_W := fun _ => ((((List.ofFn a).take cap).getD 0 false).toNat : ZMod 2)
  let place (d : cvqcPrivate16_W) (x : Qubits n) := (d,x,a)
  let R := ρ.submatrix chart chart
  have hCore (d : cvqcPrivate16_W) : U.submatrix (place d) id = if d = first then K.submatrix id chart else 0 :=
    nativeMBQCMeasuredRound_raw_submatrix s cap msg chart d a
  have hMatrix (d : cvqcPrivate16_W) : D.submatrix (place d) (place d) = (U.submatrix (place d) id) * R * (U.submatrix (place d) id)ᴴ := by
    change (U * R * Uᴴ).submatrix (place d) (place d) = _
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
        Matrix.conjTranspose_submatrix,Matrix.submatrix_id_id]
  change (∑ d : cvqcPrivate16_W, D.submatrix (place d) (place d)) = _
  simp only [hMatrix,hCore]
  rw [Finset.sum_eq_single first]
  · rw [if_pos rfl,Matrix.conjTranspose_submatrix]
    change ((K.submatrix id chart) * (ρ.submatrix chart chart)) * (Kᴴ.submatrix chart id) = _
    rw [Matrix.submatrix_mul_equiv,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]
  · intro j _ hj
    simp only [if_neg hj,Matrix.zero_mul]
  · simp

/-- Bind the measured-round Pauli representation to the actual adaptive
accepted output. The input may be the reindexed marked-source density.
The next message sees the entire original raw report and the quantum
continuation receives its exact unnormalized matrix block. -/
theorem nativeAcceptedOutput_measuredRound {O A : Type*} [DecidableEq O] [Fintype A]
    (P : Prover) (next : Transcript → Str) (output : Transcript → Option O)
    (start rounds cap : ℕ) (history : Transcript) (s : RoundStep P.n) (hStep : P.steps[start]? = some s)
    (chart : cvqcPrivate16_W × A ≃ Qubits P.n) (ρ : Matrix (Qubits P.n) (Qubits P.n) ℂ) (o : O) :
    let msg := next history
    let U := nativeMBQCMeasuredRound s cap msg chart
    let D := U * (ρ.submatrix chart chart) * Uᴴ
    nativeAcceptedOutput P next output start (rounds+1) history ρ o =
      ∑ a : Qubits s.outW.length,
        nativeAcceptedOutput P next output (start+1) rounds (history ++ [(msg,List.ofFn a)])
          (∑ d : cvqcPrivate16_W, D.submatrix (fun x => (d,x,a)) (fun x => (d,x,a))) o := by
  intro msg U D
  rw [nativeAcceptedOutput_measuredRawCore P next output start rounds history s hStep ρ o]
  apply Finset.sum_congr rfl
  intro a _
  rw [nativeMBQCMeasuredRound_rawDensity s cap msg chart ρ a]

/-- Feed the exact remaining raw report and the live prover state into
the actual adaptive continuation. This is a common linear map for all
refinements of the same updated verifier key. -/
def nativeMBQCAcceptedPostReports {O : Type*} [DecidableEq O]
    (P : Prover) (s : RoundStep P.n) (msg : Str)
    (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    Matrix (Qubits P.n × Qubits s.outW.length) (Qubits P.n × Qubits s.outW.length) ℂ →ₗ[ℂ] (O → ℂ) where
  toFun ρ := ∑ a : Qubits s.outW.length,
    nativeAcceptedOutput P next output start rounds (history ++ [(msg,List.ofFn a)])
      (ρ.submatrix (fun x => (x,a)) (fun x => (x,a)))
  map_add' ρ τ := by
    simp only [Matrix.submatrix_add, Pi.add_apply, map_add, Finset.sum_add_distrib]
  map_smul' c ρ := by
    simp only [Matrix.submatrix_smul,Pi.smul_apply,map_smul,RingHom.id_apply,Finset.smul_sum]

/-- The physical masked real-copy row or checked trap row inherits the
retained-report Pauli identity under the actual adaptive continuation.
An arbitrary reindexed marked density can be used on the input, with
its raw source record fixed in the continuation history. -/
theorem nativeMBQCMeasuredRound_acceptedFeedback_cross {O A : Type*} [DecidableEq O]
    [Fintype A] [DecidableEq A]
    (P : Prover) (s : RoundStep P.n) (cap : ℕ) (msg : Str)
    (chart : cvqcPrivate16_W × A ≃ Qubits P.n) (markedDensity : Matrix (cvqcPrivate16_W × A) (cvqcPrivate16_W × A) ℂ)
    (F : cvqcPrivate16_W → Matrix A A ℂ) (phase : cvqcPrivate16_W → ℂ) (hPhase : ∀ d, ‖phase d‖ = 1) (passed : Finset cvqcPrivate16_W)
    (next : Transcript → Str) (output : Transcript → Option O) (start rounds : ℕ) (history : Transcript) :
    let M := nativeMBQCMeasuredRound s cap msg chart
    let T := nativeMBQCAcceptedPostReports P s msg next output start rounds history
    let lifted (d : cvqcPrivate16_W) := (1 : Matrix cvqcPrivate16_W cvqcPrivate16_W ℂ) ⊗ₖ F d
    T ((Fintype.card (cvqcPrivate16_W × cvqcPrivate16_W) : ℂ)⁻¹ • (∑ pad : cvqcPrivate16_W × cvqcPrivate16_W, ∑ d ∈ passed,
      (retainedPaddedBranch M d pad * (phase d • lifted d)) * markedDensity *
        (retainedPaddedBranch M d pad * (phase d • lifted d))ᴴ)) =
      ∑ q : cvqcPrivate16_W × cvqcPrivate16_W, ∑ d ∈ passed, T
        ((retainedDecodedPauliBranch (measuredPauliCoeff M) d q * lifted d) * markedDensity *
          (retainedDecodedPauliBranch (measuredPauliCoeff M) d q * lifted d)ᴴ) := by
  intro M T lifted
  rw [retainedReport_cross_feedback M M markedDensity F phase hPhase passed]
  simp only [map_sum,lifted]

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCPauliHistory


set_option autoImplicit false
set_option maxHeartbeats 950000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Classical Kronecker

noncomputable section

private abbrev cvqcPrivate17_W := Fin 1 → ZMod 2

/-- The output of the carried operator after selecting the original raw
word. All prover data coordinates are kept in the conditional matrix. -/
def nativeMBQCPauliRawBranch {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate17_W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (cvqcPrivate17_W × C) ℂ) (q : cvqcPrivate17_W × cvqcPrivate17_W) (a : Qubits s.outW.length) : Matrix (Qubits n) C ℂ :=
  let M := nativeMBQCMeasuredRound s cap msg physical * (K.submatrix physical id)
  (measuredPauliCoeff M q).submatrix (fun x => (x,a)) id

private theorem cvqcPrivate17_refMass_sum_rawRows {A B R : Type*} [Fintype A] [Fintype B] [Fintype R]
    (Ω : Matrix A A ℂ) (K : Matrix (B × R) A ℂ) :
    ∑ r, refMass Ω (K.submatrix (fun x : B => (x,r)) id) = refMass Ω K := by
  have h (r : R) : (K.submatrix (fun x : B => (x,r)) id) * Ω * (K.submatrix (fun x : B => (x,r)) id)ᴴ =
      (K * Ω * Kᴴ).submatrix (fun x : B => (x,r)) (fun x : B => (x,r)) := by
    symm
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
  simp only [refMass,h,Matrix.trace,Matrix.diag_apply,Matrix.submatrix_apply,Complex.re_sum]
  rw [Fintype.sum_prod_type]
  exact Finset.sum_comm

private def cvqcPrivate17_extendMeasuredReference {C : Type*} (Ω : Matrix C C ℂ) : Matrix (cvqcPrivate17_W × C) (cvqcPrivate17_W × C) ℂ :=
  (((Fintype.card cvqcPrivate17_W : ℂ)⁻¹) • (1 : Matrix cvqcPrivate17_W cvqcPrivate17_W ℂ)) ⊗ₖ Ω

theorem refMass_reindex_columns {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (K : Matrix B A ℂ) (Ω : Matrix C C ℂ) (e : C ≃ A) :
    refMass Ω (K.submatrix id e) = refMass (Ω.submatrix e.symm e.symm) K := by
  unfold refMass
  rw [Matrix.conjTranspose_submatrix]
  have h : K.submatrix id e * Ω = (K * Ω.submatrix e.symm e.symm).submatrix id e := by
    rw [← Matrix.submatrix_mul_equiv K _ id e e]
    congr 1
    ext x y
    simp only [Matrix.submatrix_apply, Equiv.symm_apply_apply]
  rw [h,Matrix.submatrix_mul_equiv,Matrix.submatrix_id_id]

private theorem cvqcPrivate17_refMass_reindex_rows {A B C : Type*} [Fintype A] [Fintype B] [Fintype C]
    (K : Matrix B A ℂ) (Ω : Matrix A A ℂ) (e : C ≃ B) : refMass Ω (K.submatrix e id) = refMass Ω K := by
  unfold refMass
  have h : K.submatrix e id * Ω * (K.submatrix e id)ᴴ = (K * Ω * Kᴴ).submatrix e e := by
    symm
    rw [Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,Matrix.submatrix_mul _ _ _ id _ Function.bijective_id,
      Matrix.submatrix_id_id,Matrix.conjTranspose_submatrix]
  rw [h]
  congr 1
  exact e.sum_comp (fun p => (K * Ω * Kᴴ) p p)

/-- The actual raw refinement of a measured-Pauli step and its new Pauli
label form an exactly normalized family on the previous reference.
The physical prover chart and plaintext chart are allowed to differ. -/
theorem nativeMBQCPauliRawBranch_reference {n : ℕ} {A C D : Type*} [Fintype A] [Fintype C] [Fintype D]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate17_W × A ≃ Qubits n) (plain : cvqcPrivate17_W × C ≃ D)
    (K : Matrix (Qubits n) D ℂ) (Ω : Matrix C C ℂ) :
    (∑ q : cvqcPrivate17_W × cvqcPrivate17_W, ∑ a : Qubits s.outW.length, refMass Ω
        (nativeMBQCPauliRawBranch s cap msg physical (K.submatrix id plain) q a)) =
      refMass ((cvqcPrivate17_extendMeasuredReference Ω).submatrix plain.symm plain.symm) K := by
  let K₁ := K.submatrix id plain
  simp only [nativeMBQCPauliRawBranch,cvqcPrivate17_refMass_sum_rawRows]
  rw [nativeMBQCMeasuredRound_precomposed_reference]
  change refMass (cvqcPrivate17_extendMeasuredReference Ω) (K₁.submatrix physical id) = _
  rw [cvqcPrivate17_refMass_reindex_rows,refMass_reindex_columns]

/-- Each round refines previous records by the common measured Pauli and
its actual raw report. The adaptive public instructions see only the
latter, together with the preceding native transcript. -/
abbrev NativeMBQCPauliHistory {n : ℕ} (step : ℕ → RoundStep n) : ℕ → Type
  | 0 => Unit
  | k+1 => NativeMBQCPauliHistory step k × ((cvqcPrivate17_W × cvqcPrivate17_W) × Qubits (step k).outW.length)

noncomputable instance nativeMBQCPauliHistoryFintype {n : ℕ} (step : ℕ → RoundStep n) :
    (k : ℕ) → Fintype (NativeMBQCPauliHistory step k)
  | 0 => inferInstanceAs (Fintype Unit)
  | k+1 => @instFintypeProd (NativeMBQCPauliHistory step k) ((cvqcPrivate17_W × cvqcPrivate17_W) × Qubits (step k).outW.length)
      (nativeMBQCPauliHistoryFintype step k) inferInstance

def nativeMBQCPauliTranscript {n : ℕ} (step : ℕ → RoundStep n) (next : Transcript → Str) (history : Transcript) :
    (k : ℕ) → NativeMBQCPauliHistory step k → Transcript
  | 0, _ => history
  | k+1, (h,_,a) =>
    let prior := nativeMBQCPauliTranscript step next history k h
    prior ++ [(next prior,List.ofFn a)]

/-- The carried ciphertext operator for each complete measured Pauli
history, with the actual raw-prefix-dependent response at every step.
The plaintext coordinate type drops one consumed qubit per round. -/
def nativeMBQCPauliHistoryOperator {n : ℕ} {A : Type*} [Fintype A] {limit : ℕ}
    (step : ℕ → RoundStep n) (cap : ℕ) (next : Transcript → Str) (history : Transcript)
    (physical : (k : ℕ) → cvqcPrivate17_W × A ≃ Qubits n)
    (D : ℕ → Type*) [∀ i,Fintype (D i)] (plain : ∀ k, k < limit → cvqcPrivate17_W × D (k+1) ≃ D k)
    (initial : Matrix (Qubits n) (D 0) ℂ) :
    (k : ℕ) → k ≤ limit → NativeMBQCPauliHistory step k → Matrix (Qubits n) (D k) ℂ
  | 0, _, _ => initial
  | k+1, hk, (h,q,a) =>
    let K := nativeMBQCPauliHistoryOperator step cap next history physical D plain initial k (by omega) h
    nativeMBQCPauliRawBranch (step k) cap (next (nativeMBQCPauliTranscript step next history k h)) (physical k)
      (K.submatrix id (plain k (by omega))) q a

/-- Along an arbitrarily adaptive native measured-round schedule, summing
all original raw records and all common Pauli refinements preserves the
initial ciphertext reference mass of the reindexed source operator. -/
theorem nativeMBQCPauliHistory_reference {n : ℕ} {A : Type*} [Fintype A] {limit : ℕ}
    (step : ℕ → RoundStep n) (cap : ℕ) (next : Transcript → Str) (history : Transcript)
    (physical : (k : ℕ) → cvqcPrivate17_W × A ≃ Qubits n)
    (D : ℕ → Type*) [∀ i,Fintype (D i)] (plain : ∀ k, k < limit → cvqcPrivate17_W × D (k+1) ≃ D k)
    (initial : Matrix (Qubits n) (D 0) ℂ) (Ω : (k : ℕ) → Matrix (D k) (D k) ℂ)
    (hΩ : ∀ k hk, Ω k = (cvqcPrivate17_extendMeasuredReference (Ω (k+1))).submatrix (plain k hk).symm (plain k hk).symm)
    (k : ℕ) (hk : k ≤ limit) :
    ∑ h : NativeMBQCPauliHistory step k, refMass (Ω k)
      (nativeMBQCPauliHistoryOperator step cap next history physical D plain initial k hk h) = refMass (Ω 0) initial := by
  induction k with
  | zero =>
    change (∑ _ : Unit, refMass (Ω 0) initial) = refMass (Ω 0) initial
    exact Fintype.sum_unique _
  | succ k ih =>
    have hlt : k < limit := by omega
    have hk' : k ≤ limit := hlt.le
    rw [← ih hk']
    change (∑ p : NativeMBQCPauliHistory step k × ((cvqcPrivate17_W × cvqcPrivate17_W) × Qubits (step k).outW.length), _) = _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro h _
    rw [Fintype.sum_prod_type]
    let K := nativeMBQCPauliHistoryOperator step cap next history physical D plain initial k hk' h
    let msg := next (nativeMBQCPauliTranscript step next history k h)
    change (∑ q : cvqcPrivate17_W × cvqcPrivate17_W, ∑ a : Qubits (step k).outW.length,
      refMass (Ω (k+1)) (nativeMBQCPauliRawBranch (step k) cap msg (physical k) (K.submatrix id (plain k hlt)) q a)) = refMass (Ω k) K
    rw [nativeMBQCPauliRawBranch_reference,hΩ k hlt]

private abbrev cvqcPrivate17_PlainBits (remaining : ℕ) := Fin remaining → ZMod 2

private def cvqcPrivate17_measuredBitsEquiv (remaining : ℕ) : cvqcPrivate17_W × cvqcPrivate17_PlainBits remaining ≃ cvqcPrivate17_PlainBits (remaining+1) where
  toFun p := Fin.cons (p.1 0) p.2
  invFun p := (fun _ => p 0, Fin.tail p)
  left_inv := by
    rintro ⟨w,t⟩
    apply Prod.ext
    · funext i; fin_cases i; simp
    · change Fin.tail (Fin.cons (α := fun _ : Fin (remaining+1) => ZMod 2) (w 0) t) = t
      exact Fin.tail_cons _ _
  right_inv := fun p => Fin.cons_self_tail p

/-- The measured plaintext coordinates are consumed in their public
chronological order, while the remaining inputs stay in the same bank. -/
def nativeMeasuredPlainChart {R : Type*} (limit k : ℕ) (hk : k < limit) :
    cvqcPrivate17_W × (cvqcPrivate17_PlainBits (limit-(k+1)) × R) ≃ (cvqcPrivate17_PlainBits (limit-k) × R) :=
  let e : cvqcPrivate17_PlainBits (limit-(k+1)+1) ≃ cvqcPrivate17_PlainBits (limit-k) :=
    Equiv.cast (congrArg cvqcPrivate17_PlainBits (by omega : limit-(k+1)+1 = limit-k))
  (Equiv.prodAssoc cvqcPrivate17_W (cvqcPrivate17_PlainBits (limit-(k+1))) R).symm.trans
    (((cvqcPrivate17_measuredBitsEquiv _).trans e).prodCongr (Equiv.refl R))

/-- The literal reference is the maximally mixed remaining plaintext
register tensored with exactly the same auxiliary density. -/
def nativeMeasuredUniformReference {A R : Type*} [Fintype A] (ρ : Matrix R R ℂ) : Matrix (A × R) (A × R) ℂ :=
  (((Fintype.card A : ℂ)⁻¹) • (1 : Matrix A A ℂ)) ⊗ₖ ρ

private theorem cvqcPrivate17_extendMeasuredUniformReference {A B R : Type*} [Fintype A] [Fintype B]
    (e : cvqcPrivate17_W × A ≃ B) (ρ : Matrix R R ℂ) :
    let E := (Equiv.prodAssoc cvqcPrivate17_W A R).symm.trans (e.prodCongr (Equiv.refl R))
    cvqcPrivate17_extendMeasuredReference (nativeMeasuredUniformReference (A := A) ρ) =
      (nativeMeasuredUniformReference (A := B) ρ).submatrix E E := by
  intro E
  ext ⟨w,a,r⟩ ⟨u,b,s⟩
  have hCard : (Fintype.card B : ℂ)⁻¹ = (Fintype.card cvqcPrivate17_W : ℂ)⁻¹ * (Fintype.card A : ℂ)⁻¹ := by
    rw [Fintype.card_congr e.symm,Fintype.card_prod,Nat.cast_mul,mul_inv_rev,mul_comm]
  have hEq : e (w,a) = e (u,b) ↔ w = u ∧ a = b := by simp [e.injective.eq_iff,Prod.mk.injEq]
  change _ = (nativeMeasuredUniformReference (A := B) ρ) (e (w,a),r) (e (u,b),s)
  simp only [cvqcPrivate17_extendMeasuredReference,nativeMeasuredUniformReference,Matrix.kronecker_apply,Matrix.smul_apply,
    smul_eq_mul,Matrix.one_apply,hEq,hCard]
  by_cases hw : w = u <;> by_cases ha : a = b <;>
    simp only [hw,ha,if_true,if_false,and_true,and_false,mul_zero,zero_mul,mul_one,mul_assoc]

/-- Restoring the measured coordinate to the uniform reference agrees
with the full reference under any matching chart. -/
theorem nativeMeasuredUniformReference_split {A B R : Type*} [Fintype A] [Fintype B]
    (e : cvqcPrivate17_W × A ≃ B) (ρ : Matrix R R ℂ) :
    let E := (Equiv.prodAssoc cvqcPrivate17_W A R).symm.trans (e.prodCongr (Equiv.refl R))
    (((Fintype.card cvqcPrivate17_W : ℂ)⁻¹) • (1 : Matrix cvqcPrivate17_W cvqcPrivate17_W ℂ)) ⊗ₖ nativeMeasuredUniformReference (A := A) ρ =
      (nativeMeasuredUniformReference (A := B) ρ).submatrix E E :=
  cvqcPrivate17_extendMeasuredUniformReference e ρ

private theorem cvqcPrivate17_nativeMeasuredUniformReference_step {R : Type*} (limit k : ℕ) (hk : k < limit)
    (ρ : Matrix R R ℂ) :
    nativeMeasuredUniformReference (A := cvqcPrivate17_PlainBits (limit-k)) ρ =
      (cvqcPrivate17_extendMeasuredReference (nativeMeasuredUniformReference (A := cvqcPrivate17_PlainBits (limit-(k+1))) ρ)).submatrix
        (nativeMeasuredPlainChart limit k hk).symm (nativeMeasuredPlainChart limit k hk).symm := by
  let e := (cvqcPrivate17_measuredBitsEquiv (limit-(k+1))).trans (Equiv.cast (congrArg cvqcPrivate17_PlainBits (by omega : limit-(k+1)+1 = limit-k)))
  let E := nativeMeasuredPlainChart (R := R) limit k hk
  have h := cvqcPrivate17_extendMeasuredUniformReference e ρ
  dsimp only at h
  change cvqcPrivate17_extendMeasuredReference _ = (nativeMeasuredUniformReference (A := cvqcPrivate17_PlainBits (limit-k)) ρ).submatrix E E at h
  rw [h,Matrix.submatrix_submatrix]
  ext x y
  simp only [Matrix.submatrix_apply,Function.comp_apply,E,Equiv.apply_symm_apply]

/-- The adaptive measured rounds preserve the exact uniform reference
mass, with the same auxiliary density and the original raw prefix. -/
theorem nativeMBQCPauliHistory_uniformReference {n : ℕ} {A R : Type*} [Fintype A] [Fintype R]
    (step : ℕ → RoundStep n) (cap : ℕ) (next : Transcript → Str) (history : Transcript)
    (physical : (k : ℕ) → cvqcPrivate17_W × A ≃ Qubits n) (limit : ℕ)
    (initial : Matrix (Qubits n) (cvqcPrivate17_PlainBits limit × R) ℂ) (aux : Matrix R R ℂ) (k : ℕ) (hk : k ≤ limit) :
    let D := fun i => cvqcPrivate17_PlainBits (limit-i) × R
    let Ω (i : ℕ) := nativeMeasuredUniformReference (A := cvqcPrivate17_PlainBits (limit-i)) aux
    ∑ h : NativeMBQCPauliHistory step k, refMass (Ω k)
      (nativeMBQCPauliHistoryOperator step cap next history physical D (nativeMeasuredPlainChart limit) initial k hk h) =
      refMass (nativeMeasuredUniformReference aux) initial := by
  intro D Ω
  exact nativeMBQCPauliHistory_reference step cap next history physical D (nativeMeasuredPlainChart limit) initial Ω
    (fun i hi => cvqcPrivate17_nativeMeasuredUniformReference_step limit i hi aux) k hk

end

end QSampVerif.NativeFixedTranscript

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MBQCMeasuredKeyReindex


set_option autoImplicit false

namespace QSampVerif

private abbrev cvqcPrivate18_OriginalRowKeys := (ZMod 2 × ZMod 8 × ZMod 2 × ZMod 8) × ZMod 2
private abbrev cvqcPrivate18_BeforeRead := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8 × ZMod 8
private abbrev cvqcPrivate18_AfterRead := ZMod 2 × ZMod 2 × ZMod 2 × ZMod 8 × ZMod 8 × ZMod 2

/-- Decode the raw bit at a fixed actual mask and recover the same raw
bit in the reverse calculation. -/
def mbqcReportDecodeEquiv (r : ZMod 2) : Bool ≃ ZMod 2 where
  toFun := fun b => decodedTeleportBit b r
  invFun := fun d => xor (decide (d = 1)) (decide (r = 1))
  left_inv := by revert r; decide
  right_inv := by revert r; decide

/-- Replace only the consumed report bit and the surviving private key.
The public masked command is retained unchanged along with all prior
key-independent raw records. -/
def mbqcAfterReadKeyEquiv (feedback : Bool) : cvqcPrivate18_BeforeRead × Bool ≃ cvqcPrivate18_AfterRead where
  toFun p :=
    let r := p.1.1
    let d := mbqcReportDecodeEquiv r p.2
    let old := (p.1.2.2.1,p.1.2.2.2.1)
    let new := if feedback then teleportOutputKeyEquiv d old else old
    (r,p.1.2.1,new.1,new.2,p.1.2.2.2.2,d)
  invFun p :=
    let r := p.1
    let d := p.2.2.2.2.2
    let new := (p.2.2.1,p.2.2.2.1)
    let old := if feedback then (teleportOutputKeyEquiv d).symm new else new
    ((r,p.2.1,old.1,old.2,p.2.2.2.2.1),(mbqcReportDecodeEquiv r).symm d)
  left_inv := by
    rintro ⟨⟨r,x,s,a,δ⟩,b⟩
    cases feedback <;> simp only [Bool.false_eq_true,if_false,if_true,Prod.mk.eta,Equiv.symm_apply_apply]
  right_inv := by
    rintro ⟨r,x,s,a,δ,d⟩
    cases feedback <;> simp only [Bool.false_eq_true,if_false,if_true,Prod.mk.eta,Equiv.apply_symm_apply]

/-- Reindex the four original MBQC pad coordinates, the independent
measurement mask, and the actual raw reply bit. The new coordinates
are the consumed Pauli masks, surviving key, command, and decoded bit. -/
def mbqcMeasuredKeyEquiv (γ : ZMod 8) (feedback : Bool) : cvqcPrivate18_OriginalRowKeys × Bool ≃ cvqcPrivate18_AfterRead :=
  ((teleportKeyEquiv γ).prodCongr (Equiv.refl Bool)).trans (mbqcAfterReadKeyEquiv feedback)

/-- The original key average with outcome weights intact can be rewritten
using the exact command and surviving key, for any matrix or density
value of the branch. The outgoing raw bit remains recoverable through
the mask and decoded report. -/
theorem mbqcMeasuredKeyEquiv_sum {A : Type*} [AddCommMonoid A] (γ : ZMod 8) (feedback : Bool)
    (branch : cvqcPrivate18_OriginalRowKeys × Bool → A) :
    (∑ old, branch old) = ∑ new, branch ((mbqcMeasuredKeyEquiv γ feedback).symm new) :=
  ((mbqcMeasuredKeyEquiv γ feedback).symm.sum_comp branch).symm

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeMBQCCarriedRound


set_option autoImplicit false
set_option maxHeartbeats 850000

namespace QSampVerif.NativeFixedTranscript

open QAlgorithms QAlgorithms.Complexity Distillation
open scoped Matrix Kronecker Classical

noncomputable section

private abbrev cvqcPrivate19_W := Fin 1 → ZMod 2

/-- A literal raw reply selects the current native response while its
measured report coordinate remains available for the original-mask twirl. -/
def nativeMBQCCarriedRound {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate19_W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (cvqcPrivate19_W × C) ℂ) (a : Qubits s.outW.length) :
    Matrix (cvqcPrivate19_W × Qubits n) (cvqcPrivate19_W × C) ℂ :=
  (nativeMBQCMeasuredRound s cap msg physical * (K.submatrix physical id)).submatrix
    (fun p => (p.1,p.2,a)) id

/-- The carried round is the actual requested response times the incoming
ciphertext operator on every compatible raw plaintext-coordinate branch. -/
theorem nativeMBQCCarriedRound_apply {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate19_W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (cvqcPrivate19_W × C) ℂ) (a : Qubits s.outW.length) (b : cvqcPrivate19_W) (y : Qubits n) (p : cvqcPrivate19_W × C) :
    nativeMBQCCarriedRound s cap msg physical K a (b,y) p =
      if nativeMBQCReportCopy s cap y = (b,y,a) then (s.responseMatrix msg * K) y p else 0 := by
  unfold nativeMBQCCarriedRound
  simp only [Matrix.submatrix_apply,id_eq,Matrix.mul_apply,nativeMBQCMeasuredRound,Matrix.of_apply]
  rw [← physical.sum_comp (fun x => s.responseMatrix msg y x * K x p)]
  by_cases h : nativeMBQCReportCopy s cap y = (b,y,a) <;> simp [h]

/-- Selecting the literal raw report commutes with the measured Pauli
expansion and yields the exact carried operator used at the next stage. -/
theorem nativeMBQCCarriedRound_measuredPauliCoeff {n : ℕ} {A C : Type*} [Fintype A]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate19_W × A ≃ Qubits n)
    (K : Matrix (Qubits n) (cvqcPrivate19_W × C) ℂ) (a : Qubits s.outW.length) (q : cvqcPrivate19_W × cvqcPrivate19_W) :
    measuredPauliCoeff (nativeMBQCCarriedRound s cap msg physical K a) q =
      nativeMBQCPauliRawBranch s cap msg physical K q a := by
  rfl

/-- For a real horizontal measurement, the original pad average with
arbitrary distinct incoming cross-term operators is exactly the factored
updated-key density at each actual raw reply. -/
theorem nativeMBQCCarriedRound_teleportation_cross {n : ℕ} {A R : Type*} [Fintype A]
    [Fintype R] [DecidableEq R] (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate19_W × A ≃ Qubits n)
    (K L : Matrix (Qubits n) (cvqcPrivate19_W × (Bool × R)) ℂ) (a : Qubits s.outW.length)
    (ψ φ : cvqcPrivate19_W × (Bool × R) → ℂ) (x : ZMod 2) (t : ZMod 8) (otherPad : Matrix R R ℂ) (pass : cvqcPrivate19_W → Bool) :
    let M := nativeMBQCCarriedRound s cap msg physical K a
    let N := nativeMBQCCarriedRound s cap msg physical L a
    let oldPad (d : cvqcPrivate19_W) := (1 : Matrix cvqcPrivate19_W cvqcPrivate19_W ℂ) ⊗ₖ (survivingPadBeforeFeedback x (d 0) t ⊗ₖ otherPad)
    let raw D d p := retainedPaddedBranch D d p * oldPad d
    let P := padXT x t ⊗ₖ otherPad
    let u (q : cvqcPrivate19_W × cvqcPrivate19_W) := decodedCopyVector pass (teleportCopyBranch q ψ)
    let v (q : cvqcPrivate19_W × cvqcPrivate19_W) := decodedCopyVector pass (teleportCopyBranch q φ)
    (Fintype.card (cvqcPrivate19_W × cvqcPrivate19_W) : ℂ)⁻¹ • (∑ p : cvqcPrivate19_W × cvqcPrivate19_W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (raw M d p *ᵥ ψ) (star (raw N d p *ᵥ φ))) =
      ∑ q : cvqcPrivate19_W × cvqcPrivate19_W, (nativeMBQCPauliRawBranch s cap msg physical K q a * P) *
        traceExtracted (Matrix.vecMulVec (u q) (star (v q))) *
        (nativeMBQCPauliRawBranch s cap msg physical L q a * P)ᴴ := by
  have h := teleportation_retainedReport_copyRecord_cross
    (nativeMBQCCarriedRound s cap msg physical K a) (nativeMBQCCarriedRound s cap msg physical L a)
    ψ φ x t otherPad pass
  dsimp only at h ⊢
  rw [h]
  apply Finset.sum_congr rfl
  intro q _
  rw [← traceExtracted_decodedCopyVector_apply_cross]
  rfl

/-- The trap case preserves both arbitrary incoming cross-term operators
and the same physical raw response, while projecting the private record
against the verifier's check. -/
theorem nativeMBQCCarriedRound_trap_cross {n : ℕ} {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (s : RoundStep n) (cap : ℕ) (msg : Str) (physical : cvqcPrivate19_W × A ≃ Qubits n)
    (K L : Matrix (Qubits n) (cvqcPrivate19_W × C) ℂ) (a : Qubits s.outW.length) (P : Matrix C C ℂ)
    (ψ φ : cvqcPrivate19_W × C → ℂ) (pass : cvqcPrivate19_W → Bool) :
    let M := nativeMBQCCarriedRound s cap msg physical K a
    let N := nativeMBQCCarriedRound s cap msg physical L a
    let raw D d p := retainedPaddedBranch D d p * ((1 : Matrix cvqcPrivate19_W cvqcPrivate19_W ℂ) ⊗ₖ P)
    let u (q : cvqcPrivate19_W × cvqcPrivate19_W) := decodedCopyVector pass (TrapCopy.trapDecodedPauliBranch q ψ)
    let v (q : cvqcPrivate19_W × cvqcPrivate19_W) := decodedCopyVector pass (TrapCopy.trapDecodedPauliBranch q φ)
    (Fintype.card (cvqcPrivate19_W × cvqcPrivate19_W) : ℂ)⁻¹ • (∑ p : cvqcPrivate19_W × cvqcPrivate19_W, ∑ d ∈ Finset.univ.filter (fun d => pass d),
      Matrix.vecMulVec (raw M d p *ᵥ ψ) (star (raw N d p *ᵥ φ))) =
      ∑ q : cvqcPrivate19_W × cvqcPrivate19_W, (nativeMBQCPauliRawBranch s cap msg physical K q a * P) *
        traceExtracted (Matrix.vecMulVec (u q) (star (v q))) *
        (nativeMBQCPauliRawBranch s cap msg physical L q a * P)ᴴ := by
  exact TrapCopy.trap_retainedReport_copyRecord_cross _ _ P ψ φ pass

end

end QSampVerif.NativeFixedTranscript

end


