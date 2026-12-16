-- Prove2me | Definitions.hex_01.hex_fc.Def_CVQC_QuantumCircuits_803603fc35
-- name    : CVQC_QuantumCircuits_803603fc35
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T18:45:20.833516+00:00
-- url     : https://prove2.me/theorems/01fc1e7a-8313-5017-85f7-1c694997e789
-- title:
--   Native evaluator, retained reports, and terminal teleportation
-- statement:
--   - **Unused Terminal Outputs.** Append the fixed plaintext workspace ket. The unused workspace is indexed first.
--   - **Dynamic Target Metadata.** The native gate and readout fields travel with the unary source width and precision.
--   - **Factorizable Input Mass.** Reference mass is the squared norm of the resource after applying the outer operator when its input is a pure state.
--   - **Circuit Emitter.** A uniform polynomial-time backend writes the published layer count, singleton layer prefixes, instruction tags, and wire indices from a valid H/CCZ word.
--
--   The corresponding formal source files are [Lem_QSampVerif_UnusedTerminalOutputs](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UnusedTerminalOutputs.lean), [Lem_QSampVerif_DynamicTargetMetadata](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DynamicTargetMetadata.lean), [Lem_QSampVerif_FactorizableInputMass](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FactorizableInputMass.lean), [Lem_QSampVerif_NativeCircuitEmitter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeCircuitEmitter.lean), [Lem_QSampVerif_RoundEffects](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RoundEffects.lean), [Lem_QSampVerif_NativeResponse](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeResponse.lean), [Lem_QSampVerif_NativeEvalProgram](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeEvalProgram.lean), [Lem_QSampVerif_NativeFixedReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeFixedReport.lean), [Lem_QSampVerif_NativeOpcodeGeometry](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeOpcodeGeometry.lean), [Lem_QSampVerif_DistillationHadamardFrame](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationHadamardFrame.lean), [Lem_QSampVerif_DistillationOneBad](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationOneBad.lean), [Lem_QSampVerif_DistillationRetainedReport](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationRetainedReport.lean), [Lem_QSampVerif_DistillationOuterResidual](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_DistillationOuterResidual.lean), [Lem_QSampVerif_MeasurementFeedback](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_MeasurementFeedback.lean), [Lem_QSampVerif_RealCopyTeleportation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCopyTeleportation.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_UnusedTerminalOutputs.lean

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

import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_88.hex_c7.Def_CVQC_Authentication_ddfefb2b0b
import Definitions.hex_4c.hex_25.Def_CVQC_Compiler_4613863376
import Definitions.hex_f4.hex_80.Def_CVQC_QuantumCircuits_406c54402f
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
import Definitions.hex_04.hex_eb.Def_QSampVerif_QFHEScheme
import Definitions.hex_63.hex_59.Def_CVQC_QuantumCircuits_0e8aa9c30b
import Definitions.hex_8e.hex_06.Def_CVQC_QuantumCircuits_f14e465ba9
import Definitions.hex_fb.hex_b0.Def_CVQC_QuantumCircuits_83948099e6
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Definitions.hex_62.hex_17.Def_CVQC_QuantumCircuits_6d59aec5c0
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_UnusedTerminalOutputs


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate

/-- Append the fixed plaintext workspace ket. The unused workspace is indexed first. -/
def terminalWorkspaceInclusion {W R : Type*} [DecidableEq R]
    (χ : W → ℂ) : Matrix (W × R) R ℂ :=
  Matrix.of fun p r => if p.2 = r then χ p.1 else 0

private theorem cvqcPrivate1_selectData_adj_mul {W R : Type*} [DecidableEq W] [DecidableEq R] [Fintype R]
    (a : W) : (selectData (R := R) a)ᴴ * selectData (R := R) a =
      Matrix.diagonal (fun p : W × R => if p.1 = a then (1 : ℂ) else 0) := by
  ext ⟨x, r⟩ ⟨y, s⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single r]
  · by_cases hR : r = s
    · subst s
      by_cases hX : x = a
      · subst x
        by_cases hY : y = a <;>
          simp [selectData, Matrix.conjTranspose_apply, Prod.mk.injEq,
            hY, eq_comm (a := a) (b := y)]
      · simp [selectData, Matrix.conjTranspose_apply, Matrix.diagonal_apply, Prod.mk.injEq, hX]
    · simp [selectData, Matrix.conjTranspose_apply, Prod.mk.injEq, hR, Ne.symm hR]
  · intro j _ hj
    simp [selectData, Matrix.conjTranspose_apply, Prod.mk.injEq, Ne.symm hj]
  · simp

private theorem cvqcPrivate1_selectData_normalized {W R : Type*} [DecidableEq W] [DecidableEq R]
    [Fintype W] [Fintype R] : IsKrausFamily (fun w : W => selectData (R := R) w) := by
  unfold IsKrausFamily
  ext x y
  simp only [Matrix.sum_apply, cvqcPrivate1_selectData_adj_mul, Matrix.diagonal_apply, Matrix.one_apply]
  by_cases h : x = y <;> simp [h]

/-- Appending a normalized pure workspace preserves the input inner product. -/
theorem terminalWorkspaceInclusion_isometry {W R : Type*} [DecidableEq R]
    [Fintype W] [Fintype R] (χ : W → ℂ) (hχ : ∑ w, star (χ w) * χ w = 1) :
    (terminalWorkspaceInclusion (R := R) χ)ᴴ * terminalWorkspaceInclusion (R := R) χ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  simp only [Matrix.conjTranspose_apply, terminalWorkspaceInclusion, Matrix.of_apply]
  by_cases hij : i = j
  · subst j
    simp only [apply_ite (star : ℂ → ℂ), star_zero, ite_mul, mul_ite, mul_zero, zero_mul,
      Fintype.sum_ite_eq', if_true, hχ, Matrix.one_apply_eq]
  · simp [hij, Ne.symm hij]

private theorem cvqcPrivate1_terminalWorkspaceInclusion_conjugate {W R : Type*} [DecidableEq R]
    [Fintype W] [Fintype R] (χ : W → ℂ) (ρ : Matrix R R ℂ) :
    terminalWorkspaceInclusion (R := R) χ * ρ * (terminalWorkspaceInclusion (R := R) χ)ᴴ =
      Matrix.vecMulVec χ (star χ) ⊗ₖ ρ := by
  ext ⟨x, i⟩ ⟨y, j⟩
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [Matrix.conjTranspose_apply, terminalWorkspaceInclusion, Matrix.of_apply, if_true,
      Matrix.kronecker_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.mul_apply]
    rw [Finset.sum_eq_single i]
    · simp only [if_true]
      ring
    · intro k _ hk
      simp [Ne.symm hk]
    · simp
  · intro k _ hk
    simp [terminalWorkspaceInclusion, Matrix.conjTranspose_apply, Ne.symm hk]
  · simp

/-- The Kraus branch obtained by retaining the used registers after a plaintext attack on
both the used registers and the fixed workspace. -/
def unusedTerminalKraus {W R : Type*} [DecidableEq W] [DecidableEq R] [Fintype W] [Fintype R]
    (U : Matrix (W × R) (W × R) ℂ) (χ : W → ℂ) (a : W) : Matrix R R ℂ :=
  selectData (R := R) a * U * terminalWorkspaceInclusion (R := R) χ

/-- Section 6's terminal-output reduction, including the normalized Kraus family and the
exact action of each branch on arbitrary inputs. Any retained reference can be kept in R. -/
theorem unusedTerminalKraus_correct {W R : Type*} [DecidableEq W] [DecidableEq R]
    [Fintype W] [Fintype R] (U : Matrix (W × R) (W × R) ℂ) (hU : Uᴴ * U = 1)
    (χ : W → ℂ) (hχ : ∑ w, star (χ w) * χ w = 1) :
    IsKrausFamily (unusedTerminalKraus U χ) ∧
      ∀ ρ : Matrix R R ℂ, traceExtracted (U * (Matrix.vecMulVec χ (star χ) ⊗ₖ ρ) * Uᴴ) =
        krausApply (unusedTerminalKraus U χ) ρ := by
  constructor
  · unfold IsKrausFamily unusedTerminalKraus
    let J := terminalWorkspaceInclusion (R := R) χ
    have hN : ∑ a : W, (selectData (R := R) a)ᴴ * selectData (R := R) a = 1 := cvqcPrivate1_selectData_normalized
    simp only [Matrix.conjTranspose_mul]
    calc
      _ = Jᴴ * (Uᴴ * (∑ a : W, (selectData (R := R) a)ᴴ * selectData (R := R) a) * U) * J := by
        simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc, J]
      _ = _ := by
        rw [hN, Matrix.mul_one, hU, Matrix.mul_one]
        exact terminalWorkspaceInclusion_isometry _ hχ
  · intro ρ
    rw [← cvqcPrivate1_terminalWorkspaceInclusion_conjugate, traceExtracted_kraus]
    simp only [krausApply, unusedTerminalKraus, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- If there is no attack and the fixed workspace is a chosen basis vector, its single
nonzero branch is the identity. This is the basis of Section 6 that includes that ket. -/
theorem unusedTerminalKraus_basis_identity {W R : Type*} [DecidableEq W] [DecidableEq R]
    [Fintype W] [Fintype R] (w₀ a : W) :
    unusedTerminalKraus (1 : Matrix (W × R) (W × R) ℂ)
      (fun w => if w = w₀ then 1 else 0) a =
      if a = w₀ then (1 : Matrix R R ℂ) else 0 := by
  ext i j
  rw [unusedTerminalKraus, Matrix.mul_one, Matrix.mul_apply, Finset.sum_eq_single (a, i)]
  · by_cases h : a = w₀
    · simp [selectData, terminalWorkspaceInclusion, h, Matrix.one_apply]
    · simp [selectData, terminalWorkspaceInclusion, h]
  · intro p _ hp
    simp [selectData, hp]
  · simp

/-- Erasing the uniform pad of an unused terminal register puts it in the fixed maximally
mixed state and leaves the reduced plaintext operation on the retained register. -/
theorem unusedTerminal_pad_erasure {n : ℕ} {R : Type*} [Fintype R] [DecidableEq R]
    (X : Matrix ((Fin n → ZMod 2) × R) ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    (1 / (Fintype.card W : ℂ) ^ 2) • (∑ x : W, ∑ z : W,
      (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ)) * X * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))ᴴ) =
        ((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ traceExtracted X := by
  dsimp only
  rw [pauli_one_time_pad_secrecy]
  ext ⟨u, i⟩ ⟨v, j⟩
  by_cases huv : u = v <;> simp [traceExtracted, huv]

/-- Tensor the Kraus operators associated with the independent local records of several copies. -/
def tensorCopyKraus {I K R S : Type*} [Fintype I]
    (family : I → K → Matrix S R ℂ) (j : I → K) : Matrix (I → S) (I → R) ℂ :=
  Matrix.of fun x y => ∏ i, family i (j i) (x i) (y i)

set_option backward.isDefEq.respectTransparency false in
/-- The copywise terminal-output reduction has a normalized joint Kraus family. In particular,
its tensor operation preserves trace even on inputs entangled across copies. -/
theorem tensorCopyKraus_normalized {I K R S : Type*} [Fintype I] [DecidableEq I] [Fintype K]
    [Fintype S] [DecidableEq R] (family : I → K → Matrix S R ℂ)
    (hNorm : ∀ i, IsKrausFamily (family i)) : IsKrausFamily (tensorCopyKraus family) := by
  classical
  unfold IsKrausFamily at hNorm ⊢
  have hProduct (j : I → K) (x y : I → R) :
      (((tensorCopyKraus family j)ᴴ * tensorCopyKraus family j : Matrix (I → R) (I → R) ℂ) x y) =
        ∏ i, (((family i (j i))ᴴ * family i (j i)) (x i) (y i)) := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, tensorCopyKraus, Matrix.of_apply,
      star_prod, ← Finset.prod_mul_distrib, Fintype.prod_sum]
  ext x y
  rw [Matrix.sum_apply]
  simp_rw [hProduct]
  let p (i : I) (j : K) := (((family i j)ᴴ * family i j : Matrix R R ℂ) (x i) (y i))
  change (∑ j : I → K, ∏ i, p i (j i)) = _
  rw [← Fintype.prod_sum p]
  have hOne (i : I) : (∑ j, p i j) = (1 : Matrix R R ℂ) (x i) (y i) := by
    simpa only [Matrix.sum_apply] using congrFun (congrFun (hNorm i) (x i)) (y i)
  simp_rw [hOne]
  by_cases h : x = y
  · subst y
    simp
  · rw [Matrix.one_apply_ne h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (Matrix.one_apply_ne hi)

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DynamicTargetMetadata


set_option autoImplicit false

namespace QSampVerif.DynamicTargetMetadata

open QAlgorithms.Complexity RealCompilerLayout
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

/-- The native gate and readout fields travel with the unary source width and precision. -/
def request (n bits : ℕ) (gates wires : Str) : Str :=
  encNat n ++ (encNat bits ++ tup [gates, wires])

private inductive cvqcPrivate2_Stack where
  | input | reversed | output
  deriving DecidableEq

private instance cvqcPrivate2_instFintypeStack : Fintype cvqcPrivate2_Stack where
  elems := {.input, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate2_Label where
  | width | precision | copy | finish
  deriving DecidableEq

private instance cvqcPrivate2_instFintypeLabel : Fintype cvqcPrivate2_Label where
  elems := {.width, .precision, .copy, .finish}
  complete k := by cases k <;> decide

private def cvqcPrivate2_widthWrites (k : ℕ) : List (cvqcPrivate2_Stack × Bool) := List.replicate k (.reversed, true)

private def cvqcPrivate2_closeWidth : List (cvqcPrivate2_Stack × Bool) := cvqcPrivate2_widthWrites 18 ++ [(.reversed, false)]

private def cvqcPrivate2_program : cvqcPrivate2_Label → Stmt cvqcPrivate2_Stack cvqcPrivate2_Label
  | .width => scanUnary .input (cvqcPrivate2_widthWrites 2) .width (jump .precision)
  | .precision => scanUnary .input (cvqcPrivate2_widthWrites 6) .precision (write cvqcPrivate2_closeWidth (jump .copy))
  | .copy => sweep .input (fun b => [(.reversed, b)]) .copy (jump .finish)
  | .finish => sweep .reversed (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate2_Config := Cfg cvqcPrivate2_Stack cvqcPrivate2_Label
private abbrev cvqcPrivate2_Run (a b : cvqcPrivate2_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate2_program) a (some b) t

private def cvqcPrivate2_store (inp rev out : Str) : Stacks cvqcPrivate2_Stack
  | .input => inp
  | .reversed => rev
  | .output => out

private def cvqcPrivate2_live (label : cvqcPrivate2_Label) (inp rev : Str) : cvqcPrivate2_Config := cfg label (cvqcPrivate2_store inp rev [])

private def cvqcPrivate2_initial (inp : Str) : cvqcPrivate2_Config := cvqcPrivate2_live .width inp []

private def cvqcPrivate2_final (out : Str) : cvqcPrivate2_Config := ⟨none, none, cvqcPrivate2_store [] [] out⟩

private theorem cvqcPrivate2_flattenUnary (k n : ℕ) : (List.replicate n (unary k)).flatten = unary (k * n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, ih, Nat.mul_succ, Nat.add_comm]
    exact (List.replicate_add k (k * n) true).symm

private theorem cvqcPrivate2_depositWidth (k n : ℕ) (inp rev : Str) :
    deposit (List.replicate n (cvqcPrivate2_widthWrites k)).flatten (cvqcPrivate2_store inp rev []) =
      cvqcPrivate2_store inp (unary (k * n) ++ rev) [] := by
  funext s
  rw [deposit_replicate_apply]
  cases s <;> simp [cvqcPrivate2_widthWrites, cvqcPrivate2_store, unary, Nat.mul_comm]

private def cvqcPrivate2_widthRun (n : ℕ) (inp : Str) :
    cvqcPrivate2_Run (cvqcPrivate2_initial (encNat n ++ inp)) (cvqcPrivate2_live .precision inp (unary (2 * n))) (n + 1) := by
  let S := cvqcPrivate2_store (encNat n ++ inp) [] []
  have h := scanUnaryExecution cvqcPrivate2_program cvqcPrivate2_Stack.input (cvqcPrivate2_widthWrites 2) .width (jump .precision)
    rfl (by decide) S n inp (by simp [S, cvqcPrivate2_store, encNat])
  have hStore : Function.update S .input inp = cvqcPrivate2_store inp [] [] := by
    funext s
    cases s <;> rfl
  rw [hStore, cvqcPrivate2_depositWidth, List.append_nil, stepAux_jump] at h
  exact h

private theorem cvqcPrivate2_encodedWidth_reverse (n : ℕ) :
    (selfDelim (unary n)).reverse = false :: unary (2 * n) := by
  have hRep : (unary n).flatMap (fun b => [true, b]) = unary (2 * n) := by
    simpa [unary, List.flatMap_replicate] using cvqcPrivate2_flattenUnary 2 n
  rw [selfDelim, hRep, List.reverse_append]
  simp [unary]

private def cvqcPrivate2_precisionRun (n bits : ℕ) (inp : Str) :
    cvqcPrivate2_Run (cvqcPrivate2_live .precision (encNat bits ++ inp) (unary (2 * n)))
      (cvqcPrivate2_live .copy inp (selfDelim (unary (ambientWidth n bits))).reverse) (bits + 1) := by
  let S := cvqcPrivate2_store (encNat bits ++ inp) (unary (2 * n)) []
  have h := scanUnaryExecution cvqcPrivate2_program cvqcPrivate2_Stack.input (cvqcPrivate2_widthWrites 6) .precision
    (write cvqcPrivate2_closeWidth (jump .copy)) rfl (by decide) S bits inp (by simp [S, cvqcPrivate2_store, encNat])
  have hStore : Function.update S .input inp = cvqcPrivate2_store inp (unary (2 * n)) [] := by
    funext s
    cases s <;> rfl
  rw [hStore, cvqcPrivate2_depositWidth, stepAux_write, stepAux_jump] at h
  have hClose : deposit cvqcPrivate2_closeWidth (cvqcPrivate2_store inp (unary (6 * bits) ++ unary (2 * n)) []) =
      cvqcPrivate2_store inp (selfDelim (unary (ambientWidth n bits))).reverse [] := by
    funext s
    rw [deposit_apply]
    cases s <;> simp [cvqcPrivate2_closeWidth, cvqcPrivate2_widthWrites, cvqcPrivate2_store, cvqcPrivate2_encodedWidth_reverse]
    change List.replicate 18 true ++ (List.replicate (6 * bits) true ++
      List.replicate (2 * n) true) = List.replicate (2 * ambientWidth n bits) true
    rw [← List.replicate_add (6 * bits), ← List.replicate_add 18]
    congr 1
    unfold ambientWidth
    omega
  rwa [hClose] at h

private def cvqcPrivate2_finishRun (inp pref : Str) :
    cvqcPrivate2_Run (cvqcPrivate2_live .copy inp pref.reverse) (cvqcPrivate2_final (pref ++ inp))
      (inp.length + 1 + ((pref ++ inp).length + 1)) := by
  let S := cvqcPrivate2_store inp pref.reverse []
  let T := cvqcPrivate2_store [] (inp.reverse ++ pref.reverse) []
  have hCopy := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.input .reversed .copy (jump .finish) rfl (by decide) S
  have hS : Function.update (Function.update S .input []) cvqcPrivate2_Stack.reversed
      ((S .input).reverse ++ S .reversed) = T := by
    funext s
    cases s <;> rfl
  rw [hS, stepAux_jump] at hCopy
  have hFinal := transferExecution cvqcPrivate2_program cvqcPrivate2_Stack.reversed .output .finish .halt rfl (by decide) T
  have hT : Function.update (Function.update T .reversed []) cvqcPrivate2_Stack.output
      ((T .reversed).reverse ++ T .output) = cvqcPrivate2_store [] [] (pref ++ inp) := by
    funext s
    cases s <;> simp [T, cvqcPrivate2_store, List.reverse_append]
  rw [hT] at hFinal
  simpa [S, T, cvqcPrivate2_store, cvqcPrivate2_live, cvqcPrivate2_final, List.length_append, Nat.add_comm inp.length pref.length] using
    thenRun hCopy hFinal

private def cvqcPrivate2_compilerRun (n bits : ℕ) (gates wires : Str) :
    cvqcPrivate2_Run (cvqcPrivate2_initial (request n bits gates wires))
      (cvqcPrivate2_final (tup [unary (ambientWidth n bits), gates, wires]))
      (24 * ((request n bits gates wires).length + 1)) := by
  let inp := tup [gates, wires]
  let pref := selfDelim (unary (ambientWidth n bits))
  have h := thenRun (thenRun (cvqcPrivate2_widthRun n (encNat bits ++ inp)) (cvqcPrivate2_precisionRun n bits inp)) (cvqcPrivate2_finishRun inp pref)
  change cvqcPrivate2_Run (cvqcPrivate2_initial (request n bits gates wires)) (cvqcPrivate2_final (pref ++ inp)) _
  apply weaken h
  have hPref : pref.length = 2 * ambientWidth n bits + 1 := by
    have h := congrArg List.length (cvqcPrivate2_encodedWidth_reverse (ambientWidth n bits))
    simpa [pref, unary] using h
  have hInp : (request n bits gates wires).length = n + 1 + (bits + 1) + inp.length := by
    simp [request, inp, encNat, List.length_append]
    omega
  change n + 1 + (bits + 1) + (inp.length + 1 + ((pref ++ inp).length + 1)) ≤ _
  rw [hInp, List.length_append, hPref]
  unfold ambientWidth
  omega

/-- A single machine assembles the published native target tuple at arbitrary input width,
ticket precision, and readout. The gate code is supplied by the preceding compiler stage. -/
theorem wrapTarget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n bits : ℕ) (gates wires : Str),
        f (request n bits gates wires) = tup [unary (ambientWidth n bits), gates, wires] := by
  let I := ℕ × ℕ × Str × Str
  let inp (p : I) := request p.1 p.2.1 p.2.2.1 p.2.2.2
  let out (p : I) := tup [unary (ambientWidth p.1 p.2.1), p.2.2.1, p.2.2.2]
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 24) ^ 2, ∃ cf : cvqcPrivate2_Config,
        (flip bind (TM2.step cvqcPrivate2_program))^[t + 1] (some (cvqcPrivate2_initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk .output = out p := by
    let L := (inp p).length
    have hBound : 24 * (L + 1) ≤ (L + 24) ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    let h := weaken (cvqcPrivate2_compilerRun p.1 p.2.1 p.2.2.1 p.2.2.2) hBound
    have hPos : h.steps ≠ 0 := by
      intro ht
      have he := h.evals_in_steps
      rw [ht] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := h.evals_in_steps
    rw [ht] at he
    have hTime : h.steps ≤ ((inp p).length + 24) ^ 2 := h.steps_le_m
    exact ⟨t, by omega, cvqcPrivate2_final (out p), he, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate2_Stack) (Γ := fun _ => Bool) .input .output cvqcPrivate2_program .width
    24 2 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate2_Stack => ([] : Str)) .input (inp p) =
          cvqcPrivate2_store (inp p) [] [] := by
        funext s
        cases s <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate2_initial, cvqcPrivate2_live, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n bits gates wires => hs ⟨n, bits, gates, wires⟩⟩

/-- The realification keeps every output-wire index, including its order. -/
theorem wireList_ambientData {n : ℕ} (bits : ℕ) (readout : List (Fin n)) :
    wireList (readout.map (ambientData n bits)) = wireList readout := by
  simp [wireList, List.map_map, Function.comp_def]

/-- A polynomial-time finalizer for the exact encoded real compiler used by the verifier. -/
theorem wrapCompiledTarget_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit),
        f (request C.n (targetTicketBits lam C) (encCirc (compiledTargetCircuit lam C).circ)
          (wireList C.outW)) = (compiledTargetCircuit lam C).encode := by
  obtain ⟨f, hf, hs⟩ := wrapTarget_polytime
  refine ⟨f, hf, fun lam C => ?_⟩
  rw [hs]
  simp [TargetCircuit.encode, compiledTargetCircuit, wireList_ambientData]

end QSampVerif.DynamicTargetMetadata

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FactorizableInputMass


set_option autoImplicit false

namespace QSampVerif

open scoped Matrix Kronecker ComplexConjugate

private theorem cvqcPrivate3_ketTrace {A : Type*} [Fintype A] (u : A → ℂ) :
    (Matrix.vecMulVec u (star u)).trace = ((∑ a, ‖u a‖ ^ 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.vecMulVec_apply, Pi.star_apply,
    Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_sum]

private theorem cvqcPrivate3_traceExtracted_ket_tensor {A R : Type*} [Fintype A]
    (u : A → ℂ) (ρ : Matrix R R ℂ) :
    traceExtracted (Matrix.vecMulVec u (star u) ⊗ₖ ρ) =
      ((∑ a, ‖u a‖ ^ 2 : ℝ) : ℂ) • ρ := by
  ext x y
  simp only [traceExtracted, Matrix.of_apply, Matrix.kronecker_apply, Matrix.smul_apply,
    smul_eq_mul, ← Finset.sum_mul]
  rw [← cvqcPrivate3_ketTrace u]
  rfl

/-- Reference mass is the squared norm of the resource after applying the outer
operator when its input is a pure state. -/
theorem refMass_ket {A B : Type*} [Fintype A] [Fintype B] (u : A → ℂ) (K : Matrix B A ℂ) :
    refMass (Matrix.vecMulVec u (star u)) K = ∑ b, ‖(K *ᵥ u) b‖ ^ 2 := by
  have hStar : (star u) ᵥ* Kᴴ = star (K *ᵥ u) := by
    funext b
    simp only [Matrix.vecMul, Matrix.mulVec, dotProduct, Pi.star_apply,
      Matrix.conjTranspose_apply, star_sum, star_mul]
  rw [refMass, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, hStar, cvqcPrivate3_ketTrace, Complex.ofReal_re]

theorem refMass_sum {A B K : Type*} [Fintype A] [Fintype B] [Fintype K]
    (ρ : K → Matrix A A ℂ) (L : Matrix B A ℂ) :
    refMass (∑ i, ρ i) L = ∑ i, refMass (ρ i) L := by
  simp only [refMass, Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Complex.re_sum]

theorem refMass_realScale {A B : Type*} [Fintype A] [Fintype B]
    (a : ℝ) (ρ : Matrix A A ℂ) (L : Matrix B A ℂ) :
    refMass ((a : ℂ) • ρ) L = a * refMass ρ L := by
  simp only [refMass, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private theorem cvqcPrivate3_ket_tensor_eq {A R : Type*} (u : A → ℂ) (aux : R → ℂ) :
    Matrix.vecMulVec (fun p : A × R => u p.1 * aux p.2) (star (fun p : A × R => u p.1 * aux p.2)) =
      Matrix.vecMulVec u (star u) ⊗ₖ Matrix.vecMulVec aux (star aux) := by
  ext ⟨a, r⟩ ⟨b, s⟩
  simp only [Matrix.vecMulVec_apply, Pi.star_apply, Matrix.kronecker_apply, star_mul]
  ring

/-- Averaging the pads of the plaintext registers gives the exact live-mass identity
from Section 13. The auxiliary ket and the outer operator can be arbitrary and the
plaintext ket need only be subnormalized. -/
theorem factorizableInputMass_pad_average {n : ℕ} {R B : Type*} [Fintype R] [Fintype B] [DecidableEq R]
    (u : (Fin n → ZMod 2) → ℂ) (aux : R → ℂ)
    (K : Matrix B ((Fin n → ZMod 2) × R) ℂ) :
    let W := Fin n → ZMod 2
    (1 / (Fintype.card W : ℝ) ^ 2) *
      (∑ x : W, ∑ z : W, ∑ b,
        ‖((K * (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))) *ᵥ
          (fun p : W × R => u p.1 * aux p.2)) b‖ ^ 2) =
      refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ
        Matrix.vecMulVec aux (star aux)) K * ∑ a, ‖u a‖ ^ 2 := by
  classical
  let W := Fin n → ZMod 2
  let v : W × R → ℂ := fun p => u p.1 * aux p.2
  let auxρ := Matrix.vecMulVec aux (star aux)
  let P (x z : W) := (binaryPad x z ⊗ₖ (1 : Matrix R R ℂ))
  have hDensity (x z : W) :
      refMass (P x z * (Matrix.vecMulVec u (star u) ⊗ₖ auxρ) * (P x z)ᴴ) K =
        ∑ b, ‖((K * P x z) *ᵥ v) b‖ ^ 2 := by
    rw [← refMass_ket, cvqcPrivate3_ket_tensor_eq]
    simp only [refMass, Matrix.conjTranspose_mul, Matrix.mul_assoc, auxρ]
  have hAverage := congrArg (fun X : Matrix (W × R) (W × R) ℂ => refMass X K)
    (unusedTerminal_pad_erasure (Matrix.vecMulVec u (star u) ⊗ₖ auxρ))
  change refMass ((1 / (Fintype.card W : ℂ) ^ 2) •
    ∑ x : W, ∑ z : W, P x z * (Matrix.vecMulVec u (star u) ⊗ₖ auxρ) * (P x z)ᴴ) K =
    refMass (((1 / (Fintype.card W : ℂ)) • (1 : Matrix W W ℂ)) ⊗ₖ
      traceExtracted (Matrix.vecMulVec u (star u) ⊗ₖ auxρ)) K at hAverage
  have hScale : (1 / (Fintype.card W : ℂ) ^ 2) = ((1 / (Fintype.card W : ℝ) ^ 2 : ℝ) : ℂ) := by
    push_cast
    rfl
  change (1 / (Fintype.card W : ℝ) ^ 2) * (∑ x : W, ∑ z : W, ∑ b, ‖((K * P x z) *ᵥ v) b‖ ^ 2) = _
  rw [hScale, cvqcPrivate3_traceExtracted_ket_tensor, Matrix.kronecker_smul] at hAverage
  simp only [refMass_realScale, refMass_sum, hDensity] at hAverage
  exact hAverage.trans (mul_comm _ _)

/-- The squared norm of a joint tensor of local preparation vectors is the product
of their squared norms, also for the empty family. -/
theorem tensorPreparation_normSq {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] (u : ∀ i, EuclideanSpace ℂ (W i)) :
    (∑ x : ∀ i, W i, ‖∏ i, (u i).ofLp (x i)‖ ^ 2) = ∏ i, ‖u i‖ ^ 2 := by
  calc
    _ = ∑ x : ∀ i, W i, ∏ i, ‖(u i).ofLp (x i)‖ ^ 2 := by
      apply Finset.sum_congr rfl
      intro x _
      rw [norm_prod, Finset.prod_pow]
    _ = ∏ i, ∑ x, ‖(u i).ofLp x‖ ^ 2 := (Fintype.prod_sum (fun i x => ‖(u i).ofLp x‖ ^ 2)).symm
    _ = _ := Finset.prod_congr rfl fun i _ => (EuclideanSpace.norm_sq_eq (u i)).symm

theorem tensorPreparation_normSq_le_one {I : Type*} [Fintype I] [DecidableEq I]
    {W : I → Type*} [∀ i, Fintype (W i)] (u : ∀ i, EuclideanSpace ℂ (W i))
    (hu : ∀ i, ‖u i‖ ≤ 1) :
    (∑ x : ∀ i, W i, ‖∏ i, (u i).ofLp (x i)‖ ^ 2) ≤ 1 := by
  rw [tensorPreparation_normSq]
  exact Finset.prod_le_one (fun i _ => sq_nonneg ‖u i‖)
    (fun i _ => by nlinarith [norm_nonneg (u i), hu i])

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeCircuitEmitter


set_option autoImplicit false

namespace QSampVerif.NativeCircuitEmitter

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution discardExecution)

private inductive cvqcPrivate4_Field where
  | literal (bits : Str)
  | wire (i : Fin 3)

private def cvqcPrivate4_header (tag : ℕ) : Str := encNat 1 ++ encNat tag

private def cvqcPrivate4_fieldsOf : Instr 3 → List cvqcPrivate4_Field
  | .h i => [.literal (cvqcPrivate4_header 0), .wire i]
  | .s i => [.literal (cvqcPrivate4_header 1), .wire i]
  | .t i => [.literal (cvqcPrivate4_header 2), .wire i]
  | .x i => [.literal (cvqcPrivate4_header 3), .wire i]
  | .cnot i j _ => [.literal (cvqcPrivate4_header 4), .wire i, .wire j]

private def cvqcPrivate4_symbolic : Bool → List (Instr 3)
  | false => [.h 0]
  | true => nativeCCZWord 0 1 2 (by decide) (by decide) (by decide)

private def cvqcPrivate4_fields (mode : Bool) : List cvqcPrivate4_Field := (cvqcPrivate4_symbolic mode).flatMap cvqcPrivate4_fieldsOf

private def cvqcPrivate4_Field.cvqcPrivate4_render (values : Fin 3 → ℕ) : cvqcPrivate4_Field → Str
  | .literal bits => bits
  | .wire i => encNat (values i)

private def cvqcPrivate4_Field.cvqcPrivate4_LiteralBound : cvqcPrivate4_Field → Prop
  | .literal bits => bits.length ≤ 7
  | .wire _ => True

private instance cvqcPrivate4_instDecidableLiteralBound (f : cvqcPrivate4_Field) : Decidable f.cvqcPrivate4_LiteralBound := by
  cases f
  · exact inferInstanceAs (Decidable (_ ≤ _))
  · exact isTrue True.intro

private theorem cvqcPrivate4_fields_length (b : Bool) : (cvqcPrivate4_fields b).length ≤ 105 := by cases b <;> decide

private theorem cvqcPrivate4_fields_literal_bound (b : Bool) :
    ∀ f ∈ cvqcPrivate4_fields b, f.cvqcPrivate4_LiteralBound := by
  have h : ((cvqcPrivate4_fields b).all (fun f => decide f.cvqcPrivate4_LiteralBound)) = true := by cases b <;> decide
  simpa [List.all_eq_true] using h

private def cvqcPrivate4_mode {n : ℕ} : RealInstr n → Bool
  | .h _ => false
  | .ccz .. => true

private def cvqcPrivate4_values {n : ℕ} : RealInstr n → Fin 3 → ℕ
  | .h i => ![i.val, 0, 0]
  | .ccz i j k => ![i.val, j.val, k.val]

private def cvqcPrivate4_layerCount (b : Bool) : ℕ := if b then 35 else 1

private def cvqcPrivate4_emitGate {n : ℕ} (g : RealInstr n) : Str :=
  (cvqcPrivate4_fields (cvqcPrivate4_mode g)).flatMap (cvqcPrivate4_Field.cvqcPrivate4_render (cvqcPrivate4_values g))

private def cvqcPrivate4_body {n : ℕ} (word : List (RealInstr n)) : Str := word.flatMap cvqcPrivate4_emitGate

private def cvqcPrivate4_count {n : ℕ} (word : List (RealInstr n)) : ℕ :=
  (word.map fun g => cvqcPrivate4_layerCount (cvqcPrivate4_mode g)).sum

private def cvqcPrivate4_renameInstr {n : ℕ} (w : Fin 3 ↪ Fin n) : Instr 3 → Instr n
  | .h i => .h (w i)
  | .s i => .s (w i)
  | .t i => .t (w i)
  | .x i => .x (w i)
  | .cnot i j h => .cnot (w i) (w j) (w.injective.ne h)

private theorem cvqcPrivate4_fieldsOf_correct {n : ℕ} (w : Fin 3 ↪ Fin n) (g : Instr 3) :
    (cvqcPrivate4_fieldsOf g).flatMap (cvqcPrivate4_Field.cvqcPrivate4_render (fun j => (w j).val)) = encLayer [cvqcPrivate4_renameInstr w g] := by
  cases g <;> simp [cvqcPrivate4_fieldsOf, cvqcPrivate4_Field.cvqcPrivate4_render, cvqcPrivate4_header, encLayer, encStr, encInstr, cvqcPrivate4_renameInstr,
    List.append_assoc]

private theorem cvqcPrivate4_emitCCZ_eq {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    cvqcPrivate4_emitGate (.ccz i j k) = (nativeCCZWord i j k hij hik hjk).flatMap (fun g => encLayer [g]) := by
  let vals : Fin 3 → Fin n := ![i, j, k]
  have hInj : Function.Injective vals := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all [vals, hij.symm, hik.symm, hjk.symm]
  let w : Fin 3 ↪ Fin n := ⟨vals, hInj⟩
  have hVals : cvqcPrivate4_values (.ccz i j k) = fun l => (w l).val := by
    funext l
    fin_cases l <;> rfl
  have hWord : (cvqcPrivate4_symbolic true).map (cvqcPrivate4_renameInstr w) = nativeCCZWord i j k hij hik hjk := rfl
  have hFn :
      ((cvqcPrivate4_symbolic true).flatMap cvqcPrivate4_fieldsOf).flatMap (cvqcPrivate4_Field.cvqcPrivate4_render (fun l => (w l).val)) =
        ((cvqcPrivate4_symbolic true).map (cvqcPrivate4_renameInstr w)).flatMap (fun g => encLayer [g]) := by
    rw [List.flatMap_assoc, List.flatMap_map]
    exact congrArg (fun f => (cvqcPrivate4_symbolic true).flatMap f) (funext (cvqcPrivate4_fieldsOf_correct w))
  rw [hWord] at hFn
  simpa only [cvqcPrivate4_emitGate, cvqcPrivate4_fields, cvqcPrivate4_mode, hVals] using hFn

private theorem cvqcPrivate4_emitGate_eq {n : ℕ} (g : RealInstr n) (h : g.DistinctWires) :
    cvqcPrivate4_emitGate g = (nativeGateWord g).flatMap (fun g => encLayer [g]) := by
  cases g with
  | h i =>
    simp [cvqcPrivate4_emitGate, cvqcPrivate4_fields, cvqcPrivate4_symbolic, cvqcPrivate4_fieldsOf, cvqcPrivate4_mode, cvqcPrivate4_values, cvqcPrivate4_Field.cvqcPrivate4_render, cvqcPrivate4_header, encLayer, encStr,
      encInstr, nativeGateWord, List.append_assoc]
  | ccz i j k =>
    have h' : i ≠ j ∧ i ≠ k ∧ j ≠ k := h
    rw [nativeGateWord, dif_pos h']
    exact cvqcPrivate4_emitCCZ_eq i j k h'.1 h'.2.1 h'.2.2

private theorem cvqcPrivate4_layerCount_eq {n : ℕ} (g : RealInstr n) (h : g.DistinctWires) :
    cvqcPrivate4_layerCount (cvqcPrivate4_mode g) = (nativeGateWord g).length := by
  cases g with
  | h i => rfl
  | ccz i j k =>
    have h' : i ≠ j ∧ i ≠ k ∧ j ≠ k := h
    rw [nativeGateWord, dif_pos h', nativeCCZWord_length]
    rfl

private theorem cvqcPrivate4_count_eq {n : ℕ} (word : List (RealInstr n)) (h : ∀ g ∈ word, g.DistinctWires) :
    cvqcPrivate4_count word = (word.flatMap nativeGateWord).length := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    simp only [cvqcPrivate4_count, List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append]
    rw [cvqcPrivate4_layerCount_eq g (h g List.mem_cons_self)]
    exact congrArg ((nativeGateWord g).length + ·) (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

private theorem cvqcPrivate4_body_eq {n : ℕ} (word : List (RealInstr n)) (h : ∀ g ∈ word, g.DistinctWires) :
    cvqcPrivate4_body word = (word.flatMap nativeGateWord).flatMap (fun g => encLayer [g]) := by
  induction word with
  | nil => rfl
  | cons g gs ih =>
    simp only [cvqcPrivate4_body, List.flatMap_cons, List.flatMap_append]
    rw [cvqcPrivate4_emitGate_eq g (h g List.mem_cons_self)]
    exact congrArg (((nativeGateWord g).flatMap (fun k => encLayer [k])) ++ ·)
      (ih (fun k hk => h k (List.mem_cons_of_mem _ hk)))

private theorem cvqcPrivate4_flatMap_eq_flatten {α β : Type} (xs : List α) (f : α → List β) :
    xs.flatMap f = (xs.map f).flatten := by induction xs <;> simp_all

private theorem cvqcPrivate4_output_eq {n : ℕ} (word : List (RealInstr n)) (h : ∀ g ∈ word, g.DistinctWires) :
    encNat (cvqcPrivate4_count word) ++ cvqcPrivate4_body word = encCirc (nativeLayeredWord word) := by
  simp [cvqcPrivate4_count_eq word h, cvqcPrivate4_body_eq word h, encCirc, encStr, nativeLayeredWord, singletonLayers,
    cvqcPrivate4_flatMap_eq_flatten, List.map_map, Function.comp_def]

private abbrev cvqcPrivate4_Stack := Fin 3 ⊕ Fin 5
private def cvqcPrivate4_arg (i : Fin 3) : cvqcPrivate4_Stack := .inl i
private def cvqcPrivate4_source : cvqcPrivate4_Stack := .inr 0
private def cvqcPrivate4_scratch : cvqcPrivate4_Stack := .inr 1
private def cvqcPrivate4_reversed : cvqcPrivate4_Stack := .inr 2
private def cvqcPrivate4_counter : cvqcPrivate4_Stack := .inr 3
private def cvqcPrivate4_output : cvqcPrivate4_Stack := .inr 4

private inductive cvqcPrivate4_Label where
  | scan | read (mode : Bool) (i : Fin 3)
  | emit (mode : Bool) (j : Fin 106)
  | copy (mode : Bool) (j : Fin 106) (i : Fin 3)
  | restore (mode : Bool) (j : Fin 106) (i : Fin 3)
  | clear (i : Fin 3) | reverseOutput | prefixCount
  deriving DecidableEq, Fintype

private def cvqcPrivate4_readNext (mode : Bool) (i : Fin 3) : cvqcPrivate4_Label :=
  if mode && i.val < 2 then .read mode (i + 1) else .emit mode 0

private def cvqcPrivate4_clearNext (i : Fin 3) : cvqcPrivate4_Label := if i.val < 2 then .clear (i + 1) else .scan

private def cvqcPrivate4_copyWrites : List (cvqcPrivate4_Stack × Bool) := [(cvqcPrivate4_scratch, true), (cvqcPrivate4_reversed, true)]

private def cvqcPrivate4_countWrites (b : Bool) : List (cvqcPrivate4_Stack × Bool) :=
  List.replicate (cvqcPrivate4_layerCount b) (cvqcPrivate4_counter, true)

private def cvqcPrivate4_program : cvqcPrivate4_Label → Stmt cvqcPrivate4_Stack cvqcPrivate4_Label
  | .scan => onPop cvqcPrivate4_source (fun b => write (cvqcPrivate4_countWrites b) (jump (.read b 0))) (jump .reverseOutput)
  | .read b i => scanUnary cvqcPrivate4_source [(cvqcPrivate4_arg i, true)] (.read b i) (jump (cvqcPrivate4_readNext b i))
  | .emit b j =>
    match (cvqcPrivate4_fields b)[j.val]? with
    | none => jump (.clear 0)
    | some (.literal bits) => write (bits.map fun x => (cvqcPrivate4_reversed, x)) (jump (.emit b (j + 1)))
    | some (.wire i) => jump (.copy b j i)
  | .copy b j i => sweep (cvqcPrivate4_arg i) (fun _ => cvqcPrivate4_copyWrites) (.copy b j i)
      (write [(cvqcPrivate4_reversed, false)] (jump (.restore b j i)))
  | .restore b j i => sweep cvqcPrivate4_scratch (fun bit => [(cvqcPrivate4_arg i, bit)]) (.restore b j i)
      (jump (.emit b (j + 1)))
  | .clear i => sweep (cvqcPrivate4_arg i) (fun _ => []) (.clear i) (jump (cvqcPrivate4_clearNext i))
  | .reverseOutput => sweep cvqcPrivate4_reversed (fun bit => [(cvqcPrivate4_output, bit)]) .reverseOutput
      (write [(cvqcPrivate4_output, false)] (jump .prefixCount))
  | .prefixCount => sweep cvqcPrivate4_counter (fun bit => [(cvqcPrivate4_output, bit)]) .prefixCount .halt

private abbrev cvqcPrivate4_Config := Cfg cvqcPrivate4_Stack cvqcPrivate4_Label
private abbrev cvqcPrivate4_Run (a b : cvqcPrivate4_Config) (t : ℕ) := EvalsToInTime (TM2.step cvqcPrivate4_program) a (some b) t

private def cvqcPrivate4_store (args : Fin 3 → Str) (inp tmp rev tally out : Str) : Stacks cvqcPrivate4_Stack
  | .inl i => args i
  | .inr i => ![inp, tmp, rev, tally, out] i

private def cvqcPrivate4_live (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) : Stacks cvqcPrivate4_Stack :=
  cvqcPrivate4_store (fun i => List.replicate (args i) true) inp [] rev (List.replicate tally true) []

private def cvqcPrivate4_emptyArgs : Fin 3 → ℕ := fun _ => 0

private def cvqcPrivate4_wireScratch (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) (i : Fin 3) : Stacks cvqcPrivate4_Stack :=
  cvqcPrivate4_store (Function.update (fun j => List.replicate (args j) true) i [])
    inp (List.replicate (args i) true) rev (List.replicate tally true) []

private theorem cvqcPrivate4_store_update_arg (args : Fin 3 → Str) (inp tmp rev tally out : Str)
    (i : Fin 3) (value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev tally out) (cvqcPrivate4_arg i) value =
      cvqcPrivate4_store (Function.update args i value) inp tmp rev tally out := by
  funext k
  cases k with
  | inr j => rfl
  | inl j => simp [cvqcPrivate4_arg, cvqcPrivate4_store, Function.update_apply]

private theorem cvqcPrivate4_store_update_input (args : Fin 3 → Str) (inp tmp rev tally out value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev tally out) cvqcPrivate4_source value = cvqcPrivate4_store args value tmp rev tally out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem cvqcPrivate4_store_update_rev (args : Fin 3 → Str) (inp tmp rev tally out value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev tally out) cvqcPrivate4_reversed value = cvqcPrivate4_store args inp tmp value tally out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem cvqcPrivate4_store_update_scratch (args : Fin 3 → Str) (inp tmp rev tally out value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev tally out) cvqcPrivate4_scratch value = cvqcPrivate4_store args inp value rev tally out := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem cvqcPrivate4_store_update_output (args : Fin 3 → Str) (inp tmp rev tally out value : Str) :
    Function.update (cvqcPrivate4_store args inp tmp rev tally out) cvqcPrivate4_output value = cvqcPrivate4_store args inp tmp rev tally value := by
  funext k
  cases k with
  | inl j => rfl
  | inr j => fin_cases j <;> rfl

private theorem cvqcPrivate4_write_literal (args : Fin 3 → ℕ) (inp rev bits : Str) (tally : ℕ) :
    deposit (bits.map fun x => (cvqcPrivate4_reversed, x)) (cvqcPrivate4_live args inp rev tally) =
      cvqcPrivate4_live args inp (bits.reverse ++ rev) tally := by
  funext k
  rw [deposit_apply]
  cases k with
  | inl k => simp [cvqcPrivate4_live, cvqcPrivate4_store, cvqcPrivate4_reversed, List.filterMap_map]
  | inr k => fin_cases k <;> simp [cvqcPrivate4_live, cvqcPrivate4_store, cvqcPrivate4_reversed, List.filterMap_map]

private def cvqcPrivate4_runCopy (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ)
    (b : Bool) (j : Fin 106) (i : Fin 3) :
    cvqcPrivate4_Run (cfg (.copy b j i) (cvqcPrivate4_live args inp rev tally))
      (cfg (.restore b j i) (cvqcPrivate4_wireScratch args inp ((encNat (args i)).reverse ++ rev) tally i))
      (args i + 1) := by
  let S := cvqcPrivate4_live args inp rev tally
  let q := args i
  have hRun := sweepExecution cvqcPrivate4_program (cvqcPrivate4_arg i) (fun _ => cvqcPrivate4_copyWrites) (.copy b j i)
    (write [(cvqcPrivate4_reversed, false)] (jump (.restore b j i))) rfl (by
      intro bit k hk
      have he : k = (cvqcPrivate4_scratch, true) ∨ k = (cvqcPrivate4_reversed, true) := by simpa [cvqcPrivate4_copyWrites] using hk
      rcases he with rfl | rfl <;> simp [cvqcPrivate4_arg, cvqcPrivate4_scratch, cvqcPrivate4_reversed]) S
  have hCount : (S (cvqcPrivate4_arg i)).length = q := by simp [S, q, cvqcPrivate4_live, cvqcPrivate4_store, cvqcPrivate4_arg]
  have hWords : ((S (cvqcPrivate4_arg i)).flatMap fun _ => cvqcPrivate4_copyWrites) = (List.replicate q cvqcPrivate4_copyWrites).flatten := by
    simp [S, q, cvqcPrivate4_live, cvqcPrivate4_store, cvqcPrivate4_arg, List.flatMap_replicate]
  rw [hCount, hWords, stepAux_write, stepAux_jump] at hRun
  have hSt : deposit (List.replicate q cvqcPrivate4_copyWrites).flatten (Function.update S (cvqcPrivate4_arg i) []) =
      cvqcPrivate4_wireScratch args inp (List.replicate q true ++ rev) tally i := by
    funext k
    rw [deposit_replicate_apply]
    dsimp only [S, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_arg]
    cases k with
    | inl k => simp [cvqcPrivate4_wireScratch, cvqcPrivate4_copyWrites, cvqcPrivate4_store, cvqcPrivate4_scratch, cvqcPrivate4_reversed]
    | inr k => fin_cases k <;> simp [cvqcPrivate4_wireScratch, cvqcPrivate4_copyWrites, cvqcPrivate4_store, cvqcPrivate4_scratch, cvqcPrivate4_reversed, q]
  rw [hSt] at hRun
  have hOut : deposit [(cvqcPrivate4_reversed, false)]
      (cvqcPrivate4_wireScratch args inp (List.replicate q true ++ rev) tally i) =
      cvqcPrivate4_wireScratch args inp ((encNat (args i)).reverse ++ rev) tally i := by
    change Function.update (cvqcPrivate4_wireScratch args inp (List.replicate q true ++ rev) tally i) cvqcPrivate4_reversed
      (false :: (List.replicate q true ++ rev)) = _
    unfold cvqcPrivate4_wireScratch
    rw [cvqcPrivate4_store_update_rev]
    simp [encNat, q, List.reverse_append, List.cons_append]
  rwa [hOut] at hRun

private def cvqcPrivate4_runRestore (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ)
    (b : Bool) (j : Fin 106) (i : Fin 3) :
    cvqcPrivate4_Run (cfg (.restore b j i) (cvqcPrivate4_wireScratch args inp rev tally i))
      (cfg (.emit b (j + 1)) (cvqcPrivate4_live args inp rev tally)) (args i + 1) := by
  let S := cvqcPrivate4_wireScratch args inp rev tally i
  have hRun := transferExecution cvqcPrivate4_program cvqcPrivate4_scratch (cvqcPrivate4_arg i) (.restore b j i) (jump (.emit b (j + 1)))
    rfl (by simp [cvqcPrivate4_arg, cvqcPrivate4_scratch]) S
  have hScratch : S cvqcPrivate4_scratch = List.replicate (args i) true := rfl
  have hArg : S (cvqcPrivate4_arg i) = [] := by
    change Function.update (fun j : Fin 3 => List.replicate (args j) true) i [] i = _
    rw [Function.update_self]
  have hSt : Function.update (Function.update S cvqcPrivate4_scratch []) (cvqcPrivate4_arg i)
      ((S cvqcPrivate4_scratch).reverse ++ S (cvqcPrivate4_arg i)) = cvqcPrivate4_live args inp rev tally := by
    rw [hScratch, hArg, List.reverse_replicate, List.append_nil]
    dsimp only [S, cvqcPrivate4_wireScratch, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_scratch, cvqcPrivate4_store_update_arg, Function.update_idem, Function.update_eq_self]
  rw [hSt, stepAux_jump] at hRun
  simpa only [hScratch, List.length_replicate] using hRun

private def cvqcPrivate4_fieldTime (cap : ℕ) : ℕ := 2 * cap + 3

private def cvqcPrivate4_runField (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) (b : Bool) (j : Fin 106)
    (f : cvqcPrivate4_Field) (hf : (cvqcPrivate4_fields b)[j.val]? = some f) (cap : ℕ) (hCap : ∀ i, args i ≤ cap) :
    cvqcPrivate4_Run (cfg (.emit b j) (cvqcPrivate4_live args inp rev tally))
      (cfg (.emit b (j + 1)) (cvqcPrivate4_live args inp ((f.cvqcPrivate4_render args).reverse ++ rev) tally)) (cvqcPrivate4_fieldTime cap) := by
  cases f with
  | literal bits =>
    have h : cvqcPrivate4_Run (cfg (.emit b j) (cvqcPrivate4_live args inp rev tally))
        (cfg (.emit b (j + 1)) (cvqcPrivate4_live args inp (bits.reverse ++ rev) tally)) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate4_program (.emit b j)) none _) = _
      rw [cvqcPrivate4_program, hf, stepAux_write, stepAux_jump, cvqcPrivate4_write_literal]
    exact weaken h (by unfold cvqcPrivate4_fieldTime; omega)
  | wire i =>
    have hEnter : cvqcPrivate4_Run (cfg (.emit b j) (cvqcPrivate4_live args inp rev tally))
        (cfg (.copy b j i) (cvqcPrivate4_live args inp rev tally)) 1 := by
      apply oneStep
      change some (stepAux (cvqcPrivate4_program (.emit b j)) none _) = _
      rw [cvqcPrivate4_program, hf, stepAux_jump]
    have h := thenRun hEnter (thenRun (cvqcPrivate4_runCopy args inp rev tally b j i)
      (cvqcPrivate4_runRestore args inp ((encNat (args i)).reverse ++ rev) tally b j i))
    exact weaken h (by have := hCap i; unfold cvqcPrivate4_fieldTime; omega)

private theorem cvqcPrivate4_nextStage_val (j : Fin 106) (h : j.val < 105) : (j + 1).val = j.val + 1 := by
  change (j.val + 1) % 106 = j.val + 1
  exact Nat.mod_eq_of_lt (by omega)

private def cvqcPrivate4_runFields (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) (b : Bool) (j : Fin 106)
    (todo : List cvqcPrivate4_Field) (hTodo : (cvqcPrivate4_fields b).drop j.val = todo)
    (cap : ℕ) (hCap : ∀ i, args i ≤ cap) :
    cvqcPrivate4_Run (cfg (.emit b j) (cvqcPrivate4_live args inp rev tally))
      (cfg (.clear 0) (cvqcPrivate4_live args inp ((todo.flatMap (cvqcPrivate4_Field.cvqcPrivate4_render args)).reverse ++ rev) tally))
      (todo.length * cvqcPrivate4_fieldTime cap + 1) := by
  induction todo generalizing j rev with
  | nil =>
    have hField : (cvqcPrivate4_fields b)[j.val]? = none := by rw [← List.head?_drop, hTodo]; rfl
    simp only [List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil,
      Nat.zero_mul, Nat.zero_add]
    apply oneStep
    change some (stepAux (cvqcPrivate4_program (.emit b j)) none _) = _
    rw [cvqcPrivate4_program, hField, stepAux_jump]
  | cons f rest ih =>
    have hField : (cvqcPrivate4_fields b)[j.val]? = some f := by rw [← List.head?_drop, hTodo]; rfl
    have hLt : j.val < 105 :=
      (List.getElem?_eq_some_iff.mp hField).choose.trans_le (cvqcPrivate4_fields_length b)
    have hRest : (cvqcPrivate4_fields b).drop (j + 1).val = rest := by
      rw [cvqcPrivate4_nextStage_val j hLt, ← List.drop_drop, hTodo]
      rfl
    have hHead := cvqcPrivate4_runField args inp rev tally b j f hField cap hCap
    have hTail := ih ((f.cvqcPrivate4_render args).reverse ++ rev) (j + 1) hRest
    have hRun := thenRun hHead hTail
    simp only [List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    exact weaken hRun (by omega)

private def cvqcPrivate4_parseWire (b : Bool) (i : Fin 3) (args : Fin 3 → ℕ) (n : ℕ) (inp rev : Str)
    (tally : ℕ) (hZero : args i = 0) :
    cvqcPrivate4_Run (cfg (.read b i) (cvqcPrivate4_live args (encNat n ++ inp) rev tally))
      (cfg (cvqcPrivate4_readNext b i) (cvqcPrivate4_live (Function.update args i n) inp rev tally)) (n + 1) := by
  let S := cvqcPrivate4_live args (encNat n ++ inp) rev tally
  have hRun := scanUnaryExecution cvqcPrivate4_program cvqcPrivate4_source [(cvqcPrivate4_arg i, true)] (.read b i)
    (jump (cvqcPrivate4_readNext b i)) rfl (by simp [cvqcPrivate4_arg, cvqcPrivate4_source]) S n inp (by
      change encNat n ++ inp = _
      simp [encNat, List.append_assoc])
  rw [stepAux_jump] at hRun
  have hStore : deposit (List.replicate n [(cvqcPrivate4_arg i, true)]).flatten (Function.update S cvqcPrivate4_source inp) =
      cvqcPrivate4_live (Function.update args i n) inp rev tally := by
    funext k
    rw [deposit_replicate_apply]
    dsimp only [S, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_input]
    cases k with
    | inr j => simp [cvqcPrivate4_arg, cvqcPrivate4_store]
    | inl j =>
      by_cases h : j = i
      · subst j
        simp [cvqcPrivate4_arg, cvqcPrivate4_store, hZero]
      · simp [cvqcPrivate4_arg, cvqcPrivate4_store, h, Ne.symm h]
  rwa [hStore] at hRun

private def cvqcPrivate4_clearWire (i : Fin 3) (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) :
    cvqcPrivate4_Run (cfg (.clear i) (cvqcPrivate4_live args inp rev tally))
      (cfg (cvqcPrivate4_clearNext i) (cvqcPrivate4_live (Function.update args i 0) inp rev tally)) (args i + 1) := by
  let S := cvqcPrivate4_live args inp rev tally
  have hRun := discardExecution cvqcPrivate4_program (cvqcPrivate4_arg i) (.clear i) (jump (cvqcPrivate4_clearNext i)) rfl S
  rw [stepAux_jump] at hRun
  have hStore : Function.update S (cvqcPrivate4_arg i) [] = cvqcPrivate4_live (Function.update args i 0) inp rev tally := by
    dsimp only [S, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_arg]
    congr 1
    funext j
    by_cases h : j = i <;> simp [h]
  rw [hStore] at hRun
  have hLen : (S (cvqcPrivate4_arg i)).length = args i := by simp [S, cvqcPrivate4_live, cvqcPrivate4_store, cvqcPrivate4_arg]
  rwa [hLen] at hRun

private def cvqcPrivate4_popTag (b : Bool) (inp rev : Str) (tally : ℕ) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs (b :: inp) rev tally))
      (cfg (.read b 0) (cvqcPrivate4_live cvqcPrivate4_emptyArgs inp rev (tally + cvqcPrivate4_layerCount b))) 1 := by
  apply oneStep
  change some (stepAux (cvqcPrivate4_program .scan) none _) = _
  rw [cvqcPrivate4_program, stepAux_onPop]
  change some (stepAux (write (cvqcPrivate4_countWrites b) (jump (cvqcPrivate4_Label.read b 0))) (some b)
    (Function.update (cvqcPrivate4_live cvqcPrivate4_emptyArgs (b :: inp) rev tally) cvqcPrivate4_source inp)) = _
  dsimp only [cvqcPrivate4_live]
  rw [cvqcPrivate4_store_update_input, stepAux_write, stepAux_jump]
  congr 2
  funext k
  rw [deposit_apply]
  cases k with
  | inl k => simp [cvqcPrivate4_countWrites, cvqcPrivate4_store, cvqcPrivate4_counter]
  | inr k => fin_cases k <;> simp [cvqcPrivate4_countWrites, cvqcPrivate4_store, cvqcPrivate4_counter, Nat.add_comm]

private def cvqcPrivate4_parseGate {n : ℕ} (g : RealInstr n) (inp rev : Str) (tally : ℕ) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs (PhysicalEmitter.encodeGate g ++ inp) rev tally))
      (cfg (.emit (cvqcPrivate4_mode g) 0) (cvqcPrivate4_live (cvqcPrivate4_values g) inp rev (tally + cvqcPrivate4_layerCount (cvqcPrivate4_mode g))))
      (PhysicalEmitter.encodeGate g).length := by
  cases g with
  | h i =>
    let c := tally + cvqcPrivate4_layerCount false
    have hStart := cvqcPrivate4_popTag false (encNat i.val ++ inp) rev tally
    have hRead := cvqcPrivate4_parseWire false 0 cvqcPrivate4_emptyArgs i.val inp rev c rfl
    have hArgs : Function.update cvqcPrivate4_emptyArgs 0 i.val = cvqcPrivate4_values (.h i) := by
      funext j
      fin_cases j <;> rfl
    rw [hArgs] at hRead
    have hRun := thenRun hStart hRead
    simp only [PhysicalEmitter.encodeGate, List.cons_append, cvqcPrivate4_mode]
    exact weaken hRun (by simp [encNat]; omega)
  | ccz i j k =>
    let c := tally + cvqcPrivate4_layerCount true
    let A₁ := Function.update cvqcPrivate4_emptyArgs 0 i.val
    let A₂ := Function.update A₁ 1 j.val
    let A₃ := Function.update A₂ 2 k.val
    have hStart := cvqcPrivate4_popTag true (encNat i.val ++ (encNat j.val ++ (encNat k.val ++ inp))) rev tally
    have hRead₁ := cvqcPrivate4_parseWire true 0 cvqcPrivate4_emptyArgs i.val (encNat j.val ++ (encNat k.val ++ inp)) rev c rfl
    have hRead₂ := cvqcPrivate4_parseWire true 1 A₁ j.val (encNat k.val ++ inp) rev c rfl
    have hRead₃ := cvqcPrivate4_parseWire true 2 A₂ k.val inp rev c rfl
    have hArgs : A₃ = cvqcPrivate4_values (.ccz i j k) := by funext x; fin_cases x <;> rfl
    change cvqcPrivate4_Run _ (cfg (.emit true 0) (cvqcPrivate4_live A₃ inp rev c)) _ at hRead₃
    rw [hArgs] at hRead₃
    have hRun := thenRun (thenRun (thenRun hStart hRead₁) hRead₂) hRead₃
    simp only [PhysicalEmitter.encodeGate, List.cons_append, List.append_assoc, cvqcPrivate4_mode]
    exact weaken hRun (by simp [encNat]; omega)

private def cvqcPrivate4_clearOperands (args : Fin 3 → ℕ) (inp rev : Str) (tally : ℕ) :
    cvqcPrivate4_Run (cfg (.clear 0) (cvqcPrivate4_live args inp rev tally)) (cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs inp rev tally))
      ((args 0 + 1) + (args 1 + 1) + (args 2 + 1)) := by
  let A₁ := Function.update args 0 0
  let A₂ := Function.update A₁ 1 0
  let A₃ := Function.update A₂ 2 0
  have hFirst := cvqcPrivate4_clearWire 0 args inp rev tally
  have hSecond := cvqcPrivate4_clearWire 1 A₁ inp rev tally
  have hThird := cvqcPrivate4_clearWire 2 A₂ inp rev tally
  change cvqcPrivate4_Run (cfg (.clear 2) (cvqcPrivate4_live A₂ inp rev tally)) (cfg .scan (cvqcPrivate4_live A₃ inp rev tally))
    (args 2 + 1) at hThird
  have h : A₃ = cvqcPrivate4_emptyArgs := by
    funext i
    fin_cases i <;> rfl
  rw [h] at hThird
  exact thenRun (thenRun hFirst hSecond) hThird

private theorem cvqcPrivate4_parse_size_bound {n : ℕ} (g : RealInstr n) (cap : ℕ)
    (hCap : ∀ i, cvqcPrivate4_values g i ≤ cap) : (PhysicalEmitter.encodeGate g).length ≤ 3 * cap + 4 := by
  have h₀ := hCap 0
  have h₁ := hCap 1
  have h₂ := hCap 2
  cases g with
  | h t =>
    change t.val ≤ cap at h₀
    simp [PhysicalEmitter.encodeGate, encNat]
    omega
  | ccz i j t =>
    change i.val ≤ cap at h₀
    change j.val ≤ cap at h₁
    change t.val ≤ cap at h₂
    simp [PhysicalEmitter.encodeGate, encNat]
    omega

private def cvqcPrivate4_gateTime (cap : ℕ) : ℕ := 400 * (cap + 1)

private def cvqcPrivate4_runGate {n : ℕ} (g : RealInstr n) (inp rev : Str) (tally cap : ℕ)
    (hCap : ∀ i, cvqcPrivate4_values g i ≤ cap) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs (PhysicalEmitter.encodeGate g ++ inp) rev tally))
      (cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs inp ((cvqcPrivate4_emitGate g).reverse ++ rev) (tally + cvqcPrivate4_layerCount (cvqcPrivate4_mode g))))
      (cvqcPrivate4_gateTime cap) := by
  let t := tally + cvqcPrivate4_layerCount (cvqcPrivate4_mode g)
  let out := (cvqcPrivate4_emitGate g).reverse ++ rev
  have hRead := cvqcPrivate4_parseGate g inp rev tally
  have hEmit := cvqcPrivate4_runFields (cvqcPrivate4_values g) inp rev t (cvqcPrivate4_mode g) 0 (cvqcPrivate4_fields (cvqcPrivate4_mode g)) rfl cap hCap
  change cvqcPrivate4_Run _ (cfg (.clear 0) (cvqcPrivate4_live (cvqcPrivate4_values g) inp out t)) _ at hEmit
  have hClear := cvqcPrivate4_clearOperands (cvqcPrivate4_values g) inp out t
  have hSize := cvqcPrivate4_parse_size_bound g cap hCap
  have hFields := Nat.mul_le_mul_right (cvqcPrivate4_fieldTime cap) (cvqcPrivate4_fields_length (cvqcPrivate4_mode g))
  have h₀ := hCap 0
  have h₁ := hCap 1
  have h₂ := hCap 2
  apply weaken (thenRun (thenRun hRead hEmit) hClear)
  unfold cvqcPrivate4_gateTime cvqcPrivate4_fieldTime at *
  omega

private def cvqcPrivate4_runWord {n : ℕ} (word : List (RealInstr n)) (rev : Str) (tally cap : ℕ)
    (hCap : ∀ g ∈ word, ∀ i, cvqcPrivate4_values g i ≤ cap) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs (PhysicalEmitter.encodeWord word) rev tally))
      (cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs [] ((cvqcPrivate4_body word).reverse ++ rev) (tally + cvqcPrivate4_count word)))
      (word.length * cvqcPrivate4_gateTime cap) := by
  induction word generalizing rev tally with
  | nil =>
    simp only [PhysicalEmitter.encodeWord, cvqcPrivate4_body, cvqcPrivate4_count, List.flatMap_nil, List.map_nil,
      List.sum_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul, Nat.add_zero]
    exact EvalsToInTime.refl _ _
  | cons g gs ih =>
    have hHead := cvqcPrivate4_runGate g (PhysicalEmitter.encodeWord gs) rev tally cap (hCap g (by simp))
    have hTail := ih ((cvqcPrivate4_emitGate g).reverse ++ rev) (tally + cvqcPrivate4_layerCount (cvqcPrivate4_mode g))
      (fun g hg => hCap g (List.mem_cons_of_mem _ hg))
    have hRun := thenRun hHead hTail
    simp only [PhysicalEmitter.encodeWord, cvqcPrivate4_body, cvqcPrivate4_count, List.flatMap_cons, List.reverse_append,
      List.append_assoc, List.map_cons, List.sum_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    rw [← Nat.add_assoc]
    exact weaken hRun (by omega)

private def cvqcPrivate4_initial (inp : Str) : cvqcPrivate4_Config := cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs inp [] 0)

private def cvqcPrivate4_final (out : Str) : cvqcPrivate4_Config := ⟨none, none, cvqcPrivate4_store (fun _ => []) [] [] [] [] out⟩

private def cvqcPrivate4_finishWord (rev : Str) (tally : ℕ) :
    cvqcPrivate4_Run (cfg .scan (cvqcPrivate4_live cvqcPrivate4_emptyArgs [] rev tally)) (cvqcPrivate4_final (encNat tally ++ rev.reverse))
      (1 + (rev.length + 1) + (tally + 1)) := by
  let S := cvqcPrivate4_live cvqcPrivate4_emptyArgs [] rev tally
  let T := cvqcPrivate4_store (fun _ => []) [] [] [] (List.replicate tally true) rev.reverse
  let U := cvqcPrivate4_store (fun _ => []) [] [] [] (List.replicate tally true) (false :: rev.reverse)
  have hStart : cvqcPrivate4_Run (cfg .scan S) (cfg .reverseOutput S) 1 := by
    apply oneStep
    change some (stepAux (cvqcPrivate4_program .scan) none _) = _
    rw [cvqcPrivate4_program, stepAux_onPop]
    rfl
  have hFirst := transferExecution cvqcPrivate4_program cvqcPrivate4_reversed cvqcPrivate4_output .reverseOutput
    (write [(cvqcPrivate4_output, false)] (jump .prefixCount)) rfl (by decide) S
  have hStore : Function.update (Function.update S cvqcPrivate4_reversed []) cvqcPrivate4_output
      ((S cvqcPrivate4_reversed).reverse ++ S cvqcPrivate4_output) = T := by
    have hr : S cvqcPrivate4_reversed = rev := rfl
    have ho : S cvqcPrivate4_output = [] := rfl
    rw [hr, ho, List.append_nil]
    dsimp only [S, T, cvqcPrivate4_live]
    rw [cvqcPrivate4_store_update_rev, cvqcPrivate4_store_update_output]
    rfl
  rw [hStore, stepAux_write, stepAux_jump] at hFirst
  have hWrite : deposit [(cvqcPrivate4_output, false)] T = U := by
    change Function.update T cvqcPrivate4_output (false :: rev.reverse) = _
    unfold T U
    rw [cvqcPrivate4_store_update_output]
  rw [hWrite] at hFirst
  have hLast := transferExecution cvqcPrivate4_program cvqcPrivate4_counter cvqcPrivate4_output .prefixCount .halt rfl (by decide) U
  have hU : Function.update (Function.update U cvqcPrivate4_counter []) cvqcPrivate4_output
      ((U cvqcPrivate4_counter).reverse ++ U cvqcPrivate4_output) =
      cvqcPrivate4_store (fun _ => []) [] [] [] [] (encNat tally ++ rev.reverse) := by
    funext k
    cases k with
    | inl k => rfl
    | inr k => fin_cases k <;> simp [U, cvqcPrivate4_store, cvqcPrivate4_output, cvqcPrivate4_counter, encNat]
  rw [hU] at hLast
  have hCount : (U cvqcPrivate4_counter).length = tally + 0 := List.length_replicate
  rw [hCount, Nat.add_zero] at hLast
  exact thenRun (thenRun hStart hFirst) hLast

private theorem cvqcPrivate4_word_size {n : ℕ} (word : List (RealInstr n)) :
    word.length ≤ (PhysicalEmitter.encodeWord word).length := by
  induction word with
  | nil => simp [PhysicalEmitter.encodeWord]
  | cons g gs ih =>
    have hPos : 1 ≤ (PhysicalEmitter.encodeGate g).length := by cases g <;> simp [PhysicalEmitter.encodeGate]
    change gs.length + 1 ≤ (PhysicalEmitter.encodeGate g ++ PhysicalEmitter.encodeWord gs).length
    rw [List.length_append]
    omega

private theorem cvqcPrivate4_gate_size_le_word {n : ℕ} {word : List (RealInstr n)} {g : RealInstr n}
    (hg : g ∈ word) : (PhysicalEmitter.encodeGate g).length ≤ (PhysicalEmitter.encodeWord word).length := by
  induction word with
  | nil => simp at hg
  | cons h hs ih =>
    change _ ≤ (PhysicalEmitter.encodeGate h ++ PhysicalEmitter.encodeWord hs).length
    rw [List.length_append]
    rcases List.mem_cons.mp hg with rfl | hg
    · omega
    · have := ih hg
      omega

private theorem cvqcPrivate4_operands_bound {n : ℕ} (word : List (RealInstr n))
    (g : RealInstr n) (hg : g ∈ word) (i : Fin 3) :
    cvqcPrivate4_values g i ≤ (PhysicalEmitter.encodeWord word).length := by
  have hCode := cvqcPrivate4_gate_size_le_word hg
  cases g <;> fin_cases i <;> simp [cvqcPrivate4_values] <;>
    simp [PhysicalEmitter.encodeGate, encNat] at hCode <;> omega

private theorem cvqcPrivate4_rendered_size (fs : List cvqcPrivate4_Field) (args : Fin 3 → ℕ) (cap : ℕ)
    (hCap : ∀ i, args i ≤ cap) (hLit : ∀ f ∈ fs, f.cvqcPrivate4_LiteralBound) :
    (fs.flatMap (cvqcPrivate4_Field.cvqcPrivate4_render args)).length ≤ fs.length * (cap + 7) := by
  induction fs with
  | nil => simp
  | cons f fs ih =>
    have hField : (f.cvqcPrivate4_render args).length ≤ cap + 7 := by
      cases f with
      | literal word =>
        have h := hLit (.literal word) (by simp)
        change word.length ≤ 7 at h
        change word.length ≤ cap + 7
        omega
      | wire i =>
        have h := hCap i
        simp [cvqcPrivate4_Field.cvqcPrivate4_render, encNat]
        omega
    have hTail := ih (fun k hk => hLit k (List.mem_cons_of_mem _ hk))
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private theorem cvqcPrivate4_body_size {n : ℕ} (word : List (RealInstr n)) (cap : ℕ)
    (hCap : ∀ g ∈ word, ∀ i, cvqcPrivate4_values g i ≤ cap) :
    (cvqcPrivate4_body word).length ≤ word.length * (105 * (cap + 7)) := by
  induction word with
  | nil => simp [cvqcPrivate4_body]
  | cons g gs ih =>
    have hGate := (cvqcPrivate4_rendered_size (cvqcPrivate4_fields (cvqcPrivate4_mode g)) (cvqcPrivate4_values g) cap (hCap g (by simp))
      (cvqcPrivate4_fields_literal_bound (cvqcPrivate4_mode g))).trans
      (Nat.mul_le_mul_right (cap + 7) (cvqcPrivate4_fields_length (cvqcPrivate4_mode g)))
    have hTail := ih (fun k hk => hCap k (List.mem_cons_of_mem _ hk))
    change (cvqcPrivate4_emitGate g ++ cvqcPrivate4_body gs).length ≤ (gs.length + 1) * (105 * (cap + 7))
    rw [List.length_append, Nat.add_mul, Nat.one_mul]
    change (cvqcPrivate4_emitGate g).length ≤ _ at hGate
    omega

private theorem cvqcPrivate4_count_bound {n : ℕ} (word : List (RealInstr n)) : cvqcPrivate4_count word ≤ 35 * word.length := by
  induction word with
  | nil => simp [cvqcPrivate4_count]
  | cons g gs ih =>
    have hLayer : cvqcPrivate4_layerCount (cvqcPrivate4_mode g) ≤ 35 := by unfold cvqcPrivate4_layerCount; split <;> omega
    simp only [cvqcPrivate4_count, List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add, Nat.mul_one]
    unfold cvqcPrivate4_count at ih
    omega

private def cvqcPrivate4_compilerRun {n : ℕ} (word : List (RealInstr n)) (h : ∀ g ∈ word, g.DistinctWires) :
    cvqcPrivate4_Run (cvqcPrivate4_initial (PhysicalEmitter.encodeWord word)) (cvqcPrivate4_final (encCirc (nativeLayeredWord word)))
      (1200 * ((PhysicalEmitter.encodeWord word).length + 1) ^ 2) := by
  let cap := (PhysicalEmitter.encodeWord word).length
  let rev := (cvqcPrivate4_body word).reverse
  have hCap := cvqcPrivate4_operands_bound word
  have hWord := cvqcPrivate4_runWord word [] 0 cap hCap
  simp only [List.append_nil, Nat.zero_add] at hWord
  have hRun := thenRun hWord (cvqcPrivate4_finishWord rev (cvqcPrivate4_count word))
  rw [show rev.reverse = cvqcPrivate4_body word from List.reverse_reverse _, cvqcPrivate4_output_eq word h] at hRun
  have hLen : word.length ≤ cap := cvqcPrivate4_word_size word
  have hBody := (cvqcPrivate4_body_size word cap hCap).trans (Nat.mul_le_mul_right _ hLen)
  have hSteps := Nat.mul_le_mul_right (cvqcPrivate4_gateTime cap) hLen
  have hHeader := (cvqcPrivate4_count_bound word).trans (Nat.mul_le_mul_left 35 hLen)
  apply weaken hRun
  change word.length * cvqcPrivate4_gateTime cap + (1 + (rev.length + 1) + (cvqcPrivate4_count word + 1)) ≤ 1200 * (cap + 1) ^ 2
  simp only [rev, List.length_reverse]
  unfold cvqcPrivate4_gateTime at *
  nlinarith

/-- The finite-stack machine for native circuit serialization. -/
def nativeMachine : FinTM2 where
  K := cvqcPrivate4_Stack
  Γ _ := Bool
  k₀ := cvqcPrivate4_source
  k₁ := cvqcPrivate4_output
  Λ := cvqcPrivate4_Label
  main := .scan
  σ := Option Bool
  initialState := none
  m := cvqcPrivate4_program

private theorem cvqcPrivate4_clockRun {a b : cvqcPrivate4_Config} {cap : ℕ} (h : cvqcPrivate4_Run a b cap)
    (hStart : a.l.isSome = true) (hStop : b.l = none) :
    ∃ t ≤ cap, (flip bind (TM2.step cvqcPrivate4_program))^[t + 1] (some a) = some b := by
  have hPos : h.steps ≠ 0 := by
    intro ht
    have e := h.evals_in_steps
    rw [ht] at e
    have hab : a = b := Option.some.inj e
    simp [hab, hStop] at hStart
  obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
  have e := h.evals_in_steps
  rw [ht] at e
  exact ⟨t, by have := h.steps_le_m; omega, e⟩

/-- A uniform polynomial-time backend writes the published layer count, singleton
layer prefixes, instruction tags, and wire indices from a valid H/CCZ word. -/
theorem nativeLayeredWord_polytime :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (n : ℕ) (word : List (RealInstr n)), (∀ g ∈ word, g.DistinctWires) →
        f (PhysicalEmitter.encodeWord word) = encCirc (nativeLayeredWord word) := by
  let I := (n : ℕ) × {word : List (RealInstr n) // ∀ g ∈ word, g.DistinctWires}
  let inp (p : I) := PhysicalEmitter.encodeWord p.2.val
  let out (p : I) := encCirc (nativeLayeredWord p.2.val)
  have hClock (p : I) :
      ∃ t ≤ ((inp p).length + 1200) ^ 3, ∃ cf : cvqcPrivate4_Config,
        (flip bind (TM2.step cvqcPrivate4_program))^[t + 1] (some (cvqcPrivate4_initial (inp p))) = some cf ∧
          cf.l = none ∧ cf.stk cvqcPrivate4_output = out p := by
    let L := (inp p).length
    have hBound : 1200 * (L + 1) ^ 2 ≤ (L + 1200) ^ 3 := by
      rw [pow_succ' (L + 1200) 2]
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)
    have h := cvqcPrivate4_compilerRun p.2.val p.2.property
    obtain ⟨t, ht, hr⟩ := cvqcPrivate4_clockRun (weaken h hBound) rfl rfl
    exact ⟨t, ht, cvqcPrivate4_final (out p), hr, rfl, rfl⟩
  obtain ⟨f, hf, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate4_Stack) (Γ := fun _ => Bool) cvqcPrivate4_source cvqcPrivate4_output cvqcPrivate4_program .scan
    1200 3 none (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro p
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun _ : cvqcPrivate4_Stack => ([] : Str)) cvqcPrivate4_source (inp p) =
          cvqcPrivate4_live cvqcPrivate4_emptyArgs (inp p) [] 0 := by
        funext k
        cases k with
        | inl k => rfl
        | inr k => fin_cases k <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate4_initial, cfg, hInit] using hClock p)
  exact ⟨f, hf, fun n word h => hs ⟨n, word, h⟩⟩

/-- The published output circuit's gate field is computable from the serialized
real word of the verified compiler. The compiler's distinct-wire theorem discharges
the backend's validity premise. -/
theorem compiledTargetGates_polytime_fromRealCode :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit),
        f (PhysicalEmitter.encodeWord (RealCompilerLayout.compiledTargetWord lam C)) =
          encCirc (RealCompilerLayout.compiledTargetCircuit lam C).circ := by
  obtain ⟨f, hf, hs⟩ := nativeLayeredWord_polytime
  exact ⟨f, hf, fun lam C =>
    hs _ _ (RealCompilerLayout.compiledTargetWord_distinct lam C)⟩

/-- A string machine for the exact real compiler word suffices for compiling the
published target's gate field. -/
theorem compiledTargetGates_polytime_ofRealCode
    (hReal : ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) =
        PhysicalEmitter.encodeWord (RealCompilerLayout.compiledTargetWord lam C)) :
    ∃ f : Str → Str, PolyTimeComputable f ∧
      ∀ (lam : ℕ) (C : TargetCircuit), f (commonInput lam C) =
        encCirc (RealCompilerLayout.compiledTargetCircuit lam C).circ := by
  obtain ⟨f, hf, hs⟩ := hReal
  obtain ⟨g, hg, ht⟩ := compiledTargetGates_polytime_fromRealCode
  refine ⟨g ∘ f, hg.comp hf, fun lam C => ?_⟩
  change g (f (commonInput lam C)) = _
  rw [hs lam C, ht lam C]

end QSampVerif.NativeCircuitEmitter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RoundEffects


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix ComplexConjugate

private noncomputable def cvqcPrivate5_oneWireLinear {n : ℕ} (U : Matrix Bool Bool ℂ) (i : Fin n) :
    QState n →ₗ[ℂ] QState n where
  toFun := apply1 U i
  map_add' f g := by
    funext x
    simp only [apply1, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' r f := by
    funext x
    simp only [apply1, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring

private noncomputable def cvqcPrivate5_instructionLinear {n : ℕ} : Instr n → (QState n →ₗ[ℂ] QState n)
  | .h i => cvqcPrivate5_oneWireLinear hMat i
  | .s i => cvqcPrivate5_oneWireLinear sMat i
  | .t i => cvqcPrivate5_oneWireLinear tMat i
  | .x i => cvqcPrivate5_oneWireLinear xMat i
  | .cnot i j h =>
    { toFun := cnotState i j h, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private theorem cvqcPrivate5_instructionLinear_apply {n : ℕ} (g : Instr n) (ψ : QState n) :
    cvqcPrivate5_instructionLinear g ψ = g.apply ψ := by cases g <;> rfl

private noncomputable def cvqcPrivate5_layerLinear {n : ℕ} (layer : List (Instr n)) : QState n →ₗ[ℂ] QState n :=
  layer.foldr (fun first rest => rest.comp (cvqcPrivate5_instructionLinear first)) LinearMap.id

private theorem cvqcPrivate5_layerLinear_apply {n : ℕ} (layer : List (Instr n)) (ψ : QState n) :
    cvqcPrivate5_layerLinear layer ψ = runLayer layer ψ := by
  induction layer generalizing ψ with
  | nil => rfl
  | cons first rest ih =>
    simp only [cvqcPrivate5_layerLinear, List.foldr_cons, LinearMap.comp_apply, cvqcPrivate5_instructionLinear_apply,
      runLayer, List.foldl_cons]
    exact ih _

private noncomputable def cvqcPrivate5_loadLinear {n : ℕ} (w : List (Fin n)) (m : Str) : QState n →ₗ[ℂ] QState n :=
  { toFun := loadX w m, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }

private noncomputable def RoundStep.cvqcPrivate5_responseLinear {n : ℕ} (s : RoundStep n) (m : Str) :
    QState n →ₗ[ℂ] QState n :=
  (s.circ.foldr (fun first rest => rest.comp (cvqcPrivate5_layerLinear first)) LinearMap.id).comp
    (cvqcPrivate5_loadLinear s.inW (padEnc m))

private theorem RoundStep.cvqcPrivate5_responseLinear_apply {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) :
    s.cvqcPrivate5_responseLinear m ψ = runLayered s.circ (loadX s.inW (padEnc m) ψ) := by
  change (s.circ.foldr (fun first rest => rest.comp (cvqcPrivate5_layerLinear first)) LinearMap.id)
    (loadX s.inW (padEnc m) ψ) = _
  generalize s.circ = circ
  generalize loadX s.inW (padEnc m) ψ = φ
  induction circ generalizing φ with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.foldr_cons, LinearMap.comp_apply, cvqcPrivate5_layerLinear_apply, runLayered, List.foldl_cons]
    exact ih _

/-- The linear action of a native gate sequence without classical input. -/
noncomputable def nativeCircuitLinear {n : ℕ} (c : Layered n) : QState n →ₗ[ℂ] QState n :=
  (⟨[], c, []⟩ : RoundStep n).cvqcPrivate5_responseLinear []

theorem nativeCircuitLinear_apply {n : ℕ} (c : Layered n) (ψ : QState n) :
    nativeCircuitLinear c ψ = runLayered c ψ := by
  unfold nativeCircuitLinear
  rw [RoundStep.cvqcPrivate5_responseLinear_apply]
  have h : loadX [] (padEnc []) ψ = ψ := by
    unfold loadX
    have hMask (i : Fin n) : xmask [] (padEnc []) i = false := rfl
    simp only [hMask, Bool.xor_false]
  exact congrArg (runLayered c) h

/-- The literal response operation before the prover measures its report wires. -/
noncomputable def RoundStep.responseMatrix {n : ℕ} (s : RoundStep n) (m : Str) :
    Matrix (Qubits n) (Qubits n) ℂ := LinearMap.toMatrix' (s.cvqcPrivate5_responseLinear m)

theorem RoundStep.responseMatrix_mulVec {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) :
    s.responseMatrix m *ᵥ ψ = runLayered s.circ (loadX s.inW (padEnc m) ψ) := by
  change Matrix.toLin' (LinearMap.toMatrix' (s.cvqcPrivate5_responseLinear m)) ψ = _
  rw [Matrix.toLin'_toMatrix', RoundStep.cvqcPrivate5_responseLinear_apply]

theorem RoundStep.responseMatrix_unitary {n : ℕ} (s : RoundStep n) (m : Str) :
    (s.responseMatrix m)ᴴ * s.responseMatrix m = 1 := by
  let e := (EuclideanSpace.equiv (Qubits n) ℂ).toLinearEquiv
  let L := (e.symm.toLinearMap.comp (s.cvqcPrivate5_responseLinear m)).comp e.toLinearMap
  have hNorm (φ : EuclideanSpace ℂ (Qubits n)) : ‖L φ‖ = ‖φ‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    change bornWeight (s.cvqcPrivate5_responseLinear m φ.ofLp) = bornWeight φ.ofLp
    rw [RoundStep.cvqcPrivate5_responseLinear_apply, show bornWeight (runLayered s.circ (loadX s.inW (padEnc m) φ.ofLp)) =
      bornWeight (loadX s.inW (padEnc m) φ.ofLp) from runLayered_preserves_born_weight _ _, bornWeight_loadX]
  let U : EuclideanSpace ℂ (Qubits n) →ₗᵢ[ℂ] EuclideanSpace ℂ (Qubits n) := ⟨L, hNorm⟩
  ext x y
  have h := U.inner_map_map (WithLp.toLp 2 (Pi.single x (1 : ℂ))) (WithLp.toLp 2 (Pi.single y (1 : ℂ)))
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct] at h
  change dotProduct (s.cvqcPrivate5_responseLinear m (Pi.single y 1)) (star (s.cvqcPrivate5_responseLinear m (Pi.single x 1))) =
    dotProduct (Pi.single y 1) (star (Pi.single x 1)) at h
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, RoundStep.responseMatrix, LinearMap.toMatrix'_apply]
  change dotProduct (star (s.cvqcPrivate5_responseLinear m (Pi.single x 1))) (s.cvqcPrivate5_responseLinear m (Pi.single y 1)) = _
  rw [dotProduct_comm, h, dotProduct_comm]
  rw [dotProduct_single, mul_one]
  by_cases hxy : x = y <;> simp [hxy, Matrix.one_apply, Pi.single, eq_comm]

/-- Pull a Boolean postprocessing of the actual report back to the round input.
The predicate may check an arbitrary subset of report strings. -/
noncomputable def RoundStep.responseEffect {n : ℕ} (s : RoundStep n) (m : Str)
    (accepts : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  let D := Matrix.diagonal fun x : Qubits n => if accepts (List.ofFn fun j => x (s.outW.get j)) then 1 else 0
  (s.responseMatrix m)ᴴ * D * s.responseMatrix m

theorem RoundStep.responseEffect_hermitian {n : ℕ} (s : RoundStep n) (m : Str) (accepts : Str → Bool) :
    (s.responseEffect m accepts)ᴴ = s.responseEffect m accepts := by
  unfold RoundStep.responseEffect
  have h (x : Qubits n) : star (if accepts (List.ofFn fun j => x (s.outW.get j)) then (1 : ℂ) else 0) =
      if accepts (List.ofFn fun j => x (s.outW.get j)) then 1 else 0 := by
    split <;> simp
  have hs : (star fun x : Qubits n => if accepts (List.ofFn fun j => x (s.outW.get j)) then (1 : ℂ) else 0) =
      fun x => if accepts (List.ofFn fun j => x (s.outW.get j)) then 1 else 0 := funext h
  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.diagonal_conjTranspose,
    hs, Matrix.mul_assoc]

theorem RoundStep.responseEffect_idempotent {n : ℕ} (s : RoundStep n) (m : Str) (accepts : Str → Bool) :
    s.responseEffect m accepts * s.responseEffect m accepts = s.responseEffect m accepts := by
  let U := s.responseMatrix m
  let D : Matrix (Qubits n) (Qubits n) ℂ :=
    Matrix.diagonal fun x : Qubits n => if accepts (List.ofFn fun j => x (s.outW.get j)) then 1 else 0
  have hD : D * D = D := by
    dsimp only [D]
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    split <;> simp
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp (s.responseMatrix_unitary m)
  change (Uᴴ * D * U) * (Uᴴ * D * U) = Uᴴ * D * U
  calc
    _ = Uᴴ * (D * (U * Uᴴ) * D) * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, hD]

theorem RoundStep.responseEffect_compl {n : ℕ} (s : RoundStep n) (m : Str) (accepts : Str → Bool) :
    s.responseEffect m (fun r => !accepts r) = 1 - s.responseEffect m accepts := by
  let U := s.responseMatrix m
  let read (x : Qubits n) := List.ofFn fun j => x (s.outW.get j)
  let D : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => if accepts (read x) then 1 else 0
  have hDiag : (Matrix.diagonal fun x => if !accepts (read x) then (1 : ℂ) else 0) = 1 - D := by
    ext x y
    by_cases h : x = y
    · subst y
      cases ha : accepts (read x) <;> simp [D, ha]
    · simp [Matrix.one_apply_ne h, D, h]
  change Uᴴ * (Matrix.diagonal fun x => if !accepts (read x) then (1 : ℂ) else 0) * U = 1 - Uᴴ * D * U
  rw [hDiag, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, s.responseMatrix_unitary]

/-- The two reported signs define an actual Hermitian reflection, even for repeated
report wires or malformed strings sent to the decoder. -/
noncomputable def RoundStep.responseSign {n : ℕ} (s : RoundStep n) (m : Str)
    (negative : Str → Bool) : Matrix (Qubits n) (Qubits n) ℂ :=
  1 - (2 : ℝ) • s.responseEffect m negative

theorem RoundStep.responseSign_as_diagonal {n : ℕ} (s : RoundStep n) (m : Str) (negative : Str → Bool) :
    let U := s.responseMatrix m
    let r (x : Qubits n) := List.ofFn fun j => x (s.outW.get j)
    s.responseSign m negative = Uᴴ * Matrix.diagonal (fun x => if negative (r x) then (-1 : ℂ) else 1) * U := by
  let U := s.responseMatrix m
  let r (x : Qubits n) := List.ofFn fun j => x (s.outW.get j)
  let D : Matrix (Qubits n) (Qubits n) ℂ := Matrix.diagonal fun x => if negative (r x) then 1 else 0
  have hD : (Matrix.diagonal fun x : Qubits n => if negative (r x) then (-1 : ℂ) else 1) = 1 - (2 : ℝ) • D := by
    ext x y
    by_cases h : x = y
    · subst y
      cases hBit : negative (r x) <;> norm_num [D, hBit, Complex.real_smul]
    · simp [D, Matrix.one_apply_ne h, h]
  change 1 - (2 : ℝ) • (Uᴴ * D * U) = Uᴴ * Matrix.diagonal _ * U
  rw [hD, Matrix.mul_sub, Matrix.mul_one, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, s.responseMatrix_unitary]

/-- Two response signs from the same physical measurement multiply exactly
as the XOR of their Boolean predicates. -/
theorem RoundStep.responseSign_mul_xor {n : ℕ} (s : RoundStep n) (m : Str) (p q : Str → Bool) :
    s.responseSign m p * s.responseSign m q = s.responseSign m (fun r => xor (p r) (q r)) := by
  let U := s.responseMatrix m
  let r (x : Qubits n) := List.ofFn fun j => x (s.outW.get j)
  let D (f : Str → Bool) := Matrix.diagonal (fun x => if f (r x) then (-1 : ℂ) else 1)
  have hU : U * Uᴴ = 1 := mul_eq_one_comm.mp (s.responseMatrix_unitary m)
  have hD : D p * D q = D (fun r => xor (p r) (q r)) := by
    unfold D
    rw [Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    cases hp : p (r i) <;> cases hq : q (r i) <;> norm_num [hp, hq]
  simp only [s.responseSign_as_diagonal]
  change (Uᴴ * D p * U) * (Uᴴ * D q * U) = Uᴴ * D (fun r => xor (p r) (q r)) * U
  calc
    _ = Uᴴ * D p * (U * Uᴴ) * D q * U := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hU, Matrix.mul_one, Matrix.mul_assoc Uᴴ, hD]

theorem RoundStep.responseSign_hermitian {n : ℕ} (s : RoundStep n) (m : Str) (negative : Str → Bool) :
    (s.responseSign m negative)ᴴ = s.responseSign m negative := by
  simp only [RoundStep.responseSign, Matrix.conjTranspose_sub, Matrix.conjTranspose_one,
    Matrix.conjTranspose_smul, star_trivial, s.responseEffect_hermitian]

theorem RoundStep.responseSign_square {n : ℕ} (s : RoundStep n) (m : Str) (negative : Str → Bool) :
    s.responseSign m negative * s.responseSign m negative = 1 := by
  simp only [RoundStep.responseSign, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
    Matrix.smul_mul, Matrix.mul_smul, s.responseEffect_idempotent]
  module

/-- The matrix effect's trace on a pure input equals the Born weights of precisely
the reports selected in the interaction semantics. -/
theorem RoundStep.responseEffect_trace {n : ℕ} (s : RoundStep n) (m : Str)
    (accepts : Str → Bool) (ψ : QState n) :
    ((s.responseEffect m accepts * Matrix.vecMulVec ψ (star ψ)).trace).re =
      ∑ a : Qubits s.outW.length,
        if accepts (List.ofFn a) then bornWeight (project s.outW a
          (runLayered s.circ (loadX s.inW (padEnc m) ψ))) else 0 := by
  let U := s.responseMatrix m
  let r (x : Qubits n) : Qubits s.outW.length := fun j => x (s.outW.get j)
  let d (x : Qubits n) : ℂ := if accepts (List.ofFn (r x)) then 1 else 0
  let D := Matrix.diagonal d
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hD : Dᴴ * D = D := by
    simp only [D, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    simp only [Pi.star_apply, d]
    split <;> simp
  have hSquare : (D * U)ᴴ * (D * U) = Uᴴ * D * U := by
    rw [Matrix.conjTranspose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc Uᴴ, hD]
  have hTrace : ((Uᴴ * D * U) * ρ).trace.re = refMass ρ (D * U) := by
    rw [refMass, Matrix.trace_mul_comm ((D * U) * ρ), ← Matrix.mul_assoc, hSquare]
  change ((Uᴴ * D * U) * ρ).trace.re = _
  rw [hTrace, refMass_ket, ← Matrix.mulVec_mulVec, s.responseMatrix_mulVec]
  let φ := runLayered s.circ (loadX s.inW (padEnc m) ψ)
  change (∑ x, ‖(D *ᵥ φ) x‖ ^ 2) = ∑ a : Qubits s.outW.length,
    if accepts (List.ofFn a) then bornWeight (project s.outW a φ) else 0
  simp only [D, Matrix.mulVec_diagonal, d, ite_mul, one_mul, zero_mul, apply_ite,
    norm_zero, bornWeight, project, Finset.ite_sum_zero]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_eq_single (r x)]
  · simp [r]
  · intro a _ ha
    have h : ¬ ∀ j : Fin s.outW.length, x (s.outW.get j) = a j := fun he => ha (funext he).symm
    simp
    exact fun _ ht => (h ht).elim
  · simp

/-- The consistency-test loss on a physical response branch is the squared norm
of the component outside the projector for the required report. -/
theorem RoundStep.responseConsistency_sq {n : ℕ} (s : RoundStep n) (m : Str)
    (correct : Str → Bool) (ψ : QState n) :
    bornWeight ((1 - s.responseEffect m correct) *ᵥ ψ) =
      ∑ a : Qubits s.outW.length, if !correct (List.ofFn a) then bornWeight (project s.outW a
        (runLayered s.circ (loadX s.inW (padEnc m) ψ))) else 0 := by
  let P := s.responseEffect m (fun r => !correct r)
  let ρ := Matrix.vecMulVec ψ (star ψ)
  have hP : Pᴴ * P = P := by
    rw [s.responseEffect_hermitian, s.responseEffect_idempotent]
  rw [← s.responseEffect_compl m correct]
  change (∑ x, ‖(P *ᵥ ψ) x‖ ^ 2) = _
  rw [← refMass_ket, refMass, Matrix.trace_mul_comm (P * ρ), ← Matrix.mul_assoc, hP]
  exact s.responseEffect_trace m (fun r => !correct r) ψ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeResponse


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

theorem x_apply_update {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.x i).apply ψ x = ψ (Function.update x i (!x i)) := by
  cases h : x i <;> simp [Instr.apply, apply1, xMat, h]

theorem xWord_run {n : ℕ} (w : List (Fin n)) (hw : w.Nodup) (ψ : QState n) :
    runLayer (w.map Instr.x) ψ = fun x => ψ (fun j => xor (x j) (decide (j ∈ w))) := by
  induction w generalizing ψ with
  | nil =>
    funext x
    simp [runLayer]
  | cons i w ih =>
    obtain ⟨hi, hw⟩ := List.nodup_cons.mp hw
    change runLayer (w.map Instr.x) ((Instr.x i).apply ψ) = _
    rw [ih hw]
    funext x
    rw [x_apply_update]
    apply congrArg ψ
    funext j
    by_cases hji : j = i
    · subst j
      simp [hi]
    · simp only [Function.update_of_ne hji, List.mem_cons, hji, false_or]

/-- A fixed classical message can be loaded by a singleton layer for each occupied
wire of its exact XOR mask. The original report is left unmeasured. -/
def RoundStep.nativeResponse {n : ℕ} (s : RoundStep n) (m : Str) : Layered n :=
  let writes := (List.finRange n).filter (xmask s.inW (padEnc m))
  singletonLayers ([writes.map Instr.x] ++ s.circ)

private theorem cvqcPrivate6_runLayered_append {n : ℕ} (u v : Layered n) (ψ : QState n) :
    runLayered (u ++ v) ψ = runLayered v (runLayered u ψ) := List.foldl_append

theorem RoundStep.nativeResponse_run {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) :
    runLayered (s.nativeResponse m) ψ = s.responseMatrix m *ᵥ ψ := by
  let writes := (List.finRange n).filter (xmask s.inW (padEnc m))
  change runLayered (singletonLayers ([writes.map Instr.x] ++ s.circ)) ψ = _
  rw [singletonLayers_run, cvqcPrivate6_runLayered_append, s.responseMatrix_mulVec]
  change runLayered s.circ (runLayer (writes.map Instr.x) ψ) = _
  rw [xWord_run writes ((List.nodup_finRange n).filter _)]
  congr 1
  funext x
  congr 1
  funext j
  have h : decide (j ∈ writes) = xmask s.inW (padEnc m) j := by
    simp [writes]
  rw [h]

theorem RoundStep.nativeResponse_layerOk {n : ℕ} (s : RoundStep n) (m : Str) :
    ∀ l ∈ s.nativeResponse m, LayerOk l := singletonLayers_layerOk _

theorem RoundStep.nativeResponse_numInstr_le {n : ℕ} (s : RoundStep n) (m : Str) :
    numInstr (s.nativeResponse m) ≤ n + numInstr s.circ := by
  rw [RoundStep.nativeResponse, singletonLayers_numInstr]
  simp only [List.singleton_append, numInstr, List.map_cons, List.sum_cons, List.length_map]
  calc
    _ ≤ (List.finRange n).length + (s.circ.map List.length).sum := by
      exact Nat.add_le_add_right (List.length_filter_le _ _) _
    _ = _ := by simp

/-- The inverse emitted in the same native gate set acts as the adjoint on an
arbitrary vector. The formula includes the exact original classical-bit loading. -/
theorem RoundStep.nativeResponse_inverse {n : ℕ} (s : RoundStep n) (m : Str) (ψ : QState n) :
    runLayered (inverseNativeCircuit (s.nativeResponse m)) ψ = (s.responseMatrix m)ᴴ *ᵥ ψ := by
  let U := s.responseMatrix m
  have hUnit : U * Uᴴ = 1 := mul_eq_one_comm.mp (s.responseMatrix_unitary m)
  have hRun : runLayered (s.nativeResponse m) (Uᴴ *ᵥ ψ) = ψ := by
    rw [s.nativeResponse_run, Matrix.mulVec_mulVec, hUnit, Matrix.one_mulVec]
  calc
    _ = runLayered (inverseNativeCircuit (s.nativeResponse m))
        (runLayered (s.nativeResponse m) (Uᴴ *ᵥ ψ)) := congrArg (runLayered _) hRun.symm
    _ = _ := inverseNativeCircuit_run _ _

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeEvalProgram


set_option autoImplicit false

namespace QSampVerif.NativeEvalProgram

open QAlgorithms QAlgorithms.Complexity

variable {m n gates reports : ℕ}

private abbrev cvqcPrivate7_gateData (n gates : ℕ) : Fin n ↪ Fin (NativeProgramCode.width n gates) :=
  NativeProgramInterpreter.dataWire n gates (NativeProgramCode.recordWidth n)

private abbrev cvqcPrivate7_readData (n reports : ℕ) : Fin n ↪ Fin (NativeProgrammableReadout.width n reports) :=
  (Fin.castAddEmb reports).trans (NativeProgramInterpreter.dataWire (n + reports) reports n)

/-- The instruction interpreter and report interpreter share precisely their data
wires. Their program records, scratch and report wires are separate. -/
structure Layout (m n gates reports : ℕ) where
  program : Fin (NativeProgramCode.width n gates) ↪ Fin m
  readout : Fin (NativeProgrammableReadout.width n reports) ↪ Fin m
  dataAgreement : ∀ i, program (cvqcPrivate7_gateData n gates i) = readout (cvqcPrivate7_readData n reports i)
  disjointBanks : ∀ g r, program g = readout r → ∃ i, g = cvqcPrivate7_gateData n gates i ∧ r = cvqcPrivate7_readData n reports i

/-- Physical width of the two interpreters, with the common data bank counted once. -/
abbrev width (n gates reports : ℕ) :=
  NativeProgramCode.width n gates + (NativeProgrammableReadout.width n reports - n)

/-- Canonical placement of the common data followed by the two disjoint workspaces. -/
def contiguous (n gates reports : ℕ) : Layout (width n gates reports) n gates reports where
  program := Fin.castLEEmb (Nat.le_add_right ..)
  readout :=
    { toFun := fun j => ⟨if j.val < n then j.val else j.val + (NativeProgramCode.width n gates - n), by
        have h := j.isLt
        have hG : n ≤ NativeProgramCode.width n gates := by
          change n ≤ n + gates * NativeProgramCode.recordWidth n + NativeProgramCode.recordWidth n + 5
          omega
        have hR : n ≤ NativeProgrammableReadout.width n reports := by
          change n ≤ n + reports + reports * n + n + 5
          omega
        unfold width
        split <;> omega⟩
      inj' := by
        intro i j he
        have h := congrArg Fin.val he
        change (if i.val < n then i.val else i.val + (NativeProgramCode.width n gates - n)) =
          (if j.val < n then j.val else j.val + (NativeProgramCode.width n gates - n)) at h
        apply Fin.ext
        split at h <;> split at h <;> omega }
  dataAgreement i := by
    apply Fin.ext
    change i.val = (if i.val < n then i.val else i.val + (NativeProgramCode.width n gates - n))
    rw [if_pos i.isLt]
  disjointBanks g r he := by
    have h := congrArg Fin.val he
    change g.val = (if r.val < n then r.val else r.val + (NativeProgramCode.width n gates - n)) at h
    by_cases hr : r.val < n
    · rw [if_pos hr] at h
      exact ⟨⟨r.val, hr⟩, Fin.ext h, Fin.ext rfl⟩
    · rw [if_neg hr] at h
      have hg := g.isLt
      omega

/-- Shared quantum data register. -/
def dataWire (L : Layout m n gates reports) : Fin n ↪ Fin m :=
  (cvqcPrivate7_gateData n gates).trans L.program

/-- Fixed ordered ciphertext report wires. -/
def reportWire (L : Layout m n gates reports) : Fin reports ↪ Fin m :=
  (NativeProgrammableReadout.report n reports).trans L.readout

/-- The circuit reads its immutable gate records, then reads the immutable
report-address records and routes the selected data into the report bank. -/
def circuit (L : Layout m n gates reports) : Layered m :=
  Steane.embedCircuit L.program (NativeProgramCode.circuit n gates) ++
    Steane.embedCircuit L.readout (NativeProgrammableReadout.circuit n reports)

def gateDirty (L : Layout m n gates reports) (x : Qubits m) : Prop :=
  NativeProgramInterpreter.dirty (n := n) (slots := gates) (bits := NativeProgramCode.recordWidth n) (x ∘ L.program)

def readoutDirty (L : Layout m n gates reports) (x : Qubits m) : Prop :=
  NativeProgramInterpreter.dirty (n := n + reports) (slots := reports) (bits := n) (x ∘ L.readout)

def reportDirty (L : Layout m n gates reports) (x : Qubits m) : Prop :=
  ∃ r, x (reportWire L r) = true

/-- The native gate program encoded on the immutable instruction slots. -/
def hasGateCode (L : Layout m n gates reports) (word : List (Instr n)) (x : Qubits m) : Prop :=
  ∀ s, NativeProgramInterpreter.readRecord (n := n) (x ∘ L.program) s = NativeProgramCode.slotCode word gates s

/-- The optional output address for each measured slot is a runtime program field. -/
def hasReadout (L : Layout m n gates reports) (route : Fin reports → Option (Fin n)) (x : Qubits m) : Prop :=
  ∀ s, NativeProgramInterpreter.readRecord (n := n + reports) (x ∘ L.readout) s =
    NativeProgrammableReadout.address (route s)

private theorem cvqcPrivate7_readout_outside_data (L : Layout m n gates reports)
    (r : Fin (NativeProgrammableReadout.width n reports)) (hr : n ≤ r.val) :
    ¬∃ i, dataWire L i = L.readout r := by
  rintro ⟨i, he⟩
  have he' : L.readout (cvqcPrivate7_readData n reports i) = L.readout r :=
    (L.dataAgreement i).symm.trans he
  have hv := congrArg Fin.val (L.readout.injective he')
  change i.val = r.val at hv
  exact Nat.not_lt_of_ge hr (hv ▸ i.isLt)

private theorem cvqcPrivate7_report_outside_program (L : Layout m n gates reports) (s : Fin reports) :
    ∀ j, reportWire L s ≠ L.program j := by
  intro j he
  obtain ⟨i, _, hi⟩ := L.disjointBanks j _ he.symm
  have hv := congrArg Fin.val hi
  change n + s.val = i.val at hv
  have h := i.isLt
  omega

private theorem cvqcPrivate7_restrict_replace {k m : ℕ} (e : Fin k ↪ Fin m) (x : Qubits m) (y : Qubits k) :
    Steane.replaceBits e x y ∘ e = y := funext (Steane.replaceBits_inside e x y)

private theorem cvqcPrivate7_replace_nested {k n m : ℕ} (e : Fin k ↪ Fin n) (f : Fin n ↪ Fin m) (x : Qubits m)
    (y : Qubits k) :
    Steane.replaceBits f x (Steane.replaceBits e (x ∘ f) y) = Steane.replaceBits (e.trans f) x y := by
  funext j
  by_cases h₁ : ∃ i, f i = j
  · obtain ⟨i, rfl⟩ := h₁
    rw [Steane.replaceBits_inside]
    by_cases h₂ : ∃ a, e a = i
    · obtain ⟨a, rfl⟩ := h₂
      exact (Steane.replaceBits_inside _ _ _ a).trans (Steane.replaceBits_inside (e.trans f) x y a).symm
    · have h₃ : ¬∃ a, (e.trans f) a = f i := fun ⟨a, ha⟩ => h₂ ⟨a, f.injective ha⟩
      rw [Steane.replaceBits_outside _ _ _ _ h₂, Steane.replaceBits_outside _ _ _ _ h₃]
      rfl
  · have he : ¬∃ a, (e.trans f) a = j := fun ⟨a, ha⟩ => h₁ ⟨e a, ha⟩
    rw [Steane.replaceBits_outside _ _ _ _ h₁, Steane.replaceBits_outside _ _ _ _ he]

private theorem cvqcPrivate7_runLayer_zero {n : ℕ} (l : List (Instr n)) : runLayer l (fun _ => 0) = fun _ => 0 := by
  induction l with
  | nil => rfl
  | cons g gs ih =>
    have hZero : g.apply (fun _ => 0) = fun _ => 0 := by
      cases g <;> funext x <;> simp [Instr.apply, apply1, cnotState]
    simpa only [runLayer, List.foldl_cons, hZero] using ih

private theorem cvqcPrivate7_run_program (L : Layout m n gates reports) (word : List (Instr n)) (hWord : word.length ≤ gates)
    (ψ : QState m) (hψ : ∀ x, gateDirty L x → ψ x = 0) (x : Qubits m)
    (hx : ¬gateDirty L x) (hCode : hasGateCode L word x) :
    runLayered (Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)) ψ x =
      runLayer word (fun y => ψ (Steane.replaceBits (dataWire L) x y)) (x ∘ dataWire L) := by
  rw [Steane.runEmbedded_apply]
  have hFiber (y : Qubits (NativeProgramCode.width n gates))
      (hy : NativeProgramInterpreter.dirty (n := n) (slots := gates) (bits := NativeProgramCode.recordWidth n) y) :
      ψ (Steane.replaceBits L.program x y) = 0 :=
    hψ _ (by simpa only [gateDirty, cvqcPrivate7_restrict_replace] using hy)
  rw [NativeProgramCode.run_word word hWord _ hFiber _ hx hCode]
  simp only [cvqcPrivate7_replace_nested]
  rfl

private theorem cvqcPrivate7_run_program_preserve (L : Layout m n gates reports) (ψ : QState m)
    (hψ : ∀ x, gateDirty L x → ψ x = 0) (P : Qubits m → Prop)
    (hP : ∀ x y, P x → P (Steane.replaceBits (dataWire L) x y)) (hSupport : ∀ x, P x → ψ x = 0)
    (x : Qubits m) (hx : P x) :
    runLayered (Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)) ψ x = 0 := by
  classical
  rw [Steane.runEmbedded_apply]
  have hFiber (y : Qubits (NativeProgramCode.width n gates))
      (hy : NativeProgramInterpreter.dirty (n := n) (slots := gates) (bits := NativeProgramCode.recordWidth n) y) :
      ψ (Steane.replaceBits L.program x y) = 0 :=
    hψ _ (by simpa only [gateDirty, cvqcPrivate7_restrict_replace] using hy)
  by_cases hG : gateDirty L x
  · unfold NativeProgramCode.circuit
    exact NativeProgramInterpreter.circuit_clean _ _ hFiber _ hG
  · unfold NativeProgramCode.circuit
    rw [NativeProgramInterpreter.run_circuit _ _ hFiber _ hG]
    simp only [cvqcPrivate7_replace_nested]
    have hZero : (fun y => ψ (Steane.replaceBits ((cvqcPrivate7_gateData n gates).trans L.program) x y)) = fun _ => 0 :=
      funext fun y => hSupport _ (hP x y hx)
    rw [hZero, cvqcPrivate7_runLayer_zero]

private theorem cvqcPrivate7_data_changes_keep_readoutDirty (L : Layout m n gates reports) (x : Qubits m) (y : Qubits n) :
    readoutDirty L x → readoutDirty L (Steane.replaceBits (dataWire L) x y) := by
  have hW (j : Fin (NativeProgrammableReadout.width n reports)) (hj : n ≤ j.val) :
      Steane.replaceBits (dataWire L) x y (L.readout j) = x (L.readout j) :=
    Steane.replaceBits_outside _ _ _ _ (cvqcPrivate7_readout_outside_data L j hj)
  have hZero := hW (NativeProgramInterpreter.zeroWire (n + reports) reports n)
    (by change n ≤ n + reports + reports * n + n + 3; omega)
  have hSelect := hW (NativeProgramInterpreter.selectionWire (n + reports) reports n)
    (by change n ≤ n + reports + reports * n; omega)
  have hCarry (i : Fin (n + 2)) := hW (NativeProgramInterpreter.carryWire (n + reports) reports n i)
    (by change n ≤ n + reports + reports * n + 1 + i.val; omega)
  simp only [readoutDirty, NativeProgramInterpreter.dirty, Function.comp_apply, hZero, hSelect, hCarry, imp_self]

private theorem cvqcPrivate7_data_changes_keep_reportDirty (L : Layout m n gates reports) (x : Qubits m) (y : Qubits n) :
    reportDirty L x → reportDirty L (Steane.replaceBits (dataWire L) x y) := by
  intro hx
  obtain ⟨s, hs⟩ := hx
  have hfree := cvqcPrivate7_readout_outside_data L (NativeProgrammableReadout.report n reports s)
    (by change n ≤ n + s.val; omega)
  exact ⟨s, (Steane.replaceBits_outside _ _ _ _ hfree).trans hs⟩

/-- Exact combined gate and ciphertext-readout semantics. Readout amplitudes are
the gate-word amplitudes in the requested data fiber, at the correct report. -/
theorem run_circuit (L : Layout m n gates reports)
    (word : List (Instr n)) (hWord : word.length ≤ gates) (route : Fin reports → Option (Fin n))
    (ψ : QState m) (hGate : ∀ x, gateDirty L x → ψ x = 0)
    (hReadout : ∀ x, readoutDirty L x → ψ x = 0) (hReport : ∀ x, reportDirty L x → ψ x = 0)
    (x : Qubits m) (hxG : ¬gateDirty L x) (hxR : ¬readoutDirty L x)
    (hgCode : hasGateCode L word x) (hrCode : hasReadout L route x) :
    runLayered (circuit L) ψ x =
      if x ∘ reportWire L = NativeProgrammableReadout.routedValue route (x ∘ L.readout) then
        runLayer word
          (fun y => ψ (Steane.replaceBits (dataWire L)
            (Steane.replaceBits (reportWire L) x (fun _ => false)) y))
          (x ∘ dataWire L)
      else 0 := by
  classical
  let η := runLayered (Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)) ψ
  have hηR : ∀ z, readoutDirty L z → η z = 0 :=
    cvqcPrivate7_run_program_preserve L ψ hGate _ (cvqcPrivate7_data_changes_keep_readoutDirty L) hReadout
  have hηReport : ∀ z, reportDirty L z → η z = 0 :=
    cvqcPrivate7_run_program_preserve L ψ hGate _ (cvqcPrivate7_data_changes_keep_reportDirty L) hReport
  rw [circuit, show ∀ (a b : Layered m), runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from
    fun _ _ => List.foldl_append .., Steane.runEmbedded_apply]
  have hFiber (z : Qubits (NativeProgrammableReadout.width n reports))
      (hz : NativeProgramInterpreter.dirty (n := n + reports) (slots := reports) (bits := n) z) :
      η (Steane.replaceBits L.readout x z) = 0 :=
    hηR _ (by simpa only [readoutDirty, cvqcPrivate7_restrict_replace] using hz)
  have hFiberReport (z : Qubits (NativeProgrammableReadout.width n reports))
      (hz : ∃ s, z (NativeProgrammableReadout.report n reports s) = true) :
      η (Steane.replaceBits L.readout x z) = 0 := by
    obtain ⟨s, hs⟩ := hz
    exact hηReport _ ⟨s, (Steane.replaceBits_inside _ _ _ _).trans hs⟩
  change runLayered (NativeProgrammableReadout.circuit n reports)
    (fun z => η (Steane.replaceBits L.readout x z)) (x ∘ L.readout) = _
  rw [NativeProgrammableReadout.run_circuit_cleanReport route _ hFiber hFiberReport _ hxR hrCode, cvqcPrivate7_replace_nested]
  let clear := Steane.replaceBits (reportWire L) x (fun _ => false)
  have hInputs : clear ∘ L.program = x ∘ L.program := by
    funext j
    exact Steane.replaceBits_outside (reportWire L) x (fun _ => false) (L.program j)
      (fun ⟨s, hs⟩ => cvqcPrivate7_report_outside_program L s j hs)
  have hClearGate : ¬gateDirty L clear := by simpa only [gateDirty, hInputs] using hxG
  have hClearCode : hasGateCode L word clear := by simpa only [hasGateCode, hInputs] using hgCode
  have hData : clear ∘ dataWire L = x ∘ dataWire L := funext (fun i => congrFun hInputs (cvqcPrivate7_gateData n gates i))
  change (if x ∘ reportWire L = NativeProgrammableReadout.routedValue route (x ∘ L.readout) then η clear else 0) = _
  rw [show η clear = _ from cvqcPrivate7_run_program L word hWord ψ hGate clear hClearGate hClearCode, hData]

/-- The ordered quantum data and report wires which the readout may change. -/
def readoutMutable (L : Layout m n gates reports) : Fin (n + reports) ↪ Fin m :=
  (NativeProgramInterpreter.dataWire (n + reports) reports n).trans L.readout

/-- The complete interpreter preserves every support constraint invariant under
changes of its data and report registers, including immutable program records. -/
theorem circuit_preserves_support (L : Layout m n gates reports) (ψ : QState m)
    (hGate : ∀ x, gateDirty L x → ψ x = 0) (hReadout : ∀ x, readoutDirty L x → ψ x = 0)
    (outside : Qubits m → Prop)
    (hData : ∀ x y, outside x → outside (Steane.replaceBits (dataWire L) x y))
    (hReport : ∀ x y, outside x → outside (Steane.replaceBits (readoutMutable L) x y))
    (hψ : ∀ x, outside x → ψ x = 0)
    (x : Qubits m) (hx : outside x) : runLayered (circuit L) ψ x = 0 := by
  classical
  let η := runLayered (Steane.embedCircuit L.program (NativeProgramCode.circuit n gates)) ψ
  have hηR : ∀ z, readoutDirty L z → η z = 0 :=
    cvqcPrivate7_run_program_preserve L ψ hGate _ (cvqcPrivate7_data_changes_keep_readoutDirty L) hReadout
  have hη : ∀ z, outside z → η z = 0 := cvqcPrivate7_run_program_preserve L ψ hGate outside hData hψ
  change runLayered _ _ _ = _
  rw [circuit, show ∀ (a b : Layered m), runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) from
    fun _ _ => List.foldl_append .., Steane.runEmbedded_apply]
  let ξ := fun y => η (Steane.replaceBits L.readout x y)
  have hξ (y : Qubits (NativeProgrammableReadout.width n reports))
      (hy : NativeProgramInterpreter.dirty (n := n + reports) (slots := reports) (bits := n) y) : ξ y = 0 :=
    hηR _ (by simpa only [readoutDirty, cvqcPrivate7_restrict_replace] using hy)
  change runLayered (NativeProgrammableReadout.circuit n reports) ξ (x ∘ L.readout) = 0
  by_cases hBad : readoutDirty L x
  · exact NativeProgramInterpreter.circuit_clean _ ξ hξ _ hBad
  · unfold NativeProgrammableReadout.circuit
    rw [NativeProgramInterpreter.run_circuit _ ξ hξ _ hBad]
    have hz : (fun y => ξ (Steane.replaceBits (NativeProgramInterpreter.dataWire (n + reports) reports n)
        (x ∘ L.readout) y)) = fun _ => 0 := by
      funext y
      dsimp only [ξ]
      rw [cvqcPrivate7_replace_nested]
      exact hη _ (hReport x y hx)
    rw [hz, cvqcPrivate7_runLayer_zero]

theorem circuit_valid (L : Layout m n gates reports) : ∀ l ∈ circuit L, LayerOk l := by
  intro l hl
  rcases List.mem_append.mp hl with hl | hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (NativeProgramCode.circuit_valid _ _) _ hl
  · exact NativeRoutedLookup.embedCircuit_valid _ _ (NativeProgrammableReadout.circuit_valid _ _) _ hl

theorem circuit_numInstr (L : Layout m n gates reports) :
    numInstr (circuit L) = numInstr (NativeProgramCode.circuit n gates) +
      numInstr (NativeProgrammableReadout.circuit n reports) := by
  have h (a b : Layered m) : numInstr (a ++ b) = numInstr a + numInstr b := by simp [numInstr]
  rw [circuit, h, NativeRoutedLookup.embedCircuit_numInstr, NativeRoutedLookup.embedCircuit_numInstr]

/-- The bounded instruction word for a published Eval circuit, using the initial
data wires and leaving the extra allocated data wires available. -/
def evalWord (E : EvalCircuit) (hFit : E.N ≤ n) : List (Instr n) :=
  E.circ.flatten.map (Steane.embedInstr (Fin.castLEEmb hFit))

/-- The ordered output-wire code for Eval, with no address in the unused report slots. -/
def evalRoute (reports : ℕ) (E : EvalCircuit) (hFit : E.N ≤ n) : Fin reports → Option (Fin n) :=
  fun s => (E.outW[s.val]?).map (Fin.castLEEmb hFit)

private theorem cvqcPrivate7_evalRoute_correct (L : Layout m n gates reports) (E : EvalCircuit) (hFit : E.N ≤ n)
    (x : Qubits m) (s : Fin reports) :
    NativeProgrammableReadout.routedValue (evalRoute reports E hFit) (x ∘ L.readout) s =
      ((E.outW[s.val]?).map (x ∘ ((Fin.castLEEmb hFit).trans (dataWire L)))).getD false := by
  change (((E.outW[s.val]?).map (Fin.castLEEmb hFit)).map
    (fun j => x (L.readout (cvqcPrivate7_readData n reports j)))).getD false = _
  cases h : E.outW[s.val]? with
  | none => rfl
  | some j =>
    change x (L.readout (cvqcPrivate7_readData n reports (Fin.castLEEmb hFit j))) =
      x (L.program (cvqcPrivate7_gateData n gates (Fin.castLEEmb hFit j)))
    rw [← L.dataAgreement]

/-- A fixed padded Eval circuit computes the same amplitudes as the original
homomorphic Eval instruction word, with its exact ordered output measurement.
Unused ciphertext slots have false values. -/
theorem run_eval (L : Layout m n gates reports) (E : EvalCircuit) (hFit : E.N ≤ n)
    (hGates : E.circ.flatten.length ≤ gates) (ψ : QState m)
    (hGate : ∀ x, gateDirty L x → ψ x = 0)
    (hReadout : ∀ x, readoutDirty L x → ψ x = 0) (hReport : ∀ x, reportDirty L x → ψ x = 0)
    (x : Qubits m) (hxG : ¬gateDirty L x) (hxR : ¬readoutDirty L x)
    (hgCode : hasGateCode L (evalWord E hFit) x) (hrCode : hasReadout L (evalRoute reports E hFit) x) :
    let e := (Fin.castLEEmb hFit).trans (dataWire L)
    runLayered (circuit L) ψ x =
      if x ∘ reportWire L = fun s => ((E.outW[s.val]?).map (x ∘ e)).getD false then
        runLayered E.circ (fun y => ψ (Steane.replaceBits e
          (Steane.replaceBits (reportWire L) x (fun _ => false)) y)) (x ∘ e)
      else 0 := by
  classical
  dsimp only
  have hLen : (evalWord E hFit).length ≤ gates := by simpa only [evalWord, List.length_map] using hGates
  rw [run_circuit L (evalWord E hFit) hLen (evalRoute reports E hFit) ψ hGate hReadout hReport x hxG hxR hgCode hrCode]
  have hRoute := funext (cvqcPrivate7_evalRoute_correct L E hFit x)
  rw [hRoute]
  let e := Fin.castLEEmb hFit
  let cleared := Steane.replaceBits (reportWire L) x (fun _ => false)
  let ψData := fun y => ψ (Steane.replaceBits (dataWire L) cleared y)
  have hEmbed := Steane.runEmbedded_apply e E.circ ψData (x ∘ dataWire L)
  rw [runLayered_eq_runLayer_flatten] at hEmbed
  have hWord : (Steane.embedCircuit e E.circ).flatten = evalWord E hFit := by
    simp only [Steane.embedCircuit, List.map_flatten, evalWord]
    rfl
  rw [hWord] at hEmbed
  have hd (y : Qubits E.N) :
      ψData (Steane.replaceBits e (x ∘ dataWire L) y) = ψ (Steane.replaceBits (e.trans (dataWire L)) cleared y) := by
    have he : cleared ∘ dataWire L = x ∘ dataWire L := by
      funext j
      exact Steane.replaceBits_outside (reportWire L) x (fun _ => false) (dataWire L j)
        (fun ⟨s, hs⟩ => cvqcPrivate7_report_outside_program L s (cvqcPrivate7_gateData n gates j) hs)
    change ψ (Steane.replaceBits (dataWire L) cleared (Steane.replaceBits e (x ∘ dataWire L) y)) = _
    rw [← he, cvqcPrivate7_replace_nested]
  change (if _ then runLayer (evalWord E hFit) ψData (x ∘ dataWire L) else (0 : ℂ)) = _
  rw [hEmbed]
  simp only [hd]
  rfl

end QSampVerif.NativeEvalProgram

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeFixedReport


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private def cvqcPrivate8_fixedReportWord {n : ℕ} (out : List (Fin n)) (report : Str) : List (Instr n) :=
  ((List.finRange n).filter (xmask out report)).map Instr.x

/-- Write a fixed classical response by flipping exactly its nonzero bits. -/
def fixedReportCircuit {n : ℕ} (out : List (Fin n)) (report : Str) : Layered n :=
  singletonLayers [cvqcPrivate8_fixedReportWord out report]

theorem fixedReportCircuit_valid {n : ℕ} (out : List (Fin n)) (report : Str) :
    ∀ l ∈ fixedReportCircuit out report, LayerOk l := singletonLayers_layerOk _

theorem fixedReportCircuit_numInstr_le {n : ℕ} (out : List (Fin n)) (report : Str) :
    numInstr (fixedReportCircuit out report) ≤ n := by
  rw [fixedReportCircuit, singletonLayers_numInstr]
  simp only [cvqcPrivate8_fixedReportWord, numInstr, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Nat.add_zero, List.length_map]
  exact (List.length_filter_le _ _).trans_eq List.length_finRange

theorem fixedReportCircuit_run {n : ℕ} (out : List (Fin n)) (report : Str) (ψ : QState n) :
    runLayered (fixedReportCircuit out report) ψ = loadX out report ψ := by
  let w := (List.finRange n).filter (xmask out report)
  rw [fixedReportCircuit, singletonLayers_run]
  change runLayer (w.map Instr.x) ψ = _
  rw [xWord_run w ((List.nodup_finRange n).filter _)]
  unfold loadX
  simp [w]

/-- A report supported on a single fixed word is unchanged by its unique live
projection. All other first projections have zero amplitude. -/
theorem project_fixedReport {n : ℕ} (out : List (Fin n)) (word : Qubits out.length) (ψ : QState n)
    (hψ : ∀ x, ψ x ≠ 0 → ∀ j : Fin out.length, x (out.get j) = word j)
    (a : Qubits out.length) : project out a ψ = if a = word then ψ else 0 := by
  classical
  funext x
  by_cases hx : ψ x = 0
  · split <;> simp [project, hx]
  · have h : (∀ j : Fin out.length, x (out.get j) = a j) ↔ a = word := by
      constructor
      · intro ha
        funext j
        exact (ha j).symm.trans (hψ x hx j)
      · rintro rfl
        exact hψ x hx
    simp only [project, h]
    split <;> rfl

theorem project_fixedPacket {n p : ℕ} (ψ : QState n) (word : Str)
    (a : Qubits (List.ofFn (NativePacket.packetWire n p)).length) :
    let x : Qubits p := fun i => word.getD i.val false
    project (List.ofFn (NativePacket.packetWire n p)) a (NativePacket.withPacket ψ x) =
      if a = (fun i => word.getD i.val false) then NativePacket.withPacket ψ x else 0 := by
  classical
  dsimp only
  refine project_fixedReport _ _ _ ?_ a
  intro y h j
  have hy : y ∘ NativePacket.packetWire n p = (fun i => word.getD i.val false) := by
    by_contra hn
    exact h (if_neg hn)
  let i : Fin p := Fin.cast List.length_ofFn j
  have hWire : (List.ofFn (NativePacket.packetWire n p)).get j = NativePacket.packetWire n p i := List.get_ofFn _ j
  exact (congrArg y hWire).trans (congrFun hy i)

/-- Reading one output wire of a native CPA round selects exactly the Born
mass on the coordinates where that wire is set. -/
theorem finalResponseOne_singleton {n : ℕ} (inW : List (Fin n)) (c : Layered n) (wire : Fin n)
    (msg : Str) (ψ : QState n) :
    let φ := runLayered c (loadX inW (padEnc msg) ψ)
    finalResponseOne (⟨inW, c, [wire]⟩ : RoundStep n) msg ψ =
      ∑ x : Qubits n, if x wire then ‖φ x‖ ^ 2 else 0 := by
  classical
  let φ := runLayered c (loadX inW (padEnc msg) ψ)
  change (∑ a : Qubits 1, (∑ x, ‖project [wire] a φ x‖ ^ 2) *
    (if (List.ofFn a).head?.getD false = true then (1 : ℝ) else 0)) = _
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  let a : Qubits 1 := fun _ => x wire
  rw [Finset.sum_eq_single a]
  · cases hx : x wire <;> simp [project, List.ofFn_succ, a, φ, hx]
  · intro b _ hb
    have hDiff : x wire ≠ b 0 := by
      intro he
      apply hb
      funext i
      exact (congrArg b (Subsingleton.elim i 0)).trans he.symm
    simp [project, Fin.forall_fin_one, hDiff]
  · simp

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeOpcodeGeometry


set_option autoImplicit false

namespace QSampVerif.NativeProgramCode

open QAlgorithms.Complexity NativeProgrammableReadout UnaryTupleArithmetic

/-- The bit test for the native program record in unary wire numbering. -/
def recordBit (n op first second : ℕ) (hasSecond : Bool) (j : ℕ) : Bool :=
  if j < 5 then decide (j = op)
  else if j < 5 + n then decide (j = 5 + first)
  else hasSecond && decide (j = 5 + n + second)

theorem record_eq_bit {n : ℕ} (g : Instr n) (j : Fin (recordWidth n)) :
    record (some g) j = recordBit n (opcode g) (firstWire g) ((secondWire g).map Fin.val |>.getD 0)
      (secondWire g).isSome j.val := by
  refine Fin.addCases (fun a => ?_) (fun a => ?_) j
  · simp only [record, Fin.addCases_left, recordBit, Fin.val_castAdd, if_pos a.isLt, address,
      Option.some.injEq]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    rw [Fin.ext_iff, eq_comm]
  · refine Fin.addCases (fun a => ?_) (fun a => ?_) a
    · have ha := a.isLt
      simp only [record, Fin.addCases_right, Fin.addCases_left, recordBit, Fin.val_natAdd, Fin.val_castAdd,
        if_neg (show ¬5 + a.val < 5 by omega), if_pos (show 5 + a.val < 5 + n by omega),
        address, Option.some.injEq, Nat.add_right_inj]
      apply Bool.eq_iff_iff.mpr
      simp only [decide_eq_true_eq]
      rw [Fin.ext_iff, eq_comm]
    · have ha := a.isLt
      simp only [record, Fin.addCases_right, recordBit, Fin.val_natAdd,
        if_neg (show ¬5 + (n + a.val) < 5 by omega),
        if_neg (show ¬5 + (n + a.val) < 5 + n by omega), address]
      cases h : secondWire g with
      | none => simp
      | some b =>
        simp only [Option.some.injEq, Option.isSome_some, Option.map_some, Option.getD_some, Bool.true_and]
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq]
        rw [Fin.ext_iff]
        omega

/-- Unary equality chooses between two computed integer fields. -/
theorem ifEq {k : ℕ} {f g u v : (Fin k → ℕ) → ℕ} (hf : HasProgram f) (hg : HasProgram g)
    (hu : HasProgram u) (hv : HasProgram v) :
    HasProgram (fun a => if f a = g a then u a else v a) := by
  have he : (fun a => if f a < g a then v a else if g a < f a then v a else u a) =
      fun a => if f a = g a then u a else v a := by
    funext a
    rcases lt_trichotomy (f a) (g a) with h | h | h
    · simp [h, ne_of_lt h]
    · simp [h]
    · simp [h, ne_of_gt h, Nat.not_lt_of_ge h.le]
  rw [← he]
  exact ifLt hf hg hv (ifLt hg hf hv hu)

/-- The exact native opcode bit is testable by unary address arithmetic.
Returns 1 for a set bit and 0 otherwise. -/
theorem recordBit_hasProgram {k : ℕ} {n op first second j : (Fin k → ℕ) → ℕ}
    (hN : HasProgram n) (hOp : HasProgram op) (hFirst : HasProgram first)
    (hSecond : HasProgram second) (hJ : HasProgram j) (hasSecond : Bool) :
    HasProgram (fun a => if recordBit (n a) (op a) (first a) (second a) hasSecond (j a) then 1 else 0) := by
  let code (a : Fin k → ℕ) :=
    if j a < 5 then if j a = op a then 1 else 0
    else if j a < 5 + n a then if j a = 5 + first a then 1 else 0
    else if j a = 5 + n a + second a then if hasSecond then 1 else 0 else 0
  have hc : HasProgram code :=
    ifLt hJ (constant 5) (ifEq hJ hOp (constant 1) (constant 0))
      (ifLt hJ (add (constant 5) hN) (ifEq hJ (add (constant 5) hFirst) (constant 1) (constant 0))
        (ifEq hJ (add (add (constant 5) hN) hSecond) (constant (if hasSecond then 1 else 0)) (constant 0)))
  have hEq : code = fun a => if recordBit (n a) (op a) (first a) (second a) hasSecond (j a) then 1 else 0 := by
    funext a
    by_cases h : j a < 5
    · simp [code, recordBit, h]
    · by_cases hn : j a < 5 + n a
      · simp [code, recordBit, h, hn]
      · by_cases hs : j a = 5 + n a + second a
        · simp only [code, recordBit, if_neg h, if_neg hn, if_pos hs, decide_eq_true hs, Bool.and_true]
        · simp only [code, recordBit, if_neg h, if_neg hn, if_neg hs, decide_eq_false hs, Bool.and_false,
            Bool.false_eq_true, if_false]
  exact hEq ▸ hc

end QSampVerif.NativeProgramCode

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationHadamardFrame


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms Steane CSS
open scoped Matrix

private abbrev cvqcPrivate10_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate10_Half (v : ℕ) := 3 * 7 ^ v

private def cvqcPrivate10_boolToBinary : Bool →+* ZMod 2 where
  toFun b := if b then 1 else 0
  map_one' := rfl
  map_zero' := rfl
  map_mul' a b := by cases a <;> cases b <;> decide
  map_add' a b := by cases a <;> cases b <;> decide

private theorem cvqcPrivate10_dotBits_binary {n : ℕ} (x y : cvqcPrivate10_Word n) :
    cvqcPrivate10_boolToBinary (dotBits (bitsOfZMod x) (bitsOfZMod y)) = x ⬝ᵥ y := by
  unfold dotBits dotProduct
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hBinary : ∀ a b : ZMod 2,
      cvqcPrivate10_boolToBinary (decide (a = 1) && decide (b = 1)) = a * b := by decide
  exact hBinary _ _

/-- The binary Walsh matrix used by the CSS basis change is exactly the repository's
normalized (n)-fold Hadamard matrix. -/
theorem hadamardN_binary_entry {n : ℕ} (x y : cvqcPrivate10_Word n) :
    hadamardN n (bitsOfZMod y) (bitsOfZMod x) =
      plusTrapAmplitude n * PauliBinary.sign (y ⬝ᵥ x) := by
  rw [dotProduct_comm y x, ← cvqcPrivate10_dotBits_binary]
  cases h : dotBits (bitsOfZMod x) (bitsOfZMod y) <;>
    simp [hadamardN, h, cvqcPrivate10_boolToBinary, plusTrapAmplitude]

private theorem cvqcPrivate10_sum_character_subgroup {n : ℕ} (V : AddSubgroup (cvqcPrivate10_Word n)) (z : cvqcPrivate10_Word n) :
    (open Classical in ∑ x : cvqcPrivate10_Word n, if x ∈ V then PauliBinary.sign (z ⬝ᵥ x) else 0) =
      open Classical in if z ∈ cssPhaseStabilizers V then
        ((Finset.univ.filter fun x : cvqcPrivate10_Word n => x ∈ V).card : ℂ) else 0 := by
  classical
  let f : cvqcPrivate10_Word n → ℂ := fun x => if x ∈ V then PauliBinary.sign (z ⬝ᵥ x) else 0
  change (∑ x, f x) = _
  by_cases hz : z ∈ cssPhaseStabilizers V
  · rw [if_pos hz]
    change ∀ x ∈ V, z ⬝ᵥ x = 0 at hz
    have he (x : cvqcPrivate10_Word n) : f x = if x ∈ V then 1 else 0 := by
      by_cases hx : x ∈ V <;> simp [f, hx, hz]
    simp_rw [he]
    rw [← Finset.sum_filter]
    simp
  · rw [if_neg hz]
    change ¬∀ x ∈ V, z ⬝ᵥ x = 0 at hz
    push Not at hz
    obtain ⟨v, hv, hvz⟩ := hz
    have hNeg : PauliBinary.sign (z ⬝ᵥ v) = -1 := by simp [PauliBinary.sign, hvz]
    have hShift (x : cvqcPrivate10_Word n) : f (x + v) = -f x := by
      by_cases hx : x ∈ V
      · simp [f, hx, V.add_mem hx hv, dotProduct_add, PauliBinary.sign_add, hNeg]
      · have hxv : x + v ∉ V := fun h => hx ((V.add_mem_cancel_right hv).mp h)
        simp [f, hx, hxv]
    have hs : (∑ x : cvqcPrivate10_Word n, f (x + v)) = ∑ x : cvqcPrivate10_Word n, f x :=
      Fintype.sum_equiv (Equiv.addRight v) _ _ (fun _ => rfl)
    simp_rw [hShift, Finset.sum_neg_distrib] at hs
    linear_combination (-1 / 2 : ℂ) * hs

/-- Apply all physical Hadamards to amplitudes indexed by binary words. -/
noncomputable def binaryWalsh {n : ℕ} (ψ : cvqcPrivate10_Word n → ℂ) (y : cvqcPrivate10_Word n) : ℂ :=
  plusTrapAmplitude n * ∑ x, PauliBinary.sign (y ⬝ᵥ x) * ψ x

theorem binaryWalsh_apply {n : ℕ} (ψ : cvqcPrivate10_Word n → ℂ) (y : cvqcPrivate10_Word n) :
    (hadamardN n *ᵥ (ψ ∘ (PauliBinary.bitsEquiv n).symm)) (bitsOfZMod y) = binaryWalsh ψ y := by
  change (∑ b : Qubits n, hadamardN n (bitsOfZMod y) b * ψ ((PauliBinary.bitsEquiv n).symm b)) = _
  calc
    _ = ∑ x : cvqcPrivate10_Word n, hadamardN n (bitsOfZMod y) (bitsOfZMod x) * ψ x := by
      exact Fintype.sum_equiv (PauliBinary.bitsEquiv n).symm _ _ (fun b => by
        simp only [← PauliBinary.bitsEquiv_apply, Equiv.apply_symm_apply])
    _ = _ := by simp only [hadamardN_binary_entry, mul_assoc, binaryWalsh, Finset.mul_sum]

/-- Transform a uniform CSS support with a character and obtain the translated dual support. -/
theorem binaryWalsh_css_character {n : ℕ} (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ) (z y : cvqcPrivate10_Word n) :
    binaryWalsh (fun x => PauliBinary.sign (z ⬝ᵥ x) * cssAmplitudes V s x) y =
      open Classical in if y + z ∈ cssPhaseStabilizers V then
        plusTrapAmplitude n * (Finset.univ.filter fun x : cvqcPrivate10_Word n => x ∈ V).card * s else 0 := by
  classical
  unfold binaryWalsh
  have he (x : cvqcPrivate10_Word n) : PauliBinary.sign (y ⬝ᵥ x) *
      (PauliBinary.sign (z ⬝ᵥ x) * cssAmplitudes V s x) =
      (if x ∈ V then PauliBinary.sign ((y + z) ⬝ᵥ x) else 0) * s := by
    by_cases hx : x ∈ V <;> simp [cssAmplitudes, hx, add_dotProduct, PauliBinary.sign_add, mul_assoc]
  simp_rw [he]
  rw [← Finset.sum_mul, cvqcPrivate10_sum_character_subgroup]
  split <;> simp [mul_assoc]

private def cvqcPrivate10_trapBlockHom {n : ℕ} (j : Fin 3) : cvqcPrivate10_Word (3 * n) →+ cvqcPrivate10_Word n where
  toFun x := trapBlock x j
  map_zero' := rfl
  map_add' _ _ := rfl

private def cvqcPrivate10_hadamardHalfSupport (v : ℕ) : AddSubgroup (cvqcPrivate10_Word (cvqcPrivate10_Half v)) :=
  (binDual (checks v)).toAddSubgroup.comap (cvqcPrivate10_trapBlockHom 0) ⊓ (cvqcPrivate10_trapBlockHom 1).ker

private theorem cvqcPrivate10_mem_hadamardHalfSupport (v : ℕ) (x : cvqcPrivate10_Word (cvqcPrivate10_Half v)) :
    x ∈ cvqcPrivate10_hadamardHalfSupport v ↔ trapBlock x 0 ∈ binDual (checks v) ∧ trapBlock x 1 = 0 := Iff.rfl

private theorem cvqcPrivate10_dual_dual_checks (v : ℕ) (x : cvqcPrivate10_Word (7 ^ v)) :
    (∀ y ∈ binDual (checks v), x ⬝ᵥ y = 0) ↔ x ∈ checks v := by
  constructor
  · intro h
    apply (mem_checks_iff v x).mpr
    constructor
    · intro y hy
      rw [dotProduct_comm]
      exact h y (checks_le_binDual v hy)
    · simpa [dotProduct] using h (fun _ => 1) (allOnes_is_logical v).1
  · intro hx y hy
    exact hy x hx

private theorem cvqcPrivate10_hadamardHalfDual (v : ℕ) (x : cvqcPrivate10_Word (cvqcPrivate10_Half v)) :
    x ∈ cssPhaseStabilizers (cvqcPrivate10_hadamardHalfSupport v) ↔
      trapBlock x 0 ∈ checks v ∧ trapBlock x 2 = 0 := by
  change (∀ y ∈ cvqcPrivate10_hadamardHalfSupport v, x ⬝ᵥ y = 0) ↔ _
  constructor
  · intro h
    constructor
    · apply (cvqcPrivate10_dual_dual_checks v _).mp
      intro y hy
      let p := trapJoin (![y, 0, 0] : Fin 3 → cvqcPrivate10_Word (7 ^ v))
      have hp : p ∈ cvqcPrivate10_hadamardHalfSupport v := by simp [cvqcPrivate10_mem_hadamardHalfSupport, p, hy]
      have he := h p hp
      rw [trap_dotProduct] at he
      simpa [p] using he
    · funext j
      let p := trapJoin (![0, 0, Pi.single j 1] : Fin 3 → cvqcPrivate10_Word (7 ^ v))
      have hp : p ∈ cvqcPrivate10_hadamardHalfSupport v := by simp [cvqcPrivate10_mem_hadamardHalfSupport, p]
      have he := h p hp
      rw [trap_dotProduct] at he
      simpa [p, dotProduct_single] using he
  · rintro ⟨hxData, hxPlus⟩ y hy
    obtain ⟨hyData, hyZero⟩ := (cvqcPrivate10_mem_hadamardHalfSupport v y).mp hy
    rw [trap_dotProduct, hxPlus, hyZero, zero_dotProduct, dotProduct_zero, add_zero, add_zero]
    exact (cvqcPrivate10_dual_dual_checks v _).mpr hxData _ hyData

private theorem cvqcPrivate10_add_mask_mem_checks (v : ℕ) (x : cvqcPrivate10_Word (7 ^ v)) (t : ZMod 2) :
    x + (fun _ => t) ∈ checks v ↔ x ∈ binDual (checks v) ∧ (∑ j, x j) = t := by
  have hConst : (fun _ : Fin (7 ^ v) => t) ∈ binDual (checks v) := by
    obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t
    · rw [h]
      exact (binDual (checks v)).zero_mem
    · rw [h]
      exact (allOnes_is_logical v).1
  have hParity : (∑ j : Fin (7 ^ v), t) = t := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]
    rw [show ((7 : ℕ) : ZMod 2) = 1 by decide, one_pow, one_mul]
  have hDual : x + (fun _ => t) ∈ binDual (checks v) ↔ x ∈ binDual (checks v) :=
    (binDual (checks v)).toAddSubgroup.add_mem_cancel_right hConst
  rw [mem_checks_iff, hDual]
  simp only [Pi.add_apply, Finset.sum_add_distrib, hParity]
  have h : ∀ a b : ZMod 2, a + b = 0 ↔ a = b := by decide
  rw [h]

private def cvqcPrivate10_halfPhaseMask {n : ℕ} (c : ZMod 2) : cvqcPrivate10_Word (3 * n) :=
  trapJoin ![(fun _ => c), 0, 0]

private theorem cvqcPrivate10_halfPhaseMask_dot {n : ℕ} (c : ZMod 2) (x : cvqcPrivate10_Word (3 * n)) :
    cvqcPrivate10_halfPhaseMask c ⬝ᵥ x = c * ∑ j, trapBlock x 0 j := by
  simp only [trap_dotProduct, cvqcPrivate10_halfPhaseMask, trapBlock_trapJoin, Matrix.cons_val_zero]
  simp [dotProduct, Finset.mul_sum]

private theorem cvqcPrivate10_mem_halfRotatedPair_iff (v : ℕ) (x : cvqcPrivate10_Word (2 * cvqcPrivate10_Half v))
    (hLeft : pairBlock x 0 ∈ cvqcPrivate10_hadamardHalfSupport v) :
    pairBlock x 1 + cvqcPrivate10_halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j) ∈
        cssPhaseStabilizers (cvqcPrivate10_hadamardHalfSupport v) ↔ x ∈ trapPairSpace v true := by
  rw [cvqcPrivate10_hadamardHalfDual]
  have hL := (cvqcPrivate10_mem_hadamardHalfSupport v _).mp hLeft
  -- The added character acts only on the second data block.
  have hTrap : trapBlock (pairBlock x 1 + cvqcPrivate10_halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j)) 2 =
      trapBlock (pairBlock x 1) 2 := by
    change trapBlock (pairBlock x 1) 2 + trapBlock (cvqcPrivate10_halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j)) 2 = _
    simp [cvqcPrivate10_halfPhaseMask]
  have hData : trapBlock (pairBlock x 1 + cvqcPrivate10_halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j)) 0 =
      trapBlock (pairBlock x 1) 0 + (fun _ => ∑ j, trapBlock (pairBlock x 0) 0 j) := by
    change trapBlock (pairBlock x 1) 0 + trapBlock (cvqcPrivate10_halfPhaseMask (∑ j, trapBlock (pairBlock x 0) 0 j)) 0 = _
    simp [cvqcPrivate10_halfPhaseMask]
  rw [hTrap, hData, cvqcPrivate10_add_mask_mem_checks]
  change _ ↔ (trapBlock (pairBlock x 0) 0 ∈ binDual (checks v) ∧
      trapBlock (pairBlock x 1) 0 ∈ binDual (checks v) ∧
      (∑ j, trapBlock (pairBlock x 0) 0 j) = (∑ j, trapBlock (pairBlock x 1) 0 j)) ∧
      ((trapBlock (pairBlock x 0) 1, trapBlock (pairBlock x 1) 2) = (0, 0))
  simp only [Prod.mk.injEq, hL.1, hL.2, true_and]
  tauto

/-- Apply the tensor of physical Hadamards on the Hadamard pair's second half. -/
noncomputable def trapHadamardCommonFrame (v : ℕ) (x : cvqcPrivate10_Word (2 * cvqcPrivate10_Half v)) : ℂ :=
  binaryWalsh (fun y => trapHadamardAmplitudes v (pairJoin ![pairBlock x 0, y])) (pairBlock x 1)

private noncomputable def cvqcPrivate10_hadamardRawScale (v : ℕ) : ℂ :=
  (1 / 2 : ℂ) * (logicalNormalization v * plusTrapAmplitude (7 ^ v)) ^ 2

/-- The common amplitude in the rotated support, expressed using the exact Walsh scale. -/
noncomputable def trapHadamardCommonScale (v : ℕ) : ℂ :=
  open Classical in
  plusTrapAmplitude (cvqcPrivate10_Half v) * (Finset.univ.filter fun y : cvqcPrivate10_Word (cvqcPrivate10_Half v) => y ∈ cvqcPrivate10_hadamardHalfSupport v).card *
    cvqcPrivate10_hadamardRawScale v

theorem trapHadamardCommonScale_ne (v : ℕ) (hScale : logicalNormalization v * plusTrapAmplitude (7 ^ v) ≠ 0) :
    trapHadamardCommonScale v ≠ 0 := by
  classical
  have hCard : 0 < (Finset.univ.filter fun y : cvqcPrivate10_Word (cvqcPrivate10_Half v) => y ∈ cvqcPrivate10_hadamardHalfSupport v).card :=
    Finset.card_pos.mpr ⟨0, by simp⟩
  have hBase : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2))
  unfold trapHadamardCommonScale plusTrapAmplitude cvqcPrivate10_hadamardRawScale
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ hBase) (by exact_mod_cast hCard.ne'))
    (mul_ne_zero (by norm_num) (pow_ne_zero _ hScale))

/-- The physical Hadamard basis change gives a CSS uniform state in exactly the support
whose complementary decoded checks were verified for the rotated trap pair. -/
theorem trapHadamardCommonFrame_css (v : ℕ) :
    trapHadamardCommonFrame v =
      cssAmplitudes (trapPairSpace v true) (trapHadamardCommonScale v) := by
  classical
  funext x
  let l := pairBlock x 0
  let r := pairBlock x 1
  let z : cvqcPrivate10_Word (cvqcPrivate10_Half v) := cvqcPrivate10_halfPhaseMask (∑ j, trapBlock l 0 j)
  have hTerm (y : cvqcPrivate10_Word (cvqcPrivate10_Half v)) :
      trapHadamardAmplitudes v (pairJoin ![l, y]) =
        if l ∈ cvqcPrivate10_hadamardHalfSupport v then
          PauliBinary.sign (z ⬝ᵥ y) * cssAmplitudes (cvqcPrivate10_hadamardHalfSupport v) (cvqcPrivate10_hadamardRawScale v) y else 0 := by
    unfold trapHadamardAmplitudes
    simp only [pairBlock_pairJoin, Matrix.cons_val_zero]
    change (if l ∈ cvqcPrivate10_hadamardHalfSupport v ∧ y ∈ cvqcPrivate10_hadamardHalfSupport v then
      cvqcPrivate10_hadamardRawScale v * PauliBinary.sign ((∑ j, trapBlock l 0 j) * ∑ j, trapBlock y 0 j) else 0) = _
    dsimp only [z]
    rw [cvqcPrivate10_halfPhaseMask_dot]
    by_cases hL : l ∈ cvqcPrivate10_hadamardHalfSupport v <;> by_cases hY : y ∈ cvqcPrivate10_hadamardHalfSupport v <;>
      simp [hL, hY, cssAmplitudes, mul_comm]
  unfold trapHadamardCommonFrame cssAmplitudes
  change binaryWalsh (fun y => trapHadamardAmplitudes v (pairJoin ![l, y])) r = _
  simp_rw [hTerm]
  by_cases hL : l ∈ cvqcPrivate10_hadamardHalfSupport v
  · simp only [if_pos hL]
    rw [binaryWalsh_css_character]
    exact if_congr (cvqcPrivate10_mem_halfRotatedPair_iff v x hL) rfl rfl
  · have hNo : x ∉ trapPairSpace v true := by
      intro h
      change (trapBlock (pairBlock x 0) 0 ∈ binDual (checks v) ∧
        trapBlock (pairBlock x 1) 0 ∈ binDual (checks v) ∧ _) ∧
        ((trapBlock (pairBlock x 0) 1, trapBlock (pairBlock x 1) 2) = (0, 0)) at h
      exact hL ⟨h.1.1, congrArg Prod.fst h.2⟩
    simp [hL, hNo, binaryWalsh]

private theorem cvqcPrivate10_word_add_self {n : ℕ} (x : cvqcPrivate10_Word n) : x + x = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x j)

/-- In the rotated half, the bit and phase labels are interchanged. The displayed order of
the operations is Z after X on the transformed amplitude formula. -/
theorem binaryWalsh_xz {n : ℕ} (ψ : cvqcPrivate10_Word n → ℂ) (a z y : cvqcPrivate10_Word n) :
    binaryWalsh (fun x => PauliBinary.sign (z ⬝ᵥ (x + a)) * ψ (x + a)) y =
      PauliBinary.sign (y ⬝ᵥ a) * binaryWalsh ψ (y + z) := by
  unfold binaryWalsh
  have hSum :
      (∑ x : cvqcPrivate10_Word n, PauliBinary.sign (y ⬝ᵥ x) * (PauliBinary.sign (z ⬝ᵥ (x + a)) * ψ (x + a))) =
        ∑ x : cvqcPrivate10_Word n, PauliBinary.sign (y ⬝ᵥ a) * (PauliBinary.sign ((y + z) ⬝ᵥ x) * ψ x) := by
    apply Fintype.sum_equiv (Equiv.addRight a)
    intro x
    change _ = PauliBinary.sign (y ⬝ᵥ a) *
      (PauliBinary.sign ((y + z) ⬝ᵥ (x + a)) * ψ (x + a))
    have hXA : a + (x + a) = x := by
      calc
        _ = x + (a + a) := by abel
        _ = _ := by rw [cvqcPrivate10_word_add_self, add_zero]
    have hPhase : y ⬝ᵥ x + z ⬝ᵥ (x + a) = y ⬝ᵥ a + (y + z) ⬝ᵥ (x + a) := by
      rw [add_dotProduct, ← add_assoc, ← dotProduct_add, hXA]
    simp only [← mul_assoc, ← PauliBinary.sign_add, hPhase]
  rw [hSum, ← Finset.mul_sum]
  ring

private def cvqcPrivate10_reverseControlBasisEquiv (n : ℕ) : (Fin 4 → cvqcPrivate10_Word n) ≃ (Fin 4 → cvqcPrivate10_Word n) where
  toFun := transversalBackwardReverse
  invFun := propagateZLabels
  left_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackwardReverse, propagateZLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]
  right_inv x := by
    funext j k
    fin_cases j <;> simp [transversalBackwardReverse, propagateZLabels] <;> ring_nf
    all_goals simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero, zero_add]

private theorem cvqcPrivate10_transversal_bilinear_pairing {n : ℕ} (x y : Fin 4 → cvqcPrivate10_Word n) :
    (∑ j : Fin 4, transversalBackward x j ⬝ᵥ transversalBackwardReverse y j) =
      ∑ j : Fin 4, x j ⬝ᵥ y j := by
  simp [Fin.sum_univ_four, transversalBackward, transversalBackwardReverse, add_dotProduct, dotProduct_add]
  ring_nf
  simp only [show (2 : ZMod 2) = 0 by decide, mul_zero, add_zero]

/-- Apply Hadamard to all four copies of one logical half. -/
noncomputable def fourWalsh {n : ℕ} (ψ : (Fin 4 → cvqcPrivate10_Word n) → ℂ) (x : Fin 4 → cvqcPrivate10_Word n) : ℂ :=
  (plusTrapAmplitude n) ^ 4 * ∑ y, PauliBinary.sign (∑ j : Fin 4, x j ⬝ᵥ y j) * ψ y

/-- Rotating the four second halves by Hadamard turns the reverse-control distillation
circuit into the ordinary one, even with entangled data in the input. -/
theorem fourWalsh_reverseControl_covariance {n : ℕ} (ψ : (Fin 4 → cvqcPrivate10_Word n) → ℂ) (x : Fin 4 → cvqcPrivate10_Word n) :
    fourWalsh (ψ ∘ transversalBackwardReverse) x = fourWalsh ψ (transversalBackward x) := by
  unfold fourWalsh
  congr 1
  apply Fintype.sum_equiv (cvqcPrivate10_reverseControlBasisEquiv n)
  intro y
  change PauliBinary.sign (∑ j : Fin 4, x j ⬝ᵥ y j) * ψ (transversalBackwardReverse y) =
    PauliBinary.sign (∑ j : Fin 4, transversalBackward x j ⬝ᵥ transversalBackwardReverse y j) *
      ψ (transversalBackwardReverse y)
  rw [cvqcPrivate10_transversal_bilinear_pairing]

private theorem cvqcPrivate10_binaryWalsh_zero {n : ℕ} (y : cvqcPrivate10_Word n) :
    binaryWalsh (0 : cvqcPrivate10_Word n → ℂ) y = 0 := by
  simp [binaryWalsh]

private theorem cvqcPrivate10_binaryWalsh_cssWithPauli_unsupported {n : ℕ} (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ)
    (a z y : cvqcPrivate10_Word n) (hy : y + z ∉ cssPhaseStabilizers V) :
    binaryWalsh (cssWithPauli V s a z) y = 0 := by
  classical
  unfold cssWithPauli
  rw [binaryWalsh_xz]
  have he := binaryWalsh_css_character V s 0 (y + z)
  simp only [zero_dotProduct, PauliBinary.sign_zero, one_mul, add_zero, if_neg hy] at he
  rw [he, mul_zero]

/-- For every Pauli component, the CSS X projector is exactly the physical Hadamard
measurement check in the rotated outcome coordinates. -/
theorem binaryWalsh_cssCheckX_withPauli {n : ℕ} (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ)
    (a z y : cvqcPrivate10_Word n) :
    binaryWalsh (cssCheckX V (cssWithPauli V s a z)) y =
      open Classical in
      if y ∈ cssPhaseStabilizers V then binaryWalsh (cssWithPauli V s a z) y else 0 := by
  classical
  rw [cssCheckX_withPauli]
  by_cases hz : z ∈ cssPhaseStabilizers V <;> by_cases hy : y ∈ cssPhaseStabilizers V
  · rw [if_pos hz, if_pos hy]
  · have h : y + z ∉ cssPhaseStabilizers V := fun h => hy (((cssPhaseStabilizers V).add_mem_cancel_right hz).mp h)
    rw [if_pos hz, if_neg hy, cvqcPrivate10_binaryWalsh_cssWithPauli_unsupported V s a z y h]
  · have h : y + z ∉ cssPhaseStabilizers V := fun h => hz (((cssPhaseStabilizers V).add_mem_cancel_left hy).mp h)
    rw [if_neg hz, if_pos hy, cvqcPrivate10_binaryWalsh_zero, cvqcPrivate10_binaryWalsh_cssWithPauli_unsupported V s a z y h]
  · rw [if_neg hz, if_neg hy, cvqcPrivate10_binaryWalsh_zero]

theorem sum_character_all_words {n : ℕ} (z : cvqcPrivate10_Word n) :
    (∑ x : cvqcPrivate10_Word n, PauliBinary.sign (z ⬝ᵥ x)) =
      if z = 0 then (Fintype.card (cvqcPrivate10_Word n) : ℂ) else 0 := by
  classical
  have hOrth : z ∈ cssPhaseStabilizers (⊤ : AddSubgroup (cvqcPrivate10_Word n)) ↔ z = 0 := by
    change (∀ x ∈ (⊤ : AddSubgroup (cvqcPrivate10_Word n)), z ⬝ᵥ x = 0) ↔ z = 0
    constructor
    · intro h
      funext j
      simpa only [dotProduct_single, mul_one, Pi.zero_apply] using h (Pi.single j 1) (by simp)
    · rintro rfl x hx
      simp
  have he := cvqcPrivate10_sum_character_subgroup (⊤ : AddSubgroup (cvqcPrivate10_Word n)) z
  simpa [hOrth] using he

private theorem cvqcPrivate10_sum_cssWithPauli_Z {n : ℕ} (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ)
    (a y : cvqcPrivate10_Word n) :
    (∑ z : cvqcPrivate10_Word n, cssWithPauli V s a z y) =
      if y = a then (Fintype.card (cvqcPrivate10_Word n) : ℂ) * s else 0 := by
  classical
  simp only [cssWithPauli]
  rw [← Finset.sum_mul]
  have hSum : (∑ z : cvqcPrivate10_Word n, PauliBinary.sign (z ⬝ᵥ (y + a))) =
      if y + a = 0 then (Fintype.card (cvqcPrivate10_Word n) : ℂ) else 0 := by
    simp_rw [dotProduct_comm _ (y + a), sum_character_all_words]
  rw [hSum]
  by_cases h : y = a
  · subst y
    rw [cvqcPrivate10_word_add_self]
    simp [cssAmplitudes]
  · have h0 : y + a ≠ 0 := by
      intro hAdd
      apply h
      have he := congrArg (fun w : cvqcPrivate10_Word n => w + a) hAdd
      rw [add_assoc, cvqcPrivate10_word_add_self, add_zero, zero_add] at he
      exact he
    simp [h, h0]

/-- For a nonzero uniform amplitude, every arbitrary vector on one faulty copy is a
finite coherent sum of Pauli translates of the ideal input. -/
theorem cssWithPauli_span_all {n : ℕ} (V : AddSubgroup (cvqcPrivate10_Word n)) (s : ℂ) (hs : s ≠ 0)
    (ψ : cvqcPrivate10_Word n → ℂ) :
    ∃ c : cvqcPrivate10_Word n → ℂ, ∀ y, ψ y =
      ∑ a : cvqcPrivate10_Word n, ∑ z : cvqcPrivate10_Word n, c a * cssWithPauli V s a z y := by
  classical
  let size : ℂ := Fintype.card (cvqcPrivate10_Word n)
  have hSize : size ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨fun a => ψ a / (size * s), fun y => ?_⟩
  simp_rw [← Finset.mul_sum, cvqcPrivate10_sum_cssWithPauli_Z V s]
  rw [Finset.sum_eq_single y]
  · simp only [if_true]
    exact (div_mul_cancel₀ _ (mul_ne_zero hSize hs)).symm
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationOneBad


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms

private abbrev cvqcPrivate11_Word (n : ℕ) := Fin n → ZMod 2
private abbrev cvqcPrivate11_Copies (n : ℕ) := Fin 4 → cvqcPrivate11_Word n
private abbrev cvqcPrivate11_Measured (n : ℕ) := Fin 3 → cvqcPrivate11_Word n

/-- Insert an arbitrary faulty vector on a single input, retaining the honest vectors on the
other three copies. -/
noncomputable def oneFaultInput {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (badCopy : Fin 4) (bad : cvqcPrivate11_Word n → ℂ) (x : cvqcPrivate11_Copies n) : ℂ :=
  ∏ j : Fin 4, if j = badCopy then bad (x j) else cssAmplitudes V s (x j)

/-- Apply one binary Pauli per copy to a joint four-copy amplitude vector. -/
def pauliCopies {n : ℕ} (a z : cvqcPrivate11_Copies n) (ψ : cvqcPrivate11_Copies n → ℂ) (x : cvqcPrivate11_Copies n) : ℂ :=
  (∏ j : Fin 4, PauliBinary.sign (z j ⬝ᵥ (x j + a j))) * ψ (x + a)

/-- The accepted amplitude in the physical outcome basis. Copies 2 and 4 are read in Z,
and copy 3 in X. The first copy remains quantum. -/
noncomputable def acceptedPhysicalCSS {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (ψ : cvqcPrivate11_Copies n → ℂ)
    (u : cvqcPrivate11_Word n) (v : cvqcPrivate11_Measured n) : ℂ :=
  open Classical in
  if v 0 ∈ V ∧ v 1 ∈ cssPhaseStabilizers V ∧ v 2 ∈ V then
    binaryWalsh (fun y => ψ (Fin.cons u (Function.update v 1 y))) (v 1)
  else 0

private theorem cvqcPrivate11_word_add_self {n : ℕ} (x : cvqcPrivate11_Word n) : x + x = 0 := by
  funext j
  exact (by decide : ∀ a : ZMod 2, a + a = 0) (x j)

private theorem cvqcPrivate11_pauli_css_compose {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (a z b w x : cvqcPrivate11_Word n) :
    PauliBinary.sign (w ⬝ᵥ (x + b)) * cssWithPauli V s a z (x + b) =
      PauliBinary.sign (w ⬝ᵥ a) * cssWithPauli V s (a + b) (z + w) x := by
  unfold cssWithPauli
  have he : x + b + a = x + (a + b) := by abel
  have hCancel : a + (x + b + a) = x + b := by
    calc
      _ = x + b + (a + a) := by abel
      _ = _ := by rw [cvqcPrivate11_word_add_self, add_zero]
  have hPhase : w ⬝ᵥ (x + b) + z ⬝ᵥ (x + b + a) =
      w ⬝ᵥ a + (z + w) ⬝ᵥ (x + (a + b)) := by
    have hw : w ⬝ᵥ (x + b) = w ⬝ᵥ a + w ⬝ᵥ (x + b + a) := by
      rw [← dotProduct_add, hCancel]
    rw [← he, add_dotProduct, hw]
    abel
  rw [← he]
  simp only [← mul_assoc, ← PauliBinary.sign_add]
  rw [hPhase, he]

private theorem cvqcPrivate11_pauliCopies_fourCSS {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (a z b w : cvqcPrivate11_Copies n) :
    pauliCopies b w (fourCSSWithPauli V s a z) =
      fun x => (∏ j : Fin 4, PauliBinary.sign (w j ⬝ᵥ (a j))) *
        fourCSSWithPauli V s (a + b) (z + w) x := by
  funext x
  simp only [pauliCopies, fourCSSWithPauli, ← Finset.prod_mul_distrib, Pi.add_apply]
  exact Finset.prod_congr rfl (fun j _ => cvqcPrivate11_pauli_css_compose V s _ _ _ _ _)

private theorem cvqcPrivate11_oneFaultInput_withPauli {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (i : Fin 4) (a z : cvqcPrivate11_Word n) :
    oneFaultInput V s i (cssWithPauli V s a z) =
      fourCSSWithPauli V s (oneCopy i a) (oneCopy i z) := by
  funext x
  unfold oneFaultInput fourCSSWithPauli
  apply Finset.prod_congr rfl
  intro j _
  by_cases hj : j = i <;>
    simp [oneCopy, hj, cssWithPauli]

private theorem cvqcPrivate11_binaryWalsh_mul_const {n : ℕ} (c : ℂ) (f : cvqcPrivate11_Word n → ℂ) (y : cvqcPrivate11_Word n) :
    binaryWalsh (fun x => c * f x) y = c * binaryWalsh f y := by
  unfold binaryWalsh
  calc
    _ = plusTrapAmplitude n * ∑ x : cvqcPrivate11_Word n, c * (PauliBinary.sign (y ⬝ᵥ x) * f x) := by
      congr 1
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by rw [← Finset.mul_sum]; ring

theorem acceptedPhysicalCSS_mul_const {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (c : ℂ) (ψ : cvqcPrivate11_Copies n → ℂ)
    (u : cvqcPrivate11_Word n) (v : cvqcPrivate11_Measured n) :
    acceptedPhysicalCSS V (fun y => c * ψ y) u v = c * acceptedPhysicalCSS V ψ u v := by
  unfold acceptedPhysicalCSS
  split <;> simp [cvqcPrivate11_binaryWalsh_mul_const]

private theorem cvqcPrivate11_acceptedPhysicalCSS_fourCSS {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (a z : cvqcPrivate11_Copies n) (u : cvqcPrivate11_Word n) (v : cvqcPrivate11_Measured n) :
    acceptedPhysicalCSS V (fourCSSWithPauli V s a z) u v =
      cssWithPauli V s (a 0) (z 0) u *
      cssCheckZ V (cssWithPauli V s (a 1) (z 1)) (v 0) *
      binaryWalsh (cssCheckX V (cssWithPauli V s (a 2) (z 2))) (v 1) *
      cssCheckZ V (cssWithPauli V s (a 3) (z 3)) (v 2) := by
  classical
  let c := cssWithPauli V s (a 0) (z 0) u * cssWithPauli V s (a 1) (z 1) (v 0) *
    cssWithPauli V s (a 3) (z 3) (v 2)
  have hFactor : (fun y => fourCSSWithPauli V s a z (Fin.cons u (Function.update v 1 y))) =
      fun y => c * cssWithPauli V s (a 2) (z 2) y := by
    funext y
    unfold fourCSSWithPauli
    rw [Fin.prod_univ_four]
    change cssWithPauli V s (a 0) (z 0) u *
      cssWithPauli V s (a 1) (z 1) (Function.update v 1 y 0) *
      cssWithPauli V s (a 2) (z 2) (Function.update v 1 y 1) *
      cssWithPauli V s (a 3) (z 3) (Function.update v 1 y 2) = _
    simp only [Function.update_self, Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), c]
    ring
  rw [acceptedPhysicalCSS, hFactor, cvqcPrivate11_binaryWalsh_mul_const, binaryWalsh_cssCheckX_withPauli]
  unfold cssCheckZ
  dsimp only [c]
  by_cases h₁ : v 0 ∈ V <;> by_cases h₂ : v 1 ∈ cssPhaseStabilizers V <;>
    by_cases h₃ : v 2 ∈ V
  all_goals simp [h₁, h₂, h₃]
  all_goals ring

private theorem cvqcPrivate11_cssOneBadComponent_measured {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (i : Fin 4) (a z : cvqcPrivate11_Word n) (qx qz : cvqcPrivate11_Copies n) (u : cvqcPrivate11_Word n) (v : cvqcPrivate11_Measured n) :
    let ax := propagateXLabels (oneCopy i a) + qx
    let az := propagateZLabels (oneCopy i z) + qz
    qx 0 = 0 → qz 0 = 0 →
    acceptedPhysicalCSS V (fourCSSWithPauli V s ax az) u v =
      binaryWalsh (fun y => cssOneBadComponent V s i a z qx qz u (Function.update v 1 y)) (v 1) := by
  dsimp only
  intro hqx hqz
  let ax := propagateXLabels (oneCopy i a)
  let az := propagateZLabels (oneCopy i z)
  rw [cvqcPrivate11_acceptedPhysicalCSS_fourCSS]
  simp only [Pi.add_apply, hqx, hqz, add_zero]
  let c := cssWithPauli V s (ax 0) (az 0) u *
    cssCheckZ V (cssWithPauli V s (ax 1 + qx 1) (az 1 + qz 1)) (v 0) *
    cssCheckZ V (cssWithPauli V s (ax 3 + qx 3) (az 3 + qz 3)) (v 2)
  have hFactor : (fun y => cssOneBadComponent V s i a z qx qz u (Function.update v 1 y)) =
      fun y => c * cssCheckX V (cssWithPauli V s (ax 2 + qx 2) (az 2 + qz 2)) y := by
    funext y
    simp only [cssOneBadComponent, Function.update_self,
      Function.update_of_ne (by decide : (0 : Fin 3) ≠ 1),
      Function.update_of_ne (by decide : (2 : Fin 3) ≠ 1), c, ax, az]
    ring
  rw [hFactor, cvqcPrivate11_binaryWalsh_mul_const]
  dsimp only [c, ax, az]
  ring

/-- The physical one-bad branch factors through the paper's output Pauli for a single Pauli
component, with the actual three CNOTs and the three checked measurement bases. -/
theorem physicalCSS_oneBad_pauli {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (i : Fin 4) (a z : cvqcPrivate11_Word n) (qx qz : cvqcPrivate11_Copies n) (hx : qx 0 = 0) (hz : qz 0 = 0) :
    let r := replacementLabels i qx qz
    ∃ measured : cvqcPrivate11_Measured n → ℂ, ∀ u v,
      acceptedPhysicalCSS V (pauliCopies qx qz
        (oneFaultInput V s i (cssWithPauli V s a z) ∘ transversalBackward)) u v =
          cssWithPauli V s r.1 r.2 u * measured v := by
  dsimp only
  let ax := propagateXLabels (oneCopy i a)
  let az := propagateZLabels (oneCopy i z)
  let c := ∏ j : Fin 4, PauliBinary.sign (qz j ⬝ᵥ ax j)
  have hPropagated : (oneFaultInput V s i (cssWithPauli V s a z) ∘ transversalBackward) =
      fourCSSWithPauli V s ax az := by
    rw [cvqcPrivate11_oneFaultInput_withPauli]
    funext x
    exact fourCSSWithPauli_transversalBackward V s _ _ x
  obtain ⟨m, hm⟩ := cssOneBad_accepted_survivor V s i a z qx qz
  refine ⟨fun v => c * binaryWalsh (fun y => m (Function.update v 1 y)) (v 1), ?_⟩
  intro u v
  rw [hPropagated, cvqcPrivate11_pauliCopies_fourCSS, acceptedPhysicalCSS_mul_const]
  rw [cvqcPrivate11_cssOneBadComponent_measured V s i a z qx qz u v hx hz]
  simp_rw [hm, cvqcPrivate11_binaryWalsh_mul_const]
  ring

private theorem cvqcPrivate11_oneFaultInput_factor {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (i : Fin 4) (bad : cvqcPrivate11_Word n → ℂ) (x : cvqcPrivate11_Copies n) :
    oneFaultInput V s i bad x = bad (x i) * ∏ j ∈ Finset.univ.erase i, cssAmplitudes V s (x j) := by
  unfold oneFaultInput
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  simp only [if_true]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  exact if_neg (Finset.mem_erase.mp hj).1

private theorem cvqcPrivate11_oneFaultInput_linear {n : ℕ} {α : Type*} [Fintype α] (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ)
    (i : Fin 4) (coeff : α → ℂ) (f : α → cvqcPrivate11_Word n → ℂ) (x : cvqcPrivate11_Copies n) :
    oneFaultInput V s i (fun y => ∑ j, coeff j * f j y) x =
      ∑ j, coeff j * oneFaultInput V s i (f j) x := by
  simp only [cvqcPrivate11_oneFaultInput_factor, Finset.sum_mul, mul_assoc]

private theorem cvqcPrivate11_binaryWalsh_linear {n : ℕ} {α : Type*} [Fintype α]
    (coeff : α → ℂ) (f : α → cvqcPrivate11_Word n → ℂ) (y : cvqcPrivate11_Word n) :
    binaryWalsh (fun x => ∑ j, coeff j * f j x) y = ∑ j, coeff j * binaryWalsh (f j) y := by
  unfold binaryWalsh
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem cvqcPrivate11_acceptedPhysicalCSS_linear {n : ℕ} {α : Type*} [Fintype α] (V : AddSubgroup (cvqcPrivate11_Word n))
    (coeff : α → ℂ) (f : α → cvqcPrivate11_Copies n → ℂ) (u : cvqcPrivate11_Word n) (v : cvqcPrivate11_Measured n) :
    acceptedPhysicalCSS V (fun x => ∑ j, coeff j * f j x) u v =
      ∑ j, coeff j * acceptedPhysicalCSS V (f j) u v := by
  classical
  unfold acceptedPhysicalCSS
  by_cases h : v 0 ∈ V ∧ v 1 ∈ cssPhaseStabilizers V ∧ v 2 ∈ V
  · simp only [if_pos h]
    exact cvqcPrivate11_binaryWalsh_linear coeff _ _
  · simp [h]

/-- The checked physical acceptance branch has a fixed survivor for an arbitrary coherent
fault on one copy. The measured residue may vanish, and it keeps all interference terms. -/
theorem physicalCSS_oneBad {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ) (hs : s ≠ 0)
    (i : Fin 4) (bad : cvqcPrivate11_Word n → ℂ) (qx qz : cvqcPrivate11_Copies n) (hx : qx 0 = 0) (hz : qz 0 = 0) :
    let r := replacementLabels i qx qz
    ∃ measured : cvqcPrivate11_Measured n → ℂ, ∀ u v,
      acceptedPhysicalCSS V (pauliCopies qx qz (oneFaultInput V s i bad ∘ transversalBackward)) u v =
        cssWithPauli V s r.1 r.2 u * measured v := by
  dsimp only
  obtain ⟨c, hc⟩ := cssWithPauli_span_all V s hs bad
  let f : (cvqcPrivate11_Word n × cvqcPrivate11_Word n) → cvqcPrivate11_Word n → ℂ := fun p => cssWithPauli V s p.1 p.2
  let coeff : cvqcPrivate11_Word n × cvqcPrivate11_Word n → ℂ := fun p => c p.1
  have hBad : bad = fun y => ∑ j, coeff j * f j y := by
    funext y
    rw [Fintype.sum_prod_type]
    exact hc y
  let ψ : (cvqcPrivate11_Word n × cvqcPrivate11_Word n) → cvqcPrivate11_Copies n → ℂ :=
    fun j => pauliCopies qx qz (oneFaultInput V s i (f j) ∘ transversalBackward)
  have hExp : pauliCopies qx qz (oneFaultInput V s i bad ∘ transversalBackward) =
      fun x => ∑ j, coeff j * ψ j x := by
    funext x
    simp only [hBad, ψ, pauliCopies, Function.comp_apply, cvqcPrivate11_oneFaultInput_linear, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    ring
  choose measured hM using fun j : cvqcPrivate11_Word n × cvqcPrivate11_Word n =>
    physicalCSS_oneBad_pauli V s i j.1 j.2 qx qz hx hz
  refine ⟨fun v => ∑ j, coeff j * measured j v, ?_⟩
  intro u v
  rw [hExp, cvqcPrivate11_acceptedPhysicalCSS_linear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  change coeff j * acceptedPhysicalCSS V (pauliCopies qx qz
    (oneFaultInput V s i (cssWithPauli V s j.1 j.2) ∘ transversalBackward)) u v = _
  rw [hM j u v]
  ring

/-- Summing over the measured outcomes gives a nonnegative multiple of the same
rank-one survivor. Its scalar includes interference among plaintext fault components. -/
theorem physicalCSS_oneBad_density {n : ℕ} (V : AddSubgroup (cvqcPrivate11_Word n)) (s : ℂ) (hs : s ≠ 0)
    (i : Fin 4) (bad : cvqcPrivate11_Word n → ℂ) (qx qz : cvqcPrivate11_Copies n) (hx : qx 0 = 0) (hz : qz 0 = 0) :
    let r := replacementLabels i qx qz
    let kept := cssWithPauli V s r.1 r.2
    let branch := acceptedPhysicalCSS V (pauliCopies qx qz (oneFaultInput V s i bad ∘ transversalBackward))
    ∃ w : ℝ, 0 ≤ w ∧ ∀ u u',
      (∑ v : cvqcPrivate11_Measured n, branch u v * star (branch u' v)) = (kept u * star (kept u')) * (w : ℂ) := by
  dsimp only
  obtain ⟨m, hm⟩ := physicalCSS_oneBad V s hs i bad qx qz hx hz
  refine ⟨∑ v : cvqcPrivate11_Measured n, ‖m v‖ ^ 2, by positivity, ?_⟩
  intro u u'
  rw [Complex.ofReal_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [hm u v, hm u' v, star_mul]
  have hSquare : m v * star (m v) = (‖m v‖ ^ 2 : ℝ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [← hSquare]
  ring

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationRetainedReport


set_option autoImplicit false

namespace QSampVerif.Distillation

open QAlgorithms
open scoped Matrix

private abbrev cvqcPrivate12_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate12_Masks (m : ℕ) := cvqcPrivate12_Word m × cvqcPrivate12_Word m

private theorem cvqcPrivate12_word_add_self {m : ℕ} (x : cvqcPrivate12_Word m) : x + x = 0 := by
  funext j
  exact (by decide : ∀ c : ZMod 2, c + c = 0) (x j)

private theorem cvqcPrivate12_add_eq_zero_iff {m : ℕ} (x y : cvqcPrivate12_Word m) : x + y = 0 ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (fun z : cvqcPrivate12_Word m => z + y) h
    rwa [add_assoc, cvqcPrivate12_word_add_self, add_zero, zero_add] at h'
  · rintro rfl
    exact cvqcPrivate12_word_add_self _

private theorem cvqcPrivate12_star_sign (t : ZMod 2) : star (PauliBinary.sign t) = PauliBinary.sign t := by
  obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t
  all_goals simp [h]

private theorem cvqcPrivate12_sign_mul_self (t : ZMod 2) : PauliBinary.sign t * PauliBinary.sign t = 1 := by
  obtain h | h := (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) t
  all_goals simp [h]

/-- Commutation character of a measured-register Pauli against the consumed pad. -/
def padCharacter {m : ℕ} (q pad : cvqcPrivate12_Masks m) : ℂ :=
  PauliBinary.sign (q.2 ⬝ᵥ pad.1 + q.1 ⬝ᵥ pad.2)

private theorem cvqcPrivate12_padCharacter_orthogonal {m : ℕ} (q r : cvqcPrivate12_Masks m) :
    (∑ p : cvqcPrivate12_Masks m, padCharacter q p * star (padCharacter r p)) =
      if q = r then (Fintype.card (cvqcPrivate12_Masks m) : ℂ) else 0 := by
  classical
  have hEntry (p : cvqcPrivate12_Masks m) : padCharacter q p * star (padCharacter r p) =
      PauliBinary.sign ((q.2 + r.2) ⬝ᵥ p.1) * PauliBinary.sign ((q.1 + r.1) ⬝ᵥ p.2) := by
    unfold padCharacter
    rw [cvqcPrivate12_star_sign, ← PauliBinary.sign_add, ← PauliBinary.sign_add, add_dotProduct, add_dotProduct]
    congr 1
    abel
  simp_rw [hEntry]
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, ← Finset.sum_mul, sum_character_all_words, cvqcPrivate12_add_eq_zero_iff,
    Fintype.card_prod, Nat.cast_mul, Prod.ext_iff]
  by_cases h₁ : q.1 = r.1 <;> by_cases h₂ : q.2 = r.2 <;> simp [h₁, h₂]

/-- Expand a measured-register map in binary Paulis, leaving the surviving system and
the prover's retained records in the coefficient matrices. -/
def measuredPauliExpansion {m : ℕ} {A B : Type*} (R : cvqcPrivate12_Masks m → Matrix B A ℂ) :
    Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ :=
  Matrix.of fun y x => ∑ q : cvqcPrivate12_Masks m,
    if x.1 = y.1 + q.1 then PauliBinary.sign (q.2 ⬝ᵥ x.1) * R q y.2 x.2 else 0

/-- Extract the raw report consistent with a fixed decoded outcome and the consumed pad.
All output indices of `M`, including the prover's retained report, are kept. -/
def retainedPaddedBranch {m : ℕ} {A B : Type*} (M : Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ)
    (y : cvqcPrivate12_Word m) (pad : cvqcPrivate12_Masks m) : Matrix B (cvqcPrivate12_Word m × A) ℂ :=
  Matrix.of fun r x => M (y + pad.1, r) (x.1 + pad.1, x.2) * PauliBinary.sign (pad.2 ⬝ᵥ x.1)

/-- A single fixed Pauli branch, read at the decoded outcome. Its coefficient still
outputs the original prover report register. -/
def retainedDecodedPauliBranch {m : ℕ} {A B : Type*} (R : cvqcPrivate12_Masks m → Matrix B A ℂ)
    (y : cvqcPrivate12_Word m) (q : cvqcPrivate12_Masks m) : Matrix B (cvqcPrivate12_Word m × A) ℂ :=
  Matrix.of fun r x =>
    if x.1 = y + q.1 then PauliBinary.sign (q.2 ⬝ᵥ x.1) * R q r x.2 else 0

private theorem cvqcPrivate12_retainedPaddedBranch_character {m : ℕ} {A B : Type*}
    (R : cvqcPrivate12_Masks m → Matrix B A ℂ) (y : cvqcPrivate12_Word m) (p : cvqcPrivate12_Masks m) :
    retainedPaddedBranch (measuredPauliExpansion R) y p =
      PauliBinary.sign (p.2 ⬝ᵥ y) • ∑ q : cvqcPrivate12_Masks m,
        padCharacter q p • retainedDecodedPauliBranch R y q := by
  classical
  ext r x
  simp only [retainedPaddedBranch, measuredPauliExpansion, retainedDecodedPauliBranch, padCharacter,
    Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q _
  have he : x.1 + p.1 = y + p.1 + q.1 ↔ x.1 = y + q.1 := by
    rw [add_right_comm y, add_right_cancel_iff]
  by_cases h : x.1 = y + q.1
  · rw [if_pos h, if_pos (he.mpr h)]
    have hPhase : q.2 ⬝ᵥ (x.1 + p.1) + p.2 ⬝ᵥ x.1 =
        p.2 ⬝ᵥ y + (q.2 ⬝ᵥ p.1 + q.1 ⬝ᵥ p.2) + q.2 ⬝ᵥ x.1 := by
      rw [dotProduct_add, h, dotProduct_add p.2, dotProduct_comm q.1 p.2]
      abel
    simp only [PauliBinary.sign_add] at hPhase ⊢
    calc
      _ = PauliBinary.sign (q.2 ⬝ᵥ (x.1 + p.1) + p.2 ⬝ᵥ x.1) * R q r x.2 := by
        rw [PauliBinary.sign_add]; ring
      _ = _ := by rw [hPhase]; simp only [PauliBinary.sign_add]; ring
  · simp [h, he]

private theorem cvqcPrivate12_conjugate_sum_char {m : ℕ} {A B C : Type*} [Fintype A]
    (F : cvqcPrivate12_Masks m → Matrix B A ℂ) (G : cvqcPrivate12_Masks m → Matrix C A ℂ) (τ : Matrix A A ℂ) (pad : cvqcPrivate12_Masks m) :
    (∑ q, padCharacter q pad • F q) * τ * (∑ q, padCharacter q pad • G q)ᴴ =
      ∑ q, ∑ r, (padCharacter q pad * star (padCharacter r pad)) • (F q * τ * (G r)ᴴ) := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.sum_mul, Matrix.mul_sum,
    Matrix.smul_mul, Matrix.mul_smul, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp only [mul_comm]

set_option maxHeartbeats 800000 in
/-- Fixed decoded-outcome partial twirl for a paired term. Both sets of retained output
indices stay intact, even when the two attacks have different output spaces. -/
theorem retainedReport_partial_twirl_cross {m : ℕ} {A B C : Type*} [Fintype A]
    (R : cvqcPrivate12_Masks m → Matrix B A ℂ) (S : cvqcPrivate12_Masks m → Matrix C A ℂ)
    (τ : Matrix (cvqcPrivate12_Word m × A) (cvqcPrivate12_Word m × A) ℂ) (y : cvqcPrivate12_Word m) :
    (Fintype.card (cvqcPrivate12_Masks m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate12_Masks m, retainedPaddedBranch (measuredPauliExpansion R) y p * τ *
        (retainedPaddedBranch (measuredPauliExpansion S) y p)ᴴ) =
      ∑ q : cvqcPrivate12_Masks m, retainedDecodedPauliBranch R y q * τ * (retainedDecodedPauliBranch S y q)ᴴ := by
  classical
  let F := retainedDecodedPauliBranch R y
  let G := retainedDecodedPauliBranch S y
  let d : ℂ := Fintype.card (cvqcPrivate12_Masks m)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hPhase (p : cvqcPrivate12_Masks m) :
      let left : Matrix B (cvqcPrivate12_Word m × A) ℂ := ∑ q, padCharacter q p • F q
      let right : Matrix C (cvqcPrivate12_Word m × A) ℂ := ∑ q, padCharacter q p • G q
      (PauliBinary.sign (p.2 ⬝ᵥ y) • left) * τ * (PauliBinary.sign (p.2 ⬝ᵥ y) • right)ᴴ = left * τ * rightᴴ := by
    dsimp only
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      cvqcPrivate12_star_sign, cvqcPrivate12_sign_mul_self, one_smul]
  simp_rw [cvqcPrivate12_retainedPaddedBranch_character]
  change d⁻¹ • (∑ p, (PauliBinary.sign (p.2 ⬝ᵥ y) • (∑ q, padCharacter q p • F q)) * τ *
    (PauliBinary.sign (p.2 ⬝ᵥ y) • (∑ q, padCharacter q p • G q))ᴴ) = _
  simp_rw [hPhase, cvqcPrivate12_conjugate_sum_char]
  calc
    _ = d⁻¹ • ∑ q : cvqcPrivate12_Masks m, ∑ r : cvqcPrivate12_Masks m, ∑ p : cvqcPrivate12_Masks m,
        (padCharacter q p * star (padCharacter r p)) • (F q * τ * (G r)ᴴ) := by
      apply congrArg (fun W : Matrix B C ℂ => d⁻¹ • W)
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro q _
      rw [Finset.sum_comm]
    _ = _ := by
      simp_rw [← Finset.sum_smul, cvqcPrivate12_padCharacter_orthogonal]
      simp only [ite_smul, zero_smul, Fintype.sum_ite_eq, ← Finset.smul_sum, smul_smul,
        show (Fintype.card (cvqcPrivate12_Masks m) : ℂ) = d from rfl, inv_mul_cancel₀ hd, one_smul, F, G]

/-- Fixed decoded-outcome partial twirl on a single attack. -/
theorem retainedReport_partial_twirl {m : ℕ} {A B : Type*} [Fintype A]
    (R : cvqcPrivate12_Masks m → Matrix B A ℂ) (τ : Matrix (cvqcPrivate12_Word m × A) (cvqcPrivate12_Word m × A) ℂ) (y : cvqcPrivate12_Word m) :
    (Fintype.card (cvqcPrivate12_Masks m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate12_Masks m, retainedPaddedBranch (measuredPauliExpansion R) y p * τ *
        (retainedPaddedBranch (measuredPauliExpansion R) y p)ᴴ) =
      ∑ q : cvqcPrivate12_Masks m, retainedDecodedPauliBranch R y q * τ * (retainedDecodedPauliBranch R y q)ᴴ :=
  retainedReport_partial_twirl_cross R R τ y

private theorem cvqcPrivate12_unscaledWalsh_inversion {m : ℕ} (f : cvqcPrivate12_Word m → ℂ) (x : cvqcPrivate12_Word m) :
    (∑ z : cvqcPrivate12_Word m, PauliBinary.sign (z ⬝ᵥ x) * ((Fintype.card (cvqcPrivate12_Word m) : ℂ)⁻¹ *
        ∑ y : cvqcPrivate12_Word m, PauliBinary.sign (z ⬝ᵥ y) * f y)) = f x := by
  classical
  let d : ℂ := Fintype.card (cvqcPrivate12_Word m)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ = ∑ z : cvqcPrivate12_Word m, ∑ y : cvqcPrivate12_Word m, d⁻¹ * (PauliBinary.sign ((x + y) ⬝ᵥ z) * f y) := by
      apply Finset.sum_congr rfl
      intro z _
      rw [Finset.mul_sum, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [dotProduct_comm (x + y) z, dotProduct_add, PauliBinary.sign_add]
      ring
    _ = d⁻¹ * ∑ y : cvqcPrivate12_Word m, (∑ z : cvqcPrivate12_Word m, PauliBinary.sign ((x + y) ⬝ᵥ z)) * f y := by
      rw [Finset.sum_comm, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro y _
      rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ = _ := by
      simp only [sum_character_all_words, cvqcPrivate12_add_eq_zero_iff, ite_mul, zero_mul, Fintype.sum_ite_eq]
      change d⁻¹ * (d * f x) = f x
      rw [← mul_assoc, inv_mul_cancel₀ hd, one_mul]

/-- The actual coefficient of an arbitrary rectangular measured-register map. -/
noncomputable def measuredPauliCoeff {m : ℕ} {A B : Type*}
    (M : Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ) (q : cvqcPrivate12_Masks m) : Matrix B A ℂ :=
  Matrix.of fun r s => (Fintype.card (cvqcPrivate12_Word m) : ℂ)⁻¹ *
    ∑ x : cvqcPrivate12_Word m, PauliBinary.sign (q.2 ⬝ᵥ x) * M (x + q.1, r) (x, s)

theorem measuredPauliExpansion_coeff {m : ℕ} {A B : Type*}
    (M : Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ) :
    measuredPauliExpansion (measuredPauliCoeff M) = M := by
  classical
  ext ⟨y,r⟩ ⟨x,s⟩
  simp only [measuredPauliExpansion, Matrix.of_apply, Fintype.sum_prod_type, measuredPauliCoeff]
  rw [Finset.sum_eq_single (x + y)]
  · have hYX : y + (x + y) = x := by
      calc
        _ = x + (y + y) := by abel
        _ = _ := by rw [cvqcPrivate12_word_add_self, add_zero]
    simp only [hYX]
    exact (cvqcPrivate12_unscaledWalsh_inversion (fun t => M (t + (x + y), r) (t, s)) x).trans (by
      rw [← add_assoc, cvqcPrivate12_word_add_self, zero_add])
  · intro u _ hu
    have he : x ≠ y + u := by
      intro h
      apply hu
      rw [h, add_right_comm, cvqcPrivate12_word_add_self, zero_add]
    simp [he]
  · simp

/-- The retained-report identity holds for any joint measured-register attack, without a
separability assumption on either the map or the premeasurement operator. -/
theorem retainedReport_partial_twirl_actual {m : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ) (τ : Matrix (cvqcPrivate12_Word m × A) (cvqcPrivate12_Word m × A) ℂ)
    (y : cvqcPrivate12_Word m) :
    (Fintype.card (cvqcPrivate12_Masks m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate12_Masks m, retainedPaddedBranch M y p * τ * (retainedPaddedBranch M y p)ᴴ) =
      ∑ q : cvqcPrivate12_Masks m, retainedDecodedPauliBranch (measuredPauliCoeff M) y q * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff M) y q)ᴴ := by
  have h := retainedReport_partial_twirl (measuredPauliCoeff M) τ y
  rwa [measuredPauliExpansion_coeff] at h

/-- Coherent histories can carry different measured-register maps on the two sides.
The same measured pad removes the off-diagonal Pauli terms. -/
theorem retainedReport_partial_twirl_cross_actual {m : ℕ} {A B C : Type*} [Fintype A]
    (M : Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ) (N : Matrix (cvqcPrivate12_Word m × C) (cvqcPrivate12_Word m × A) ℂ)
    (τ : Matrix (cvqcPrivate12_Word m × A) (cvqcPrivate12_Word m × A) ℂ) (y : cvqcPrivate12_Word m) :
    (Fintype.card (cvqcPrivate12_Masks m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate12_Masks m, retainedPaddedBranch M y p * τ * (retainedPaddedBranch N y p)ᴴ) =
      ∑ q : cvqcPrivate12_Masks m, retainedDecodedPauliBranch (measuredPauliCoeff M) y q * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff N) y q)ᴴ := by
  have h := retainedReport_partial_twirl_cross (measuredPauliCoeff M) (measuredPauliCoeff N) τ y
  rwa [measuredPauliExpansion_coeff, measuredPauliExpansion_coeff] at h

open scoped Kronecker ComplexConjugate in
/-- The measured-register identity of Section 13 with arbitrary decoded-outcome
feedback. Both cross-term sides have the same public report and decoded outcome. -/
theorem retainedReport_cross_feedback {m : ℕ} {A B C : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ) (N : Matrix (cvqcPrivate12_Word m × C) (cvqcPrivate12_Word m × A) ℂ)
    (τ : Matrix (cvqcPrivate12_Word m × A) (cvqcPrivate12_Word m × A) ℂ) (F : cvqcPrivate12_Word m → Matrix A A ℂ) (phase : cvqcPrivate12_Word m → ℂ)
    (hPhase : ∀ y, ‖phase y‖ = 1) (accepted : Finset (cvqcPrivate12_Word m)) :
    let lifted (y : cvqcPrivate12_Word m) := (1 : Matrix (cvqcPrivate12_Word m) (cvqcPrivate12_Word m) ℂ) ⊗ₖ F y
    (Fintype.card (cvqcPrivate12_Masks m) : ℂ)⁻¹ • (∑ p : cvqcPrivate12_Masks m, ∑ y ∈ accepted,
      (retainedPaddedBranch M y p * (phase y • lifted y)) * τ *
        (retainedPaddedBranch N y p * (phase y • lifted y))ᴴ) =
      ∑ q : cvqcPrivate12_Masks m, ∑ y ∈ accepted,
        (retainedDecodedPauliBranch (measuredPauliCoeff M) y q * lifted y) * τ *
          (retainedDecodedPauliBranch (measuredPauliCoeff N) y q * lifted y)ᴴ := by
  let lifted (y : cvqcPrivate12_Word m) := (1 : Matrix (cvqcPrivate12_Word m) (cvqcPrivate12_Word m) ℂ) ⊗ₖ F y
  let ρ (y : cvqcPrivate12_Word m) := lifted y * τ * (lifted y)ᴴ
  have hUnit (y : cvqcPrivate12_Word m) : star (phase y) * phase y = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hPhase, one_pow, Complex.ofReal_one]
  have hLeft (p : cvqcPrivate12_Masks m) (y : cvqcPrivate12_Word m) :
      (retainedPaddedBranch M y p * (phase y • lifted y)) * τ *
          (retainedPaddedBranch N y p * (phase y • lifted y))ᴴ =
        retainedPaddedBranch M y p * ρ y * (retainedPaddedBranch N y p)ᴴ := by
    simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.conjTranspose_smul, smul_smul,
      hUnit, one_smul, Matrix.conjTranspose_mul, Matrix.mul_assoc, ρ]
  have hRight (q : cvqcPrivate12_Masks m) (y : cvqcPrivate12_Word m) :
      (retainedDecodedPauliBranch (measuredPauliCoeff M) y q * lifted y) * τ *
          (retainedDecodedPauliBranch (measuredPauliCoeff N) y q * lifted y)ᴴ =
        retainedDecodedPauliBranch (measuredPauliCoeff M) y q * ρ y *
          (retainedDecodedPauliBranch (measuredPauliCoeff N) y q)ᴴ := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ρ]
  change (Fintype.card (cvqcPrivate12_Masks m) : ℂ)⁻¹ • (∑ p : cvqcPrivate12_Masks m, ∑ y ∈ accepted,
    (retainedPaddedBranch M y p * (phase y • lifted y)) * τ *
      (retainedPaddedBranch N y p * (phase y • lifted y))ᴴ) =
    ∑ q : cvqcPrivate12_Masks m, ∑ y ∈ accepted,
      (retainedDecodedPauliBranch (measuredPauliCoeff M) y q * lifted y) * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff N) y q * lifted y)ᴴ
  simp only [hLeft, hRight]
  rw [Finset.sum_comm, Finset.smul_sum]
  simp_rw [retainedReport_partial_twirl_cross_actual]
  exact Finset.sum_comm

/-- The verifier may select any subset of decoded outcomes before forgetting the temporary
outcome; the original retained report labels remain in both output matrices. -/
theorem retainedReport_postselected_twirl {m : ℕ} {A B : Type*} [Fintype A]
    (M : Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ) (τ : Matrix (cvqcPrivate12_Word m × A) (cvqcPrivate12_Word m × A) ℂ)
    (accept : Finset (cvqcPrivate12_Word m)) :
    (Fintype.card (cvqcPrivate12_Masks m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate12_Masks m, ∑ y ∈ accept, retainedPaddedBranch M y p * τ * (retainedPaddedBranch M y p)ᴴ) =
      ∑ q : cvqcPrivate12_Masks m, ∑ y ∈ accept, retainedDecodedPauliBranch (measuredPauliCoeff M) y q * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff M) y q)ᴴ := by
  rw [Finset.sum_comm, Finset.smul_sum]
  simp_rw [retainedReport_partial_twirl_actual]
  exact Finset.sum_comm

/-- Decoded report set of the concrete zero-state trap distillation circuit, in the
publicly rotated measurement coordinates. -/
noncomputable def trapZeroDistillAccepted (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v))) :
    Finset (cvqcPrivate12_Word (3 * (3 * 7 ^ v))) :=
  open Classical in
  Finset.univ.filter fun y =>
    trapZeroAcceptZ v (trapUnpermute π (trapBlock y 0)) ∧
    trapZeroAcceptX v (trapUnpermute π (trapBlock y 1)) ∧
    trapZeroAcceptZ v (trapUnpermute π (trapBlock y 2))

/-- The twirl preserves the accepted branch of the concrete zero-state trap decoder
whilst keeping the prover's public record. -/
theorem retainedReport_trapZero_twirl (v : ℕ) (π : Equiv.Perm (Fin (3 * 7 ^ v)))
    {A B : Type*} [Fintype A]
    (M : Matrix (cvqcPrivate12_Word (3 * (3 * 7 ^ v)) × B) (cvqcPrivate12_Word (3 * (3 * 7 ^ v)) × A) ℂ)
    (τ : Matrix (cvqcPrivate12_Word (3 * (3 * 7 ^ v)) × A) (cvqcPrivate12_Word (3 * (3 * 7 ^ v)) × A) ℂ) :
    let accept := trapZeroDistillAccepted v π
    let m := 3 * (3 * 7 ^ v)
    (Fintype.card (cvqcPrivate12_Masks m) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate12_Masks m, ∑ y ∈ accept, retainedPaddedBranch M y p * τ * (retainedPaddedBranch M y p)ᴴ) =
      ∑ q : cvqcPrivate12_Masks m, ∑ y ∈ accept, retainedDecodedPauliBranch (measuredPauliCoeff M) y q * τ *
        (retainedDecodedPauliBranch (measuredPauliCoeff M) y q)ᴴ :=
  retainedReport_postselected_twirl M τ (trapZeroDistillAccepted v π)

section ReferenceMass

open scoped Kronecker

private def cvqcPrivate12_measuredPauli {m : ℕ} (q : cvqcPrivate12_Masks m) : Matrix (cvqcPrivate12_Word m) (cvqcPrivate12_Word m) ℂ :=
  Matrix.of fun y x => if x = y + q.1 then PauliBinary.sign (q.2 ⬝ᵥ x) else 0

private theorem cvqcPrivate12_measuredPauliExpansion_kronecker {m : ℕ} {A B : Type*}
    (R : cvqcPrivate12_Masks m → Matrix B A ℂ) :
    measuredPauliExpansion R = ∑ q : cvqcPrivate12_Masks m, cvqcPrivate12_measuredPauli q ⊗ₖ R q := by
  ext y x
  simp only [measuredPauliExpansion, cvqcPrivate12_measuredPauli, Matrix.of_apply, Matrix.sum_apply,
    Matrix.kroneckerMap_apply, ite_mul, zero_mul]

private theorem cvqcPrivate12_shift_eq_iff {m : ℕ} (x y a : cvqcPrivate12_Word m) : x = y + a ↔ y = x + a := by
  constructor <;> intro h <;> rw [h, add_assoc, cvqcPrivate12_word_add_self, add_zero]

private theorem cvqcPrivate12_measuredPauli_trace_inner {m : ℕ} (q r : cvqcPrivate12_Masks m) :
    ((cvqcPrivate12_measuredPauli q)ᴴ * cvqcPrivate12_measuredPauli r).trace =
      if q = r then (Fintype.card (cvqcPrivate12_Word m) : ℂ) else 0 := by
  classical
  have hRow (x : cvqcPrivate12_Word m) :
      (∑ y : cvqcPrivate12_Word m, star (cvqcPrivate12_measuredPauli q y x) * cvqcPrivate12_measuredPauli r y x) =
        if q.1 = r.1 then PauliBinary.sign ((q.2 + r.2) ⬝ᵥ x) else 0 := by
    rw [Finset.sum_eq_single (x + q.1)]
    · have hDiag : x = x + q.1 + q.1 := by rw [add_assoc, cvqcPrivate12_word_add_self, add_zero]
      simp only [cvqcPrivate12_measuredPauli, Matrix.of_apply, if_pos hDiag]
      by_cases h : q.1 = r.1
      · have hDiag' : x = x + q.1 + r.1 := by simpa only [← h] using hDiag
        rw [if_pos h, if_pos hDiag', cvqcPrivate12_star_sign, add_dotProduct, PauliBinary.sign_add]
      · have hNe : x ≠ x + q.1 + r.1 := by
          intro he
          apply h
          have hz : x + 0 = x + (q.1 + r.1) := by simpa only [add_zero, add_assoc] using he
          exact (cvqcPrivate12_add_eq_zero_iff _ _).mp (add_left_cancel hz).symm
        rw [if_neg hNe, if_neg h, mul_zero]
    · intro y _ hy
      have h : ¬x = y + q.1 := fun h => hy ((cvqcPrivate12_shift_eq_iff ..).mp h)
      simp [cvqcPrivate12_measuredPauli, h]
    · simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, hRow]
  by_cases h : q.1 = r.1
  · simp only [if_pos h, sum_character_all_words, cvqcPrivate12_add_eq_zero_iff]
    have he : q = r ↔ q.2 = r.2 := ⟨congrArg Prod.snd, Prod.ext h⟩
    simp only [he]
  · have hNe : q ≠ r := fun he => h (congrArg Prod.fst he)
    simp [h, hNe]

/-- The sum of residual Pauli weights is the original weight with the consumed register
maximally mixed. Retained output records may be arbitrary and are all included in the trace. -/
theorem retainedReport_reference_trace {m : ℕ} {A B : Type*} [Fintype A] [Fintype B]
    (M : Matrix (cvqcPrivate12_Word m × B) (cvqcPrivate12_Word m × A) ℂ) (Ω : Matrix A A ℂ) :
    (∑ q : cvqcPrivate12_Masks m, (measuredPauliCoeff M q * Ω * (measuredPauliCoeff M q)ᴴ).trace) =
      (M * ((((Fintype.card (cvqcPrivate12_Word m) : ℂ)⁻¹) • (1 : Matrix (cvqcPrivate12_Word m) (cvqcPrivate12_Word m) ℂ)) ⊗ₖ Ω) * Mᴴ).trace := by
  classical
  let d : ℂ := Fintype.card (cvqcPrivate12_Word m)
  have hd : d ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  let R := measuredPauliCoeff M
  have hM : M = ∑ q, cvqcPrivate12_measuredPauli q ⊗ₖ R q :=
    (measuredPauliExpansion_coeff M).symm.trans (cvqcPrivate12_measuredPauliExpansion_kronecker R)
  have hCross (q r : cvqcPrivate12_Masks m) :
      ((cvqcPrivate12_measuredPauli q ⊗ₖ R q) * ((1 : Matrix (cvqcPrivate12_Word m) (cvqcPrivate12_Word m) ℂ) ⊗ₖ Ω) *
        (cvqcPrivate12_measuredPauli r ⊗ₖ R r)ᴴ).trace =
        if q = r then d * (R q * Ω * (R q)ᴴ).trace else 0 := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.trace_kronecker, Matrix.trace_mul_comm, cvqcPrivate12_measuredPauli_trace_inner]
    by_cases h : q = r
    · subst r
      simp [d]
    · rw [if_neg h, if_neg (Ne.symm h), zero_mul]
  change (∑ q : cvqcPrivate12_Masks m, (R q * Ω * (R q)ᴴ).trace) = _
  symm
  rw [Matrix.smul_kronecker, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hTrace :
      (M * ((1 : Matrix (cvqcPrivate12_Word m) (cvqcPrivate12_Word m) ℂ) ⊗ₖ Ω) * Mᴴ).trace =
        ∑ r : cvqcPrivate12_Masks m, ∑ q : cvqcPrivate12_Masks m, if q = r then d * (R q * Ω * (R q)ᴴ).trace else 0 := by
    rw [hM]
    simp only [Matrix.conjTranspose_sum, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum, hCross]
  rw [hTrace]
  simp only [Fintype.sum_ite_eq', ← Finset.mul_sum, ← mul_assoc]
  change d⁻¹ * d * ∑ q, (R q * Ω * (R q)ᴴ).trace = _
  rw [inv_mul_cancel₀ hd, one_mul]

end ReferenceMass

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_DistillationOuterResidual


set_option autoImplicit false

namespace QSampVerif.Distillation

open scoped Matrix Kronecker MatrixOrder ComplexOrder

private abbrev cvqcPrivate13_Word (m : ℕ) := Fin m → ZMod 2
private abbrev cvqcPrivate13_Key (m : ℕ) := cvqcPrivate13_Word m × cvqcPrivate13_Word m

/-- Project a consumed register onto its original measurement-basis word. -/
def measuredWordSlice {m : ℕ} {A : Type*} [DecidableEq A] (y : cvqcPrivate13_Word m) :
    Matrix A (cvqcPrivate13_Word m × A) ℂ :=
  Matrix.of fun a x => if x.1 = y ∧ x.2 = a then 1 else 0

/-- The residual map recorded in a fixed outer Pauli and retained-report history.
It does not inspect the verifier's decoded measurement word. -/
noncomputable def retainedPauliResidual {m : ℕ} {A R B : Type*}
    (M : Matrix (cvqcPrivate13_Word m × (R × B)) (cvqcPrivate13_Word m × A) ℂ) (q : cvqcPrivate13_Key m) (r : R) : Matrix B A ℂ :=
  (measuredPauliCoeff M q).submatrix (fun b => (r, b)) id

/-- Each retained report branch separates into the fixed residual map and a
physical word projection translated by the measured Pauli. -/
theorem retainedDecodedPauliBranch_factor {m : ℕ} {A R B : Type*} [Fintype A] [DecidableEq A]
    (M : Matrix (cvqcPrivate13_Word m × (R × B)) (cvqcPrivate13_Word m × A) ℂ) (y : cvqcPrivate13_Word m) (q : cvqcPrivate13_Key m) (r : R) :
    (retainedDecodedPauliBranch (measuredPauliCoeff M) y q).submatrix (fun b => (r, b)) id =
      PauliBinary.sign (q.2 ⬝ᵥ (y + q.1)) •
        (retainedPauliResidual M q r * measuredWordSlice (y + q.1)) := by
  ext b x
  have hMul : (retainedPauliResidual M q r * measuredWordSlice (y + q.1) : Matrix B (cvqcPrivate13_Word m × A) ℂ) b x =
      ∑ a : A, measuredPauliCoeff M q (r, b) a * (if x.1 = y + q.1 ∧ x.2 = a then 1 else 0) := rfl
  simp only [Matrix.submatrix_apply, Matrix.smul_apply, smul_eq_mul, hMul, retainedDecodedPauliBranch,
    Matrix.of_apply, id_eq]
  by_cases hx : x.1 = y + q.1
  · simp [hx, mul_ite, Finset.sum_ite_eq]
  · simp [hx]

/-- The paper's reference state with an independent maximally mixed measured block. -/
noncomputable def extendMeasuredReference (m : ℕ) {A : Type*} (Ω : Matrix A A ℂ) :
    Matrix (cvqcPrivate13_Word m × A) (cvqcPrivate13_Word m × A) ℂ :=
  (((Fintype.card (cvqcPrivate13_Word m) : ℂ)⁻¹) • (1 : Matrix (cvqcPrivate13_Word m) (cvqcPrivate13_Word m) ℂ)) ⊗ₖ Ω

theorem extendMeasuredReference_pos {m : ℕ} {A : Type*} [Finite A] (Ω : Matrix A A ℂ)
    (hΩ : Ω.PosSemidef) : (extendMeasuredReference m Ω).PosSemidef := by
  let k : ℝ := (Fintype.card (cvqcPrivate13_Word m) : ℝ)⁻¹
  have hk : (k : ℂ) = (Fintype.card (cvqcPrivate13_Word m) : ℂ)⁻¹ := by simp [k]
  have hkI : k • (1 : Matrix (cvqcPrivate13_Word m) (cvqcPrivate13_Word m) ℂ) =
      (Fintype.card (cvqcPrivate13_Word m) : ℂ)⁻¹ • (1 : Matrix (cvqcPrivate13_Word m) (cvqcPrivate13_Word m) ℂ) := by
    ext i j
    simp only [Matrix.smul_apply, Complex.real_smul, hk, smul_eq_mul]
  rw [extendMeasuredReference, ← hkI]
  exact (Matrix.PosSemidef.one.smul (by positivity : 0 ≤ k)).kronecker hΩ

theorem extendMeasuredReference_trace {m : ℕ} {A : Type*} [Fintype A] (Ω : Matrix A A ℂ) :
    (extendMeasuredReference m Ω).trace = Ω.trace := by
  simp only [extendMeasuredReference, Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]
  rw [inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero), one_mul]

/-- The sum of the fixed residual weights after one complete contraction is bounded by
its incoming reference weight, with the entire retained report included. -/
theorem outerResidual_reference_budget {m : ℕ} {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (M : Matrix (cvqcPrivate13_Word m × B) (cvqcPrivate13_Word m × A) ℂ) (hM : IsKrausContraction M)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) :
    (∑ q : cvqcPrivate13_Key m, (measuredPauliCoeff M q * Ω * (measuredPauliCoeff M q)ᴴ).trace).re ≤ Ω.trace.re := by
  rw [retainedReport_reference_trace]
  have he := IsKrausContraction.trace_le M hM (extendMeasuredReference m Ω)
    (extendMeasuredReference_pos Ω hΩ)
  rw [extendMeasuredReference_trace] at he
  exact he

private theorem cvqcPrivate13_residual_trace_split {m : ℕ} {A R B : Type*} [Fintype A] [Fintype R] [Fintype B]
    (M : Matrix (cvqcPrivate13_Word m × (R × B)) (cvqcPrivate13_Word m × A) ℂ) (Ω : Matrix A A ℂ) (q : cvqcPrivate13_Key m) :
    (∑ r, (retainedPauliResidual M q r * Ω * (retainedPauliResidual M q r)ᴴ).trace) =
      (measuredPauliCoeff M q * Ω * (measuredPauliCoeff M q)ᴴ).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type]
  rfl

/-- The reference budget for one adaptive step, including the incoming joint
ciphertext operator, every new twirled label, and every retained raw report. -/
theorem outerResidual_joint_reference_step {m : ℕ} {A R B : Type*}
    [Fintype A] [Fintype R] [Fintype B] [DecidableEq A]
    (G : Matrix (cvqcPrivate13_Word m × A) (cvqcPrivate13_Word m × A) ℂ)
    (M : Matrix (cvqcPrivate13_Word m × (R × B)) (cvqcPrivate13_Word m × A) ℂ) (hM : IsKrausContraction M)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) :
    (∑ q : cvqcPrivate13_Key m, ∑ r : R, refMass Ω (retainedPauliResidual (M * G) q r)) ≤
      refMass (extendMeasuredReference m Ω) G := by
  simp only [refMass, ← Complex.re_sum, cvqcPrivate13_residual_trace_split, retainedReport_reference_trace]
  let ρ := extendMeasuredReference m Ω
  have hPos : (G * ρ * Gᴴ).PosSemidef :=
    (extendMeasuredReference_pos Ω hΩ).mul_mul_conjTranspose_same G
  simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc, ρ, extendMeasuredReference] using
    IsKrausContraction.trace_le M hM (G * ρ * Gᴴ) hPos

/-- Moving a fixed incoming operator through the honest change of coordinates
preserves its reference mass exactly. -/
theorem transported_reference_mass {A C : Type*} [Fintype A] [Fintype C] [DecidableEq C]
    (W : Matrix A C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ) (Ω : Matrix C C ℂ) :
    refMass (W * Ω * Wᴴ) (W * G * Wᴴ) = refMass Ω G := by
  unfold refMass
  have hComp :
      (W * G * Wᴴ) * (W * Ω * Wᴴ) * (W * G * Wᴴ)ᴴ =
        W * (G * Ω * Gᴴ) * Wᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    calc
      _ = W * G * (Wᴴ * W) * Ω * (Wᴴ * W) * Gᴴ * Wᴴ := by simp only [Matrix.mul_assoc]
      _ = _ := by simp only [hW, Matrix.mul_one, Matrix.mul_assoc]
  rw [hComp, Matrix.trace_mul_comm, ← Matrix.mul_assoc Wᴴ W (G * Ω * Gᴴ), hW, Matrix.one_mul]

/-- The adaptive reference step remains valid when the preceding joint residual
is transported through the actual honest gate and split. The transport witness
identifies the product reference in the new measured coordinates. -/
theorem outerResidual_joint_reference_transport {m : ℕ} {A R B C : Type*}
    [Fintype A] [Fintype R] [Fintype B] [Fintype C] [DecidableEq A] [DecidableEq C]
    (W : Matrix (cvqcPrivate13_Word m × A) C ℂ) (hW : Wᴴ * W = 1) (G : Matrix C C ℂ)
    (M : Matrix (cvqcPrivate13_Word m × (R × B)) (cvqcPrivate13_Word m × A) ℂ) (hM : IsKrausContraction M)
    (Ω : Matrix A A ℂ) (hΩ : Ω.PosSemidef) (Ω₀ : Matrix C C ℂ)
    (hRef : W * Ω₀ * Wᴴ = extendMeasuredReference m Ω) :
    (∑ q : cvqcPrivate13_Key m, ∑ r : R, refMass Ω (retainedPauliResidual (M * (W * G * Wᴴ)) q r)) ≤
      refMass Ω₀ G := by
  refine (outerResidual_joint_reference_step (W * G * Wᴴ) M hM Ω hΩ).trans_eq ?_
  rw [← hRef]
  exact transported_reference_mass W hW G Ω₀

/-- Summing over all complete adaptive outer histories preserves the initial
reference budget whenever each physical round satisfies its reference step. -/
theorem joint_outer_history_budget {I : Type*} [Fintype I] (mass : (h : ℕ) → (Fin h → I) → ℝ)
    (step : ∀ h (p : Fin h → I), (∑ i, mass (h + 1) (Fin.snoc p i)) ≤ mass h p)
    (h : ℕ) : (∑ p : Fin h → I, mass h p) ≤ mass 0 Fin.elim0 := by
  induction h with
  | zero =>
    simp only [Fintype.sum_unique]
    rw [Subsingleton.elim (default : Fin 0 → I) Fin.elim0]
  | succ h ih =>
    let e : ((Fin h → I) × I) ≃ (Fin (h + 1) → I) :=
      { toFun p := Fin.snoc p.1 p.2
        invFun p := (Fin.init p, p (Fin.last h))
        left_inv p := Prod.ext (Fin.init_snoc (α := fun _ => I) p.2 p.1)
          (Fin.snoc_last (α := fun _ => I) p.2 p.1)
        right_inv := Fin.snoc_init_self }
    rw [← Equiv.sum_comp e (mass (h + 1)), Fintype.sum_prod_type]
    exact (Finset.sum_le_sum (fun p _ => step h p)).trans ih

end QSampVerif.Distillation

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_MeasurementFeedback


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker ComplexConjugate

/-- The surviving pad before the decoded outcome's key update. -/
noncomputable def survivingPadBeforeFeedback (s β : ZMod 2) (a : ZMod 8) : Matrix Bool Bool ℂ :=
  padXT (s - β) (equatorPadExponent β a)

theorem survivingPadBeforeFeedback_eq (s β : ZMod 2) (a : ZMod 8) :
    let old := (teleportOutputKeyEquiv β).symm (s, a)
    survivingPadBeforeFeedback s β a = padXT old.1 old.2 := rfl

/-- The phase in the exact inverse of the teleportation key update. -/
noncomputable def feedbackPhase (β : ZMod 2) (a : ZMod 8) : ℂ :=
  eighthRoot ^ (-(β.val : ZMod 8) * a).val

theorem norm_feedbackPhase (β : ZMod 2) (a : ZMod 8) : ‖feedbackPhase β a‖ = 1 := by
  simp [feedbackPhase, norm_pow, eighthRoot_norm]

/-- Inverting the surviving-key update gives the new pad followed by the plaintext
feedback X, with one common phase per decoded outcome. -/
theorem survivingPadBeforeFeedback_correct (s β : ZMod 2) (a : ZMod 8) :
    survivingPadBeforeFeedback s β a = feedbackPhase β a • (padXT s a * pauliX ^ β.val) := by
  have hBit : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
  rcases hBit β with rfl | rfl
  · simp [survivingPadBeforeFeedback, feedbackPhase, equatorPadExponent]
  · have hX : pauliX * pauliX = 1 := by
      ext i j
      cases i <;> cases j <;> simp [pauliX, Matrix.mul_apply]
    have hFlip : pauliX ^ (s - 1).val = pauliX ^ s.val * pauliX := by
      rcases hBit s with rfl | rfl <;> simp [show (0 : ZMod 2) - 1 = 1 by decide, ZMod.val_one, hX]
    have hPhase : eighthRoot ^ (-a).val * eighthRoot ^ a.val = 1 := by
      rw [← eighthRoot_pow_add, neg_add_cancel, ZMod.val_zero, pow_zero]
    have hComm : gateT ^ a.val * pauliX = eighthRoot ^ a.val • (pauliX * gateT ^ (-a).val) := by
      simpa only [ZMod.val_zero, pow_zero, Matrix.mul_one, zero_sub] using gateT_mul_pauliX_phase a 0
    simp only [survivingPadBeforeFeedback, feedbackPhase, equatorPadExponent, ZMod.val_one,
      Nat.cast_one, one_ne_zero, if_false, neg_one_mul, padXT, pow_one]
    rw [hFlip, Matrix.mul_assoc (pauliX ^ s.val) (gateT ^ a.val), hComm, Matrix.mul_smul,
      smul_smul, hPhase, one_smul, Matrix.mul_assoc]

private abbrev cvqcPrivate14_TeleportationReport := Fin 1 → ZMod 2

/-- The Section 13 measurement identity before forgetting the decoded outcome.
The raw report stays in the output of each attack. Both sides of a coherent term use
the exact inverse pad update and the same temporary decoded outcome. -/
theorem teleportation_retainedReport_cross {R B C : Type*} [Fintype R] [DecidableEq R]
    (M : Matrix (cvqcPrivate14_TeleportationReport × B) (cvqcPrivate14_TeleportationReport × (Bool × R)) ℂ)
    (N : Matrix (cvqcPrivate14_TeleportationReport × C) (cvqcPrivate14_TeleportationReport × (Bool × R)) ℂ)
    (τ : Matrix (cvqcPrivate14_TeleportationReport × (Bool × R)) (cvqcPrivate14_TeleportationReport × (Bool × R)) ℂ)
    (s : ZMod 2) (a : ZMod 8) (otherPad : Matrix R R ℂ) (accepted : Finset cvqcPrivate14_TeleportationReport) :
    let oldPad (y : cvqcPrivate14_TeleportationReport) := (1 : Matrix cvqcPrivate14_TeleportationReport cvqcPrivate14_TeleportationReport ℂ) ⊗ₖ
      (survivingPadBeforeFeedback s (y 0) a ⊗ₖ otherPad)
    let updated (y : cvqcPrivate14_TeleportationReport) := (1 : Matrix cvqcPrivate14_TeleportationReport cvqcPrivate14_TeleportationReport ℂ) ⊗ₖ
      ((padXT s a * pauliX ^ (y 0).val) ⊗ₖ otherPad)
    (Fintype.card (cvqcPrivate14_TeleportationReport × cvqcPrivate14_TeleportationReport) : ℂ)⁻¹ •
      (∑ p : cvqcPrivate14_TeleportationReport × cvqcPrivate14_TeleportationReport, ∑ y ∈ accepted,
        (Distillation.retainedPaddedBranch M y p * oldPad y) * τ *
          (Distillation.retainedPaddedBranch N y p * oldPad y)ᴴ) =
      ∑ q : cvqcPrivate14_TeleportationReport × cvqcPrivate14_TeleportationReport, ∑ y ∈ accepted,
        (Distillation.retainedDecodedPauliBranch (Distillation.measuredPauliCoeff M) y q * updated y) * τ *
          (Distillation.retainedDecodedPauliBranch (Distillation.measuredPauliCoeff N) y q * updated y)ᴴ := by
  let F (y : cvqcPrivate14_TeleportationReport) := (padXT s a * pauliX ^ (y 0).val) ⊗ₖ otherPad
  have hPad (y : cvqcPrivate14_TeleportationReport) : (1 : Matrix cvqcPrivate14_TeleportationReport cvqcPrivate14_TeleportationReport ℂ) ⊗ₖ
      (survivingPadBeforeFeedback s (y 0) a ⊗ₖ otherPad) =
        feedbackPhase (y 0) a • ((1 : Matrix cvqcPrivate14_TeleportationReport cvqcPrivate14_TeleportationReport ℂ) ⊗ₖ F y) := by
    rw [survivingPadBeforeFeedback_correct, Matrix.smul_kronecker, Matrix.kronecker_smul]
  dsimp only
  simp_rw [hPad]
  exact Distillation.retainedReport_cross_feedback M N τ F (fun y => feedbackPhase (y 0) a)
    (fun y => norm_feedbackPhase (y 0) a) accepted

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCopyTeleportation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix Kronecker

/-- The decoded bit used by the feedback uses the temporary bit mask and the raw
measurement. The verifier keeps only the updated key. -/
def decodedTeleportBit (b : Bool) (r : ZMod 2) : ZMod 2 :=
  ((xor b (decide (r = 1))).toNat : ℕ)

private theorem cvqcPrivate15_decodedTeleportBit_val (b : Bool) (r : ZMod 2) :
    (decodedTeleportBit b r).val = (xor b (decide (r = 1))).toNat := by
  cases b <;> have h : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  all_goals rcases h r with rfl | rfl <;> decide

private theorem cvqcPrivate15_maskedTeleportRow (r x : ZMod 2) (P : Matrix Bool Bool ℂ)
    (v : Bool × Bool → ℂ) (b q : Bool) :
    ((measurementPauliPad r x ⊗ₖ P) *ᵥ v) (b, q) =
      PauliBinary.sign (x * decodedTeleportBit b r) *
        (P *ᵥ fun w => v (xor b (decide (r = 1)), w)) q := by
  have h : ∀ k : ZMod 2, k = 0 ∨ k = 1 := by decide
  rcases h r with rfl | rfl <;> rcases h x with rfl | rfl <;> cases b <;>
    simp [measurementPauliPad, pauliX, pauliZ, ZMod.val_one, PauliBinary.sign, decodedTeleportBit,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.kronecker_apply, Fintype.sum_prod_type] <;> ring

/-- The real copy's physical horizontal step before the computational-basis readout.
The input can be any left-wire amplitude vector. -/
noncomputable def encryptedRealTeleport (γ : ZMod 8) (x y r : ZMod 2) (t u : ZMod 8)
    (ψ : Bool → ℂ) : Bool × Bool → ℂ :=
  let k := updateCZ x t y u
  let V := (hadamard * gateT ^ (teleportInstruction γ k.1 k.2.1 r).val) ⊗ₖ (1 : Matrix Bool Bool ℂ)
  V *ᵥ (controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ
    (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2)))

/-- Each raw branch of encrypted real-copy teleportation implements the intended
Hadamard and phase gate, retains the updated pad, and has common amplitude magnitude
1 over the square root of two. The global phase is independent of the input vector. -/
theorem encryptedRealTeleport_branch (γ : ZMod 8) (x y r : ZMod 2) (t u : ZMod 8) (b : Bool) :
    let k := updateCZ x t y u
    let new := teleportOutputKeyEquiv (decodedTeleportBit b r) (k.2.2.1, k.2.2.2)
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ (ψ : Bool → ℂ) q,
      encryptedRealTeleport γ x y r t u ψ (b, q) =
        (phase * (Real.sqrt 2 : ℂ)⁻¹) *
          ((padXT new.1 new.2 * (hadamard * gateT ^ γ.val)) *ᵥ ψ) q := by
  let k := updateCZ x t y u
  let β := decodedTeleportBit b r
  let new := teleportOutputKeyEquiv β (k.2.2.1, k.2.2.2)
  let P := padXT k.2.2.1 k.2.2.2
  let U := hadamard * gateT ^ γ.val
  let V := hadamard * gateT ^ (teleportInstruction γ k.1 k.2.1 r).val
  let Q := measurementPauliPad r k.1
  obtain ⟨a, ha, hCZ⟩ := encryptedCZ_pad_order x y t u
  obtain ⟨f, hf, hMask⟩ := teleportInstruction_pad γ k.2.1 k.1 r
  have hStep : V * padXT k.1 k.2.1 = f • (Q * U) := by
    simpa only [V, Q, U, measurementPauliPad, Matrix.mul_assoc] using hMask
  have hBefore (ψ : Bool → ℂ) :
      encryptedRealTeleport γ x y r t u ψ =
        (a * f) • ((Q ⊗ₖ P) *ᵥ (((U ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ) *ᵥ
          (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2))) := by
    let w := fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2
    change (V ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
      (controlled pauliZ *ᵥ ((padXT x t ⊗ₖ padXT y u) *ᵥ w)) = _
    have hCZ' : controlled pauliZ * (padXT x t ⊗ₖ padXT y u) =
        a • ((padXT k.1 k.2.1 ⊗ₖ P) * controlled pauliZ) := hCZ
    have hLocal : (V ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (padXT k.1 k.2.1 ⊗ₖ P) =
        f • ((Q ⊗ₖ P) * (U ⊗ₖ (1 : Matrix Bool Bool ℂ))) := by
      rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hStep, Matrix.smul_kronecker,
        ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    calc
      _ = (V ⊗ₖ (1 : Matrix Bool Bool ℂ)) *ᵥ
          ((controlled pauliZ * (padXT x t ⊗ₖ padXT y u)) *ᵥ w) := by
        rw [Matrix.mulVec_mulVec (M := controlled pauliZ)]
      _ = a • (((V ⊗ₖ (1 : Matrix Bool Bool ℂ)) * (padXT k.1 k.2.1 ⊗ₖ P)) *ᵥ
          (controlled pauliZ *ᵥ w)) := by
        rw [hCZ', Matrix.smul_mulVec, Matrix.mulVec_smul, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec (M := V ⊗ₖ (1 : Matrix Bool Bool ℂ))]
      _ = _ := by
        rw [hLocal, Matrix.smul_mulVec, smul_smul, ← Matrix.mulVec_mulVec,
          Matrix.mulVec_mulVec (M := U ⊗ₖ (1 : Matrix Bool Bool ℂ))]
  have hOld : P = survivingPadBeforeFeedback new.1 β new.2 := by
    rw [survivingPadBeforeFeedback_eq]
    exact congrArg (fun p : ZMod 2 × ZMod 8 => padXT p.1 p.2)
      ((teleportOutputKeyEquiv β).symm_apply_apply _).symm
  have hXX : pauliX ^ β.val * pauliX ^ β.val = (1 : Matrix Bool Bool ℂ) := by
    have h : ∀ b : ZMod 2, b = 0 ∨ b = 1 := by decide
    rcases h β with hβ | hβ
    · simp [hβ]
    · simp only [hβ, ZMod.val_one, pow_one]
      ext i j
      cases i <;> cases j <;> simp [pauliX, Matrix.mul_apply]
  have hUpdate : P * pauliX ^ β.val = feedbackPhase β new.2 • padXT new.1 new.2 := by
    rw [hOld, survivingPadBeforeFeedback_correct, Matrix.smul_mul, Matrix.mul_assoc, hXX, Matrix.mul_one]
  have hSign : ‖PauliBinary.sign (k.1 * β)‖ = 1 := by
    by_cases h : k.1 * β = 0 <;> simp [PauliBinary.sign, h]
  refine ⟨a * f * PauliBinary.sign (k.1 * β) * feedbackPhase β new.2,
    by simp only [norm_mul, ha, hf, hSign, norm_feedbackPhase, mul_one], fun ψ q => ?_⟩
  rw [hBefore]
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [cvqcPrivate15_maskedTeleportRow r k.1 P]
  have hRow :
      (fun w => (((U ⊗ₖ (1 : Matrix Bool Bool ℂ)) * controlled pauliZ) *ᵥ
          (fun p : Bool × Bool => ψ p.1 * equatorialState 0 p.2)) (xor b (decide (r = 1)), w)) =
        (Real.sqrt 2 : ℂ)⁻¹ • ((pauliX ^ β.val * U) *ᵥ ψ) := by
    funext w
    have h := congrFun (teleport_before_measurement γ ψ) (xor b (decide (r = 1)), w)
    simpa only [β, cvqcPrivate15_decodedTeleportBit_val, Pi.smul_apply, smul_eq_mul, U] using h
  rw [hRow, Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hUpdate,
    Matrix.smul_mul, Matrix.smul_mulVec]
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- A horizontal measurement preserves coherence with an arbitrary reference. Each
reference fiber sees the same scalar, so the formula applies to entangled inputs. -/
theorem encryptedRealTeleport_branch_with_reference {R : Type*}
    (γ : ZMod 8) (x y r : ZMod 2) (t u : ZMod 8) (b : Bool) :
    let k := updateCZ x t y u
    let new := teleportOutputKeyEquiv (decodedTeleportBit b r) (k.2.2.1, k.2.2.2)
    ∃ phase : ℂ, ‖phase‖ = 1 ∧ ∀ (ψ : Bool × R → ℂ) (q : Bool) (z : R),
      encryptedRealTeleport γ x y r t u (fun a => ψ (a, z)) (b, q) =
        (phase * (Real.sqrt 2 : ℂ)⁻¹) *
          ((padXT new.1 new.2 * (hadamard * gateT ^ γ.val)) *ᵥ fun a => ψ (a, z)) q := by
  obtain ⟨phase, hNorm, h⟩ := encryptedRealTeleport_branch γ x y r t u b
  exact ⟨phase, hNorm, fun ψ q z => h (fun a => ψ (a, z)) q⟩

end QSampVerif

end


