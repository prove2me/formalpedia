-- Prove2me | Definitions.hex_89.hex_b7.Def_CVQC_QuantumCircuits_0d0b3c14ad
-- name    : CVQC_QuantumCircuits_0d0b3c14ad
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:57:22.066493+00:00
-- url     : https://prove2.me/theorems/89b7c7a4-734a-5504-acb8-60e87da6c6b9
-- title:
--   Exact real gate gadgets and native circuit interpretation
-- statement:
--   The native real-circuit model implements gates through exact basis operations, controlled operations, comparisons, and Hadamard operations on ticket registers. It records their adjoints, encodings, and interpreter semantics used by the compiler correctness proof.
--
--   Lean source files are [Lem_QSampVerif_RealGateCompilation](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealGateCompilation.lean), [Lem_QSampVerif_RealExactGadgets](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealExactGadgets.lean), [Lem_QSampVerif_NativeCircuitAdjoint](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeCircuitAdjoint.lean), [Lem_QSampVerif_NativeGateEncoding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeGateEncoding.lean), [Lem_QSampVerif_NativeControlledGates](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeControlledGates.lean), [Lem_QSampVerif_RealBasisReflection](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealBasisReflection.lean), [Lem_QSampVerif_NativeLiteralMatch](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeLiteralMatch.lean), [Lem_QSampVerif_TicketHadamard](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_TicketHadamard.lean), [Lem_QSampVerif_NativeProgramInterpreter](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_NativeProgramInterpreter.lean), [Lem_QSampVerif_RealComparator](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealComparator.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealGateCompilation.lean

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

import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
import Theorems.hex_a3.hex_13.Thm_QSampVerif_runLayered_preserves_born_weight
import Definitions.hex_2b.hex_22.Def_CVQC_ExistingTheory_ebceed0806
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealGateCompilation


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

namespace RealInstr

/-- Toffoli conjugates CCZ by a Hadamard on its target wire. -/
theorem h_ccz_h_apply {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : Qubits n → ℝ) :
    (RealInstr.h k).apply ((RealInstr.ccz i j k).apply ((RealInstr.h k).apply ψ)) =
      fun x => ψ (Function.update x k (xor (x k) (x i && x j))) := by
  funext x
  have hSq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  cases hi : x i <;> cases hj : x j <;> cases hk : x k <;>
    simp [RealInstr.apply, Function.update_of_ne hik, Function.update_of_ne hjk,
      Function.update_idem, hi, hj, hk]
  all_goals
    ring_nf
    rw [hSq]
    ring

/-- One-wire Hadamard in the real computational basis. -/
private noncomputable def cvqcPrivate1_hadamardBlock : Matrix Bool Bool ℝ :=
  fun a b => if a && b then -(Real.sqrt 2)⁻¹ else (Real.sqrt 2)⁻¹

private theorem cvqcPrivate1_det_hadamardBlock : cvqcPrivate1_hadamardBlock.det = -1 := by
  rw [← Matrix.det_submatrix_equiv_self finTwoEquiv cvqcPrivate1_hadamardBlock, Matrix.det_fin_two]
  change (Real.sqrt 2)⁻¹ * (-(Real.sqrt 2)⁻¹) -
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = -1
  have hSq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  nlinarith only [hSq]

/-- Wire-local Hadamard, specified as one block for each spectator configuration. -/
noncomputable def hadamardMatrix {n : ℕ} (i : Fin n) : Matrix (Qubits n) (Qubits n) ℝ :=
  (Matrix.blockDiagonal (fun _ : {j : Fin n // j ≠ i} → Bool => cvqcPrivate1_hadamardBlock)).submatrix
    (Equiv.funSplitAt i Bool) (Equiv.funSplitAt i Bool)

private theorem cvqcPrivate1_funSplitAt_update_symm {n : ℕ} (i : Fin n) (x : Qubits n) (b : Bool) :
    (Equiv.funSplitAt i Bool).symm (b, (Equiv.funSplitAt i Bool x).2) =
      Function.update x i b := by
  apply (Equiv.funSplitAt i Bool).injective
  apply Prod.ext
  · simp
  · funext j
    simp [Function.update_of_ne j.property]

theorem mulVec_hadamardMatrix {n : ℕ} (i : Fin n) (ψ : Qubits n → ℝ) :
    (hadamardMatrix i).mulVec ψ = (RealInstr.h i).apply ψ := by
  funext x
  let e := Equiv.funSplitAt i Bool
  change (∑ y, Matrix.blockDiagonal (fun _ : {j : Fin n // j ≠ i} → Bool => cvqcPrivate1_hadamardBlock)
    (e x) (e y) * ψ y) = _
  rw [Fintype.sum_equiv e _ (fun p => Matrix.blockDiagonal
    (fun _ : {j : Fin n // j ≠ i} → Bool => cvqcPrivate1_hadamardBlock) (e x) p * ψ (e.symm p))
    (by intro y; simp)]
  rw [Fintype.sum_prod_type]
  simp only [Matrix.blockDiagonal_apply, ite_mul, zero_mul, Finset.sum_ite_eq]
  have hUpdate (b : Bool) : (Equiv.funSplitAt i Bool).symm (b, fun j => x j.1) =
      Function.update x i b := cvqcPrivate1_funSplitAt_update_symm i x b
  simp only [Finset.mem_univ, if_true, e, Equiv.funSplitAt_apply, hUpdate,
    Fintype.sum_bool, cvqcPrivate1_hadamardBlock]
  cases h : x i <;> simp [RealInstr.apply, h] <;> ring

/-- Three-wire local Hadamard is orientation-preserving on real amplitudes. -/
theorem det_hadamardMatrix_three (i : Fin 3) : (hadamardMatrix i).det = 1 := by
  rw [hadamardMatrix, Matrix.det_submatrix_equiv_self, Matrix.det_blockDiagonal]
  simp only [cvqcPrivate1_det_hadamardBlock, Finset.prod_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, Fintype.card_subtype_compl, Fintype.card_subtype_eq, Fintype.card_fin]
  norm_num

/-- CCZ is diagonal in the real computational basis. -/
noncomputable def cczMatrix {n : ℕ} (i j k : Fin n) : Matrix (Qubits n) (Qubits n) ℝ :=
  Matrix.diagonal fun x => if x i && x j && x k then -1 else 1

theorem mulVec_cczMatrix {n : ℕ} (i j k : Fin n) (ψ : Qubits n → ℝ) :
    (cczMatrix i j k).mulVec ψ = (RealInstr.ccz i j k).apply ψ := by
  funext x
  rw [cczMatrix, Matrix.mulVec_diagonal]
  simp only [RealInstr.apply]
  split <;> ring

/-- CCZ on the three distinct wires is orientation-reversing. -/
theorem det_cczMatrix_three (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (cczMatrix i j k).det = -1 := by
  rw [cczMatrix, Matrix.det_diagonal]
  let allSet : Qubits 3 := fun _ => true
  have hExhaust (l : Fin 3) : l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp_all
  have hUnique (x : Qubits 3) (hx : (x i && x j && x k) = true) : x = allSet := by
    simp only [Bool.and_eq_true] at hx
    obtain ⟨⟨hi, hj⟩, hk⟩ := hx
    funext l
    rcases hExhaust l with rfl | rfl | rfl
    · exact hi
    · exact hj
    · exact hk
  rw [Finset.prod_eq_single allSet]
  · rfl
  · intro x _ hx
    exact if_neg (fun h => hx (hUnique x h))
  · exact fun h => (h (Finset.mem_univ _)).elim

/-- The real matrix of Toffoli obtained by CCZ conjugation. -/
noncomputable def toffoliMatrix {n : ℕ} (i j k : Fin n) : Matrix (Qubits n) (Qubits n) ℝ :=
  hadamardMatrix k * cczMatrix i j k * hadamardMatrix k

theorem mulVec_toffoliMatrix {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : Qubits n → ℝ) :
    (toffoliMatrix i j k).mulVec ψ = fun x => ψ (Function.update x k (xor (x k) (x i && x j))) := by
  simp only [toffoliMatrix, ← Matrix.mulVec_mulVec, mulVec_hadamardMatrix, mulVec_cczMatrix]
  exact h_ccz_h_apply i j k hik hjk ψ

/-- Three-wire Toffoli is orientation-reversing on real amplitudes. -/
theorem det_toffoliMatrix_three (i j k : Fin 3) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (toffoliMatrix i j k).det = -1 := by
  simp [toffoliMatrix, det_hadamardMatrix_three, det_cczMatrix_three i j k hij hik hjk]

private lemma cvqcPrivate1_h_apply_coe {n : ℕ} (i : Fin n) (ψ : Qubits n → ℝ) :
    (fun x => (((RealInstr.h i).apply ψ x : ℝ) : ℂ)) =
      (Instr.h i).apply (fun x => (ψ x : ℂ)) := by
  funext x
  cases hx : x i <;>
    simp [RealInstr.apply, Instr.apply, apply1, hMat, hx, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_neg, Complex.ofReal_inv] <;> ring

/-- Real Hadamard and CCZ both preserve the squared Euclidean norm. -/
theorem sum_sq_apply {n : ℕ} (g : RealInstr n) (ψ : Qubits n → ℝ) :
    ∑ x, (g.apply ψ x) ^ 2 = ∑ x, (ψ x) ^ 2 := by
  cases g with
  | h i =>
    have h := runLayered_preserves_born_weight [[.h i]] (fun x => (ψ x : ℂ))
    change (∑ x, ‖(Instr.h i).apply (fun y => (ψ y : ℂ)) x‖ ^ 2) =
      ∑ x, ‖(ψ x : ℂ)‖ ^ 2 at h
    rw [← cvqcPrivate1_h_apply_coe] at h
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using h
  | ccz i j k =>
    apply Finset.sum_congr rfl
    intro x _
    simp only [RealInstr.apply]
    split <;> ring

/-- The real gate as a linear map on its Euclidean amplitude space. -/
noncomputable def toLinearMap {n : ℕ} (g : RealInstr n) :
    EuclideanSpace ℝ (Qubits n) →ₗ[ℝ] EuclideanSpace ℝ (Qubits n) where
  toFun ψ := WithLp.toLp 2 (g.apply ψ.ofLp)
  map_add' ψ φ := by
    apply WithLp.ofLp_injective 2
    funext x
    change g.apply (fun y => ψ.ofLp y + φ.ofLp y) x = g.apply ψ.ofLp x + g.apply φ.ofLp x
    cases g <;> simp only [RealInstr.apply]
    · split <;> ring
    · split <;> ring
  map_smul' a ψ := by
    apply WithLp.ofLp_injective 2
    funext x
    change g.apply (fun y => a * ψ.ofLp y) x = a * g.apply ψ.ofLp x
    cases g <;> simp only [RealInstr.apply]
    · split <;> ring
    · split <;> ring

/-- The continuous linear operator representing a real instruction. -/
noncomputable def toCLM {n : ℕ} (g : RealInstr n) :
    EuclideanSpace ℝ (Qubits n) →L[ℝ] EuclideanSpace ℝ (Qubits n) :=
  g.toLinearMap.toContinuousLinearMap

theorem toCLM_apply {n : ℕ} (g : RealInstr n) (ψ : EuclideanSpace ℝ (Qubits n)) :
    g.toCLM ψ = WithLp.toLp 2 (g.apply ψ.ofLp) :=
  rfl

theorem norm_toCLM_apply {n : ℕ} (g : RealInstr n) (ψ : EuclideanSpace ℝ (Qubits n)) :
    ‖g.toCLM ψ‖ = ‖ψ‖ := by
  have h : ‖g.toCLM ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, toCLM_apply]
    exact sum_sq_apply g ψ.ofLp
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp h

/-- Evaluate a synthesized gate word as one continuous linear map, in circuit order. -/
noncomputable def wordCLM {n : ℕ} (word : List (RealInstr n)) :
    EuclideanSpace ℝ (Qubits n) →L[ℝ] EuclideanSpace ℝ (Qubits n) :=
  match word with
  | [] => ContinuousLinearMap.id ℝ _
  | g :: tail => (wordCLM tail).comp g.toCLM

theorem wordCLM_apply {n : ℕ} (word : List (RealInstr n))
    (ψ : EuclideanSpace ℝ (Qubits n)) :
    wordCLM word ψ = WithLp.toLp 2 (word.foldl (fun v g => g.apply v) ψ.ofLp) := by
  induction word generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    change wordCLM tail (g.toCLM ψ) = _
    rw [ih, toCLM_apply]
    rfl

theorem norm_wordCLM_apply {n : ℕ} (word : List (RealInstr n))
    (ψ : EuclideanSpace ℝ (Qubits n)) : ‖wordCLM word ψ‖ = ‖ψ‖ := by
  induction word generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    change ‖wordCLM tail (g.toCLM ψ)‖ = _
    rw [ih, norm_toCLM_apply]

end RealInstr

/-- Readout of a real Euclidean amplitude vector in the computational basis. -/
noncomputable def realBornReadout {α : Type*} [Fintype α] (ψ : EuclideanSpace ℝ α)
    (read : α → Option Str) (z : Option Str) : ℝ :=
  ∑ x, if read x = z then (ψ.ofLp x) ^ 2 else 0

theorem realBornReadout_tv_le {α : Type*} [Fintype α]
    (ψ φ : EuclideanSpace ℝ α) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (read : α → Option Str) :
    tvDist (realBornReadout ψ read) (realBornReadout φ read) ≤ ‖ψ - φ‖ := by
  let complexState (v : EuclideanSpace ℝ α) (x : α) : ℂ := v.ofLp x
  have hWeight (v : EuclideanSpace ℝ α) : ∑ x, ‖complexState v x‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp only [complexState, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hDiff : Real.sqrt (∑ x, ‖complexState ψ x - complexState φ x‖ ^ 2) = ‖ψ - φ‖ := by
    have hPoint (x : α) : complexState ψ x - complexState φ x = ((ψ - φ).ofLp x : ℂ) :=
      (Complex.ofReal_sub _ _).symm
    simp_rw [hPoint]
    rw [show (∑ x, ‖((ψ - φ).ofLp x : ℂ)‖ ^ 2) = ‖ψ - φ‖ ^ 2 from hWeight _]
    rw [Real.sqrt_sq (norm_nonneg _)]
  have h := tvDist_born_readout_le (complexState ψ) (complexState φ)
    (by rw [hWeight, hψ, one_pow]) (by rw [hWeight, hφ, one_pow]) read
  rw [hDiff] at h
  unfold realBornReadout
  simpa only [complexState, Complex.norm_real, Real.norm_eq_abs, sq_abs] using h

private theorem cvqcPrivate1_wordCLM_append_apply {n : ℕ} (a b : List (RealInstr n))
    (ψ : EuclideanSpace ℝ (Qubits n)) :
    RealInstr.wordCLM (a ++ b) ψ = RealInstr.wordCLM b (RealInstr.wordCLM a ψ) := by
  simp only [RealInstr.wordCLM_apply, List.foldl_append]

private theorem cvqcPrivate1_wordCLM_flatten_apply {n : ℕ} {α : Type*}
    (steps : List (α × List (RealInstr n))) (ψ : EuclideanSpace ℝ (Qubits n)) :
    RealInstr.wordCLM (steps.map Prod.snd).flatten ψ =
      steps.foldl (fun v p => RealInstr.wordCLM p.2 v) ψ := by
  induction steps generalizing ψ with
  | nil => rfl
  | cons p tail ih =>
    simp only [List.map_cons, List.flatten_cons, List.foldl_cons, cvqcPrivate1_wordCLM_append_apply, ih]

private theorem cvqcPrivate1_norm_foldl_of_norm_preserving {E α : Type*} [Norm E]
    (A : α → E → E) (steps : List α)
    (hIso : ∀ p ∈ steps, ∀ v, ‖A p v‖ = ‖v‖) (ψ : E) :
    ‖steps.foldl (fun v p => A p v) ψ‖ = ‖ψ‖ := by
  induction steps generalizing ψ with
  | nil => rfl
  | cons p tail ih =>
    rw [List.foldl_cons, ih (fun q hq => hIso q (List.mem_cons_of_mem p hq))]
    exact hIso p List.mem_cons_self ψ

private abbrev cvqcPrivate1_RealGateOperator (n : ℕ) :=
  EuclideanSpace ℝ (Qubits n) →L[ℝ] EuclideanSpace ℝ (Qubits n)

/-- Assemble locally synthesized H/CCZ words in circuit order. The output-law error
is at most the sum of the operator-norm errors supplied by synthesis. The readout can
forget the shared phase wire and all other workspace. -/
theorem tvDist_real_synthesized_circuit_le {n : ℕ}
    (steps : List (cvqcPrivate1_RealGateOperator n × List (RealInstr n)))
    (ψ : EuclideanSpace ℝ (Qubits n)) (hψ : ‖ψ‖ = 1)
    (hIso : ∀ p ∈ steps, ∀ v, ‖p.1 v‖ = ‖v‖) (read : Qubits n → Option Str) :
    tvDist (realBornReadout (steps.foldl (fun v p => p.1 v) ψ) read)
      (realBornReadout (RealInstr.wordCLM (steps.map Prod.snd).flatten ψ) read) ≤
      (steps.map fun p => ‖p.1 - RealInstr.wordCLM p.2‖).sum := by
  let gates : List (cvqcPrivate1_RealGateOperator n × cvqcPrivate1_RealGateOperator n) :=
    steps.map fun p => (p.1, RealInstr.wordCLM p.2)
  have hIdeal (p : cvqcPrivate1_RealGateOperator n × cvqcPrivate1_RealGateOperator n) (hp : p ∈ gates) : ‖p.1‖ ≤ 1 := by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by rw [hIso q hq, one_mul])
  have hSynth (p : cvqcPrivate1_RealGateOperator n × cvqcPrivate1_RealGateOperator n) (hp : p ∈ gates) : ‖p.2‖ ≤ 1 := by
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hp
    exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one
      (fun v => by rw [RealInstr.norm_wordCLM_apply, one_mul])
  have hCloseness := norm_gateSequence_sub_le gates ψ ψ hψ.le hIdeal hSynth
  simp only [gates, List.foldl_map, List.map_map, sub_self, norm_zero, zero_add] at hCloseness
  rw [← cvqcPrivate1_wordCLM_flatten_apply steps ψ] at hCloseness
  let ideal := steps.foldl (fun v p => p.1 v) ψ
  let word := (steps.map Prod.snd).flatten
  have hNormIdeal : ‖ideal‖ = 1 :=
    (cvqcPrivate1_norm_foldl_of_norm_preserving (fun p : cvqcPrivate1_RealGateOperator n × List (RealInstr n) => p.1)
      steps hIso ψ).trans hψ
  have hNormWord : ‖RealInstr.wordCLM word ψ‖ = 1 :=
    (RealInstr.norm_wordCLM_apply word ψ).trans hψ
  exact (realBornReadout_tv_le ideal (RealInstr.wordCLM word ψ) hNormIdeal hNormWord read).trans
    hCloseness

private theorem cvqcPrivate1_sum_map_le_nsmul_length {α M : Type*} [AddCommMonoid M] [Preorder M]
    [AddLeftMono M] (xs : List α) (f : α → M) (bound : M)
    (h : ∀ x ∈ xs, f x ≤ bound) :
    (xs.map f).sum ≤ xs.length • bound := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, add_nsmul, one_nsmul]
    rw [add_comm (_ • bound) bound]
    exact add_le_add (h x List.mem_cons_self)
      (ih (fun y hy => h y (List.mem_cons_of_mem x hy)))

/-- A per-gate synthesis guarantee yields one H/CCZ word with the accumulated size and error
bounds. A Solovay–Kitaev compiler can supply `hSynthesis` with a length bound at the chosen
operator-norm tolerance. -/
theorem exists_real_synthesized_circuit {n : ℕ}
    (gates : List (cvqcPrivate1_RealGateOperator n)) (ψ : EuclideanSpace ℝ (Qubits n)) (hψ : ‖ψ‖ = 1)
    (hIso : ∀ A ∈ gates, ∀ v, ‖A v‖ = ‖v‖) (read : Qubits n → Option Str)
    (maxLength : ℕ) (tolerance : ℝ)
    (hSynthesis : ∀ A ∈ gates, ∃ word : List (RealInstr n),
      word.length ≤ maxLength ∧ ‖A - RealInstr.wordCLM word‖ ≤ tolerance) :
    ∃ word : List (RealInstr n), word.length ≤ gates.length * maxLength ∧
      tvDist (realBornReadout (gates.foldl (fun v A => A v) ψ) read)
        (realBornReadout (RealInstr.wordCLM word ψ) read) ≤ gates.length * tolerance := by
  have hSelected : ∃ steps : List (cvqcPrivate1_RealGateOperator n × List (RealInstr n)),
      steps.map Prod.fst = gates ∧
      ∀ p ∈ steps, p.2.length ≤ maxLength ∧ ‖p.1 - RealInstr.wordCLM p.2‖ ≤ tolerance := by
    clear hIso
    induction gates with
    | nil => exact ⟨[], rfl, by simp⟩
    | cons A tail ih =>
      obtain ⟨word, hLen, hErr⟩ := hSynthesis A List.mem_cons_self
      obtain ⟨steps, hMap, hBounds⟩ := ih (fun B hB => hSynthesis B (List.mem_cons_of_mem A hB))
      refine ⟨(A, word) :: steps, by simp only [List.map_cons, hMap], ?_⟩
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact ⟨hLen, hErr⟩
      · exact hBounds p hp
  obtain ⟨steps, hAligned, hBounds⟩ := hSelected
  have hLength : steps.length = gates.length := by
    simpa only [List.length_map] using congrArg List.length hAligned
  have hStepIso (p : cvqcPrivate1_RealGateOperator n × List (RealInstr n)) (hp : p ∈ steps)
      (v : EuclideanSpace ℝ (Qubits n)) : ‖p.1 v‖ = ‖v‖ := by
    apply hIso
    rw [← hAligned]
    exact List.mem_map_of_mem hp
  refine ⟨(steps.map Prod.snd).flatten, ?_, ?_⟩
  · simp only [List.length_flatten, List.map_map, Function.comp_def]
    simpa only [hLength, Nat.nsmul_eq_mul] using cvqcPrivate1_sum_map_le_nsmul_length steps
      (fun p => p.2.length) maxLength (fun p hp => (hBounds p hp).1)
  · rw [← hAligned, List.foldl_map, List.length_map]
    refine (tvDist_real_synthesized_circuit_le steps ψ hψ hStepIso read).trans ?_
    simpa only [nsmul_eq_mul] using cvqcPrivate1_sum_map_le_nsmul_length steps
      (fun p => ‖p.1 - RealInstr.wordCLM p.2‖) tolerance (fun p hp => (hBounds p hp).2)


/-- Identify the last qubit as the phase wire of a realified circuit. -/
def phaseWireBasisEquiv (n : ℕ) : Qubits (n + 1) ≃ Qubits n × Bool where
  toFun x := (Fin.init x, x (Fin.last n))
  invFun x := Fin.snoc x.1 x.2
  left_inv := Fin.snoc_init_self
  right_inv x := by simp

/-- A realified target instruction as a Euclidean operator on the enlarged register. -/
noncomputable def realifiedGateCLM {n : ℕ} (g : Instr n) : cvqcPrivate1_RealGateOperator (n + 1) :=
  Matrix.toEuclideanCLM (n := Qubits (n + 1)) (𝕜 := ℝ) ((realifyMatrix (instrMatrix g)).submatrix
    (phaseWireBasisEquiv n) (phaseWireBasisEquiv n))

private noncomputable def cvqcPrivate1_realifiedStateVec {n : ℕ} (ψ : QState n) :
    EuclideanSpace ℝ (Qubits (n + 1)) :=
  WithLp.toLp 2 (realifyState ψ ∘ phaseWireBasisEquiv n)

private theorem cvqcPrivate1_realifiedGateCLM_realifiedStateVec {n : ℕ} (g : Instr n) (ψ : QState n) :
    realifiedGateCLM g (cvqcPrivate1_realifiedStateVec ψ) = cvqcPrivate1_realifiedStateVec (g.apply ψ) := by
  apply WithLp.ofLp_injective 2
  funext x
  let e := phaseWireBasisEquiv n
  let U := realifyMatrix (instrMatrix g)
  change (∑ y, U (e x) (e y) * realifyState ψ (e y)) = realifyState (g.apply ψ) (e x)
  rw [Fintype.sum_equiv e _ (fun p => U (e x) p * realifyState ψ p) (fun _ => rfl)]
  change (U *ᵥ realifyState ψ) (e x) = _
  rw [realifyMatrix_mulVec, instrMatrix_mulVec]

private theorem cvqcPrivate1_norm_sq_realifiedStateVec {n : ℕ} (ψ : QState n) :
    ‖cvqcPrivate1_realifiedStateVec ψ‖ ^ 2 = ∑ x, ‖ψ x‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  change (∑ x, (realifyState ψ (phaseWireBasisEquiv n x)) ^ 2) = _
  rw [Fintype.sum_equiv (phaseWireBasisEquiv n) _ (fun p => (realifyState ψ p) ^ 2)
    (fun _ => rfl), Fintype.sum_prod_type]
  simp only [realifyState_marginal]

private theorem cvqcPrivate1_realifiedStateVec_surjective {n : ℕ} :
    Function.Surjective (@cvqcPrivate1_realifiedStateVec n) := by
  intro v
  let e := phaseWireBasisEquiv n
  refine ⟨fun x => ⟨v.ofLp (e.symm (x, false)), v.ofLp (e.symm (x, true))⟩, ?_⟩
  apply WithLp.ofLp_injective 2
  funext x
  change (if (e x).2 then v.ofLp (e.symm ((e x).1, true))
    else v.ofLp (e.symm ((e x).1, false))) = v.ofLp x
  cases h : e x with
  | mk bits phase =>
    have hx : e.symm (bits, phase) = x := by rw [← h, Equiv.symm_apply_apply]
    cases phase <;> simpa only [Bool.false_eq_true, if_false, if_true] using hx ▸ rfl

theorem norm_realifiedGateCLM_apply {n : ℕ} (g : Instr n)
    (v : EuclideanSpace ℝ (Qubits (n + 1))) : ‖realifiedGateCLM g v‖ = ‖v‖ := by
  obtain ⟨ψ, rfl⟩ := cvqcPrivate1_realifiedStateVec_surjective v
  rw [cvqcPrivate1_realifiedGateCLM_realifiedStateVec]
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [cvqcPrivate1_norm_sq_realifiedStateVec, cvqcPrivate1_norm_sq_realifiedStateVec]
  exact runLayered_preserves_born_weight [[g]] ψ

private theorem cvqcPrivate1_foldl_realifiedLayer {n : ℕ} (l : List (Instr n)) (ψ : QState n) :
    l.foldl (fun v g => realifiedGateCLM g v) (cvqcPrivate1_realifiedStateVec ψ) =
      cvqcPrivate1_realifiedStateVec (runLayer l ψ) := by
  induction l generalizing ψ with
  | nil => rfl
  | cons g l ih =>
    rw [List.foldl_cons, cvqcPrivate1_realifiedGateCLM_realifiedStateVec, ih]
    rfl

private theorem cvqcPrivate1_foldl_realifiedCircuit {n : ℕ} (c : Layered n) (ψ : QState n) :
    (c.flatten.map realifiedGateCLM).foldl (fun v A => A v) (cvqcPrivate1_realifiedStateVec ψ) =
      cvqcPrivate1_realifiedStateVec (runLayered c ψ) := by
  rw [List.foldl_map]
  induction c generalizing ψ with
  | nil => rfl
  | cons l c ih =>
    rw [List.flatten_cons, List.foldl_append, cvqcPrivate1_foldl_realifiedLayer, ih]
    rfl

/-- Read the target's output wires and discard the phase wire. -/
def TargetCircuit.readRealOutput (C : TargetCircuit) (x : Qubits (C.n + 1)) : Option Str :=
  some (List.ofFn fun j => (phaseWireBasisEquiv C.n x).1 (C.outW.get j))

private theorem cvqcPrivate1_realBornReadout_reference (C : TargetCircuit) :
    realBornReadout (cvqcPrivate1_realifiedStateVec (runLayered C.circ (zeroState C.n))) C.readRealOutput =
      C.pushSome := by
  let ψ := runLayered C.circ (zeroState C.n)
  funext z
  have hSum : realBornReadout (cvqcPrivate1_realifiedStateVec ψ) C.readRealOutput z =
      ∑ x : Qubits C.n, if some (List.ofFn fun j => x (C.outW.get j)) = z then ‖ψ x‖ ^ 2 else 0 := by
    unfold realBornReadout
    change (∑ x, if some (List.ofFn fun j => (phaseWireBasisEquiv C.n x).1
      (C.outW.get j)) = z then (realifyState ψ (phaseWireBasisEquiv C.n x)) ^ 2 else 0) = _
    rw [Fintype.sum_equiv (phaseWireBasisEquiv C.n) _ (fun p =>
      if some (List.ofFn fun j => p.1 (C.outW.get j)) = z then (realifyState ψ p) ^ 2 else 0)
      (fun _ => rfl), Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : some (List.ofFn fun j => x (C.outW.get j)) = z
    · simpa only [if_pos hx] using realifyState_marginal ψ x
    · simp only [if_neg hx, Finset.sum_const_zero]
  change realBornReadout (cvqcPrivate1_realifiedStateVec ψ) C.readRealOutput z = C.pushSome z
  rw [hSum]
  cases z with
  | none => simp [TargetCircuit.pushSome]
  | some s =>
    simp only [TargetCircuit.pushSome, Option.some.injEq]
    by_cases hs : ∃ y : Qubits C.outW.length, List.ofFn y = s
    · obtain ⟨y, rfl⟩ := hs
      simp only [List.ofFn_inj, Fintype.sum_ite_eq', TargetCircuit.outputDist]
      congr 1
      funext x
      simp only [funext_iff, ψ]
    · push Not at hs
      simp only [if_neg (hs _), Finset.sum_const_zero]

private theorem cvqcPrivate1_norm_realifiedZero (n : ℕ) : ‖cvqcPrivate1_realifiedStateVec (zeroState n)‖ = 1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [cvqcPrivate1_norm_sq_realifiedStateVec]
  simp [zeroState, apply_ite]

private theorem cvqcPrivate1_ofLp_realifiedZero (n : ℕ) :
    (cvqcPrivate1_realifiedStateVec (zeroState n)).ofLp = fun x => if x = (fun _ => false) then 1 else 0 := by
  let e := phaseWireBasisEquiv n
  funext x
  change realifyState (zeroState n) (e x) = _
  rw [realifyState_zeroState]
  have hE : e (fun _ => false) = ((fun _ => false), false) := rfl
  have hEq : (e x).1 = (fun _ => false) ∧ (e x).2 = false ↔ x = fun _ => false := by
    rw [← Prod.mk.injEq, ← hE, Equiv.apply_eq_iff_eq]
  exact if_congr hEq rfl rfl

/-- An H/CCZ synthesis guarantee for the realified instructions approximates the target's
measured output law from the all-zero input, with one extra phase wire. -/
theorem TargetCircuit.exists_real_compilation (C : TargetCircuit) (maxLength : ℕ) (tolerance : ℝ)
    (hSynthesis : ∀ g ∈ C.circ.flatten, ∃ word : List (RealInstr (C.n + 1)),
      word.length ≤ maxLength ∧ ‖realifiedGateCLM g - RealInstr.wordCLM word‖ ≤ tolerance) :
    ∃ word : List (RealInstr (C.n + 1)), word.length ≤ C.circ.flatten.length * maxLength ∧
      tvDist C.pushSome
        (fun z => ∑ x, if C.readRealOutput x = z then
          (RealInstr.run word (fun _ => false) x) ^ 2 else 0) ≤ C.circ.flatten.length * tolerance := by
  let gates := C.circ.flatten.map realifiedGateCLM
  have hIso (A : cvqcPrivate1_RealGateOperator (C.n + 1)) (hA : A ∈ gates)
      (v : EuclideanSpace ℝ (Qubits (C.n + 1))) : ‖A v‖ = ‖v‖ := by
    obtain ⟨g, _, rfl⟩ := List.mem_map.mp hA
    exact norm_realifiedGateCLM_apply g v
  have hSynth (A : cvqcPrivate1_RealGateOperator (C.n + 1)) (hA : A ∈ gates) :
      ∃ word : List (RealInstr (C.n + 1)),
        word.length ≤ maxLength ∧ ‖A - RealInstr.wordCLM word‖ ≤ tolerance := by
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hA
    exact hSynthesis g hg
  obtain ⟨word, hLength, hTV⟩ := exists_real_synthesized_circuit gates
    (cvqcPrivate1_realifiedStateVec (zeroState C.n)) (cvqcPrivate1_norm_realifiedZero C.n) hIso C.readRealOutput
    maxLength tolerance hSynth
  refine ⟨word, by simpa only [gates, List.length_map] using hLength, ?_⟩
  dsimp only [gates] at hTV
  rw [cvqcPrivate1_foldl_realifiedCircuit, cvqcPrivate1_realBornReadout_reference, RealInstr.wordCLM_apply,
    List.length_map] at hTV
  unfold realBornReadout at hTV
  simpa only [WithLp.ofLp_toLp, cvqcPrivate1_ofLp_realifiedZero, RealInstr.run] using hTV


/-- Split an ambient basis state by an injective choice of acted-on wires. -/
noncomputable def wireSubsetBasisEquiv {m n : ℕ} (wires : Fin m ↪ Fin n) :
    Qubits n ≃ Qubits m × ({j : Fin n // j ∉ Set.range wires} → Bool) := by
  classical
  refine {
    toFun := fun x => (fun j => x (wires j), fun j => x j.1)
    invFun := fun p i => if h : i ∈ Set.range wires then p.1 (Classical.choose h) else p.2 ⟨i,h⟩
    left_inv := ?_
    right_inv := ?_
  }
  · intro x
    funext i
    dsimp only
    split
    · rename_i h
      rw [Classical.choose_spec h]
    · rfl
  · intro p
    apply Prod.ext
    · funext j
      change (if h : wires j ∈ Set.range wires then p.1 (Classical.choose h)
        else p.2 ⟨wires j,h⟩) = p.1 j
      have hj : wires j ∈ Set.range wires := ⟨j, rfl⟩
      rw [dif_pos hj]
      exact congrArg p.1 (wires.injective (Classical.choose_spec hj))
    · funext j
      exact dif_neg j.property

private theorem cvqcPrivate1_wireSubsetBasisEquiv_symm_update {m n : ℕ} (wires : Fin m ↪ Fin n)
    (x : Qubits n) (i : Fin m) (b : Bool) :
    let e := wireSubsetBasisEquiv wires
    e.symm (Function.update (e x).1 i b, (e x).2) = Function.update x (wires i) b := by
  dsimp only
  let e := wireSubsetBasisEquiv wires
  apply e.injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · funext j
    change Function.update (fun j => x (wires j)) i b j =
      Function.update x (wires i) b (wires j)
    by_cases h : j = i
    · subst j
      simp
    · simp only [Function.update_of_ne h, Function.update_of_ne (wires.injective.ne h)]
  · funext j
    change x j.1 = Function.update x (wires i) b j.1
    rw [Function.update_of_ne (fun h => j.property ⟨i, h.symm⟩)]

namespace RealInstr

/-- Rename the acted-on wires along an injection into a larger register. -/
def embed {m n : ℕ} (wires : Fin m ↪ Fin n) : RealInstr m → RealInstr n
  | .h i => .h (wires i)
  | .ccz i j k => .ccz (wires i) (wires j) (wires k)

/-- The real matrix of a single gate. -/
noncomputable def matrix {n : ℕ} : RealInstr n → Matrix (Qubits n) (Qubits n) ℝ
  | .h i => hadamardMatrix i
  | .ccz i j k => cczMatrix i j k

theorem mulVec_matrix {n : ℕ} (g : RealInstr n) (v : Qubits n → ℝ) :
    g.matrix *ᵥ v = g.apply v := by
  cases g
  · apply mulVec_hadamardMatrix
  · apply mulVec_cczMatrix

theorem toEuclideanCLM_matrix {n : ℕ} (g : RealInstr n) :
    Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℝ) g.matrix = g.toCLM := by
  apply ContinuousLinearMap.ext
  intro v
  rw [toCLM_apply]
  change WithLp.toLp 2 (g.matrix *ᵥ v.ofLp) = _
  rw [mulVec_matrix]

/-- Relabeling the instructions agrees with adjoining spectator identities to their matrices. -/
theorem matrix_embed {m n : ℕ} (wires : Fin m ↪ Fin n) (g : RealInstr m) :
    (g.embed wires).matrix = localMatrixWithSpectators (wireSubsetBasisEquiv wires) g.matrix := by
  classical
  apply Matrix.mulVec_injective
  funext v x
  rw [localMatrixWithSpectators_mulVec, mulVec_matrix, mulVec_matrix]
  let e := wireSubsetBasisEquiv wires
  let vSlice (a : Qubits m) := v (e.symm (a, (e x).2))
  change (g.embed wires).apply v x = g.apply vSlice (e x).1
  have hFst (i : Fin m) : (e x).1 i = x (wires i) := rfl
  have hAt : vSlice (e x).1 = v x := congrArg v (e.symm_apply_apply x)
  have hUpdate (i : Fin m) (b : Bool) :
      vSlice (Function.update (e x).1 i b) = v (Function.update x (wires i) b) :=
    congrArg v (cvqcPrivate1_wireSubsetBasisEquiv_symm_update wires x i b)
  cases g <;> simp only [embed, apply, hFst, hAt, hUpdate]

/-- Evaluate the matrix of a real gate word in execution order. -/
noncomputable def wordMatrix {n : ℕ} : List (RealInstr n) → Matrix (Qubits n) (Qubits n) ℝ
  | [] => 1
  | g :: tail => wordMatrix tail * g.matrix

theorem toEuclideanCLM_wordMatrix {n : ℕ} (word : List (RealInstr n)) :
    Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℝ) (wordMatrix word) = wordCLM word := by
  induction word with
  | nil => exact map_one _
  | cons g tail ih =>
    simp only [wordMatrix, map_mul, ih, toEuclideanCLM_matrix]
    rfl

theorem wordMatrix_embed {m n : ℕ} (wires : Fin m ↪ Fin n) (word : List (RealInstr m)) :
    wordMatrix (word.map (embed wires)) =
      localMatrixWithSpectators (wireSubsetBasisEquiv wires) (wordMatrix word) := by
  induction word with
  | nil => exact (localMatrixWithSpectators_one (wireSubsetBasisEquiv wires)).symm
  | cons g tail ih =>
    simp only [List.map_cons, wordMatrix, ih, matrix_embed, localMatrixWithSpectators_mul]

/-- A local H/CCZ synthesis result gives the same error bound on the selected ambient wires. -/
theorem opNorm_embedded_word_error_le {m n : ℕ} (wires : Fin m ↪ Fin n)
    (A : Matrix (Qubits m) (Qubits m) ℝ) (word : List (RealInstr m)) :
    ‖Matrix.toEuclideanCLM (n := Qubits n) (𝕜 := ℝ)
          (localMatrixWithSpectators (wireSubsetBasisEquiv wires) A) -
        wordCLM (word.map (embed wires))‖ ≤
      ‖Matrix.toEuclideanCLM (n := Qubits m) (𝕜 := ℝ) A - wordCLM word‖ := by
  rw [← toEuclideanCLM_wordMatrix, ← toEuclideanCLM_wordMatrix, wordMatrix_embed]
  exact opNorm_sub_localMatrixWithSpectators_le (wireSubsetBasisEquiv wires) A (wordMatrix word)

end RealInstr

/-- Three-wire synthesis suffices for the target output law once each realified instruction
is presented on those wires with identity on the spectators. -/
theorem TargetCircuit.exists_real_compilation_of_three_wire_synthesis
    (C : TargetCircuit) (maxLength : ℕ) (tolerance : ℝ)
    (hLocal : ∀ g ∈ C.circ.flatten, ∃ (wires : Fin 3 ↪ Fin (C.n + 1))
        (A : Matrix (Qubits 3) (Qubits 3) ℝ) (word : List (RealInstr 3)),
      realifiedGateCLM g = Matrix.toEuclideanCLM (n := Qubits (C.n + 1)) (𝕜 := ℝ)
        (localMatrixWithSpectators (wireSubsetBasisEquiv wires) A) ∧
      word.length ≤ maxLength ∧
        ‖Matrix.toEuclideanCLM (n := Qubits 3) (𝕜 := ℝ) A - RealInstr.wordCLM word‖ ≤ tolerance) :
    ∃ word : List (RealInstr (C.n + 1)), word.length ≤ C.circ.flatten.length * maxLength ∧
      tvDist C.pushSome
        (fun z => ∑ x, if C.readRealOutput x = z then
          (RealInstr.run word (fun _ => false) x) ^ 2 else 0) ≤ C.circ.flatten.length * tolerance := by
  apply C.exists_real_compilation maxLength tolerance
  intro g hg
  obtain ⟨wires, A, word, hEmbed, hLength, hError⟩ := hLocal g hg
  refine ⟨word.map (RealInstr.embed wires), by simpa only [List.length_map] using hLength, ?_⟩
  rw [hEmbed]
  exact (RealInstr.opNorm_embedded_word_error_le wires A word).trans hError

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealExactGadgets


/-!
# Exact reversible gates from real Hadamard and CCZ gates

The phase gadget is the square of the quarter turn used in Takeuchi,
*Catalytic Transformation from Computationally Universal to Strictly
Universal Measurement-Based Quantum Computation*, Fig. 3(a) and Appendix B
(arXiv:2312.16433v2). Conjugating its target Toffoli with Hadamards gives CCZ,
so the quarter turn can be written as CCZ followed by Toffoli. The spectator
Hadamards in the displayed circuit cancel. The same figure gives the clean
bit flip via CNOT, controlled Z, and another CNOT between target Hadamards.
-/

set_option autoImplicit false

namespace QSampVerif.RealInstr

open QAlgorithms

/-- Evaluate a real word on an arbitrary amplitude vector. -/
noncomputable def evalWord {n : ℕ} (word : List (RealInstr n)) (ψ : Qubits n → ℝ) : Qubits n → ℝ :=
  word.foldl (fun v g => g.apply v) ψ

theorem evalWord_append {n : ℕ} (a b : List (RealInstr n)) (ψ : Qubits n → ℝ) :
    evalWord (a ++ b) ψ = evalWord b (evalWord a ψ) := List.foldl_append ..

@[simp] theorem evalWord_nil {n : ℕ} (ψ : Qubits n → ℝ) : evalWord [] ψ = ψ := rfl

@[simp] theorem evalWord_singleton {n : ℕ} (g : RealInstr n) (ψ : Qubits n → ℝ) :
    evalWord [g] ψ = g.apply ψ := rfl

theorem wordCLM_eq_evalWord {n : ℕ} (word : List (RealInstr n))
    (ψ : EuclideanSpace ℝ (Qubits n)) :
    wordCLM word ψ = WithLp.toLp 2 (evalWord word ψ.ofLp) := wordCLM_apply word ψ

/-- In a CCZ instruction the three wires are distinct. -/
def DistinctWires {n : ℕ} : RealInstr n → Prop
  | .h _ => True
  | .ccz i j k => i ≠ j ∧ i ≠ k ∧ j ≠ k

private noncomputable def cvqcPrivate2_phaseIf {n : ℕ} (f : Qubits n → Bool) (ψ : Qubits n → ℝ) : Qubits n → ℝ :=
  fun x => if f x then -ψ x else ψ x

private theorem cvqcPrivate2_h_phase_h {n : ℕ} (i : Fin n) (enabled : Qubits n → Bool)
    (hEnabled : ∀ x b, enabled (Function.update x i b) = enabled x) (ψ : Qubits n → ℝ) :
    (RealInstr.h i).apply (cvqcPrivate2_phaseIf (fun x => enabled x && x i) ((RealInstr.h i).apply ψ)) =
      fun x => ψ (Function.update x i (xor (x i) (enabled x))) := by
  funext x
  have hSq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), one_div]
  cases hE : enabled x <;> cases hi : x i <;>
    simp [RealInstr.apply, cvqcPrivate2_phaseIf, hEnabled, Function.update_idem, hE, hi]
  all_goals
    ring_nf
    rw [hSq]
    ring

private theorem cvqcPrivate2_update_of_value {n : ℕ} (x : Qubits n) (i : Fin n) (b : Bool) (h : x i = b) :
    Function.update x i b = x := by
  rw [← h, Function.update_eq_self]

private theorem cvqcPrivate2_h_involutive {n : ℕ} (i : Fin n) : Function.Involutive (RealInstr.h i).apply := by
  intro ψ
  have h := cvqcPrivate2_h_phase_h i (fun _ => false) (fun _ _ => rfl) ψ
  have hPhase : cvqcPrivate2_phaseIf (fun _ => false) ((RealInstr.h i).apply ψ) = (RealInstr.h i).apply ψ := by
    funext x
    simp [cvqcPrivate2_phaseIf]
  simp only [Bool.false_and, hPhase, Bool.xor_false, Function.update_eq_self] at h
  exact h

/-- Every elementary real instruction is its own inverse. -/
theorem apply_involutive {n : ℕ} (g : RealInstr n) : Function.Involutive g.apply := by
  cases g with
  | h i => exact cvqcPrivate2_h_involutive i
  | ccz i j k =>
    intro ψ
    funext x
    by_cases h : (x i && x j && x k) = true <;> simp [apply, h]

/-- The reverse gate list uncomputes any real word. -/
theorem evalWord_reverse_after {n : ℕ} (c : List (RealInstr n)) (ψ : Qubits n → ℝ) :
    evalWord c.reverse (evalWord c ψ) = ψ := by
  induction c generalizing ψ with
  | nil => rfl
  | cons g tail ih =>
    rw [List.reverse_cons, evalWord_append, evalWord_singleton]
    change g.apply (evalWord tail.reverse (evalWord tail (g.apply ψ))) = ψ
    rw [ih, apply_involutive g]

/-- A Hadamard and a distinct-wire CCZ implement Toffoli. -/
def ccxWord {n : ℕ} (i j k : Fin n) : List (RealInstr n) := [.h k, .ccz i j k, .h k]

theorem ccxWord_apply {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : Qubits n → ℝ) :
    evalWord (ccxWord i j k) ψ = fun x => ψ (Function.update x k (xor (x k) (x i && x j))) :=
  h_ccz_h_apply i j k hik hjk ψ

private def cvqcPrivate2_quarterTurnWord {n : ℕ} (i j a : Fin n) : List (RealInstr n) :=
  .ccz i j a :: ccxWord i j a

private theorem cvqcPrivate2_quarterTurnWord_apply {n : ℕ} (i j a : Fin n) (hia : i ≠ a) (hja : j ≠ a)
    (ψ : Qubits n → ℝ) : evalWord (cvqcPrivate2_quarterTurnWord i j a) ψ =
      fun x => if x i && x j then
        (if x a then ψ (Function.update x a false) else -ψ (Function.update x a true))
      else ψ x := by
  change evalWord (ccxWord i j a) ((RealInstr.ccz i j a).apply ψ) = _
  rw [ccxWord_apply i j a hia hja]
  funext x
  cases hi : x i <;> cases hj : x j <;> cases ha : x a <;>
    simp [RealInstr.apply, Function.update_of_ne hia, Function.update_of_ne hja,
      hi, hj, cvqcPrivate2_update_of_value x a _ ha]

/-- Controlled Z from H and CCZ. The borrowed wire `a` can hold an arbitrary state. -/
def czWord {n : ℕ} (i j a : Fin n) : List (RealInstr n) :=
  cvqcPrivate2_quarterTurnWord i j a ++ cvqcPrivate2_quarterTurnWord i j a

theorem czWord_apply {n : ℕ} (i j a : Fin n) (hia : i ≠ a) (hja : j ≠ a)
    (ψ : Qubits n → ℝ) : evalWord (czWord i j a) ψ = fun x => if x i && x j then -ψ x else ψ x := by
  rw [czWord, evalWord_append, cvqcPrivate2_quarterTurnWord_apply i j a hia hja,
    cvqcPrivate2_quarterTurnWord_apply i j a hia hja]
  funext x
  cases hi : x i <;> cases hj : x j <;> cases ha : x a <;>
    simp [Function.update_of_ne hia, Function.update_of_ne hja, Function.update_idem,
      hi, hj, cvqcPrivate2_update_of_value x a _ ha]

/-- CNOT from H and CCZ. The borrowed wire is preserved for every input. -/
def cxWord {n : ℕ} (i j a : Fin n) : List (RealInstr n) := [.h j] ++ czWord i j a ++ [.h j]

theorem cxWord_apply {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (ψ : Qubits n → ℝ) :
    evalWord (cxWord i j a) ψ = fun x => ψ (Function.update x j (xor (x j) (x i))) := by
  simp only [cxWord, evalWord_append, evalWord_singleton, czWord_apply i j a hia hja]
  exact cvqcPrivate2_h_phase_h j (fun x => x i) (fun x b => Function.update_of_ne hij b x) ψ

private theorem cvqcPrivate2_cx_cz_cx_apply {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a)
    (ψ : Qubits n → ℝ) :
    evalWord (cxWord i j a ++ czWord i j a ++ cxWord i j a) ψ = cvqcPrivate2_phaseIf (fun x => !x j && x i) ψ := by
  simp only [evalWord_append, cxWord_apply i j a hij hia hja, czWord_apply i j a hia hja]
  funext x
  cases hi : x i <;> cases hj : x j <;>
    simp [cvqcPrivate2_phaseIf, Function.update_of_ne hij, Function.update_idem, hi, hj, cvqcPrivate2_update_of_value x j _ hj]

/-- An X gate on `i` when `z` is clean, with a borrowed wire `a` of arbitrary state. -/
def xWord {n : ℕ} (i z a : Fin n) : List (RealInstr n) :=
  [.h i] ++ (cxWord i z a ++ czWord i z a ++ cxWord i z a) ++ [.h i]

/-- On the full register, the circuit flips `i` exactly when wire `z` is zero. -/
theorem xWord_apply {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a)
    (ψ : Qubits n → ℝ) :
    evalWord (xWord i z a) ψ = fun x => ψ (Function.update x i (xor (x i) (!x z))) := by
  rw [xWord, evalWord_append, evalWord_append, evalWord_singleton, evalWord_singleton,
    cvqcPrivate2_cx_cz_cx_apply i z a hiz hia hza]
  exact cvqcPrivate2_h_phase_h i (fun x => !x z) (fun x b => by simp [Function.update_of_ne hiz.symm]) ψ

/-- When the amplitudes are supported on `z = 0`, this is exactly an unconditional X gate. -/
theorem xWord_apply_clean {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a)
    (ψ : Qubits n → ℝ) (hClean : ∀ x, x z = true → ψ x = 0) :
    evalWord (xWord i z a) ψ = fun x => ψ (Function.update x i (!x i)) := by
  rw [xWord_apply i z a hiz hia hza]
  funext x
  cases hz : x z
  · cases x i <;> rfl
  · have hx : (Function.update x i (!x i)) z = true := by
      rw [Function.update_of_ne hiz.symm, hz]
    simp [hClean _ hz, hClean _ hx, Function.update_eq_self]

/-- The clean Z phase is obtained by a Hadamard on either side of the clean X gate. -/
def zWord {n : ℕ} (i z a : Fin n) : List (RealInstr n) := [.h i] ++ xWord i z a ++ [.h i]

theorem zWord_apply {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a)
    (ψ : Qubits n → ℝ) :
    evalWord (zWord i z a) ψ = fun x => if !x z && x i then -ψ x else ψ x := by
  have hc := cvqcPrivate2_h_phase_h i (fun x => !x z) (fun x b => by simp [Function.update_of_ne hiz.symm])
    ((RealInstr.h i).apply ψ)
  rw [cvqcPrivate2_h_involutive i] at hc
  have h := congrArg (RealInstr.h i).apply hc
  rw [cvqcPrivate2_h_involutive i] at h
  rw [zWord, evalWord_append, evalWord_append, evalWord_singleton, evalWord_singleton,
    xWord_apply i z a hiz hia hza]
  exact h.symm

@[simp] theorem ccxWord_length {n : ℕ} (i j a : Fin n) : (ccxWord i j a).length = 3 := rfl
@[simp] theorem czWord_length {n : ℕ} (i j a : Fin n) : (czWord i j a).length = 8 := rfl
@[simp] theorem cxWord_length {n : ℕ} (i j a : Fin n) : (cxWord i j a).length = 10 := rfl
@[simp] theorem xWord_length {n : ℕ} (i z a : Fin n) : (xWord i z a).length = 30 := rfl
@[simp] theorem zWord_length {n : ℕ} (i z a : Fin n) : (zWord i z a).length = 32 := rfl

theorem ccxWord_distinct {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    ∀ g ∈ ccxWord i j a, g.DistinctWires := by
  simp [ccxWord, DistinctWires, hij, hia, hja]

theorem czWord_distinct {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    ∀ g ∈ czWord i j a, g.DistinctWires := by
  simp [czWord, cvqcPrivate2_quarterTurnWord, ccxWord, DistinctWires, hij, hia, hja]

theorem cxWord_distinct {n : ℕ} (i j a : Fin n) (hij : i ≠ j) (hia : i ≠ a) (hja : j ≠ a) :
    ∀ g ∈ cxWord i j a, g.DistinctWires := by
  simp [cxWord, czWord, cvqcPrivate2_quarterTurnWord, ccxWord, DistinctWires, hij, hia, hja]

theorem xWord_distinct {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a) :
    ∀ g ∈ xWord i z a, g.DistinctWires := by
  simp [xWord, cxWord, czWord, cvqcPrivate2_quarterTurnWord, ccxWord, DistinctWires, hiz, hia, hza]

theorem zWord_distinct {n : ℕ} (i z a : Fin n) (hiz : i ≠ z) (hia : i ≠ a) (hza : z ≠ a) :
    ∀ g ∈ zWord i z a, g.DistinctWires := by
  simp [zWord, xWord, cxWord, czWord, cvqcPrivate2_quarterTurnWord, ccxWord, DistinctWires, hiz, hia, hza]

open scoped Matrix

theorem mulVec_wordMatrix {n : ℕ} (word : List (RealInstr n)) (v : Qubits n → ℝ) :
    wordMatrix word *ᵥ v = evalWord word v := by
  induction word generalizing v with
  | nil => simp [wordMatrix]
  | cons g word ih =>
    change (wordMatrix word * g.matrix) *ᵥ v = evalWord word (g.apply v)
    rw [← Matrix.mulVec_mulVec, mulVec_matrix, ih]

theorem wordMatrix_append {n : ℕ} (a b : List (RealInstr n)) :
    wordMatrix (a ++ b) = wordMatrix b * wordMatrix a := by
  induction a with
  | nil => simp [wordMatrix]
  | cons g a ih =>
    simp only [List.cons_append, wordMatrix, ih, Matrix.mul_assoc]

@[simp] theorem matrix_conjTranspose {n : ℕ} (g : RealInstr n) : g.matrixᴴ = g.matrix := by
  ext x y
  cases g with
  | h i =>
    simp only [Matrix.conjTranspose_apply, star_trivial, matrix, hadamardMatrix, Matrix.submatrix_apply,
      Matrix.blockDiagonal_apply, Equiv.funSplitAt_apply]
    let a := fun z : {j : Fin n // j ≠ i} => x z.1
    let b := fun z : {j : Fin n // j ≠ i} => y z.1
    by_cases h : a = b
    · rw [if_pos h, if_pos h.symm]
      change (if y i && x i then -((Real.sqrt 2)⁻¹) else (Real.sqrt 2)⁻¹) =
        (if x i && y i then -((Real.sqrt 2)⁻¹) else (Real.sqrt 2)⁻¹)
      rw [Bool.and_comm]
    · rw [if_neg h, if_neg (Ne.symm h)]
  | ccz i j k =>
    simp only [Matrix.conjTranspose_apply, star_trivial, matrix]
    by_cases h : x = y
    · subst y
      rfl
    · rw [cczMatrix, Matrix.diagonal_apply_ne _ h, Matrix.diagonal_apply_ne _ (Ne.symm h)]

theorem wordMatrix_reverse {n : ℕ} (word : List (RealInstr n)) :
    wordMatrix word.reverse = (wordMatrix word)ᴴ := by
  induction word with
  | nil => simp [wordMatrix]
  | cons g word ih =>
    rw [List.reverse_cons, wordMatrix_append, ih]
    change (1 * g.matrix) * (wordMatrix word)ᴴ = (wordMatrix word * g.matrix)ᴴ
    rw [Matrix.conjTranspose_mul, matrix_conjTranspose, one_mul]

theorem wordMatrix_reverse_mul {n : ℕ} (word : List (RealInstr n)) :
    wordMatrix word.reverse * wordMatrix word = 1 := by
  apply Matrix.mulVec_injective
  funext v
  rw [← Matrix.mulVec_mulVec, mulVec_wordMatrix, mulVec_wordMatrix, Matrix.one_mulVec,
    evalWord_reverse_after]

theorem wordMatrix_mul_reverse {n : ℕ} (word : List (RealInstr n)) :
    wordMatrix word * wordMatrix word.reverse = 1 := by
  simpa using wordMatrix_reverse_mul word.reverse

end QSampVerif.RealInstr

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeCircuitAdjoint


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate3_apply1_comp {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 A i (apply1 B i ψ) = apply1 (A * B) i ψ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

private theorem cvqcPrivate3_apply1_identity {n : ℕ} (i : Fin n) (ψ : QState n) : apply1 1 i ψ = ψ := by
  funext x
  simp [apply1, Matrix.one_apply]

private theorem cvqcPrivate3_runLayer_append {n : ℕ} (u v : List (Instr n)) (ψ : QState n) :
    runLayer (u ++ v) ψ = runLayer v (runLayer u ψ) := List.foldl_append

theorem repeatedOneWire {n : ℕ} (g : Instr n) (M : Matrix Bool Bool ℂ)
    (i : Fin n) (h : g.apply = apply1 M i) (k : ℕ) (ψ : QState n) :
    runLayer (List.replicate k g) ψ = apply1 (M ^ k) i ψ := by
  induction k generalizing ψ with
  | zero => simp [runLayer, cvqcPrivate3_apply1_identity]
  | succ k ih =>
    simp only [List.replicate_succ, runLayer, List.foldl_cons, h]
    rw [show List.foldl (fun st g' => Instr.apply g' st) (apply1 M i ψ) (List.replicate k g) =
      runLayer (List.replicate k g) (apply1 M i ψ) from rfl, ih, cvqcPrivate3_apply1_comp, pow_succ]

/-- An exact inverse word in the published Clifford+T gate set. Each inverse uses
at most seven ordinary instructions. -/
def inverseInstruction {n : ℕ} : Instr n → List (Instr n)
  | .h i => [.h i]
  | .s i => List.replicate 3 (.s i)
  | .t i => List.replicate 7 (.t i)
  | .x i => [.x i]
  | .cnot i j h => [.cnot i j h]

private theorem cvqcPrivate3_hMat_sq : hMat ^ 2 = 1 := by
  rw [show hMat = hadamard by
    ext a b
    cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv], pow_two]
  exact hadamard_mul_self

private theorem cvqcPrivate3_xMat_sq : xMat ^ 2 = 1 := by
  rw [pow_two]
  ext a b
  cases a <;> cases b <;> simp [xMat, Matrix.mul_apply]

private theorem cvqcPrivate3_sMat_four : sMat ^ 4 = 1 := by
  have h : sMat = Matrix.diagonal fun b : Bool => if b then Complex.I else 1 := by
    ext a b
    cases a <;> cases b <;> simp [sMat]
  have hI : Complex.I ^ 4 = 1 := by
    rw [show 4 = 2 * 2 by decide, pow_mul, Complex.I_sq]
    norm_num
  rw [h, Matrix.diagonal_pow]
  ext a b
  cases a <;> cases b <;> simp [hI]

private theorem cvqcPrivate3_tMat_eight : tMat ^ 8 = 1 := by
  have h : tMat = Matrix.diagonal fun b : Bool => if b then eighthRoot else 1 := by
    ext a b
    cases a <;> cases b <;> simp [tMat, eighthRoot]
  have hT : eighthRoot ^ 8 = 1 := by
    rw [show 8 = 4 * 2 by decide, pow_mul, eighthRoot_four]
    norm_num
  rw [h, Matrix.diagonal_pow]
  ext a b
  cases a <;> cases b <;> simp [hT]

theorem inverseInstruction_run {n : ℕ} (g : Instr n) (ψ : QState n) :
    runLayer (inverseInstruction g) (g.apply ψ) = ψ := by
  have hOne (g' : Instr n) (M : Matrix Bool Bool ℂ) (i : Fin n)
      (hg : g'.apply = apply1 M i) (k : ℕ) (hM : M ^ (k + 1) = 1) :
      runLayer (List.replicate k g') (g'.apply ψ) = ψ := by
    rw [hg, repeatedOneWire g' M i hg, cvqcPrivate3_apply1_comp, ← pow_succ, hM, cvqcPrivate3_apply1_identity]
  cases g with
  | h i => exact hOne (.h i) hMat i rfl 1 cvqcPrivate3_hMat_sq
  | s i => exact hOne (.s i) sMat i rfl 3 cvqcPrivate3_sMat_four
  | t i => exact hOne (.t i) tMat i rfl 7 cvqcPrivate3_tMat_eight
  | x i => exact hOne (.x i) xMat i rfl 1 cvqcPrivate3_xMat_sq
  | cnot i j h =>
    change cnotState i j h (cnotState i j h ψ) = ψ
    let flip (x : Qubits n) := Function.update x j (xor (x j) (x i))
    funext x
    change ψ (flip (flip x)) = ψ x
    apply congrArg ψ
    funext k
    by_cases hk : k = j
    · subst k
      simp only [flip, Function.update_self, Function.update_of_ne h]
      cases x j <;> cases x i <;> rfl
    · simp [flip, Function.update_of_ne hk]

/-- Reverse the original instruction order and serialize every inverse into singleton
layers, even if the original instructions were packaged in overlapping layers. -/
def inverseNativeCircuit {n : ℕ} (c : Layered n) : Layered n :=
  singletonLayers [(c.flatten.reverse.flatMap inverseInstruction)]

theorem native_embedCircuit_append {n m : ℕ} (e : Fin n ↪ Fin m) (c d : Layered n) :
    Steane.embedCircuit e (c++d) = Steane.embedCircuit e c ++ Steane.embedCircuit e d :=
  List.map_append ..

theorem native_embedCircuit_trans {n m k : ℕ} (e : Fin n ↪ Fin m) (f : Fin m ↪ Fin k) (c : Layered n) :
    Steane.embedCircuit f (Steane.embedCircuit e c) = Steane.embedCircuit (e.trans f) c := by
  have h : (Steane.embedInstr f ∘ Steane.embedInstr e) = Steane.embedInstr (e.trans f) := by
    funext g
    cases g <;> rfl
  simp only [Steane.embedCircuit,List.map_map]
  apply congrArg (fun g => c.map g)
  funext l
  change (l.map (Steane.embedInstr e)).map (Steane.embedInstr f) = _
  rw [List.map_map,h]

theorem native_embedCircuit_singletonLayers {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    Steane.embedCircuit e (singletonLayers c) = singletonLayers (Steane.embedCircuit e c) := by
  have h : (Steane.embedCircuit e c).flatten = c.flatten.map (Steane.embedInstr e) := by
    simp only [Steane.embedCircuit,← List.map_flatten]
  simp only [singletonLayers,Steane.embedCircuit,List.map_map,
    show (c.map (List.map (Steane.embedInstr e))).flatten = _ from h]
  rfl

/-- Reversing a native circuit preserves the placement of every
original instruction, including its inverse phase powers. -/
theorem inverseNativeCircuit_embed {n m : ℕ} (e : Fin n ↪ Fin m) (c : Layered n) :
    inverseNativeCircuit (Steane.embedCircuit e c) = Steane.embedCircuit e (inverseNativeCircuit c) := by
  have hInstr (g : Instr n) :
      inverseInstruction (Steane.embedInstr e g) = (inverseInstruction g).map (Steane.embedInstr e) := by
    cases g <;> simp [inverseInstruction,Steane.embedInstr]
  have hWord (w : List (Instr n)) :
      (w.map (Steane.embedInstr e)).flatMap inverseInstruction = (w.flatMap inverseInstruction).map (Steane.embedInstr e) := by
    induction w with
    | nil => rfl
    | cons g w ih => simp only [List.map_cons,List.flatMap_cons,List.map_append,hInstr,ih]
  rw [inverseNativeCircuit,inverseNativeCircuit,native_embedCircuit_singletonLayers]
  congr 2
  change ((c.map (List.map (Steane.embedInstr e))).flatten.reverse.flatMap inverseInstruction) =
    (c.flatten.reverse.flatMap inverseInstruction).map (Steane.embedInstr e)
  rw [← List.map_flatten,← List.map_reverse,hWord]

private theorem cvqcPrivate3_inverseWord_run {n : ℕ} (w : List (Instr n)) (ψ : QState n) :
    runLayer (w.reverse.flatMap inverseInstruction) (runLayer w ψ) = ψ := by
  induction w generalizing ψ with
  | nil => rfl
  | cons g w ih =>
    simp only [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, cvqcPrivate3_runLayer_append]
    change runLayer (inverseInstruction g)
      (runLayer (w.reverse.flatMap inverseInstruction) (runLayer w (g.apply ψ))) = ψ
    rw [ih, inverseInstruction_run]

theorem inverseNativeCircuit_run {n : ℕ} (c : Layered n) (ψ : QState n) :
    runLayered (inverseNativeCircuit c) (runLayered c ψ) = ψ := by
  rw [inverseNativeCircuit, singletonLayers_run, runLayered_eq_runLayer_flatten c]
  exact cvqcPrivate3_inverseWord_run c.flatten ψ

theorem inverseNativeCircuit_layerOk {n : ℕ} (c : Layered n) :
    ∀ l ∈ inverseNativeCircuit c, LayerOk l := singletonLayers_layerOk _

theorem inverseNativeCircuit_numInstr_le {n : ℕ} (c : Layered n) :
    numInstr (inverseNativeCircuit c) ≤ 7 * numInstr c := by
  have h (w : List (Instr n)) : (w.flatMap inverseInstruction).length ≤ 7 * w.length := by
    induction w with
    | nil => simp
    | cons g w ih =>
      have hg : (inverseInstruction g).length ≤ 7 := by cases g <;> norm_num [inverseInstruction]
      simp only [List.flatMap_cons, List.length_append, List.length_cons]
      omega
  rw [inverseNativeCircuit, singletonLayers_numInstr]
  change (c.flatten.reverse.flatMap inverseInstruction).length ≤ 7 * (c.map List.length).sum
  simpa only [List.length_reverse, List.length_flatten] using h c.flatten.reverse

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeGateEncoding


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

private noncomputable def cvqcPrivate4_eighthPhase : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private theorem cvqcPrivate4_eighthPhase_pow_four : cvqcPrivate4_eighthPhase ^ 4 = -1 := by
  rw [cvqcPrivate4_eighthPhase, ← Complex.exp_nat_mul]
  rw [show (↑(4 : ℕ) : ℂ) * (Complex.I * Real.pi / 4) = Real.pi * Complex.I by push_cast; ring]
  exact Complex.exp_pi_mul_I

private theorem cvqcPrivate4_eighthPhase_pow_sixteen : cvqcPrivate4_eighthPhase ^ 16 = 1 := by
  rw [show (16 : ℕ) = 4 * 4 by decide, pow_mul, cvqcPrivate4_eighthPhase_pow_four]
  norm_num

private theorem cvqcPrivate4_runLayer_append_native {n : ℕ} (xs ys : List (Instr n)) (ψ : QState n) :
    runLayer (xs ++ ys) ψ = runLayer ys (runLayer xs ψ) := List.foldl_append ..

private theorem cvqcPrivate4_phaseGate_apply {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.t i).apply ψ x = (if x i then cvqcPrivate4_eighthPhase else 1) * ψ x := by
  change apply1 tMat i ψ x = _
  unfold apply1
  rw [Finset.sum_eq_single (x i)]
  · simp [tMat, cvqcPrivate4_eighthPhase, Function.update_eq_self]
  · intro k _ hk
    simp [tMat, Ne.symm hk]
  · simp

private theorem cvqcPrivate4_run_phaseGatePow {n : ℕ} (i : Fin n) (k : ℕ) (ψ : QState n) (x : Qubits n) :
    runLayer (List.replicate k (Instr.t i)) ψ x = (if x i then cvqcPrivate4_eighthPhase ^ k else 1) * ψ x := by
  induction k generalizing ψ with
  | zero => simp [runLayer]
  | succ k ih =>
    rw [List.replicate_succ]
    change runLayer (List.replicate k (Instr.t i)) ((Instr.t i).apply ψ) x = _
    rw [ih, cvqcPrivate4_phaseGate_apply]
    cases x i <;> simp [pow_succ, mul_assoc]

theorem runFourPhaseGates {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer (List.replicate 4 (Instr.t i)) ψ x = (if x i then -1 else 1) * ψ x := by
  rw [cvqcPrivate4_run_phaseGatePow,cvqcPrivate4_eighthPhase_pow_four]

private def cvqcPrivate4_parityPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : ℕ) : List (Instr n) :=
  [.cnot i j hij] ++ List.replicate k (.t j) ++ [.cnot i j hij]

private theorem cvqcPrivate4_run_parityPair {n : ℕ} (i j : Fin n) (hij : i ≠ j) (k : ℕ)
    (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate4_parityPair i j hij k) ψ x = (if xor (x j) (x i) then cvqcPrivate4_eighthPhase ^ k else 1) * ψ x := by
  rw [cvqcPrivate4_parityPair, cvqcPrivate4_runLayer_append_native, cvqcPrivate4_runLayer_append_native]
  change runLayer (List.replicate k (.t j)) ((Instr.cnot i j hij).apply ψ)
    (Function.update x j (xor (x j) (x i))) = _
  rw [cvqcPrivate4_run_phaseGatePow]
  simp only [Instr.apply, cnotState, Function.update_self, Function.update_of_ne hij, Function.update_idem]
  cases x i <;> cases hJ : x j <;>
    simp [hJ, show ∀ b : Bool, x j = b → Function.update x j b = x from fun b hb => by
      rw [← hb, Function.update_eq_self]]

private def cvqcPrivate4_parityTriple {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k) : List (Instr n) :=
  [.cnot i k hik, .cnot j k hjk, .t k, .cnot j k hjk, .cnot i k hik]

private theorem cvqcPrivate4_run_parityTriple {n : ℕ} (i j k : Fin n) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : QState n) (x : Qubits n) :
    runLayer (cvqcPrivate4_parityTriple i j k hik hjk) ψ x =
      (if xor (xor (x k) (x i)) (x j) then cvqcPrivate4_eighthPhase else 1) * ψ x := by
  let f (a : Fin n) (s : Qubits n) := Function.update s k (xor (s k) (s a))
  change (Instr.t k).apply ((Instr.cnot j k hjk).apply ((Instr.cnot i k hik).apply ψ))
    (f j (f i x)) = _
  rw [cvqcPrivate4_phaseGate_apply]
  change (if f j (f i x) k then cvqcPrivate4_eighthPhase else 1) * ψ (f i (f j (f j (f i x)))) = _
  simp only [f, Function.update_self, Function.update_of_ne hik, Function.update_of_ne hjk,
    Function.update_idem]
  cases x i <;> cases x j <;> cases hK : x k <;>
    simp [hK, show ∀ b : Bool, x k = b → Function.update x k b = x from fun b hb => by
      rw [← hb, Function.update_eq_self]]

/-- Clifford+T translation of CCZ using the three single bits, their three pair
parities with inverse T phases, and the triple parity. Every parity is uncomputed. -/
def nativeCCZWord {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : List (Instr n) :=
  [.t i, .t j, .t k] ++ cvqcPrivate4_parityPair i j hij 7 ++ cvqcPrivate4_parityPair i k hik 7 ++
    cvqcPrivate4_parityPair j k hjk 7 ++ cvqcPrivate4_parityTriple i j k hik hjk

theorem nativeCCZWord_length {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    (nativeCCZWord i j k hij hik hjk).length = 35 := rfl

private theorem cvqcPrivate4_run_three_phaseGates {n : ℕ} (i j k : Fin n) (ψ : QState n) (x : Qubits n) :
    runLayer [.t i, .t j, .t k] ψ x =
      (if x k then cvqcPrivate4_eighthPhase else 1) * ((if x j then cvqcPrivate4_eighthPhase else 1) *
        ((if x i then cvqcPrivate4_eighthPhase else 1) * ψ x)) := by
  change (Instr.t k).apply ((Instr.t j).apply ((Instr.t i).apply ψ)) x = _
  rw [cvqcPrivate4_phaseGate_apply, cvqcPrivate4_phaseGate_apply, cvqcPrivate4_phaseGate_apply]

/-- Exact action of the translated CCZ on arbitrary complex amplitudes, including
inputs entangled with other wires of the circuit. -/
theorem run_nativeCCZWord {n : ℕ} (i j k : Fin n) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (ψ : QState n) (x : Qubits n) :
    runLayer (nativeCCZWord i j k hij hik hjk) ψ x = if x i && x j && x k then -ψ x else ψ x := by
  simp only [nativeCCZWord, cvqcPrivate4_runLayer_append_native, cvqcPrivate4_run_parityPair, cvqcPrivate4_run_parityTriple, cvqcPrivate4_run_three_phaseGates]
  cases x i <;> cases x j <;> cases x k <;> simp
  all_goals
    ring_nf
    simp [cvqcPrivate4_eighthPhase_pow_four, cvqcPrivate4_eighthPhase_pow_sixteen]

/-- Encode one native gate in the Clifford+T model of prover circuits. The distinct-wire
condition of a legal CCZ supplies the well-formed CNOT instructions. -/
def nativeGateWord {n : ℕ} (g : RealInstr n) : List (Instr n) :=
  match g with
  | .h i => [.h i]
  | .ccz i j k => if h : i ≠ j ∧ i ≠ k ∧ j ≠ k then nativeCCZWord i j k h.1 h.2.1 h.2.2 else []

private theorem cvqcPrivate4_nativeGateWord_embed {n m : ℕ} (e : Fin n ↪ Fin m) (g : RealInstr n) :
    nativeGateWord (g.embed e) = (nativeGateWord g).map (Steane.embedInstr e) := by
  cases g with
  | h i => rfl
  | ccz i j k =>
    have hEq : (e i ≠ e j ∧ e i ≠ e k ∧ e j ≠ e k) ↔ (i ≠ j ∧ i ≠ k ∧ j ≠ k) :=
      by simp only [e.injective.ne_iff]
    by_cases h : i ≠ j ∧ i ≠ k ∧ j ≠ k
    · simp [RealInstr.embed, nativeGateWord, dif_pos h, dif_pos (hEq.mpr h),
        nativeCCZWord, cvqcPrivate4_parityPair, cvqcPrivate4_parityTriple, Steane.embedInstr]
    · simp [RealInstr.embed, nativeGateWord, dif_neg h]

theorem nativeGateWord_length {n : ℕ} (g : RealInstr n) : (nativeGateWord g).length ≤ 35 := by
  cases g with
  | h => simp [nativeGateWord]
  | ccz => simp only [nativeGateWord]; split <;> simp [nativeCCZWord_length]

theorem runLayer_nativeGateWord {n : ℕ} (g : RealInstr n) (hg : g.DistinctWires)
    (ψ : Qubits n → ℝ) :
    runLayer (nativeGateWord g) (fun x => (ψ x : ℂ)) = fun x => (g.apply ψ x : ℂ) := by
  funext x
  cases g with
  | h i =>
    change apply1 hMat i (fun x => (ψ x : ℂ)) x = _
    cases hx : x i <;> simp [apply1, hMat, RealInstr.apply, hx] <;> ring
  | ccz i j k =>
    have h : i ≠ j ∧ i ≠ k ∧ j ≠ k := hg
    rw [nativeGateWord, dif_pos h, run_nativeCCZWord]
    by_cases hx : (x i && x j && x k) = true <;> simp [RealInstr.apply, hx]

/-- Put the native H/CCZ gates into the published layered prover instruction model. -/
def nativeLayeredWord {n : ℕ} (word : List (RealInstr n)) : Layered n :=
  singletonLayers [word.flatMap nativeGateWord]

/-- Translation from real gates to the prover gate set commutes with relocation. -/
theorem nativeLayeredWord_embed {n m : ℕ} (e : Fin n ↪ Fin m) (word : List (RealInstr n)) :
    nativeLayeredWord (word.map (RealInstr.embed e)) =
      Steane.embedCircuit e (nativeLayeredWord word) := by
  have hw : (word.map (RealInstr.embed e)).flatMap nativeGateWord =
      (word.flatMap nativeGateWord).map (Steane.embedInstr e) := by
    rw [List.flatMap_map, List.map_flatMap]
    exact List.flatMap_congr (fun g _ => cvqcPrivate4_nativeGateWord_embed e g)
  simp [nativeLayeredWord, hw, Steane.embedCircuit, singletonLayers, List.map_map, Function.comp_def]

theorem nativeLayeredWord_valid {n : ℕ} (word : List (RealInstr n)) :
    ∀ l ∈ nativeLayeredWord word, LayerOk l := singletonLayers_layerOk _

theorem nativeLayeredWord_numInstr {n : ℕ} (word : List (RealInstr n)) :
    numInstr (nativeLayeredWord word) ≤ 35 * word.length := by
  rw [nativeLayeredWord, singletonLayers_numInstr]
  change (word.flatMap nativeGateWord).length ≤ 35 * word.length
  induction word with
  | nil => simp
  | cons g gs ih =>
    have h := nativeGateWord_length g
    rw [List.flatMap_cons, List.length_append, List.length_cons]
    omega

private theorem cvqcPrivate4_runLayer_nativeGateWords {n : ℕ} (word : List (RealInstr n))
    (hWord : ∀ g ∈ word, g.DistinctWires) (ψ : Qubits n → ℝ) :
    runLayer (word.flatMap nativeGateWord) (fun x => (ψ x : ℂ)) =
      fun x => (RealInstr.evalWord word ψ x : ℂ) := by
  induction word generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    rw [List.flatMap_cons, cvqcPrivate4_runLayer_append_native, runLayer_nativeGateWord g (hWord _ List.mem_cons_self)]
    exact ih (fun k hk => hWord k (List.mem_cons_of_mem _ hk)) (g.apply ψ)

theorem runLayered_nativeLayeredWord {n : ℕ} (word : List (RealInstr n))
    (hWord : ∀ g ∈ word, g.DistinctWires) (ψ : Qubits n → ℝ) :
    runLayered (nativeLayeredWord word) (fun x => (ψ x : ℂ)) =
      fun x => (RealInstr.evalWord word ψ x : ℂ) := by
  rw [nativeLayeredWord, singletonLayers_run]
  exact cvqcPrivate4_runLayer_nativeGateWords word hWord ψ

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeControlledGates


set_option autoImplicit false

namespace QSampVerif.NativeControlledGates

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate5_run_append {n : ℕ} (left right : List (Instr n)) (ψ : QState n) :
    runLayer (left ++ right) ψ = runLayer right (runLayer left ψ) := List.foldl_append ..

private theorem cvqcPrivate5_sqrtTwo_inv_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) ^ 2 = 1 / 2 := by
  rw [← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private theorem cvqcPrivate5_update_same_of {n : ℕ} (x : Qubits n) (q : Fin n) (b : Bool) (hb : x q = b) :
    Function.update x q b = x := by rw [← hb, Function.update_eq_self]

private theorem cvqcPrivate5_apply1_comp {n : ℕ} (A B : Matrix Bool Bool ℂ) (i : Fin n) (ψ : QState n) :
    apply1 A i (apply1 B i ψ) = apply1 (A * B) i ψ := by
  funext x
  simp only [apply1, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- Hadamards convert a conditional phase on the target bit to a conditional flip. -/
theorem hadamard_conditionalPhase {n : ℕ} (target : Fin n) (enable : Qubits n → Bool)
    (hEnable : ∀ x b, enable (Function.update x target b) = enable x) (ψ : QState n) (x : Qubits n) :
    apply1 hMat target (fun y => if enable y && y target then -apply1 hMat target ψ y else apply1 hMat target ψ y) x =
      ψ (Function.update x target (xor (x target) (enable x))) := by
  cases hE : enable x <;> cases hX : x target
  all_goals
    simp only [apply1, Fintype.sum_bool, hEnable, hE, hX, Function.update_self, Function.update_idem,
      hMat, Matrix.of_apply, Bool.false_and, Bool.true_and, Bool.false_eq_true, if_true, if_false,
      Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true, Complex.ofReal_inv]
    ring_nf
    norm_num [← Complex.ofReal_inv, cvqcPrivate5_sqrtTwo_inv_sq]
    ring

/-- Exact Toffoli, implemented by the native CCZ word between two Hadamards. -/
def toffoli {n : ℕ} (a b target : Fin n) (hab : a ≠ b) (hat : a ≠ target) (hbt : b ≠ target) : List (Instr n) :=
  [.h target] ++ nativeCCZWord a b target hab hat hbt ++ [.h target]

theorem toffoli_length {n : ℕ} (a b t : Fin n) (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (toffoli a b t hab hat hbt).length = 37 := by simp [toffoli, nativeCCZWord_length]

/-- Toffoli acts as the stated permutation on any complex amplitude vector. -/
theorem run_toffoli {n : ℕ} (a b target : Fin n) (hab : a ≠ b) (hat : a ≠ target) (hbt : b ≠ target)
    (ψ : QState n) (x : Qubits n) : runLayer (toffoli a b target hab hat hbt) ψ x =
      ψ (Function.update x target (xor (x target) (x a && x b))) := by
  simp only [toffoli, cvqcPrivate5_run_append]
  change apply1 hMat target (runLayer (nativeCCZWord a b target hab hat hbt) (apply1 hMat target ψ)) x = _
  have hCCZ : runLayer (nativeCCZWord a b target hab hat hbt) (apply1 hMat target ψ) =
      fun y => if y a && y b && y target then -apply1 hMat target ψ y else apply1 hMat target ψ y :=
    funext (run_nativeCCZWord a b target hab hat hbt (apply1 hMat target ψ))
  rw [hCCZ]
  exact hadamard_conditionalPhase target (fun y => y a && y b) (by
    intro y bit
    rw [Function.update_of_ne hat, Function.update_of_ne hbt]) ψ x

private theorem cvqcPrivate5_apply_x {n : ℕ} (i : Fin n) (ψ : QState n) (x : Qubits n) :
    (Instr.x i).apply ψ x = ψ (Function.update x i (!x i)) := by
  cases hi : x i <;> simp [Instr.apply, apply1, xMat, hi]

/-- Native controlled X needs one CNOT. -/
theorem run_controlledX {n : ℕ} (control target : Fin n) (h : control ≠ target) (ψ : QState n) (x : Qubits n) :
    runLayer [.cnot control target h] ψ x = if x control then (Instr.x target).apply ψ x else ψ x := by
  change ψ (Function.update x target (xor (x target) (x control))) = _
  rw [cvqcPrivate5_apply_x]
  cases hc : x control <;> simp

/-- Native controlled CNOT needs one Toffoli. -/
theorem run_controlledCnot {n : ℕ} (control a target : Fin n) (hca : control ≠ a)
    (hct : control ≠ target) (hat : a ≠ target) (ψ : QState n) (x : Qubits n) :
    runLayer (toffoli control a target hca hct hat) ψ x =
      if x control then (Instr.cnot a target hat).apply ψ x else ψ x := by
  rw [run_toffoli]
  cases hc : x control <;> simp [Instr.apply, cnotState]

/-- The clean AND wire selects a phase and is uncomputed by the second Toffoli. -/
def controlledPhase {n : ℕ} (isT : Bool) (control target ancilla : Fin n)
    (hct : control ≠ target) (hca : control ≠ ancilla) (hta : target ≠ ancilla) : List (Instr n) :=
  let compute := toffoli control target ancilla hct hca hta
  compute ++ [if isT then .t ancilla else .s ancilla] ++ compute

private noncomputable def cvqcPrivate5_phase (isT : Bool) : ℂ := if isT then Complex.exp (Complex.I * Real.pi / 4) else Complex.I

private theorem cvqcPrivate5_apply_phase {n : ℕ} (isT : Bool) (wire : Fin n) (ψ : QState n) (x : Qubits n) :
    (if isT then Instr.t wire else Instr.s wire).apply ψ x = (if x wire then cvqcPrivate5_phase isT else 1) * ψ x := by
  cases isT <;> cases hw : x wire <;>
    simp [Instr.apply, apply1, sMat, tMat, cvqcPrivate5_phase, hw, cvqcPrivate5_update_same_of x wire _ hw]

private theorem cvqcPrivate5_run_controlledPhase_diagonal {n : ℕ} (isT : Bool) (control target ancilla : Fin n)
    (hct : control ≠ target) (hca : control ≠ ancilla) (hta : target ≠ ancilla)
    (ψ : QState n) (x : Qubits n) :
    runLayer (controlledPhase isT control target ancilla hct hca hta) ψ x =
      (if xor (x ancilla) (x control && x target) then cvqcPrivate5_phase isT else 1) * ψ x := by
  let a := xor (x ancilla) (x control && x target)
  let y := Function.update x ancilla a
  simp only [controlledPhase, cvqcPrivate5_run_append, run_toffoli]
  change (if isT then Instr.t ancilla else Instr.s ancilla).apply
    (runLayer (toffoli control target ancilla hct hca hta) ψ) y = _
  rw [cvqcPrivate5_apply_phase, run_toffoli]
  have hyAnc : y ancilla = a := Function.update_self ..
  have hyC : y control = x control := Function.update_of_ne hca _ _
  have hyT : y target = x target := Function.update_of_ne hta _ _
  rw [hyAnc, hyC, hyT]
  have hReturn : xor a (x control && x target) = x ancilla := by
    dsimp only [a]
    cases x ancilla <;> cases (x control && x target) <;> rfl
  change (if a then cvqcPrivate5_phase isT else 1) * ψ (Function.update (Function.update x ancilla a) ancilla
    (xor a (x control && x target))) = _
  rw [hReturn, Function.update_idem, Function.update_eq_self]

/-- Controlled S/T applies the requested phase precisely on the selected target bit. -/
theorem run_controlledPhase {n : ℕ} (isT : Bool) (control target ancilla : Fin n)
    (hct : control ≠ target) (hca : control ≠ ancilla) (hta : target ≠ ancilla)
    (ψ : QState n) (x : Qubits n) (hClean : x ancilla = false) :
    runLayer (controlledPhase isT control target ancilla hct hca hta) ψ x =
      if x control then (if isT then Instr.t target else Instr.s target).apply ψ x else ψ x := by
  rw [cvqcPrivate5_run_controlledPhase_diagonal, hClean, Bool.false_xor, cvqcPrivate5_apply_phase]
  cases hc : x control <;> simp

theorem controlledPhase_length {n : ℕ} (isT : Bool) (c t a : Fin n)
    (hct : c ≠ t) (hca : c ≠ a) (hta : t ≠ a) :
    (controlledPhase isT c t a hct hca hta).length = 75 := by
  simp [controlledPhase, toffoli_length]

private theorem cvqcPrivate5_apply_h_twice {n : ℕ} (i : Fin n) (ψ : QState n) :
    apply1 hMat i (apply1 hMat i ψ) = ψ := by
  have he : hMat = hadamard := by
    ext a b
    cases a <;> cases b <;> simp [hMat, hadamard, Complex.ofReal_inv]
  rw [cvqcPrivate5_apply1_comp, he, hadamard_mul_self]
  funext x
  simp [apply1, Matrix.one_apply]

def controlledZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) : List (Instr n) :=
  [.h t, .cnot c t hct, .h t]

theorem run_controlledZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) (ψ : QState n) (x : Qubits n) :
    runLayer (controlledZ c t hct) ψ x = if x c && x t then -ψ x else ψ x := by
  let z : QState n := fun y => if y c && y t then -ψ y else ψ y
  have hX : (Instr.cnot c t hct).apply (apply1 hMat t ψ) = apply1 hMat t z := by
    funext y
    have h := hadamard_conditionalPhase t (fun q => q c) (fun q b => Function.update_of_ne hct b q)
      (apply1 hMat t ψ) y
    rw [cvqcPrivate5_apply_h_twice] at h
    exact h.symm
  change apply1 hMat t ((Instr.cnot c t hct).apply (apply1 hMat t ψ)) x = _
  rw [hX, cvqcPrivate5_apply_h_twice]

private noncomputable def cvqcPrivate5_scale : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)

private noncomputable def cvqcPrivate5_root : ℂ := Complex.exp (Complex.I * Real.pi / 4)

private theorem cvqcPrivate5_root_eq : cvqcPrivate5_root = cvqcPrivate5_scale + Complex.I * cvqcPrivate5_scale := by
  unfold cvqcPrivate5_root cvqcPrivate5_scale
  rw [show Complex.I * Real.pi / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hs : Real.sqrt 2 / 2 = (Real.sqrt 2)⁻¹ := by
    field_simp [ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2))]
    nlinarith only [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  rw [hs]
  ring

private noncomputable def cvqcPrivate5_turnMat : Matrix Bool Bool ℂ := sMat * (hMat * (tMat * hMat))

private noncomputable def cvqcPrivate5_turnEntry (a b : Bool) : ℂ :=
  (if a then Complex.I else 1) * ((1 + (if a = b then cvqcPrivate5_root else -cvqcPrivate5_root)) / 2)

private theorem cvqcPrivate5_turnMat_apply (a b : Bool) : cvqcPrivate5_turnMat a b = cvqcPrivate5_turnEntry a b := by
  cases a <;> cases b <;>
    simp [cvqcPrivate5_turnMat, cvqcPrivate5_turnEntry, Matrix.mul_apply, sMat, tMat, hMat, cvqcPrivate5_root] <;>
    ring_nf <;> norm_num [← Complex.ofReal_inv, cvqcPrivate5_sqrtTwo_inv_sq] <;> ring

/-- The native change of basis intertwines Pauli Z and Hadamard exactly. -/
private theorem cvqcPrivate5_turn_intertwines : cvqcPrivate5_turnMat * pauliZ = hMat * cvqcPrivate5_turnMat := by
  have hCast : (↑(Real.sqrt 2) : ℂ)⁻¹ = cvqcPrivate5_scale := by simp [cvqcPrivate5_scale]
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.mul_apply, pauliZ, hMat, cvqcPrivate5_turnMat_apply, cvqcPrivate5_turnEntry, cvqcPrivate5_root_eq, hCast] <;>
    ring_nf
  all_goals
    have h₂ : cvqcPrivate5_scale ^ 2 = 1 / 2 := cvqcPrivate5_sqrtTwo_inv_sq
    have hi : Complex.I ^ 3 = -Complex.I := by rw [pow_succ', Complex.I_sq]; ring
    norm_num [h₂, Complex.I_sq, hi]
    ring

private def cvqcPrivate5_turnWord {n : ℕ} (target : Fin n) : List (Instr n) := [.h target, .t target, .h target, .s target]

private theorem cvqcPrivate5_run_turn {n : ℕ} (t : Fin n) (ψ : QState n) : runLayer (cvqcPrivate5_turnWord t) ψ = apply1 cvqcPrivate5_turnMat t ψ := by
  simp [cvqcPrivate5_turnWord, runLayer, Instr.apply, cvqcPrivate5_apply1_comp, cvqcPrivate5_turnMat]

private def cvqcPrivate5_inverseWord {n : ℕ} (word : List (Instr n)) := word.reverse.flatMap inverseInstruction

private theorem cvqcPrivate5_run_inverseWord_left {n : ℕ} (word : List (Instr n)) (ψ : QState n) :
    runLayer (cvqcPrivate5_inverseWord word) (runLayer word ψ) = ψ := by
  have h := inverseNativeCircuit_run [word] ψ
  rw [inverseNativeCircuit, singletonLayers_run] at h
  simpa [cvqcPrivate5_inverseWord, runLayered] using h

private theorem cvqcPrivate5_run_inverseWord_right {n : ℕ} (word : List (Instr n)) (ψ : QState n) :
    runLayer word (runLayer (cvqcPrivate5_inverseWord word) ψ) = ψ := by
  have hInj : Function.Injective (runLayer (cvqcPrivate5_inverseWord word)) := by
    intro v w hvw
    have h := congrArg (runLayer (cvqcPrivate5_inverseWord (cvqcPrivate5_inverseWord word))) hvw
    rwa [cvqcPrivate5_run_inverseWord_left, cvqcPrivate5_run_inverseWord_left] at h
  apply hInj
  rw [cvqcPrivate5_run_inverseWord_left]

/-- Controlled H in the published gate set. The basis change is unconditional on
both branches and uses only H, T, and S on the target. -/
def controlledH {n : ℕ} (control target : Fin n) (hct : control ≠ target) : List (Instr n) :=
  cvqcPrivate5_inverseWord (cvqcPrivate5_turnWord target) ++ controlledZ control target hct ++ cvqcPrivate5_turnWord target

private theorem cvqcPrivate5_turn_controlledZ {n : ℕ} (c t : Fin n) (hct : c ≠ t) (ψ : QState n) (x : Qubits n) :
    apply1 cvqcPrivate5_turnMat t (runLayer (controlledZ c t hct) ψ) x =
      if x c then apply1 cvqcPrivate5_turnMat t (apply1 pauliZ t ψ) x else apply1 cvqcPrivate5_turnMat t ψ x := by
  cases hc : x c <;>
    simp [apply1, run_controlledZ, pauliZ, hc, Function.update_of_ne hct, Function.update_self]

theorem run_controlledH {n : ℕ} (control target : Fin n) (hct : control ≠ target) (ψ : QState n) (x : Qubits n) :
    runLayer (controlledH control target hct) ψ x = if x control then (Instr.h target).apply ψ x else ψ x := by
  let ξ := runLayer (cvqcPrivate5_inverseWord (cvqcPrivate5_turnWord target)) ψ
  have hReturn : apply1 cvqcPrivate5_turnMat target ξ = ψ := by
    rw [← cvqcPrivate5_run_turn]
    exact cvqcPrivate5_run_inverseWord_right _ _
  have hControlled := cvqcPrivate5_turn_controlledZ control target hct ξ x
  rw [cvqcPrivate5_apply1_comp cvqcPrivate5_turnMat, cvqcPrivate5_turn_intertwines, ← cvqcPrivate5_apply1_comp hMat, hReturn] at hControlled
  simpa [controlledH, cvqcPrivate5_run_append, cvqcPrivate5_run_turn, Instr.apply, ξ, hReturn] using hControlled

/-- Compile a controlled native instruction with a single reusable clean ancillary wire. -/
def controlledInstr {n : ℕ} (flag ancilla : Fin n) (g : Instr n)
    (hFlag : flag ∉ g.support) (hAnc : ancilla ∉ g.support) (hFA : flag ≠ ancilla) : List (Instr n) := by
  cases g with
  | h i => exact controlledH flag i (by simpa [Instr.support] using hFlag)
  | s i =>
    exact controlledPhase false flag i ancilla (by simpa [Instr.support] using hFlag) hFA
      (Ne.symm (by simpa [Instr.support] using hAnc))
  | t i =>
    exact controlledPhase true flag i ancilla (by simpa [Instr.support] using hFlag) hFA
      (Ne.symm (by simpa [Instr.support] using hAnc))
  | x i => exact [.cnot flag i (by simpa [Instr.support] using hFlag)]
  | cnot i j hij =>
    have h : flag ≠ i ∧ flag ≠ j := by simpa [Instr.support] using hFlag
    exact toffoli flag i j h.1 h.2 hij

/-- Each controlled native instruction is a fixed word under ordered wire
relocation, including its clean ancillary wire and its phase gates. -/
theorem controlledInstr_embed {n m : ℕ} (e : Fin n ↪ Fin m) (flag ancilla : Fin n) (g : Instr n)
    (hf : flag ∉ g.support) (ha : ancilla ∉ g.support) (hfa : flag ≠ ancilla)
    (hf' : e flag ∉ (Steane.embedInstr e g).support) (ha' : e ancilla ∉ (Steane.embedInstr e g).support)
    (hfa' : e flag ≠ e ancilla) :
    controlledInstr (e flag) (e ancilla) (Steane.embedInstr e g) hf' ha' hfa' =
      (controlledInstr flag ancilla g hf ha hfa).map (Steane.embedInstr e) := by
  cases g <;> rfl

/-- The controlled native instruction is exact on the initialized ancillary slice. -/
theorem run_controlledInstr {n : ℕ} (flag ancilla : Fin n) (g : Instr n)
    (hFlag : flag ∉ g.support) (hAnc : ancilla ∉ g.support) (hFA : flag ≠ ancilla)
    (ψ : QState n) (x : Qubits n) (hZero : x ancilla = false) :
    runLayer (controlledInstr flag ancilla g hFlag hAnc hFA) ψ x = if x flag then g.apply ψ x else ψ x := by
  cases g with
  | h i => exact run_controlledH flag i _ ψ x
  | s i => exact run_controlledPhase false flag i ancilla _ _ _ ψ x hZero
  | t i => exact run_controlledPhase true flag i ancilla _ _ _ ψ x hZero
  | x i => exact run_controlledX flag i _ ψ x
  | cnot i j hij => exact run_controlledCnot flag i j _ _ _ ψ x

/-- Every controlled native instruction is a fixed bounded-size gate template. -/
theorem controlledInstr_length {n : ℕ} (flag ancilla : Fin n) (g : Instr n)
    (hFlag : flag ∉ g.support) (hAnc : ancilla ∉ g.support) (hFA : flag ≠ ancilla) :
    (controlledInstr flag ancilla g hFlag hAnc hFA).length ≤ 75 := by
  cases g <;> simp [controlledInstr, controlledPhase_length, toffoli_length, controlledH, cvqcPrivate5_inverseWord,
    cvqcPrivate5_turnWord, controlledZ, inverseInstruction]

/-- A native gate reads only the amplitude fiber on its support. -/
theorem gate_preserves_fiber {n : ℕ} (g : Instr n) (ψ ξ : QState n) (x : Qubits n)
    (h : ∀ y : Qubits n, (∀ j, j ∉ g.support → y j = x j) → ψ y = ξ y) :
    g.apply ψ x = g.apply ξ x := by
  have hSingle (M : Matrix Bool Bool ℂ) (i : Fin n)
      (hs : ∀ y : Qubits n, (∀ j, j ≠ i → y j = x j) → ψ y = ξ y) :
      apply1 M i ψ x = apply1 M i ξ x := by
    unfold apply1
    apply Finset.sum_congr rfl
    intro b _
    rw [hs (Function.update x i b) (fun j hj => Function.update_of_ne hj b x)]
  cases g with
  | h i => exact hSingle _ i (by simpa [Instr.support] using h)
  | s i => exact hSingle _ i (by simpa [Instr.support] using h)
  | t i => exact hSingle _ i (by simpa [Instr.support] using h)
  | x i => exact hSingle _ i (by simpa [Instr.support] using h)
  | cnot i j hij =>
    apply h
    intro k hk
    have hn : k ≠ j := (show k ≠ i ∧ k ≠ j by simpa [Instr.support] using hk).2
    exact Function.update_of_ne hn _ _

/-- The controlled instruction restores its zero ancilla on a state supported there. -/
theorem controlledInstr_clean {n : ℕ} (flag ancilla : Fin n) (g : Instr n)
    (hFlag : flag ∉ g.support) (hAnc : ancilla ∉ g.support) (hFA : flag ≠ ancilla)
    (ψ : QState n) (hψ : ∀ x : Qubits n, x ancilla = true → ψ x = 0)
    (x : Qubits n) (hX : x ancilla = true) :
    runLayer (controlledInstr flag ancilla g hFlag hAnc hFA) ψ x = 0 := by
  have hPure : g.apply ψ x = 0 := by
    have h := gate_preserves_fiber g ψ (fun _ => 0) x (fun y hy => hψ y ((hy ancilla hAnc).trans hX))
    rw [h]
    cases g <;> simp [Instr.apply, apply1, cnotState]
  have hx := hψ x hX
  cases g with
  | h i =>
    change runLayer (controlledH flag i _) ψ x = 0
    rw [run_controlledH, hPure, hx, ite_self]
  | s i =>
    change runLayer (controlledPhase false flag i ancilla _ _ _) ψ x = 0
    rw [cvqcPrivate5_run_controlledPhase_diagonal, hx, mul_zero]
  | t i =>
    change runLayer (controlledPhase true flag i ancilla _ _ _) ψ x = 0
    rw [cvqcPrivate5_run_controlledPhase_diagonal, hx, mul_zero]
  | x i =>
    change runLayer [.cnot flag i _] ψ x = 0
    rw [run_controlledX, hPure, hx, ite_self]
  | cnot i j hij =>
    change runLayer (toffoli flag i j _ _ _) ψ x = 0
    rw [run_controlledCnot, hPure, hx, ite_self]

/-- A native instruction and the program bit that enables it. -/
structure GuardedInstruction (n : ℕ) (ancilla : Fin n) where
  flag : Fin n
  gate : Instr n
  flagFree : flag ∉ gate.support
  ancillaFree : ancilla ∉ gate.support
  distinct : flag ≠ ancilla

/-- A fixed word of guarded instructions. The circuit is independent of the flag values. -/
def guardedWord {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla)) : List (Instr n) :=
  program.flatMap fun step => controlledInstr step.flag ancilla step.gate step.flagFree step.ancillaFree step.distinct

/-- The native instructions selected by a computational-basis assignment to the program wires. -/
def selectedWord {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla))
    (x : Qubits n) : List (Instr n) :=
  program.filterMap fun step => if x step.flag then some step.gate else none

/-- A fixed guarded circuit executes exactly the selected instructions, in order.
All program bits are spectator wires for the underlying native instructions. -/
theorem run_guardedWord {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla))
    (hFlags : ∀ a ∈ program, ∀ b ∈ program, a.flag ∉ b.gate.support)
    (ψ : QState n) (x : Qubits n) (hZero : x ancilla = false) :
    runLayer (guardedWord program) ψ x = runLayer (selectedWord program x) ψ x := by
  induction program using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton word step ih =>
    have hPrefix : ∀ a ∈ word, ∀ b ∈ word, a.flag ∉ b.gate.support := by
      intro a ha b hb
      exact hFlags a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
    simp only [guardedWord, List.flatMap_append, List.flatMap_singleton, cvqcPrivate5_run_append, run_controlledInstr _ _ _ _ _ _ _ _ hZero]
    have hUnpack : selectedWord (word ++ [step]) x =
        selectedWord word x ++ (if x step.flag then [step.gate] else []) := by
      cases h : x step.flag <;> simp [selectedWord, h]
    rw [hUnpack, cvqcPrivate5_run_append]
    by_cases hStep : x step.flag = true
    · simp only [hStep, ↓reduceIte]
      change step.gate.apply (runLayer (guardedWord word) ψ) x =
        step.gate.apply (runLayer (selectedWord word x) ψ) x
      apply gate_preserves_fiber
      intro y hy
      have hY : y ancilla = false := (hy ancilla step.ancillaFree).trans hZero
      rw [ih hPrefix y hY]
      have hs : selectedWord word y = selectedWord word x := by
        apply List.filterMap_congr
        intro a ha
        rw [hy a.flag (hFlags a (List.mem_append_left _ ha) step (by simp))]
      rw [hs]
    · simp only [hStep]
      exact ih hPrefix x hZero

/-- The scratch wire remains zero throughout the composed guarded-word interface. -/
theorem guardedWord_clean {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla))
    (ψ : QState n) (hψ : ∀ x : Qubits n, x ancilla = true → ψ x = 0)
    (x : Qubits n) (hX : x ancilla = true) : runLayer (guardedWord program) ψ x = 0 := by
  induction program generalizing ψ with
  | nil => exact hψ x hX
  | cons g gs ih =>
    simp only [guardedWord, List.flatMap_cons, cvqcPrivate5_run_append]
    exact ih _ (controlledInstr_clean g.flag ancilla g.gate g.flagFree g.ancillaFree g.distinct ψ hψ)

theorem guardedWord_length {n : ℕ} {ancilla : Fin n} (program : List (GuardedInstruction n ancilla)) :
    (guardedWord program).length ≤ 75 * program.length := by
  induction program with
  | nil => simp [guardedWord]
  | cons g gs ih =>
    have h := controlledInstr_length g.flag ancilla g.gate g.flagFree g.ancillaFree g.distinct
    simp only [guardedWord, List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_add,
      Nat.mul_one] at *
    omega

end QSampVerif.NativeControlledGates

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealBasisReflection


set_option autoImplicit false

namespace QSampVerif.RealInstr

open QAlgorithms
open scoped Matrix

private def cvqcPrivate6_toggle {n : ℕ} (i : Fin n) (p : Qubits n → Bool) (x : Qubits n) : Qubits n :=
  Function.update x i (xor (x i) (p x))

private theorem cvqcPrivate6_toggle_twice {n : ℕ} (i : Fin n) (p : Qubits n → Bool)
    (h : ∀ x b, p (Function.update x i b) = p x) : Function.Involutive (cvqcPrivate6_toggle i p) := by
  intro x
  simp [cvqcPrivate6_toggle, h, Function.update_idem, Function.update_eq_self]

private inductive cvqcPrivate6_PatternStep (n : ℕ) where
  | enable (flag : Fin n)
  | absorb (previous data output : Fin n) (desired : Bool)

private def cvqcPrivate6_PatternStep.cvqcPrivate6_word {n : ℕ} (z a : Fin n) : cvqcPrivate6_PatternStep n → List (RealInstr n)
  | .enable i => xWord i z a
  | .absorb p i k b => if b then ccxWord p i k else xWord i z a ++ ccxWord p i k ++ xWord i z a

private def cvqcPrivate6_PatternStep.cvqcPrivate6_apply {n : ℕ} (z : Fin n) : cvqcPrivate6_PatternStep n → Qubits n → Qubits n
  | .enable i => cvqcPrivate6_toggle i fun x => !x z
  | .absorb p i k b => cvqcPrivate6_toggle k fun x => x p && xor (x i) (!b && !x z)

private def cvqcPrivate6_PatternStep.cvqcPrivate6_Valid {n : ℕ} (z a : Fin n) : cvqcPrivate6_PatternStep n → Prop
  | .enable i => i ≠ z ∧ i ≠ a ∧ z ≠ a
  | .absorb p i k _ => p ≠ i ∧ p ≠ k ∧ i ≠ k ∧ k ≠ z ∧ i ≠ z ∧ i ≠ a ∧ z ≠ a

private theorem cvqcPrivate6_PatternStep.cvqcPrivate6_involutive {n : ℕ} {z a : Fin n} {g : cvqcPrivate6_PatternStep n} (h : g.cvqcPrivate6_Valid z a) :
    Function.Involutive (g.cvqcPrivate6_apply z) := by
  cases g with
  | enable i =>
    apply cvqcPrivate6_toggle_twice
    intro x b
    simp [Function.update_of_ne h.1.symm]
  | absorb p i k b =>
    obtain ⟨_, hpk, hik, hkz, _, _, _⟩ := h
    apply cvqcPrivate6_toggle_twice
    intro x bit
    simp [Function.update_of_ne hpk, Function.update_of_ne hik, Function.update_of_ne hkz.symm]

private theorem cvqcPrivate6_PatternStep.cvqcPrivate6_word_apply {n : ℕ} {z a : Fin n} {g : cvqcPrivate6_PatternStep n} (h : g.cvqcPrivate6_Valid z a)
    (ψ : Qubits n → ℝ) : evalWord (g.cvqcPrivate6_word z a) ψ = fun x => ψ (g.cvqcPrivate6_apply z x) := by
  cases g with
  | enable i => exact xWord_apply i z a h.1 h.2.1 h.2.2 ψ
  | absorb p i k b =>
    obtain ⟨hpi, hpk, hik, hkz, hiz, hia, hza⟩ := h
    cases b
    · simp only [cvqcPrivate6_PatternStep.cvqcPrivate6_word, Bool.false_eq_true, if_false, evalWord_append,
        ccxWord_apply p i k hpk hik, xWord_apply i z a hiz hia hza, cvqcPrivate6_PatternStep.cvqcPrivate6_apply,
        Bool.not_false, Bool.true_and, cvqcPrivate6_toggle]
      funext x
      apply congrArg ψ
      funext j
      by_cases hji : j = i
      · subst j
        simp [Function.update_of_ne hik, Function.update_of_ne hiz.symm, Function.update_of_ne hkz.symm]
      · by_cases hjk : j = k
        · subst j
          simp [Function.update_of_ne hik, Function.update_of_ne hik.symm, Function.update_of_ne hpi]
        · simp [Function.update_of_ne hji, Function.update_of_ne hjk]
    · simp [cvqcPrivate6_PatternStep.cvqcPrivate6_word, ccxWord_apply p i k hpk hik, cvqcPrivate6_PatternStep.cvqcPrivate6_apply, cvqcPrivate6_toggle]

private theorem cvqcPrivate6_PatternStep.cvqcPrivate6_word_distinct {n : ℕ} {z a : Fin n} {g : cvqcPrivate6_PatternStep n}
    (h : g.cvqcPrivate6_Valid z a) : ∀ instr ∈ g.cvqcPrivate6_word z a, instr.DistinctWires := by
  cases g with
  | enable i => exact xWord_distinct i z a h.1 h.2.1 h.2.2
  | absorb p i k b =>
    obtain ⟨hpi, hpk, hik, _, hiz, hia, hza⟩ := h
    have hc := ccxWord_distinct p i k hpi hpk hik
    have hx := xWord_distinct i z a hiz hia hza
    cases b <;> simp [cvqcPrivate6_PatternStep.cvqcPrivate6_word] <;> grind

private theorem cvqcPrivate6_PatternStep.cvqcPrivate6_word_length {n : ℕ} (z a : Fin n) (g : cvqcPrivate6_PatternStep n) :
    (g.cvqcPrivate6_word z a).length ≤ 63 := by
  cases g with
  | enable i => simp [cvqcPrivate6_PatternStep.cvqcPrivate6_word]
  | absorb p i k b => cases b <;> simp [cvqcPrivate6_PatternStep.cvqcPrivate6_word]

private theorem cvqcPrivate6_PatternStep.cvqcPrivate6_reverse_apply {n : ℕ} {z a : Fin n} {g : cvqcPrivate6_PatternStep n} (h : g.cvqcPrivate6_Valid z a)
    (ψ : Qubits n → ℝ) : evalWord (g.cvqcPrivate6_word z a).reverse ψ = fun x => ψ (g.cvqcPrivate6_apply z x) := by
  have hTwice : evalWord (g.cvqcPrivate6_word z a) (evalWord (g.cvqcPrivate6_word z a) ψ) = ψ := by
    rw [cvqcPrivate6_PatternStep.cvqcPrivate6_word_apply h, cvqcPrivate6_PatternStep.cvqcPrivate6_word_apply h]
    funext x
    exact congrArg ψ (cvqcPrivate6_PatternStep.cvqcPrivate6_involutive h x)
  calc
    evalWord (g.cvqcPrivate6_word z a).reverse ψ =
        evalWord (g.cvqcPrivate6_word z a).reverse (evalWord (g.cvqcPrivate6_word z a) (evalWord (g.cvqcPrivate6_word z a) ψ)) := by rw [hTwice]
    _ = evalWord (g.cvqcPrivate6_word z a) ψ := evalWord_reverse_after ..
    _ = _ := cvqcPrivate6_PatternStep.cvqcPrivate6_word_apply h ψ

private def cvqcPrivate6_patternWord {n : ℕ} (z a : Fin n) (steps : List (cvqcPrivate6_PatternStep n)) : List (RealInstr n) :=
  steps.flatMap (cvqcPrivate6_PatternStep.cvqcPrivate6_word z a)

private def cvqcPrivate6_runPattern {n : ℕ} (z : Fin n) (steps : List (cvqcPrivate6_PatternStep n)) (x : Qubits n) : Qubits n :=
  steps.foldl (fun v g => g.cvqcPrivate6_apply z v) x

private theorem cvqcPrivate6_patternWord_reverse_apply {n : ℕ} {z a : Fin n} (steps : List (cvqcPrivate6_PatternStep n))
    (h : ∀ g ∈ steps, g.cvqcPrivate6_Valid z a) (ψ : Qubits n → ℝ) :
    evalWord (cvqcPrivate6_patternWord z a steps).reverse ψ = fun x => ψ (cvqcPrivate6_runPattern z steps x) := by
  induction steps with
  | nil => rfl
  | cons g steps ih =>
    change evalWord ((g.cvqcPrivate6_word z a ++ cvqcPrivate6_patternWord z a steps).reverse) ψ = _
    rw [List.reverse_append, evalWord_append, cvqcPrivate6_PatternStep.cvqcPrivate6_reverse_apply (h g List.mem_cons_self),
      ih (fun g hg => h g (List.mem_cons_of_mem _ hg))]
    rfl

private theorem cvqcPrivate6_compiled_sign {n : ℕ} {z a k : Fin n} (steps : List (cvqcPrivate6_PatternStep n))
    (h : ∀ g ∈ steps, g.cvqcPrivate6_Valid z a) (hkz : k ≠ z) (hka : k ≠ a) (hza : z ≠ a) (ψ : Qubits n → ℝ) :
    evalWord (cvqcPrivate6_patternWord z a steps ++ zWord k z a ++ (cvqcPrivate6_patternWord z a steps).reverse) ψ =
      fun x => if !(cvqcPrivate6_runPattern z steps x) z && (cvqcPrivate6_runPattern z steps x) k then -ψ x else ψ x := by
  simp only [evalWord_append, cvqcPrivate6_patternWord_reverse_apply steps h, zWord_apply k z a hkz hka hza]
  have he := evalWord_reverse_after (cvqcPrivate6_patternWord z a steps) ψ
  rw [cvqcPrivate6_patternWord_reverse_apply steps h] at he
  simp_rw [congrFun he]

private def cvqcPrivate6_andSteps {n : ℕ} : (p : List (Fin n × Bool)) →
    (Fin (p.length + 1) ↪ Fin n) → List (cvqcPrivate6_PatternStep n)
  | [], _ => []
  | (i, b) :: p, flags =>
    .absorb (flags 0) i (flags (Fin.succ 0)) b :: cvqcPrivate6_andSteps p ((Fin.succEmb _).trans flags)

private theorem cvqcPrivate6_andSteps_length {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n) :
    (cvqcPrivate6_andSteps p flags).length = p.length := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    simp [cvqcPrivate6_andSteps, ih]

private theorem cvqcPrivate6_andSteps_valid {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) :
    ∀ g ∈ cvqcPrivate6_andSteps p flags, g.cvqcPrivate6_Valid z a := by
  induction p with
  | nil => simp [cvqcPrivate6_andSteps]
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    intro g hg
    simp only [cvqcPrivate6_andSteps, List.mem_cons] at hg
    rcases hg with rfl | hg
    · exact ⟨(hDataFlags _ List.mem_cons_self 0).symm,
        fun h => Fin.succ_ne_zero 0 (flags.injective h).symm,
        hDataFlags _ List.mem_cons_self _, hFlagZ _, hDataZ _ List.mem_cons_self,
        hDataA _ List.mem_cons_self, hza⟩
    · exact ih _ (fun j => hFlagZ j.succ)
        (fun t ht => hDataZ t (List.mem_cons_of_mem _ ht))
        (fun t ht => hDataA t (List.mem_cons_of_mem _ ht))
        (fun t ht j => hDataFlags t (List.mem_cons_of_mem _ ht) j.succ) g hg

private theorem cvqcPrivate6_runPattern_cons {n : ℕ} (z : Fin n) (g : cvqcPrivate6_PatternStep n) (steps : List (cvqcPrivate6_PatternStep n))
    (x : Qubits n) : cvqcPrivate6_runPattern z (g :: steps) x = cvqcPrivate6_runPattern z steps (g.cvqcPrivate6_apply z x) := rfl

private theorem cvqcPrivate6_andSteps_preserve_z {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z : Fin n) (hFlagZ : ∀ j, flags j ≠ z) (x : Qubits n) :
    cvqcPrivate6_runPattern z (cvqcPrivate6_andSteps p flags) x z = x z := by
  induction p generalizing x with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    rw [cvqcPrivate6_andSteps, cvqcPrivate6_runPattern_cons, ih _ (fun j => hFlagZ j.succ)]
    exact Function.update_of_ne (hFlagZ _).symm ..

private theorem cvqcPrivate6_all_congr_of_mem {α : Type*} (l : List α) (f g : α → Bool)
    (h : ∀ a ∈ l, f a = g a) : l.all f = l.all g := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun hf a ha => h a ha ▸ hf a ha, fun hg a ha => (h a ha).symm ▸ hg a ha⟩

private theorem cvqcPrivate6_andSteps_correct {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z : Fin n) (hFlagZ : ∀ j, flags j ≠ z) (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j)
    (x : Qubits n) (hZ : x z = false) (hTail : ∀ j : Fin p.length, x (flags j.succ) = false) :
    cvqcPrivate6_runPattern z (cvqcPrivate6_andSteps p flags) x (flags (Fin.last p.length)) =
      (x (flags 0) && p.all (fun t => x t.1 == t.2)) := by
  induction p generalizing x with
  | nil => simp [cvqcPrivate6_andSteps, cvqcPrivate6_runPattern, Fin.last_zero]
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    let tailFlags : Fin (p.length + 1) ↪ Fin n := (Fin.succEmb _).trans flags
    let y := (cvqcPrivate6_PatternStep.absorb (flags 0) i (flags (Fin.succ 0)) b).cvqcPrivate6_apply z x
    have hyz : y z = false := (Function.update_of_ne (hFlagZ _).symm ..).trans hZ
    have hytail : ∀ j : Fin p.length, y (tailFlags j.succ) = false := by
      intro j
      have hne : tailFlags j.succ ≠ flags (Fin.succ 0) := by
        exact fun h => Fin.succ_ne_zero j (Fin.succ_injective _ (flags.injective h))
      exact (Function.update_of_ne hne ..).trans (hTail j.succ)
    have hyd : ∀ t ∈ p, y t.1 = x t.1 := by
      intro t ht
      exact Function.update_of_ne (hDataFlags t (List.mem_cons_of_mem _ ht) _) ..
    have hy0 : y (tailFlags 0) = (x (flags 0) && (x i == b)) := by
      change Function.update x (flags (Fin.succ 0))
        (xor (x (flags (Fin.succ 0))) (x (flags 0) && xor (x i) (!b && !x z)))
        (flags (Fin.succ 0)) = _
      rw [Function.update_self, hTail 0, hZ]
      cases b <;> cases x i <;> simp
    have hall : p.all (fun t => y t.1 == t.2) = p.all (fun t => x t.1 == t.2) :=
      cvqcPrivate6_all_congr_of_mem _ _ _ fun t ht => congrArg (fun b => b == t.2) (hyd t ht)
    have hlast : tailFlags (Fin.last p.length) = flags (Fin.last ((i, b) :: p).length) := by
      change flags (Fin.succ (Fin.last p.length)) = _
      rw [Fin.succ_last]
      rfl
    rw [cvqcPrivate6_andSteps, cvqcPrivate6_runPattern_cons]
    change cvqcPrivate6_runPattern z (cvqcPrivate6_andSteps p tailFlags) y (flags (Fin.last ((i, b) :: p).length)) = _
    rw [← hlast, ih tailFlags (fun j => hFlagZ j.succ)
      (fun t ht j => hDataFlags t (List.mem_cons_of_mem _ ht) j.succ) y hyz hytail, hy0, hall]
    simp [Bool.and_assoc]

private def cvqcPrivate6_reflectionSteps {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n) :
    List (cvqcPrivate6_PatternStep n) :=
  .enable (flags 0) :: cvqcPrivate6_andSteps p flags

/-- The phase reflection that negates amplitudes matching a specified binary pattern.
The first and subsequent flags are scratch wires, `z` is a zero scratch wire, and `a` is a borrowed
wire that can start in either state. The reversed computation uncomputes the flags. -/
def basisReflectionWord {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) :
    List (RealInstr n) :=
  let compute := cvqcPrivate6_patternWord z a (cvqcPrivate6_reflectionSteps p flags)
  compute ++ zWord (flags (Fin.last p.length)) z a ++ compute.reverse

/-- The reflection's forward steps, indexed by the position of the pattern bit. -/
def basisReflectionRows {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) : List (List (RealInstr n)) :=
  List.ofFn fun j : Fin p.length =>
    let wire := (p.get j).1
    let toffoli := ccxWord (flags j.castSucc) wire (flags j.succ)
    if (p.get j).2 then toffoli else xWord wire z a ++ toffoli ++ xWord wire z a

private theorem cvqcPrivate6_patternWord_eq_rows {n : ℕ} (p : List (Fin n × Bool))
    (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) :
    cvqcPrivate6_patternWord z a (cvqcPrivate6_andSteps p flags) = (basisReflectionRows p flags z a).flatten := by
  induction p with
  | nil => rfl
  | cons t p ih =>
    rcases t with ⟨i, b⟩
    simp only [cvqcPrivate6_andSteps, cvqcPrivate6_patternWord, List.flatMap_cons, basisReflectionRows, List.ofFn_succ,
      List.flatten_cons, cvqcPrivate6_PatternStep.cvqcPrivate6_word]
    congr 1
    exact ih ((Fin.succEmb _).trans flags)

/-- The explicit compute, phase, and uncompute decomposition used by the classical serializer. -/
theorem basisReflectionWord_eq_rows {n : ℕ} (p : List (Fin n × Bool))
    (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) :
    let forward := xWord (flags 0) z a ++ (basisReflectionRows p flags z a).flatten
    basisReflectionWord p flags z a =
      forward ++ zWord (flags (Fin.last p.length)) z a ++ forward.reverse := by
  dsimp only [basisReflectionWord]
  rw [show cvqcPrivate6_patternWord z a (cvqcPrivate6_reflectionSteps p flags) =
    xWord (flags 0) z a ++ cvqcPrivate6_patternWord z a (cvqcPrivate6_andSteps p flags) from rfl, cvqcPrivate6_patternWord_eq_rows]

private theorem cvqcPrivate6_reflectionSteps_valid {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) :
    ∀ g ∈ cvqcPrivate6_reflectionSteps p flags, g.cvqcPrivate6_Valid z a := by
  intro g hg
  simp only [cvqcPrivate6_reflectionSteps, List.mem_cons] at hg
  rcases hg with rfl | hg
  · exact ⟨hFlagZ 0, hFlagA 0, hza⟩
  · exact cvqcPrivate6_andSteps_valid p flags z a hza hFlagZ hDataZ hDataA hDataFlags g hg

private theorem cvqcPrivate6_patternWord_length {n : ℕ} (z a : Fin n) (steps : List (cvqcPrivate6_PatternStep n)) :
    (cvqcPrivate6_patternWord z a steps).length ≤ 63 * steps.length := by
  induction steps with
  | nil => simp [cvqcPrivate6_patternWord]
  | cons g steps ih =>
    change (g.cvqcPrivate6_word z a ++ cvqcPrivate6_patternWord z a steps).length ≤ 63 * (g :: steps).length
    have hg := cvqcPrivate6_PatternStep.cvqcPrivate6_word_length z a g
    simp only [List.length_append, List.length_cons, Nat.mul_succ]
    omega

theorem basisReflectionWord_length {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) : (basisReflectionWord p flags z a).length ≤ 126 * p.length + 92 := by
  have h := cvqcPrivate6_patternWord_length z a (cvqcPrivate6_andSteps p flags)
  rw [cvqcPrivate6_andSteps_length] at h
  unfold basisReflectionWord
  simp only [List.length_append, List.length_reverse, zWord_length]
  change ((xWord (flags 0) z a ++ cvqcPrivate6_patternWord z a (cvqcPrivate6_andSteps p flags)).length + 32) +
    (xWord (flags 0) z a ++ cvqcPrivate6_patternWord z a (cvqcPrivate6_andSteps p flags)).length ≤ _
  simp only [List.length_append, xWord_length]
  omega

theorem basisReflectionWord_distinct {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) :
    ∀ instr ∈ basisReflectionWord p flags z a, instr.DistinctWires := by
  have hc : ∀ instr ∈ cvqcPrivate6_patternWord z a (cvqcPrivate6_reflectionSteps p flags), instr.DistinctWires := by
    intro instr h
    obtain ⟨g, hg, hi⟩ := List.mem_flatMap.mp h
    exact cvqcPrivate6_PatternStep.cvqcPrivate6_word_distinct (cvqcPrivate6_reflectionSteps_valid p flags z a hza hFlagZ hFlagA hDataZ hDataA
      hDataFlags g hg) instr hi
  intro instr h
  simp only [basisReflectionWord, List.mem_append, List.mem_reverse] at h
  rcases h with (h | h) | h
  · exact hc instr h
  · exact zWord_distinct _ z a (hFlagZ _) (hFlagA _) hza instr h
  · exact hc instr h

private theorem cvqcPrivate6_reflectionSteps_correct {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z : Fin n) (hFlagZ : ∀ j, flags j ≠ z) (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j)
    (x : Qubits n) (hZ : x z = false) (hFlags : ∀ j, x (flags j) = false) :
    cvqcPrivate6_runPattern z (cvqcPrivate6_reflectionSteps p flags) x z = false ∧
    cvqcPrivate6_runPattern z (cvqcPrivate6_reflectionSteps p flags) x (flags (Fin.last p.length)) =
      p.all (fun t => x t.1 == t.2) := by
  let y := (cvqcPrivate6_PatternStep.enable (flags 0)).cvqcPrivate6_apply z x
  have hyz : y z = false := (Function.update_of_ne (hFlagZ 0).symm ..).trans hZ
  have hyTail : ∀ j : Fin p.length, y (flags j.succ) = false := by
    intro j
    have hne : flags j.succ ≠ flags 0 := fun h => Fin.succ_ne_zero j (flags.injective h)
    exact (Function.update_of_ne hne ..).trans (hFlags j.succ)
  have hy0 : y (flags 0) = true := by
    simp [y, cvqcPrivate6_PatternStep.cvqcPrivate6_apply, cvqcPrivate6_toggle, hFlags, hZ]
  have hall : p.all (fun t => y t.1 == t.2) = p.all (fun t => x t.1 == t.2) := by
    have hd : ∀ t ∈ p, y t.1 = x t.1 := fun t ht => Function.update_of_ne (hDataFlags t ht 0) ..
    exact cvqcPrivate6_all_congr_of_mem _ _ _ fun t ht => congrArg (fun b => b == t.2) (hd t ht)
  change cvqcPrivate6_runPattern z (cvqcPrivate6_andSteps p flags) y z = false ∧
    cvqcPrivate6_runPattern z (cvqcPrivate6_andSteps p flags) y (flags (Fin.last p.length)) = _
  constructor
  · rw [cvqcPrivate6_andSteps_preserve_z p flags z hFlagZ, hyz]
  · rw [cvqcPrivate6_andSteps_correct p flags z hFlagZ hDataFlags y hyz hyTail, hy0, hall, Bool.true_and]

/-- On inputs supported on zero scratch wires, the reflection acts diagonally on all wires.
The flags and the borrowed and zero scratch wires are therefore restored. -/
theorem basisReflectionWord_apply {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) (ψ : Qubits n → ℝ)
    (hClean : ∀ x, (x z = true ∨ ∃ j, x (flags j) = true) → ψ x = 0) :
    evalWord (basisReflectionWord p flags z a) ψ =
      fun x => if p.all (fun t => x t.1 == t.2) then -ψ x else ψ x := by
  have hv := cvqcPrivate6_reflectionSteps_valid p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags
  unfold basisReflectionWord
  rw [cvqcPrivate6_compiled_sign (cvqcPrivate6_reflectionSteps p flags) hv (hFlagZ _) (hFlagA _) hza]
  funext x
  by_cases h : x z = true ∨ ∃ j, x (flags j) = true
  · simp [hClean x h]
  · have hz : x z = false := Bool.eq_false_iff.mpr (fun ht => h (.inl ht))
    have hf : ∀ j, x (flags j) = false := fun j =>
      Bool.eq_false_iff.mpr (fun ht => h (.inr ⟨j, ht⟩))
    obtain ⟨hz', hf'⟩ := cvqcPrivate6_reflectionSteps_correct p flags z hFlagZ hDataFlags x hz hf
    simp [hz', hf']

/-- On each basis state with zero scratch wires the matrix has the required diagonal entry. -/
theorem basisReflectionWord_matrix_column {n : ℕ} (p : List (Fin n × Bool))
    (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) (hza : z ≠ a)
    (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) (x y : Qubits n)
    (hyz : y z = false) (hyf : ∀ j, y (flags j) = false) :
    wordMatrix (basisReflectionWord p flags z a) x y =
      if x = y then (if p.all (fun t => y t.1 == t.2) then -1 else 1) else 0 := by
  have hs : ∀ u, (u z = true ∨ ∃ j, u (flags j) = true) → Pi.single (M := fun _ : Qubits n => ℝ) y 1 u = 0 := by
    intro u hu
    apply Pi.single_eq_of_ne
    intro h
    subst u
    rcases hu with h | ⟨j, h⟩
    · simp [hyz] at h
    · simp [hyf] at h
  have he := congrFun (basisReflectionWord_apply p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags _
    hs) x
  rw [← mulVec_wordMatrix, Matrix.mulVec_single_one] at he
  refine he.trans ?_
  by_cases h : x = y
  · subst x
    simp
  · simp [h]

/-- A circuit working on the zero scratch subspace can compose with the reflection matrix
by replacing that reflection by the ideal diagonal phase matrix. -/
theorem basisReflectionWord_mul_cleanProjection {n : ℕ} (p : List (Fin n × Bool))
    (flags : Fin (p.length + 1) ↪ Fin n) (z a : Fin n) (hza : z ≠ a)
    (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) :
    let clean := Matrix.diagonal fun x : Qubits n => if x z = false ∧ ∀ j, x (flags j) = false then (1 : ℝ) else 0
    let selected := Matrix.diagonal fun x : Qubits n => if p.all (fun t => x t.1 == t.2) then (1 : ℝ) else 0
    wordMatrix (basisReflectionWord p flags z a) * clean = (1 - 2 • selected) * clean := by
  dsimp only
  ext x y
  simp only [Matrix.mul_diagonal, Matrix.sub_apply, Matrix.smul_apply]
  split_ifs with h
  · rw [basisReflectionWord_matrix_column p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags x y h.1 h.2]
    by_cases hxy : x = y
    · subst x
      simp only [Matrix.one_apply_eq, Matrix.diagonal_apply_eq, mul_one]
      cases hp : p.all (fun t => y t.1 == t.2) <;> simp only [Bool.false_eq_true, if_false, if_true] <;> norm_num
    · simp [hxy]
  · simp

end QSampVerif.RealInstr

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeLiteralMatch


set_option autoImplicit false

namespace QSampVerif.NativeLiteralMatch

open QAlgorithms QAlgorithms.Complexity
open scoped Matrix

private theorem cvqcPrivate7_oneWire_linear {n : ℕ} (M : Matrix Bool Bool ℂ) (i : Fin n) (a : ℂ) (ψ ξ : QState n) :
    apply1 M i (ψ + a • ξ) = apply1 M i ψ + a • apply1 M i ξ := by
  funext x
  simp only [apply1, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib]
  congr 1
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b _
  ring

private theorem cvqcPrivate7_instruction_linear {n : ℕ} (g : Instr n) (a : ℂ) (ψ ξ : QState n) :
    g.apply (ψ + a • ξ) = g.apply ψ + a • g.apply ξ := by
  cases g with
  | h i => exact cvqcPrivate7_oneWire_linear _ i a ψ ξ
  | s i => exact cvqcPrivate7_oneWire_linear _ i a ψ ξ
  | t i => exact cvqcPrivate7_oneWire_linear _ i a ψ ξ
  | x i => exact cvqcPrivate7_oneWire_linear _ i a ψ ξ
  | cnot i j h => rfl

private theorem cvqcPrivate7_layer_linear {n : ℕ} (layer : List (Instr n)) (a : ℂ) (ψ ξ : QState n) :
    runLayer layer (ψ + a • ξ) = runLayer layer ψ + a • runLayer layer ξ := by
  induction layer generalizing ψ ξ with
  | nil => rfl
  | cons g gs ih =>
    change runLayer gs (g.apply (ψ + a • ξ)) = _
    rw [cvqcPrivate7_instruction_linear, ih]
    rfl

private theorem cvqcPrivate7_circuit_linear {n : ℕ} (c : Layered n) (a : ℂ) (ψ ξ : QState n) :
    runLayered c (ψ + a • ξ) = runLayered c ψ + a • runLayered c ξ := by
  induction c generalizing ψ ξ with
  | nil => rfl
  | cons layer c ih =>
    change runLayered c (runLayer layer (ψ + a • ξ)) = _
    rw [cvqcPrivate7_layer_linear, ih]
    rfl

/-- The native reflection acts diagonally on arbitrary complex amplitudes supported
on its clean workspace. -/
theorem runReflection {n : ℕ} (p : List (Fin n × Bool)) (flags : Fin (p.length + 1) ↪ Fin n)
    (z a : Fin n) (hza : z ≠ a) (hFlagZ : ∀ j, flags j ≠ z) (hFlagA : ∀ j, flags j ≠ a)
    (hDataZ : ∀ t ∈ p, t.1 ≠ z) (hDataA : ∀ t ∈ p, t.1 ≠ a)
    (hDataFlags : ∀ t ∈ p, ∀ j, t.1 ≠ flags j) (ψ : QState n)
    (hClean : ∀ x, (x z = true ∨ ∃ j, x (flags j) = true) → ψ x = 0) :
    runLayered (nativeLayeredWord (RealInstr.basisReflectionWord p flags z a)) ψ =
      fun x => if p.all (fun t => x t.1 == t.2) then -ψ x else ψ x := by
  let rePart : Qubits n → ℝ := fun x => (ψ x).re
  let imPart : Qubits n → ℝ := fun x => (ψ x).im
  let w := RealInstr.basisReflectionWord p flags z a
  have hDistinct : ∀ h ∈ w, h.DistinctWires :=
    RealInstr.basisReflectionWord_distinct p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags
  have hr : ∀ x, (x z = true ∨ ∃ j, x (flags j) = true) → rePart x = 0 := by
    intro x hx
    simp [rePart, hClean x hx]
  have hi : ∀ x, (x z = true ∨ ∃ j, x (flags j) = true) → imPart x = 0 := by
    intro x hx
    simp [imPart, hClean x hx]
  have hSplit : (fun x => (rePart x : ℂ)) + Complex.I • (fun x => (imPart x : ℂ)) = ψ := by
    funext x
    change (ψ x).re + Complex.I * (ψ x).im = ψ x
    simpa only [mul_comm Complex.I] using (Complex.re_add_im (ψ x))
  have h := cvqcPrivate7_circuit_linear (nativeLayeredWord w) Complex.I
    (fun x => (rePart x : ℂ)) (fun x => (imPart x : ℂ))
  rw [hSplit, runLayered_nativeLayeredWord _ hDistinct, runLayered_nativeLayeredWord _ hDistinct,
    RealInstr.basisReflectionWord_apply p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags rePart hr,
    RealInstr.basisReflectionWord_apply p flags z a hza hFlagZ hFlagA hDataZ hDataA hDataFlags imPart hi] at h
  rw [h]
  funext x
  have hx := congrFun hSplit x
  change (rePart x : ℂ) + Complex.I * (imPart x : ℂ) = ψ x at hx
  cases hPat : p.all (fun t => x t.1 == t.2) with
  | false => simpa only [hPat, Bool.false_eq_true, ↓reduceIte, Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hx
  | true =>
    simp only [hPat, ↓reduceIte, Complex.ofReal_neg, Pi.add_apply, Pi.smul_apply, smul_eq_mul, ← hx]
    ring

/-- A literal binary program record, a target selection bit, and its clean workspace. -/
structure Layout (n : ℕ) where
  pattern : List (Fin n × Bool)
  target : Fin n
  zero : Fin n
  borrow : Fin n
  flags : Fin ((pattern ++ [(target, true)]).length + 1) ↪ Fin n
  zero_ne_borrow : zero ≠ borrow
  flags_ne_zero : ∀ j, flags j ≠ zero
  flags_ne_borrow : ∀ j, flags j ≠ borrow
  data_ne_zero : ∀ t ∈ pattern ++ [(target, true)], t.1 ≠ zero
  data_ne_borrow : ∀ t ∈ pattern ++ [(target, true)], t.1 ≠ borrow
  data_ne_flags : ∀ t ∈ pattern ++ [(target, true)], ∀ j, t.1 ≠ flags j
  pattern_ne_target : ∀ t ∈ pattern, t.1 ≠ target

private abbrev cvqcPrivate7_expanded {n : ℕ} (L : Layout n) := L.pattern ++ [(L.target, true)]

/-- Test the immutable program wires against the literal bit pattern. -/
def patternMatches {n : ℕ} (L : Layout n) (x : Qubits n) : Bool := L.pattern.all fun t => x t.1 == t.2

/-- Amplitudes outside the clean workspace are precisely those with a dirty scratch bit. -/
def dirty {n : ℕ} (L : Layout n) (x : Qubits n) : Prop := x L.zero = true ∨ ∃ j, x (L.flags j) = true

private theorem cvqcPrivate7_target_ne_zero {n : ℕ} (L : Layout n) : L.target ≠ L.zero :=
  L.data_ne_zero (L.target, true) (by simp)

private theorem cvqcPrivate7_target_ne_flags {n : ℕ} (L : Layout n) (j : Fin ((cvqcPrivate7_expanded L).length + 1)) : L.target ≠ L.flags j :=
  L.data_ne_flags (L.target, true) (by simp) j

private theorem cvqcPrivate7_dirty_update {n : ℕ} (L : Layout n) (x : Qubits n) (b : Bool) :
    dirty L (Function.update x L.target b) ↔ dirty L x := by
  have hf (j : Fin ((cvqcPrivate7_expanded L).length + 1)) :
      Function.update x L.target b (L.flags j) = x (L.flags j) :=
    Function.update_of_ne (cvqcPrivate7_target_ne_flags L j).symm b x
  simp only [dirty, Function.update_of_ne (cvqcPrivate7_target_ne_zero L).symm, hf]

private theorem cvqcPrivate7_matches_update_of_free {n : ℕ} (L : Layout n) (wire : Fin n)
    (hFree : ∀ t ∈ L.pattern, t.1 ≠ wire) (x : Qubits n) (b : Bool) :
    patternMatches L (Function.update x wire b) = patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches, List.all_eq_true]
  constructor
  · intro h t ht
    simpa only [Function.update_of_ne (hFree t ht)] using h t ht
  · intro h t ht
    simpa only [Function.update_of_ne (hFree t ht)] using h t ht

private theorem cvqcPrivate7_matches_update {n : ℕ} (L : Layout n) (x : Qubits n) (b : Bool) :
    patternMatches L (Function.update x L.target b) = patternMatches L x :=
  cvqcPrivate7_matches_update_of_free L L.target L.pattern_ne_target x b

/-- The literal equality test flips one selection bit and leaves the input record available. -/
def circuit {n : ℕ} (L : Layout n) : Layered n :=
  [[.h L.target]] ++ nativeLayeredWord (RealInstr.basisReflectionWord (cvqcPrivate7_expanded L) L.flags L.zero L.borrow) ++ [[.h L.target]]

private theorem cvqcPrivate7_embed_basisReflectionWord {n m : ℕ} (e : Fin n ↪ Fin m)
    (p : List (Fin n × Bool)) (q : List (Fin m × Bool))
    (f : Fin (p.length + 1) ↪ Fin n) (g : Fin (q.length + 1) ↪ Fin m)
    (z a : Fin n) (hp : q = p.map (fun t => (e t.1, t.2)))
    (hf : ∀ i j, i.val = j.val → g j = e (f i)) :
    RealInstr.basisReflectionWord q g (e z) (e a) =
      (RealInstr.basisReflectionWord p f z a).map (RealInstr.embed e) := by
  have hLen : q.length = p.length := by rw [hp, List.length_map]
  have hx (i : Fin n) : (RealInstr.xWord i z a).map (RealInstr.embed e) =
      RealInstr.xWord (e i) (e z) (e a) := rfl
  have hz (i : Fin n) : (RealInstr.zWord i z a).map (RealInstr.embed e) =
      RealInstr.zWord (e i) (e z) (e a) := rfl
  have hc (i j k : Fin n) : (RealInstr.ccxWord i j k).map (RealInstr.embed e) =
      RealInstr.ccxWord (e i) (e j) (e k) := rfl
  have hRows :
      RealInstr.basisReflectionRows q g (e z) (e a) =
        (RealInstr.basisReflectionRows p f z a).map (List.map (RealInstr.embed e)) := by
    apply List.ext_getElem (by simp [RealInstr.basisReflectionRows, hLen])
    intro i hi hj
    have hiq : i < q.length := by simpa [RealInstr.basisReflectionRows] using hi
    have hip : i < p.length := by simpa [RealInstr.basisReflectionRows] using hj
    have hPair : q[i] = (e p[i].1, p[i].2) := by simp [hp]
    have hPrev := hf (Fin.castSucc ⟨i, hip⟩) (Fin.castSucc ⟨i, hiq⟩) rfl
    have hNext := hf (Fin.succ ⟨i, hip⟩) (Fin.succ ⟨i, hiq⟩) rfl
    simp only [RealInstr.basisReflectionRows, List.getElem_map, List.getElem_ofFn,
      List.get_eq_getElem]
    rw [hPair, hPrev, hNext]
    cases p[i].2 <;> simp [List.map_append, hx, hc]
  rw [RealInstr.basisReflectionWord_eq_rows, RealInstr.basisReflectionWord_eq_rows]
  simp only [List.map_append, List.map_reverse, hRows, ← List.map_flatten, hx, hz,
    hf 0 0 rfl, hf (Fin.last p.length) (Fin.last q.length) hLen.symm]

private theorem cvqcPrivate7_embedCircuit_append {n m : ℕ} (e : Fin n ↪ Fin m) (a b : Layered n) :
    Steane.embedCircuit e (a ++ b) = Steane.embedCircuit e a ++ Steane.embedCircuit e b :=
  List.map_append

/-- A literal-match circuit depends only on its ordered pattern and workspace wires. -/
theorem circuit_embed {n m : ℕ} (e : Fin n ↪ Fin m) (L : Layout n) (R : Layout m)
    (hp : R.pattern = L.pattern.map (fun t => (e t.1, t.2)))
    (ht : R.target = e L.target) (hz : R.zero = e L.zero) (ha : R.borrow = e L.borrow)
    (hf : ∀ i j, i.val = j.val → R.flags j = e (L.flags i)) :
    circuit R = Steane.embedCircuit e (circuit L) := by
  have hw : cvqcPrivate7_expanded R = (cvqcPrivate7_expanded L).map (fun t => (e t.1, t.2)) := by
    simp [cvqcPrivate7_expanded, hp, ht]
  have hr := cvqcPrivate7_embed_basisReflectionWord e (cvqcPrivate7_expanded L) (cvqcPrivate7_expanded R) L.flags R.flags L.zero L.borrow hw hf
  rw [circuit, circuit, cvqcPrivate7_embedCircuit_append, cvqcPrivate7_embedCircuit_append, hz, ha, hr, nativeLayeredWord_embed]
  rw [ht]
  rfl

private theorem cvqcPrivate7_run_append {n : ℕ} (a b : Layered n) (ψ : QState n) :
    runLayered (a ++ b) ψ = runLayered b (runLayered a ψ) := List.foldl_append ..

/-- Native Clifford+T implements a literal pattern test coherently. All scratch
wires are restored and the final output bit is toggled exactly upon a match. -/
theorem run_circuit {n : ℕ} (L : Layout n) (ψ : QState n) (hClean : ∀ x, dirty L x → ψ x = 0) (x : Qubits n) :
    runLayered (circuit L) ψ x = ψ (Function.update x L.target (xor (x L.target) (patternMatches L x))) := by
  have hH : ∀ x, dirty L x → apply1 hMat L.target ψ x = 0 := by
    intro y hy
    unfold apply1
    have hz (b : Bool) : ψ (Function.update y L.target b) = 0 := hClean _ ((cvqcPrivate7_dirty_update L y b).mpr hy)
    simp [hz]
  simp only [circuit, cvqcPrivate7_run_append]
  change apply1 hMat L.target (runLayered (nativeLayeredWord (RealInstr.basisReflectionWord
    (cvqcPrivate7_expanded L) L.flags L.zero L.borrow)) (apply1 hMat L.target ψ)) x = _
  rw [runReflection (cvqcPrivate7_expanded L) L.flags L.zero L.borrow L.zero_ne_borrow L.flags_ne_zero L.flags_ne_borrow
    L.data_ne_zero L.data_ne_borrow L.data_ne_flags _ hH]
  have hExpr (y : Qubits n) : (cvqcPrivate7_expanded L).all (fun t => y t.1 == t.2) = (patternMatches L y && y L.target) := by
    simp [cvqcPrivate7_expanded, patternMatches]
  simp only [hExpr]
  exact NativeControlledGates.hadamard_conditionalPhase L.target (patternMatches L) (cvqcPrivate7_matches_update L) ψ x

/-- The scratch wires remain zero after every literal test. -/
theorem circuit_clean {n : ℕ} (L : Layout n) (ψ : QState n) (hClean : ∀ x, dirty L x → ψ x = 0)
    (x : Qubits n) (hx : dirty L x) : runLayered (circuit L) ψ x = 0 := by
  rw [run_circuit L ψ hClean]
  exact hClean _ ((cvqcPrivate7_dirty_update L x _).mpr hx)

/-- Each literal comparison uses a linear number of native instructions. -/
theorem circuit_numInstr_le {n : ℕ} (L : Layout n) :
    numInstr (circuit L) ≤ 2 + 35 * (126 * (L.pattern.length + 1) + 92) := by
  have h := nativeLayeredWord_numInstr (RealInstr.basisReflectionWord (cvqcPrivate7_expanded L) L.flags L.zero L.borrow)
  have hg := RealInstr.basisReflectionWord_length (cvqcPrivate7_expanded L) L.flags L.zero L.borrow
  have hL : (cvqcPrivate7_expanded L).length = L.pattern.length + 1 := by simp [cvqcPrivate7_expanded]
  rw [hL] at hg
  simp only [circuit, numInstr, List.map_append, List.map_cons, List.map_nil, List.sum_append,
    List.sum_cons, List.sum_nil, List.length_cons, List.length_nil, Nat.add_zero]
  change 1 + numInstr _ + 1 ≤ _
  omega

private def cvqcPrivate7_flipOnMatch {n : ℕ} (L : Layout n) (x : Qubits n) : Qubits n :=
  Function.update x L.target (xor (x L.target) (patternMatches L x))

private theorem cvqcPrivate7_flip_involutive {n : ℕ} (L : Layout n) (x : Qubits n) : cvqcPrivate7_flipOnMatch L (cvqcPrivate7_flipOnMatch L x) = x := by
  have hx := cvqcPrivate7_matches_update L x (xor (x L.target) (patternMatches L x))
  dsimp only [cvqcPrivate7_flipOnMatch]
  rw [Function.update_self, hx, Function.update_idem]
  have h : xor (xor (x L.target) (patternMatches L x)) (patternMatches L x) = x L.target := by
    cases x L.target <;> cases patternMatches L x <;> rfl
  rw [h, Function.update_eq_self]

private theorem cvqcPrivate7_flip_commutes_update {n : ℕ} (L : Layout n) (wire : Fin n) (h : L.target ≠ wire)
    (hPattern : ∀ t ∈ L.pattern, t.1 ≠ wire) (x : Qubits n) (b : Bool) :
    cvqcPrivate7_flipOnMatch L (Function.update x wire b) = Function.update (cvqcPrivate7_flipOnMatch L x) wire b := by
  unfold cvqcPrivate7_flipOnMatch
  rw [Function.update_of_ne h, cvqcPrivate7_matches_update_of_free L wire hPattern, Function.update_comm h]

private theorem cvqcPrivate7_gate_commutes_match {n : ℕ} (L : Layout n) (g : Instr n)
    (hTarget : L.target ∉ g.support) (hPattern : ∀ t ∈ L.pattern, t.1 ∉ g.support)
    (ψ : QState n) (x : Qubits n) :
    g.apply (ψ ∘ cvqcPrivate7_flipOnMatch L) (cvqcPrivate7_flipOnMatch L x) = g.apply ψ x := by
  have hOne (M : Matrix Bool Bool ℂ) (i : Fin n) (hi : L.target ≠ i)
      (hs : ∀ t ∈ L.pattern, t.1 ≠ i) :
      apply1 M i (ψ ∘ cvqcPrivate7_flipOnMatch L) (cvqcPrivate7_flipOnMatch L x) = apply1 M i ψ x := by
    unfold apply1
    have hsame : cvqcPrivate7_flipOnMatch L x i = x i := Function.update_of_ne hi.symm _ _
    rw [hsame]
    apply Finset.sum_congr rfl
    intro b _
    rw [Function.comp_apply, ← cvqcPrivate7_flip_commutes_update L i hi hs, cvqcPrivate7_flip_involutive]
  cases g with
  | h i => exact hOne _ i (by simpa [Instr.support] using hTarget) (by simpa [Instr.support] using hPattern)
  | s i => exact hOne _ i (by simpa [Instr.support] using hTarget) (by simpa [Instr.support] using hPattern)
  | t i => exact hOne _ i (by simpa [Instr.support] using hTarget) (by simpa [Instr.support] using hPattern)
  | x i => exact hOne _ i (by simpa [Instr.support] using hTarget) (by simpa [Instr.support] using hPattern)
  | cnot i j hij =>
    have hT : L.target ≠ i ∧ L.target ≠ j := by simpa [Instr.support] using hTarget
    have hP (t : Fin n × Bool) (ht : t ∈ L.pattern) : t.1 ≠ j :=
      (show t.1 ≠ i ∧ t.1 ≠ j by simpa [Instr.support] using hPattern t ht).2
    have hI : cvqcPrivate7_flipOnMatch L x i = x i := Function.update_of_ne hT.1.symm _ _
    have hJ : cvqcPrivate7_flipOnMatch L x j = x j := Function.update_of_ne hT.2.symm _ _
    change ψ (cvqcPrivate7_flipOnMatch L (Function.update (cvqcPrivate7_flipOnMatch L x) j
      (xor (cvqcPrivate7_flipOnMatch L x j) (cvqcPrivate7_flipOnMatch L x i)))) = ψ (Function.update x j (xor (x j) (x i)))
    rw [hI, hJ, ← cvqcPrivate7_flip_commutes_update L j hT.2 hP, cvqcPrivate7_flip_involutive]

/-- A fixed native gate, selected by equality against a literal program record. -/
structure MatchedInstruction (n : ℕ) where
  layout : Layout n
  gate : Instr n
  targetFree : layout.target ∉ gate.support
  zeroFree : layout.zero ∉ gate.support
  flagsFree : ∀ j, layout.flags j ∉ gate.support
  patternFree : ∀ t ∈ layout.pattern, t.1 ∉ gate.support

def controlledPart {n : ℕ} (g : MatchedInstruction n) : List (Instr n) :=
  NativeControlledGates.controlledInstr g.layout.target g.layout.zero g.gate
    g.targetFree g.zeroFree (cvqcPrivate7_target_ne_zero g.layout)

/-- Compute the record match, run the selected gate, and erase the match bit. -/
def matchedCircuit {n : ℕ} (g : MatchedInstruction n) : Layered n :=
  circuit g.layout ++ singletonLayers [controlledPart g] ++ circuit g.layout

/-- A literal-controlled instruction is a fixed template under ordered wire placement. -/
theorem matchedCircuit_embed {n m : ℕ} (e : Fin n ↪ Fin m)
    (L : MatchedInstruction n) (R : MatchedInstruction m)
    (hg : R.gate = Steane.embedInstr e L.gate)
    (hp : R.layout.pattern = L.layout.pattern.map (fun t => (e t.1, t.2)))
    (ht : R.layout.target = e L.layout.target) (hz : R.layout.zero = e L.layout.zero)
    (ha : R.layout.borrow = e L.layout.borrow)
    (hf : ∀ j k, j.val = k.val → R.layout.flags k = e (L.layout.flags j)) :
    matchedCircuit R = Steane.embedCircuit e (matchedCircuit L) := by
  have hControl (flag zero : Fin m) (gate : Instr m)
      (hFlag : flag ∉ gate.support) (hZero : zero ∉ gate.support) (hne : flag ≠ zero)
      (hFlagEq : flag = e L.layout.target) (hZeroEq : zero = e L.layout.zero)
      (hGateEq : gate = Steane.embedInstr e L.gate) :
      NativeControlledGates.controlledInstr flag zero gate hFlag hZero hne =
        (controlledPart L).map (Steane.embedInstr e) := by
    subst flag
    subst zero
    subst gate
    exact NativeControlledGates.controlledInstr_embed e L.layout.target L.layout.zero L.gate
      L.targetFree L.zeroFree (cvqcPrivate7_target_ne_zero _) hFlag hZero hne
  have hPart : controlledPart R = (controlledPart L).map (Steane.embedInstr e) :=
    hControl R.layout.target R.layout.zero R.gate R.targetFree R.zeroFree (cvqcPrivate7_target_ne_zero _) ht hz hg
  have hC := circuit_embed e L.layout R.layout hp ht hz ha hf
  have hOne (w : List (Instr n)) :
      singletonLayers [w.map (Steane.embedInstr e)] = Steane.embedCircuit e (singletonLayers [w]) := by
    simp [singletonLayers, Steane.embedCircuit, List.map_map, Function.comp_def]
  rw [matchedCircuit, matchedCircuit, cvqcPrivate7_embedCircuit_append, cvqcPrivate7_embedCircuit_append, hC, hPart, hOne]

theorem matchedCircuit_embed_x {n m : ℕ} (e : Fin n ↪ Fin m)
    (L : MatchedInstruction n) (R : MatchedInstruction m) (i : Fin n)
    (hl : L.gate = .x i) (hr : R.gate = .x (e i))
    (hp : R.layout.pattern = L.layout.pattern.map (fun t => (e t.1, t.2)))
    (ht : R.layout.target = e L.layout.target) (hz : R.layout.zero = e L.layout.zero)
    (ha : R.layout.borrow = e L.layout.borrow)
    (hf : ∀ j k, j.val = k.val → R.layout.flags k = e (L.layout.flags j)) :
    matchedCircuit R = Steane.embedCircuit e (matchedCircuit L) :=
  matchedCircuit_embed e L R (by rw [hl, hr]; rfl) hp ht hz ha hf

private theorem cvqcPrivate7_zero_gate_on_fiber {n : ℕ} (g : Instr n) (ψ : QState n) (x : Qubits n)
    (h : ∀ y : Qubits n, (∀ j, j ∉ g.support → y j = x j) → ψ y = 0) : g.apply ψ x = 0 := by
  rw [NativeControlledGates.gate_preserves_fiber g ψ (fun _ => 0) x h]
  cases g <;> simp [Instr.apply, apply1, cnotState]

private theorem cvqcPrivate7_dirty_preserved_in_gate_fiber {n : ℕ} (g : MatchedInstruction n) (x y : Qubits n)
    (hy : ∀ j, j ∉ g.gate.support → y j = x j) (hx : dirty g.layout x) : dirty g.layout y := by
  rcases hx with hz | ⟨j, hj⟩
  · exact Or.inl ((hy g.layout.zero g.zeroFree).trans hz)
  · exact Or.inr ⟨j, (hy _ (g.flagsFree j)).trans hj⟩

private theorem cvqcPrivate7_controlled_keeps_clean {n : ℕ} (g : MatchedInstruction n) (ψ : QState n)
    (hψ : ∀ x, dirty g.layout x → ψ x = 0) :
    ∀ x, dirty g.layout x → runLayer (controlledPart g) ψ x = 0 := by
  intro x hx
  by_cases hZero : x g.layout.zero = false
  · have hg : g.gate.apply ψ x = 0 := by
      apply cvqcPrivate7_zero_gate_on_fiber
      intro y hy
      exact hψ y (cvqcPrivate7_dirty_preserved_in_gate_fiber g x y hy hx)
    unfold controlledPart
    rw [NativeControlledGates.run_controlledInstr _ _ _ _ _ _ _ _ hZero, hg, hψ x hx, ite_self]
  · have hz : x g.layout.zero = true := Bool.eq_true_of_not_eq_false hZero
    exact NativeControlledGates.controlledInstr_clean g.layout.target g.layout.zero g.gate
      g.targetFree g.zeroFree (cvqcPrivate7_target_ne_zero g.layout) ψ (fun y hy => hψ y (.inl hy)) x hz

/-- The fixed circuit reads a padded literal record without changing it, and restores
all scratch, including the selection bit on the initialized branch. -/
theorem run_matchedCircuit {n : ℕ} (g : MatchedInstruction n) (ψ : QState n)
    (hClean : ∀ x, dirty g.layout x → ψ x = 0) (x : Qubits n) (hZero : x g.layout.zero = false) :
    runLayered (matchedCircuit g) ψ x =
      if xor (x g.layout.target) (patternMatches g.layout x) then g.gate.apply ψ x else ψ x := by
  let L := g.layout
  let before := runLayered (circuit L) ψ
  let after := runLayer (controlledPart g) before
  have hBefore : ∀ y, dirty L y → before y = 0 := circuit_clean L ψ hClean
  have hAfter : ∀ y, dirty L y → after y = 0 := cvqcPrivate7_controlled_keeps_clean g before hBefore
  have hBeforeEq : before = ψ ∘ cvqcPrivate7_flipOnMatch L := funext (run_circuit L ψ hClean)
  unfold matchedCircuit
  rw [cvqcPrivate7_run_append, cvqcPrivate7_run_append, singletonLayers_run]
  change runLayered (circuit L) after x = _
  rw [run_circuit L after hAfter]
  change after (cvqcPrivate7_flipOnMatch L x) = _
  have hX : cvqcPrivate7_flipOnMatch L x L.zero = false := (Function.update_of_ne (cvqcPrivate7_target_ne_zero L).symm _ _).trans hZero
  have hCtrl := NativeControlledGates.run_controlledInstr L.target L.zero g.gate g.targetFree g.zeroFree
    (cvqcPrivate7_target_ne_zero L) before (cvqcPrivate7_flipOnMatch L x) hX
  change after (cvqcPrivate7_flipOnMatch L x) = _ at hCtrl
  rw [hCtrl, hBeforeEq]
  rw [cvqcPrivate7_gate_commutes_match L g.gate g.targetFree g.patternFree, Function.comp_apply, cvqcPrivate7_flip_involutive]
  rw [show cvqcPrivate7_flipOnMatch L x L.target = xor (x L.target) (patternMatches L x) from Function.update_self ..]

/-- A program record with an initialized selection bit applies exactly its matching gate. -/
theorem run_matchedCircuit_cleanFlag {n : ℕ} (g : MatchedInstruction n) (ψ : QState n)
    (hClean : ∀ x, dirty g.layout x → ψ x = 0) (x : Qubits n)
    (hZero : x g.layout.zero = false) (hFlag : x g.layout.target = false) :
    runLayered (matchedCircuit g) ψ x = if patternMatches g.layout x then g.gate.apply ψ x else ψ x := by
  rw [run_matchedCircuit g ψ hClean x hZero, hFlag, Bool.false_xor]

/-- The entire compute, dispatch and uncompute word leaves workspace and one-shot
selection wires available for the next record. -/
theorem matchedCircuit_clean {n : ℕ} (g : MatchedInstruction n) (ψ : QState n)
    (hClean : ∀ x, dirty g.layout x ∨ x g.layout.target = true → ψ x = 0) (x : Qubits n)
    (hx : dirty g.layout x ∨ x g.layout.target = true) : runLayered (matchedCircuit g) ψ x = 0 := by
  have hd : ∀ y, dirty g.layout y → ψ y = 0 := fun y hy => hClean y (.inl hy)
  by_cases hZero : x g.layout.zero = false
  · have hGate : g.gate.apply ψ x = 0 := by
      apply cvqcPrivate7_zero_gate_on_fiber
      intro y hy
      apply hClean
      rcases hx with hDirty | hTrue
      · exact .inl (cvqcPrivate7_dirty_preserved_in_gate_fiber g x y hy hDirty)
      · exact .inr ((hy _ g.targetFree).trans hTrue)
    rw [run_matchedCircuit g ψ hd x hZero, hGate, hClean x hx, ite_self]
  · let before := runLayered (circuit g.layout) ψ
    let after := runLayer (controlledPart g) before
    have hBefore : ∀ y, dirty g.layout y → before y = 0 := circuit_clean g.layout ψ hd
    have hAfter : ∀ y, dirty g.layout y → after y = 0 := cvqcPrivate7_controlled_keeps_clean g before hBefore
    unfold matchedCircuit
    rw [cvqcPrivate7_run_append, cvqcPrivate7_run_append, singletonLayers_run]
    change runLayered (circuit g.layout) after x = 0
    exact circuit_clean g.layout after hAfter x (.inl (Bool.eq_true_of_not_eq_false hZero))

/-- The code of a static table of literal program records. Actual program bits are
read from wires when the circuit runs. -/
def tableCircuit {n : ℕ} (table : List (MatchedInstruction n)) : Layered n := table.flatMap matchedCircuit

/-- The gate word specified by literal matches in the program record registers. -/
def selectedGates {n : ℕ} (table : List (MatchedInstruction n)) (x : Qubits n) : List (Instr n) :=
  table.filterMap fun g => if patternMatches g.layout x then some g.gate else none

/-- Reuse the same clean workspace for every literal record in the table. -/
theorem tableCircuit_clean {n : ℕ} (table : List (MatchedInstruction n)) (dirtySpace : Qubits n → Prop)
    (hSpace : ∀ g ∈ table, ∀ x, dirtySpace x ↔ dirty g.layout x ∨ x g.layout.target = true)
    (ψ : QState n) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits n) (hx : dirtySpace x) :
    runLayered (tableCircuit table) ψ x = 0 := by
  induction table generalizing ψ with
  | nil => exact hψ x hx
  | cons g gs ih =>
    have hGate (y : Qubits n) (hy : dirtySpace y) : runLayered (matchedCircuit g) ψ y = 0 :=
      matchedCircuit_clean g ψ (fun z hz => hψ z ((hSpace g List.mem_cons_self z).mpr hz)) y
        ((hSpace g List.mem_cons_self y).mp hy)
    simp only [tableCircuit, List.flatMap_cons, cvqcPrivate7_run_append]
    exact ih (fun q hq => hSpace q (List.mem_cons_of_mem _ hq)) _ hGate

private theorem cvqcPrivate7_pattern_in_fiber {n : ℕ} (L : Layout n) (g : Instr n) (x y : Qubits n)
    (hFree : ∀ t ∈ L.pattern, t.1 ∉ g.support) (hFiber : ∀ k, k ∉ g.support → y k = x k) :
    patternMatches L y = patternMatches L x := by
  apply Bool.eq_iff_iff.mpr
  simp only [patternMatches, List.all_eq_true]
  constructor
  · intro h t ht
    simpa only [hFiber t.1 (hFree t ht)] using h t ht
  · intro h t ht
    simpa only [hFiber t.1 (hFree t ht)] using h t ht

/-- A fixed table of padded native-gate records implements the gate word selected
by the program register. The supplied input amplitudes may be entangled with the
program, while its bit values and the initialized workspace are preserved. -/
theorem run_tableCircuit {n : ℕ} (table : List (MatchedInstruction n)) (dirtySpace : Qubits n → Prop)
    (hSpace : ∀ g ∈ table, ∀ x, dirtySpace x ↔ dirty g.layout x ∨ x g.layout.target = true)
    (hData : ∀ a ∈ table, ∀ b ∈ table, ∀ t ∈ a.layout.pattern, t.1 ∉ b.gate.support)
    (ψ : QState n) (hψ : ∀ x, dirtySpace x → ψ x = 0) (x : Qubits n) (hx : ¬dirtySpace x) :
    runLayered (tableCircuit table) ψ x = runLayer (selectedGates table x) ψ x := by
  induction table using List.reverseRecOn generalizing x with
  | nil => rfl
  | append_singleton word g ih =>
    have hMem : g ∈ word ++ [g] := by simp
    have hSpaceWord : ∀ a ∈ word, ∀ y, dirtySpace y ↔ dirty a.layout y ∨ y a.layout.target = true :=
      fun a ha => hSpace a (List.mem_append_left _ ha)
    have hDataWord : ∀ a ∈ word, ∀ b ∈ word, ∀ t ∈ a.layout.pattern, t.1 ∉ b.gate.support :=
      fun a ha b hb => hData a (List.mem_append_left _ ha) b (List.mem_append_left _ hb)
    let state := runLayered (tableCircuit word) ψ
    have hState : ∀ y, dirtySpace y → state y = 0 := tableCircuit_clean word dirtySpace hSpaceWord ψ hψ
    have hZero : x g.layout.zero = false := Bool.eq_false_iff.mpr (fun hz => hx ((hSpace g hMem x).mpr (.inl (.inl hz))))
    have hFlag : x g.layout.target = false := Bool.eq_false_iff.mpr (fun hg => hx ((hSpace g hMem x).mpr (.inr hg)))
    have hRun : runLayered (tableCircuit (word ++ [g])) ψ x = runLayered (matchedCircuit g) state x := by
      simp [tableCircuit, List.flatMap_append, cvqcPrivate7_run_append, state]
    have hWord : selectedGates (word ++ [g]) x = selectedGates word x ++
        (if patternMatches g.layout x then [g.gate] else []) := by
      cases hg : patternMatches g.layout x <;> simp [selectedGates, hg]
    rw [hRun, run_matchedCircuit_cleanFlag g state (fun y hy => hState y ((hSpace g hMem y).mpr (.inl hy))) x hZero hFlag,
      hWord]
    cases hg : patternMatches g.layout x with
    | false =>
      simpa [hg, state] using ih hSpaceWord hDataWord x hx
    | true =>
      simp only [↓reduceIte]
      rw [show runLayer (selectedGates word x ++ [g.gate]) ψ x =
        runLayer [g.gate] (runLayer (selectedGates word x) ψ) x from congrFun (List.foldl_append ..) x]
      change g.gate.apply state x = g.gate.apply (runLayer (selectedGates word x) ψ) x
      apply NativeControlledGates.gate_preserves_fiber
      intro y hy
      have hySafe : ¬dirtySpace y := by
        intro hyBad
        apply hx
        have hyW := (hSpace g hMem y).mp hyBad
        apply (hSpace g hMem x).mpr
        rcases hyW with hd | ht
        · exact .inl (cvqcPrivate7_dirty_preserved_in_gate_fiber g y x (fun j hj => (hy j hj).symm) hd)
        · exact .inr ((hy g.layout.target g.targetFree).symm.trans ht)
      change runLayered (tableCircuit word) ψ y = _
      rw [ih hSpaceWord hDataWord y hySafe]
      have hSameWord : selectedGates word y = selectedGates word x := by
        apply List.filterMap_congr
        intro a ha
        have he := cvqcPrivate7_pattern_in_fiber a.layout g.gate x y (hData a (List.mem_append_left _ ha) g hMem) hy
        rw [he]
      rw [hSameWord]

private theorem cvqcPrivate7_numInstr_append {n : ℕ} (a b : Layered n) :
    numInstr (a ++ b) = numInstr a + numInstr b := by
  simp [numInstr]

theorem circuit_valid {n : ℕ} (L : Layout n) : ∀ l ∈ circuit L, LayerOk l := by
  intro l hl
  simp only [circuit, List.mem_append, List.mem_singleton] at hl
  rcases hl with (rfl | hl) | rfl
  · simp [LayerOk]
  · exact nativeLayeredWord_valid _ _ hl
  · simp [LayerOk]

theorem matchedCircuit_valid {n : ℕ} (g : MatchedInstruction n) :
    ∀ l ∈ matchedCircuit g, LayerOk l := by
  intro l hl
  simp only [matchedCircuit, List.mem_append] at hl
  rcases hl with (hl | hl) | hl
  · exact circuit_valid _ _ hl
  · exact singletonLayers_layerOk _ _ hl
  · exact circuit_valid _ _ hl

/-- Literal dispatch uses two record comparisons and one controlled native gate. -/
theorem matchedCircuit_numInstr_le {n : ℕ} (g : MatchedInstruction n) :
    numInstr (matchedCircuit g) ≤ 2 * (2 + 35 * (126 * (g.layout.pattern.length + 1) + 92)) + 75 := by
  simp only [matchedCircuit, cvqcPrivate7_numInstr_append, singletonLayers_numInstr]
  have hCompare := circuit_numInstr_le g.layout
  have hGate : numInstr [controlledPart g] ≤ 75 := by
    simpa [numInstr, controlledPart] using NativeControlledGates.controlledInstr_length
      g.layout.target g.layout.zero g.gate g.targetFree g.zeroFree (cvqcPrivate7_target_ne_zero g.layout)
  omega

theorem tableCircuit_valid {n : ℕ} (table : List (MatchedInstruction n)) :
    ∀ l ∈ tableCircuit table, LayerOk l := by
  intro l hl
  obtain ⟨g, _, hg⟩ := List.mem_flatMap.mp hl
  exact matchedCircuit_valid g l hg

/-- The table cost is linear in both the number and the maximum length of records. -/
theorem tableCircuit_numInstr_le {n : ℕ} (table : List (MatchedInstruction n)) (b : ℕ)
    (hLen : ∀ g ∈ table, g.layout.pattern.length ≤ b) :
    numInstr (tableCircuit table) ≤ table.length * (2 * (2 + 35 * (126 * (b + 1) + 92)) + 75) := by
  induction table with
  | nil => simp only [tableCircuit, List.flatMap_nil, numInstr, List.map_nil, List.sum_nil,
      List.length_nil, Nat.zero_mul, Nat.le_refl]
  | cons g gs ih =>
    rw [tableCircuit, List.flatMap_cons, cvqcPrivate7_numInstr_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hTail := ih (fun a ha => hLen a (List.mem_cons_of_mem _ ha))
    have hHead := matchedCircuit_numInstr_le g
    have h := hLen g List.mem_cons_self
    change numInstr (gs.flatMap matchedCircuit) ≤ _ at hTail
    omega

end QSampVerif.NativeLiteralMatch

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_TicketHadamard


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms
open scoped Matrix

theorem run_hadamards_basis {n : ℕ} (wires : List (Fin n)) (hNodup : wires.Nodup)
    (b x : Qubits n) (hBasis : ∀ i ∈ wires, b i = false) :
    RealInstr.run (wires.map RealInstr.h) b x =
      if ∀ i, i ∉ wires → x i = b i then (Real.sqrt 2)⁻¹ ^ wires.length else 0 := by
  induction wires using List.reverseRecOn generalizing x with
  | nil =>
    have hEq : (∀ i : Fin n, i ∉ ([] : List (Fin n)) → x i = b i) ↔ x = b := by
      simp [funext_iff]
    rw [if_congr hEq rfl rfl]
    simp [RealInstr.run]
  | append_singleton wires i ih =>
    have hParts := List.nodup_append.mp hNodup
    have hi : i ∉ wires := fun hm => hParts.2.2 i hm i List.mem_cons_self rfl
    have hFalse :
        (∀ j, j ∉ wires → (Function.update x i false) j = b j) ↔
          ∀ j, j ∉ wires ++ [i] → x j = b j := by
      constructor
      · intro h j hj
        have hNot : j ∉ wires ∧ j ≠ i := by
          simpa only [List.mem_append, List.mem_singleton, not_or] using hj
        simpa only [Function.update_of_ne hNot.2] using h j hNot.1
      · intro h j hj
        by_cases hji : j = i
        · simp [hji, hBasis i (by simp)]
        · rw [Function.update_of_ne hji]
          exact h j (by simp [List.mem_append, hj, hji])
    have hTrue : ¬ (∀ j, j ∉ wires → (Function.update x i true) j = b j) := by
      intro h
      simpa [hBasis i (by simp)] using h i hi
    simp only [List.map_append, List.map_cons, List.map_nil, RealInstr.run, List.foldl_append,
      List.foldl_cons, List.foldl_nil, List.length_append, List.length_cons, List.length_nil, pow_succ]
    change (RealInstr.h i).apply (RealInstr.run (wires.map RealInstr.h) b) x = _
    have hOld : ∀ j ∈ wires, b j = false := fun j hj => hBasis j (List.mem_append_left _ hj)
    simp only [RealInstr.apply, ih hParts.1 _ hOld, hFalse, hTrue, if_false, neg_zero, ite_self, add_zero]
    split <;> ring

private theorem cvqcPrivate8_run_hadamards_zero {n : ℕ} (wires : List (Fin n)) (hNodup : wires.Nodup)
    (x : Qubits n) :
    RealInstr.run (wires.map RealInstr.h) (fun _ => false) x =
      if ∀ i, i ∉ wires → x i = false then (Real.sqrt 2)⁻¹ ^ wires.length else 0 :=
  run_hadamards_basis wires hNodup _ x (by simp)

/-- The preparation word applies one Hadamard to each ticket wire. -/
def ticketHadamardWord (b : ℕ) : List (RealInstr b) :=
  (List.finRange b).map RealInstr.h

theorem length_ticketHadamardWord (b : ℕ) : (ticketHadamardWord b).length = b := by
  simp [ticketHadamardWord]

/-- From a zero ticket, the word prepares all bit strings at equal amplitude. -/
theorem run_ticketHadamardWord (b : ℕ) (x : Qubits b) :
    RealInstr.run (ticketHadamardWord b) (fun _ => false) x = (Real.sqrt 2)⁻¹ ^ b := by
  rw [ticketHadamardWord, cvqcPrivate8_run_hadamards_zero _ (List.nodup_finRange b)]
  simp

private theorem cvqcPrivate8_mulVec_wordMatrix {n : ℕ} (word : List (RealInstr n)) (v : Qubits n → ℝ) :
    RealInstr.wordMatrix word *ᵥ v = word.foldl (fun s g => g.apply s) v := by
  have h := congrArg (fun A : EuclideanSpace ℝ (Qubits n) →L[ℝ] EuclideanSpace ℝ (Qubits n) =>
    (A (WithLp.toLp 2 v)).ofLp) (RealInstr.toEuclideanCLM_wordMatrix word)
  simpa only [Matrix.ofLp_toEuclideanCLM, RealInstr.wordCLM_apply, WithLp.ofLp_toLp] using h

/-- Every entry of the all-zero column has the same amplitude. -/
theorem ticketHadamardWord_matrix_zero (b : ℕ) (x : Qubits b) :
    RealInstr.wordMatrix (ticketHadamardWord b) x (fun _ => false) = (Real.sqrt 2)⁻¹ ^ b := by
  let z : Qubits b := fun _ => false
  let M := RealInstr.wordMatrix (ticketHadamardWord b)
  have hV : (Pi.single z (1 : ℝ)) = fun y => if y = z then (1 : ℝ) else 0 := by
    funext y
    simp only [Pi.single_apply]
  have hAction : M *ᵥ Pi.single z 1 = RealInstr.run (ticketHadamardWord b) z := by
    change RealInstr.wordMatrix (ticketHadamardWord b) *ᵥ Pi.single z 1 = _
    rw [hV, cvqcPrivate8_mulVec_wordMatrix, RealInstr.run]
  change M x z = _
  calc
    _ = (M *ᵥ Pi.single z 1) x := by rw [Matrix.mulVec_single_one]; rfl
    _ = _ := by rw [hAction, run_ticketHadamardWord]

theorem ticketHadamardWord_amplitude_sq (b : ℕ) :
    (((Real.sqrt 2)⁻¹ : ℝ) ^ b) ^ 2 = 1 / (2 : ℝ) ^ b := by
  rw [← pow_mul, mul_comm b 2, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    inv_pow, one_div]

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_NativeProgramInterpreter


set_option autoImplicit false

namespace QSampVerif.NativeProgramInterpreter

open QAlgorithms QAlgorithms.Complexity

/-- Data, equally padded input slots, and reusable literal matcher workspace. -/
def width (n slots bits : ℕ) : ℕ := n + slots * bits + bits + 5

private def cvqcPrivate9_workspaceStart (n slots bits : ℕ) : ℕ := n + slots * bits

def dataWire (n slots bits : ℕ) : Fin n ↪ Fin (width n slots bits) :=
  Fin.castLEEmb (by simp only [width]; omega)

/-- Slot wires are ordered first by record and then by bit position. -/
def recordWire (n slots bits : ℕ) (s : Fin slots) (j : Fin bits) : Fin (width n slots bits) :=
  ⟨n + s.val * bits + j.val, by
    have h₁ := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt s.isLt)
    have h₂ := j.isLt
    rw [Nat.succ_mul] at h₁
    simp only [width]
    omega⟩

def selectionWire (n slots bits : ℕ) : Fin (width n slots bits) :=
  ⟨cvqcPrivate9_workspaceStart n slots bits, by simp only [width, cvqcPrivate9_workspaceStart]; omega⟩

def carryWire (n slots bits : ℕ) : Fin (bits + 2) ↪ Fin (width n slots bits) where
  toFun i := ⟨cvqcPrivate9_workspaceStart n slots bits + 1 + i.val, by
    have hi := i.isLt
    simp only [width, cvqcPrivate9_workspaceStart]
    omega⟩
  inj' i j h := by
    have hVal := congrArg Fin.val h
    change cvqcPrivate9_workspaceStart n slots bits + 1 + i.val = cvqcPrivate9_workspaceStart n slots bits + 1 + j.val at hVal
    exact Fin.ext (by omega)

def zeroWire (n slots bits : ℕ) : Fin (width n slots bits) :=
  ⟨cvqcPrivate9_workspaceStart n slots bits + bits + 3, by simp only [width, cvqcPrivate9_workspaceStart]; omega⟩

def borrowWire (n slots bits : ℕ) : Fin (width n slots bits) :=
  ⟨cvqcPrivate9_workspaceStart n slots bits + bits + 4, by simp only [width, cvqcPrivate9_workspaceStart]; omega⟩

private theorem cvqcPrivate9_recordBefore {n slots bits : ℕ} (s : Fin slots) (j : Fin bits) :
    (recordWire n slots bits s j).val < cvqcPrivate9_workspaceStart n slots bits := by
  have h₁ := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt s.isLt)
  have h₂ := j.isLt
  rw [Nat.succ_mul] at h₁
  simp only [recordWire, cvqcPrivate9_workspaceStart]
  omega

private theorem cvqcPrivate9_recordAfter {n slots bits : ℕ} (s : Fin slots) (j : Fin bits) :
    n ≤ (recordWire n slots bits s j).val := by
  simp only [recordWire]
  omega

/-- The static dispatch table may contain different opcodes for each record slot.
A padding opcode can be represented by an absent row. -/
structure Row (n slots bits : ℕ) where
  slot : Fin slots
  code : Fin bits → Bool
  gate : Instr n

private def cvqcPrivate9_pattern {n slots bits : ℕ} (row : Row n slots bits) : List (Fin (width n slots bits) × Bool) :=
  List.ofFn fun j => (recordWire n slots bits row.slot j, row.code j)

private theorem cvqcPrivate9_patternLength {n slots bits : ℕ} (row : Row n slots bits) :
    ((cvqcPrivate9_pattern row ++ [(selectionWire n slots bits, true)]).length + 1) = bits + 2 := by
  simp [cvqcPrivate9_pattern]

private theorem cvqcPrivate9_beforeWorkspace {n slots bits : ℕ} (row : Row n slots bits) (t : Fin (width n slots bits) × Bool)
    (ht : t ∈ cvqcPrivate9_pattern row ++ [(selectionWire n slots bits, true)]) :
    t.1.val ≤ cvqcPrivate9_workspaceStart n slots bits := by
  rcases List.mem_append.mp ht with ht | ht
  · obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact (cvqcPrivate9_recordBefore row.slot j).le
  · have h := List.mem_singleton.mp ht
    subst t
    exact le_rfl

def layout {n slots bits : ℕ} (row : Row n slots bits) : NativeLiteralMatch.Layout (width n slots bits) where
  pattern := cvqcPrivate9_pattern row
  target := selectionWire n slots bits
  zero := zeroWire n slots bits
  borrow := borrowWire n slots bits
  flags := ((Fin.castOrderIso (cvqcPrivate9_patternLength row)).toEquiv.toEmbedding).trans (carryWire n slots bits)
  zero_ne_borrow := by
    intro h
    have he := congrArg Fin.val h
    simp only [zeroWire, borrowWire] at he
    omega
  flags_ne_zero j := by
    intro h
    have he := congrArg Fin.val h
    change cvqcPrivate9_workspaceStart n slots bits + 1 + j.val = cvqcPrivate9_workspaceStart n slots bits + bits + 3 at he
    have hj := (Fin.cast (cvqcPrivate9_patternLength row) j).isLt
    change j.val < bits + 2 at hj
    omega
  flags_ne_borrow j := by
    intro h
    have he := congrArg Fin.val h
    change cvqcPrivate9_workspaceStart n slots bits + 1 + j.val = cvqcPrivate9_workspaceStart n slots bits + bits + 4 at he
    have hj := (Fin.cast (cvqcPrivate9_patternLength row) j).isLt
    change j.val < bits + 2 at hj
    omega
  data_ne_zero t ht := by
    intro h
    have he := congrArg Fin.val h
    have ht' := cvqcPrivate9_beforeWorkspace row t ht
    simp only [zeroWire] at he
    omega
  data_ne_borrow t ht := by
    intro h
    have he := congrArg Fin.val h
    have ht' := cvqcPrivate9_beforeWorkspace row t ht
    simp only [borrowWire] at he
    omega
  data_ne_flags t ht j := by
    intro h
    have he := congrArg Fin.val h
    have ht' := cvqcPrivate9_beforeWorkspace row t ht
    change t.1.val = cvqcPrivate9_workspaceStart n slots bits + 1 + j.val at he
    omega
  pattern_ne_target t ht := by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    intro h
    have he := congrArg Fin.val h
    have hj := cvqcPrivate9_recordBefore (n := n) row.slot j
    simp only [selectionWire] at he
    omega

private theorem cvqcPrivate9_embedSupport {n slots bits : ℕ} (g : Instr n) (j : Fin (width n slots bits)) :
    j ∈ (Steane.embedInstr (dataWire n slots bits) g).support → j.val < n := by
  intro hj
  have hi (i : Fin n) : (dataWire n slots bits i).val < n := i.isLt
  cases g with
  | h i =>
    have h : j = dataWire n slots bits i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hi i
  | s i =>
    have h : j = dataWire n slots bits i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hi i
  | t i =>
    have h : j = dataWire n slots bits i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hi i
  | x i =>
    have h : j = dataWire n slots bits i := by simpa [Steane.embedInstr, Instr.support] using hj
    exact h ▸ hi i
  | cnot i k hik =>
    have h : j = dataWire n slots bits i ∨ j = dataWire n slots bits k := by
      simpa [Steane.embedInstr, Instr.support] using hj
    rcases h with rfl | rfl
    · exact hi i
    · exact hi k

private theorem cvqcPrivate9_outsideSupport {n slots bits : ℕ} (g : Instr n) (j : Fin (width n slots bits))
    (hj : n ≤ j.val) : j ∉ (Steane.embedInstr (dataWire n slots bits) g).support :=
  fun h => (Nat.not_lt_of_ge hj) (cvqcPrivate9_embedSupport g j h)

def instantiate {n slots bits : ℕ} (row : Row n slots bits) :
    NativeLiteralMatch.MatchedInstruction (width n slots bits) where
  layout := layout row
  gate := Steane.embedInstr (dataWire n slots bits) row.gate
  targetFree := cvqcPrivate9_outsideSupport row.gate _ (by simp [layout, selectionWire, cvqcPrivate9_workspaceStart])
  zeroFree := cvqcPrivate9_outsideSupport row.gate _ (by
    simp only [layout, zeroWire, cvqcPrivate9_workspaceStart]
    omega)
  flagsFree j := cvqcPrivate9_outsideSupport row.gate _ (by
    change n ≤ cvqcPrivate9_workspaceStart n slots bits + 1 + j.val
    simp only [cvqcPrivate9_workspaceStart]
    omega)
  patternFree t ht := cvqcPrivate9_outsideSupport row.gate _ (by
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact cvqcPrivate9_recordAfter row.slot j)

/-- Every slot comparison reuses precisely these clean ancillary wires. The borrowed
wire is unconstrained. -/
def dirty {n slots bits : ℕ} (x : Qubits (width n slots bits)) : Prop :=
  (x (zeroWire n slots bits) = true ∨ ∃ j, x (carryWire n slots bits j) = true) ∨
    x (selectionWire n slots bits) = true

private theorem cvqcPrivate9_sameWorkspace {n slots bits : ℕ} (row : Row n slots bits)
    (x : Qubits (width n slots bits)) :
    dirty (n := n) (slots := slots) (bits := bits) x ↔
      NativeLiteralMatch.dirty (layout row) x ∨ x (layout row).target = true := by
  have hFlags : (∃ j, x (carryWire n slots bits j) = true) ↔ (∃ j, x ((layout row).flags j) = true) := by
    constructor
    · rintro ⟨j, hj⟩
      exact ⟨(Fin.castOrderIso (cvqcPrivate9_patternLength row)).symm j, hj⟩
    · rintro ⟨j, hj⟩
      exact ⟨Fin.cast (cvqcPrivate9_patternLength row) j, hj⟩
  simp only [dirty, NativeLiteralMatch.dirty, layout]
  rw [hFlags]
  rfl

/-- The padded record is decoded from the wire values inside the circuit. -/
def readRecord {n slots bits : ℕ} (x : Qubits (width n slots bits)) (s : Fin slots) : Fin bits → Bool :=
  x ∘ recordWire n slots bits s

theorem matches_iff {n slots bits : ℕ} (row : Row n slots bits) (x : Qubits (width n slots bits)) :
    NativeLiteralMatch.patternMatches (layout row) x = true ↔ readRecord (n := n) x row.slot = row.code := by
  rw [NativeLiteralMatch.patternMatches, List.all_eq_true]
  constructor
  · intro h
    funext j
    have hj : (recordWire n slots bits row.slot j, row.code j) ∈ (layout row).pattern :=
      List.mem_ofFn.mpr ⟨j, rfl⟩
    have eq := h _ hj
    exact beq_iff_eq.mp eq
  · intro h t ht
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
    exact beq_iff_eq.mpr (congrFun h j)

private theorem cvqcPrivate9_allDataFree {n slots bits : ℕ} (a b : Row n slots bits)
    (t : Fin (width n slots bits) × Bool) (ht : t ∈ (instantiate a).layout.pattern) :
    t.1 ∉ (instantiate b).gate.support := by
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ht
  exact cvqcPrivate9_outsideSupport b.gate _ (cvqcPrivate9_recordAfter a.slot j)

/-- The static circuit can interpret a whole padded bounded native program. Rows are
executed in order, so grouping consecutive alternatives by slot gives instruction order. -/
def circuit {n slots bits : ℕ} (table : List (Row n slots bits)) : Layered (width n slots bits) :=
  NativeLiteralMatch.tableCircuit (table.map instantiate)

theorem circuit_eq_rows {n slots bits : ℕ} (table : List (Row n slots bits)) :
    circuit table = table.flatMap (fun row => circuit [row]) := by
  simp [circuit, NativeLiteralMatch.tableCircuit, List.flatMap_map]

/-- Numerical placement of a one-slot lookup's data, record, and shared
workspace wires in a parallel table. -/
def lookupRowWire (n bits i j : ℕ) : ℕ :=
  if j = 0 then i
  else if j < 1 + bits then n + i * bits + (j - 1)
  else n + n * bits + (j - (1 + bits))

private theorem cvqcPrivate9_lookupRowWire_limit (n bits : ℕ) (i : Fin n) (j : Fin (width 1 1 bits)) :
    lookupRowWire n bits i j < width n n bits := by
  have hLast := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
  rw [Nat.succ_mul] at hLast
  have hi := i.isLt
  have hj := j.isLt
  simp only [width, Nat.one_mul] at hj ⊢
  unfold lookupRowWire
  split
  · omega
  · split <;> omega

/-- Ordered injection for one literal lookup at a given parallel output index. -/
def lookupRowEmbedding (n bits : ℕ) (i : Fin n) : Fin (width 1 1 bits) ↪ Fin (width n n bits) :=
  ⟨fun j => ⟨lookupRowWire n bits i j, cvqcPrivate9_lookupRowWire_limit n bits i j⟩, by
    apply StrictMono.injective
    intro j k hjk
    change lookupRowWire n bits i j < lookupRowWire n bits i k
    have hLast := Nat.mul_le_mul_right bits (Nat.succ_le_of_lt i.isLt)
    rw [Nat.succ_mul] at hLast
    have hi := i.isLt
    have hlt : j.val < k.val := hjk
    by_cases hjZero : j.val = 0
    · have hkZero : k.val ≠ 0 := by omega
      simp only [lookupRowWire, if_pos hjZero, if_neg hkZero]
      split <;> omega
    · have hkZero : k.val ≠ 0 := by omega
      simp only [lookupRowWire, if_neg hjZero, if_neg hkZero]
      split
      · split <;> omega
      · have hkLarge : ¬k.val < 1 + bits := by omega
        rw [if_neg hkLarge]
        omega⟩

/-- Fixed circuit template implementing one literal match and controlled flip. -/
def lookupRowTemplate {bits : ℕ} (code : Fin bits → Bool) : Layered (width 1 1 bits) :=
  circuit [⟨0, code, .x 0⟩]

theorem lookupRow_eq_template {n bits : ℕ} (i : Fin n) (code : Fin bits → Bool) :
    circuit [⟨i, code, .x i⟩] = Steane.embedCircuit (lookupRowEmbedding n bits i) (lookupRowTemplate code) := by
  let e := lookupRowEmbedding n bits i
  have hData : e (dataWire 1 1 bits 0) = dataWire n n bits i := rfl
  have hRecord (j : Fin bits) : e (recordWire 1 1 bits 0 j) = recordWire n n bits i j := by
    have hj := j.isLt
    apply Fin.ext
    change lookupRowWire n bits i (1 + (0 : ℕ) * bits + j.val) = n + i.val * bits + j.val
    simp only [Nat.zero_mul, Nat.add_zero]
    rw [lookupRowWire, if_neg (by omega), if_pos (by omega)]
    omega
  have hSelect : e (selectionWire 1 1 bits) = selectionWire n n bits := by
    apply Fin.ext
    change lookupRowWire n bits i (1 + 1 * bits) = n + n * bits
    simp [lookupRowWire]
  have hZero : e (zeroWire 1 1 bits) = zeroWire n n bits := by
    apply Fin.ext
    change lookupRowWire n bits i (1 + 1 * bits + bits + 3) = n + n * bits + bits + 3
    simp only [Nat.one_mul]
    rw [lookupRowWire, if_neg (by omega), if_neg (by omega)]
    omega
  have hBorrow : e (borrowWire 1 1 bits) = borrowWire n n bits := by
    apply Fin.ext
    change lookupRowWire n bits i (1 + 1 * bits + bits + 4) = n + n * bits + bits + 4
    simp only [Nat.one_mul]
    rw [lookupRowWire, if_neg (by omega), if_neg (by omega)]
    omega
  have hCarry (j : Fin (bits + 2)) : e (carryWire 1 1 bits j) = carryWire n n bits j := by
    apply Fin.ext
    change lookupRowWire n bits i (1 + 1 * bits + 1 + j.val) = n + n * bits + 1 + j.val
    simp only [Nat.one_mul]
    rw [lookupRowWire, if_neg (by omega), if_neg (by omega)]
    omega
  have h := NativeLiteralMatch.matchedCircuit_embed_x e
    (instantiate (n := 1) (slots := 1) ⟨0, code, .x 0⟩)
    (instantiate ⟨i, code, .x i⟩) (dataWire 1 1 bits 0) rfl
    (by change Instr.x (dataWire n n bits i) = .x (e (dataWire 1 1 bits 0)); rw [hData])
    (by simp [instantiate, layout, cvqcPrivate9_pattern, List.map_ofFn, Function.comp_def, hRecord])
    hSelect.symm hZero.symm hBorrow.symm
    (by
      intro j k hjk
      change carryWire n n bits (Fin.cast (cvqcPrivate9_patternLength ⟨i, code, .x i⟩) k) =
        e (carryWire 1 1 bits (Fin.cast (cvqcPrivate9_patternLength (n := 1) (slots := 1) ⟨0, code, .x 0⟩) j))
      rw [hCarry]
      exact congrArg (carryWire n n bits) (Fin.ext hjk.symm))
  simpa only [lookupRowTemplate, circuit, List.map_cons, List.map_nil, NativeLiteralMatch.tableCircuit,
    List.flatMap_cons, List.flatMap_nil, List.append_nil] using h

/-- The native word described by the program registers, viewed in the original data space. -/
def decodedWord {n slots bits : ℕ} (table : List (Row n slots bits)) (code : Fin slots → Fin bits → Bool) :
    List (Instr n) :=
  table.filterMap fun row => if code row.slot = row.code then some row.gate else none

private theorem cvqcPrivate9_selectedWord {n slots bits : ℕ} (table : List (Row n slots bits)) (x : Qubits (width n slots bits)) :
    NativeLiteralMatch.selectedGates (table.map instantiate) x =
      (decodedWord table (readRecord (n := n) x)).map (Steane.embedInstr (dataWire n slots bits)) := by
  rw [NativeLiteralMatch.selectedGates, decodedWord, List.filterMap_map, List.map_filterMap]
  apply List.filterMap_congr
  intro row hrow
  have h := matches_iff row x
  by_cases he : readRecord (n := n) x row.slot = row.code
  · simp [instantiate, he, h.mpr he]
  · have hf : NativeLiteralMatch.patternMatches (layout row) x = false :=
      Bool.eq_false_iff.mpr (fun hTrue => he (h.mp hTrue))
    simp [instantiate, he, hf]

/-- On each clean program-register fiber, the fixed circuit executes exactly the
decoded native word, preserving the program and all non-data wires. -/
theorem run_circuit {n slots bits : ℕ} (table : List (Row n slots bits)) (ψ : QState (width n slots bits))
    (hψ : ∀ x, dirty (n := n) (slots := slots) (bits := bits) x → ψ x = 0)
    (x : Qubits (width n slots bits)) (hx : ¬dirty (n := n) (slots := slots) (bits := bits) x) :
    runLayered (circuit table) ψ x =
      runLayer (decodedWord table (readRecord (n := n) x))
        (fun y => ψ (Steane.replaceBits (dataWire n slots bits) x y)) (x ∘ dataWire n slots bits) := by
  have hSpace : ∀ a ∈ table.map instantiate, ∀ y, dirty (n := n) (slots := slots) (bits := bits) y ↔
      NativeLiteralMatch.dirty a.layout y ∨ y a.layout.target = true := by
    intro a ha y
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp ha
    exact cvqcPrivate9_sameWorkspace row y
  have hData : ∀ a ∈ table.map instantiate, ∀ b ∈ table.map instantiate, ∀ t ∈ a.layout.pattern,
      t.1 ∉ b.gate.support := by
    intro a ha b hb t ht
    obtain ⟨rowA, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨rowB, _, rfl⟩ := List.mem_map.mp hb
    exact cvqcPrivate9_allDataFree rowA rowB t ht
  rw [circuit, NativeLiteralMatch.run_tableCircuit _ _ hSpace hData ψ hψ x hx, cvqcPrivate9_selectedWord]
  have h := Steane.runEmbedded_apply (dataWire n slots bits) [decodedWord table (readRecord (n := n) x)] ψ x
  simpa [Steane.embedCircuit, runLayered] using h

theorem circuit_clean {n slots bits : ℕ} (table : List (Row n slots bits)) (ψ : QState (width n slots bits))
    (hψ : ∀ x, dirty (n := n) (slots := slots) (bits := bits) x → ψ x = 0)
    (x : Qubits (width n slots bits)) (hx : dirty (n := n) (slots := slots) (bits := bits) x) :
    runLayered (circuit table) ψ x = 0 := by
  apply NativeLiteralMatch.tableCircuit_clean _ _ _ ψ hψ x hx
  intro a ha y
  obtain ⟨row, _, rfl⟩ := List.mem_map.mp ha
  exact cvqcPrivate9_sameWorkspace row y

theorem circuit_valid {n slots bits : ℕ} (table : List (Row n slots bits)) :
    ∀ l ∈ circuit table, LayerOk l := NativeLiteralMatch.tableCircuit_valid _

theorem circuit_numInstr_le {n slots bits : ℕ} (table : List (Row n slots bits)) :
    numInstr (circuit table) ≤ table.length * (2 * (2 + 35 * (126 * (bits + 1) + 92)) + 75) := by
  have hLen : ∀ g ∈ table.map instantiate, g.layout.pattern.length ≤ bits := by
    intro g hg
    obtain ⟨row, _, rfl⟩ := List.mem_map.mp hg
    simp [instantiate, layout, cvqcPrivate9_pattern]
  simpa only [circuit, List.length_map] using
    NativeLiteralMatch.tableCircuit_numInstr_le (table.map instantiate) bits hLen

end QSampVerif.NativeProgramInterpreter

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealComparator


set_option autoImplicit false

namespace QSampVerif.ReversibleBitGate

open QAlgorithms

/-- Restrict a basis assignment to the logical wires of the reversible program. -/
def restrictBasis {m n : ℕ} (w : Fin m ↪ Fin n) (x : Qubits n) (j : ℕ) : Bool :=
  if h : j < m then x (w ⟨j, h⟩) else false

private def cvqcPrivate10_placedWire {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n) (j : ℕ) : Fin n :=
  if h : j < m then w ⟨j, h⟩ else zero

/-- Place all logical wires in the quantum workspace and use two additional wires
for the exact X gadget. Only the first of the two additional wires must be zero. -/
def toRealWord {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n) :
    ReversibleBitGate → List (RealInstr n)
  | .flip t => RealInstr.xWord (cvqcPrivate10_placedWire w zero t) zero spare
  | .toffoli i j t =>
    RealInstr.ccxWord (cvqcPrivate10_placedWire w zero i) (cvqcPrivate10_placedWire w zero j) (cvqcPrivate10_placedWire w zero t)

private def cvqcPrivate10_applyPlaced {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (g : ReversibleBitGate) (x : Qubits n) : Qubits n :=
  let wire := cvqcPrivate10_placedWire w zero
  match g with
  | .flip t => Function.update x (wire t) (!x (wire t))
  | .toffoli i j t => Function.update x (wire t)
    (xor (x (wire t)) (x (wire i) && x (wire j)))

private theorem cvqcPrivate10_placed_ne {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    {i j : ℕ} (hi : i < m) (hj : j < m) (hne : i ≠ j) :
    cvqcPrivate10_placedWire w zero i ≠ cvqcPrivate10_placedWire w zero j := by
  simp only [cvqcPrivate10_placedWire, dif_pos hi, dif_pos hj]
  exact fun h => hne (congrArg Fin.val (w.injective h))

private theorem cvqcPrivate10_placed_outside {m n : ℕ} (w : Fin m ↪ Fin n) (zero a : Fin n)
    (ha : ∀ i, w i ≠ a) {i : ℕ} (hi : i < m) : cvqcPrivate10_placedWire w zero i ≠ a := by
  simpa [cvqcPrivate10_placedWire, hi] using ha ⟨i, hi⟩

private theorem cvqcPrivate10_applyPlaced_zero {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (hZero : ∀ i, w i ≠ zero) (g : ReversibleBitGate) (hG : ∀ i ∈ g.wires, i < m)
    (x : Qubits n) : cvqcPrivate10_applyPlaced w zero g x zero = x zero := by
  cases g with
  | flip t =>
    exact Function.update_of_ne (cvqcPrivate10_placed_outside w zero zero hZero (hG t (by simp [wires]))).symm _ _
  | toffoli i j t =>
    exact Function.update_of_ne (cvqcPrivate10_placed_outside w zero zero hZero (hG t (by simp [wires]))).symm _ _

private theorem cvqcPrivate10_restrictBasis_update {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (t : ℕ) (ht : t < m) (x : Qubits n) (b : Bool) :
    restrictBasis w (Function.update x (cvqcPrivate10_placedWire w zero t) b) =
      Function.update (restrictBasis w x) t b := by
  funext j
  by_cases hj : j = t
  · subst j
    simp [cvqcPrivate10_placedWire, restrictBasis, ht]
  · by_cases hjb : j < m
    · have hNe := cvqcPrivate10_placed_ne w zero hjb ht hj
      simp only [cvqcPrivate10_placedWire, dif_pos hjb, dif_pos ht] at hNe
      simp [restrictBasis, cvqcPrivate10_placedWire, hj, ht, hjb, hNe]
    · simp [restrictBasis, hj, hjb]

private theorem cvqcPrivate10_applyPlaced_restrict {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (g : ReversibleBitGate) (hG : ∀ i ∈ g.wires, i < m) (x : Qubits n) :
    restrictBasis w (cvqcPrivate10_applyPlaced w zero g x) = g.apply (restrictBasis w x) := by
  cases g with
  | flip t =>
    have ht := hG t (by simp [wires])
    simp only [cvqcPrivate10_applyPlaced, apply, cvqcPrivate10_restrictBasis_update _ _ t ht]
    simp [cvqcPrivate10_placedWire, restrictBasis, ht]
  | toffoli i j t =>
    have hi := hG i (by simp [wires])
    have hj := hG j (by simp [wires])
    have ht := hG t (by simp [wires])
    simp only [cvqcPrivate10_applyPlaced, apply, cvqcPrivate10_restrictBasis_update _ _ t ht]
    simp [cvqcPrivate10_placedWire, restrictBasis, hi, hj, ht]

private theorem cvqcPrivate10_toRealWord_eval {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (g : ReversibleBitGate) (hG : ∀ i ∈ g.wires, i < m) (hValid : g.Valid)
    (ψ : Qubits n → ℝ) (x : Qubits n) (hx : x zero = false) :
    RealInstr.evalWord (toRealWord w zero spare g) ψ x = ψ (cvqcPrivate10_applyPlaced w zero g x) := by
  cases g with
  | flip t =>
    have ht := hG t (by simp [wires])
    rw [toRealWord, RealInstr.xWord_apply _ _ _
      (cvqcPrivate10_placed_outside w zero zero hz ht) (cvqcPrivate10_placed_outside w zero spare ha ht) hza]
    cases hb : x (cvqcPrivate10_placedWire w zero t) <;> simp [cvqcPrivate10_applyPlaced, hx, hb]
  | toffoli i j t =>
    have hi := hG i (by simp [wires])
    have hj := hG j (by simp [wires])
    have ht := hG t (by simp [wires])
    obtain ⟨_, hit, hjt⟩ := hValid
    rw [toRealWord, RealInstr.ccxWord_apply _ _ _ (cvqcPrivate10_placed_ne w zero hi ht hit) (cvqcPrivate10_placed_ne w zero hj ht hjt)]
    rfl

/-- Run the reversible program as a basis permutation on the quantum register. -/
def runPlaced {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (gates : List ReversibleBitGate) (x : Qubits n) : Qubits n :=
  gates.foldl (fun current g => cvqcPrivate10_applyPlaced w zero g current) x

/-- Translate a reversible program to H and CCZ without adding per-gate workspace. -/
def compileReal {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (gates : List ReversibleBitGate) : List (RealInstr n) :=
  gates.flatMap (toRealWord w zero spare)

private theorem cvqcPrivate10_runPlaced_zero {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (hz : ∀ i, w i ≠ zero) (gates : List ReversibleBitGate)
    (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m) (x : Qubits n) :
    runPlaced w zero gates x zero = x zero := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change runPlaced w zero gs (cvqcPrivate10_applyPlaced w zero g x) zero = x zero
    rw [ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk))]
    exact cvqcPrivate10_applyPlaced_zero w zero hz g (hRange g (List.mem_cons_self)) x

theorem runPlaced_restrict {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m) (x : Qubits n) :
    restrictBasis w (runPlaced w zero gates x) = run gates (restrictBasis w x) := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change restrictBasis w (runPlaced w zero gs (cvqcPrivate10_applyPlaced w zero g x)) =
      run gs (g.apply (restrictBasis w x))
    rw [ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk)),
      cvqcPrivate10_applyPlaced_restrict w zero g (hRange g (List.mem_cons_self))]

/-- A compiled word acts by pullback along the inverse basis program, for every basis
assignment where the extra ancilla wire is zero. -/
theorem compileReal_eval {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) (ψ : Qubits n → ℝ) (x : Qubits n) (hx : x zero = false) :
    RealInstr.evalWord (compileReal w zero spare gates) ψ x =
      ψ (runPlaced w zero gates.reverse x) := by
  induction gates generalizing ψ with
  | nil => rfl
  | cons g gs ih =>
    have hTailRange (k : ReversibleBitGate) (hk : k ∈ gs) := hRange k (List.mem_cons_of_mem _ hk)
    have hTailValid (k : ReversibleBitGate) (hk : k ∈ gs) := hValid k (List.mem_cons_of_mem _ hk)
    simp only [compileReal, List.flatMap_cons, RealInstr.evalWord_append, List.reverse_cons]
    rw [← compileReal, ih hTailRange hTailValid]
    rw [cvqcPrivate10_toRealWord_eval w zero spare hz ha hza g (hRange g (List.mem_cons_self))
      (hValid g (List.mem_cons_self))]
    · simp [runPlaced, List.foldl_append]
    · rw [cvqcPrivate10_runPlaced_zero w zero hz gs.reverse (fun k hk => hTailRange k (List.mem_reverse.mp hk)), hx]

theorem compileReal_length {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (gates : List ReversibleBitGate) : (compileReal w zero spare gates).length ≤ 30 * gates.length := by
  induction gates with
  | nil => rfl
  | cons g gs ih =>
    have hLocal : (toRealWord w zero spare g).length ≤ 30 := by
      cases g <;> simp only [toRealWord, RealInstr.xWord_length, RealInstr.ccxWord_length] <;> decide
    change (toRealWord w zero spare g ++ compileReal w zero spare gs).length ≤ 30 * (gs.length + 1)
    rw [List.length_append]
    omega

theorem compileReal_distinct {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) : ∀ q ∈ compileReal w zero spare gates, q.DistinctWires := by
  intro q hq
  obtain ⟨g, hg, hq⟩ := List.mem_flatMap.mp hq
  have hG := hRange g hg
  have hV := hValid g hg
  cases g with
  | flip t =>
    have ht := hG t (by simp [wires])
    exact RealInstr.xWord_distinct _ _ _ (cvqcPrivate10_placed_outside w zero zero hz ht)
      (cvqcPrivate10_placed_outside w zero spare ha ht) hza q hq
  | toffoli i j t =>
    have hi := hG i (by simp [wires])
    have hj := hG j (by simp [wires])
    have ht := hG t (by simp [wires])
    obtain ⟨hij, hit, hjt⟩ := hV
    exact RealInstr.ccxWord_distinct _ _ _ (cvqcPrivate10_placed_ne w zero hi hj hij)
      (cvqcPrivate10_placed_ne w zero hi ht hit) (cvqcPrivate10_placed_ne w zero hj ht hjt) q hq

private theorem cvqcPrivate10_applyPlaced_involutive {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (g : ReversibleBitGate) (hG : ∀ i ∈ g.wires, i < m) (hValid : g.Valid) :
    Function.Involutive (cvqcPrivate10_applyPlaced w zero g) := by
  intro x
  funext a
  cases g with
  | flip t =>
    by_cases h : a = cvqcPrivate10_placedWire w zero t
    · subst a
      simp [cvqcPrivate10_applyPlaced]
    · simp [cvqcPrivate10_applyPlaced]
  | toffoli i j t =>
    obtain ⟨_, hi, hj⟩ := hValid
    have hI := cvqcPrivate10_placed_ne w zero (hG i (by simp [wires])) (hG t (by simp [wires])) hi
    have hJ := cvqcPrivate10_placed_ne w zero (hG j (by simp [wires])) (hG t (by simp [wires])) hj
    by_cases h : a = cvqcPrivate10_placedWire w zero t
    · subst a
      simp only [cvqcPrivate10_applyPlaced, Function.update_self, Function.update_of_ne hI, Function.update_of_ne hJ]
      cases x (cvqcPrivate10_placedWire w zero t) <;> cases (x (cvqcPrivate10_placedWire w zero i) && x (cvqcPrivate10_placedWire w zero j)) <;> rfl
    · simp [cvqcPrivate10_applyPlaced, h]

theorem runPlaced_reverse_after {m n : ℕ} (w : Fin m ↪ Fin n) (zero : Fin n)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) (x : Qubits n) :
    runPlaced w zero gates.reverse (runPlaced w zero gates x) = x := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.reverse_cons]
    change List.foldl (fun s k => cvqcPrivate10_applyPlaced w zero k s) (runPlaced w zero (g :: gs) x)
      (gs.reverse ++ [g]) = x
    rw [List.foldl_append]
    change cvqcPrivate10_applyPlaced w zero g (runPlaced w zero gs.reverse (runPlaced w zero gs (cvqcPrivate10_applyPlaced w zero g x))) = x
    rw [ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk)) (fun k hk => hValid k (List.mem_cons_of_mem _ hk))]
    exact cvqcPrivate10_applyPlaced_involutive w zero g (hRange g (List.mem_cons_self)) (hValid g (List.mem_cons_self)) x

theorem runPlaced_outside {m n : ℕ} (w : Fin m ↪ Fin n) (zero a : Fin n)
    (ha : ∀ i, w i ≠ a) (gates : List ReversibleBitGate)
    (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m) (x : Qubits n) :
    runPlaced w zero gates x a = x a := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change runPlaced w zero gs (cvqcPrivate10_applyPlaced w zero g x) a = x a
    rw [ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk))]
    cases g with
    | flip t =>
      exact Function.update_of_ne (cvqcPrivate10_placed_outside w zero a ha (hRange _ (List.mem_cons_self) t (by simp [wires]))).symm _ _
    | toffoli i j t =>
      exact Function.update_of_ne (cvqcPrivate10_placed_outside w zero a ha (hRange _ (List.mem_cons_self) t (by simp [wires]))).symm _ _

private theorem cvqcPrivate10_runPlaced_update_outside {m n : ℕ} (w : Fin m ↪ Fin n) (zero a : Fin n)
    (ha : ∀ i, w i ≠ a) (gates : List ReversibleBitGate)
    (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m) (x : Qubits n) (b : Bool) :
    runPlaced w zero gates (Function.update x a b) = Function.update (runPlaced w zero gates x) a b := by
  induction gates generalizing x with
  | nil => rfl
  | cons g gs ih =>
    change runPlaced w zero gs (cvqcPrivate10_applyPlaced w zero g (Function.update x a b)) =
      Function.update (runPlaced w zero gs (cvqcPrivate10_applyPlaced w zero g x)) a b
    have hG := hRange g (List.mem_cons_self)
    have hSwitch : cvqcPrivate10_applyPlaced w zero g (Function.update x a b) =
        Function.update (cvqcPrivate10_applyPlaced w zero g x) a b := by
      cases g with
      | flip t =>
        have h := cvqcPrivate10_placed_outside w zero a ha (hG t (by simp [wires]))
        simp only [cvqcPrivate10_applyPlaced, Function.update_of_ne h]
        exact Function.update_comm h.symm _ _ _
      | toffoli i j t =>
        have hi := cvqcPrivate10_placed_outside w zero a ha (hG i (by simp [wires]))
        have hj := cvqcPrivate10_placed_outside w zero a ha (hG j (by simp [wires]))
        have ht := cvqcPrivate10_placed_outside w zero a ha (hG t (by simp [wires]))
        simp only [cvqcPrivate10_applyPlaced, Function.update_of_ne hi, Function.update_of_ne hj, Function.update_of_ne ht]
        exact Function.update_comm ht.symm _ _ _
    rw [hSwitch, ih (fun k hk => hRange k (List.mem_cons_of_mem _ hk))]

/-- Computing a Boolean flag, acting on an external data wire, and uncomputing all the
scratch has the exact signed basis action of the middle word with the flag computed.
The middle word is specified on the subspace where the borrowed X ancilla is zero. -/
theorem compileReal_act_uncompute {m n : ℕ} (w : Fin m ↪ Fin n) (zero spare data : Fin n)
    (hz : ∀ i, w i ≠ zero) (ha : ∀ i, w i ≠ spare) (hza : zero ≠ spare)
    (hd : ∀ i, w i ≠ data) (hdz : data ≠ zero)
    (gates : List ReversibleBitGate) (hRange : ∀ g ∈ gates, ∀ i ∈ g.wires, i < m)
    (hValid : ∀ g ∈ gates, g.Valid) (action : List (RealInstr n))
    (phase : Qubits n → ℝ) (bit : Qubits n → Bool)
    (hAction : ∀ (φ : Qubits n → ℝ) (y : Qubits n), y zero = false →
      RealInstr.evalWord action φ y = phase y * φ (Function.update y data (bit y)))
    (ψ : Qubits n → ℝ) (x : Qubits n) (hx : x zero = false) :
    let y := runPlaced w zero gates x
    RealInstr.evalWord
      (compileReal w zero spare gates ++ action ++ compileReal w zero spare gates.reverse) ψ x =
        phase y * ψ (Function.update x data (bit y)) := by
  dsimp only
  have hY : runPlaced w zero gates x zero = false := (cvqcPrivate10_runPlaced_zero w zero hz gates hRange x).trans hx
  simp only [RealInstr.evalWord_append]
  rw [compileReal_eval w zero spare hz ha hza gates.reverse
    (fun g hg => hRange g (List.mem_reverse.mp hg)) (fun g hg => hValid g (List.mem_reverse.mp hg)) _ _ hx,
    List.reverse_reverse, hAction _ _ hY]
  rw [compileReal_eval w zero spare hz ha hza gates hRange hValid]
  · rw [cvqcPrivate10_runPlaced_update_outside w zero data hd gates.reverse
      (fun g hg => hRange g (List.mem_reverse.mp hg)), runPlaced_reverse_after w zero gates hRange hValid]
  · simpa only [Function.update_of_ne hdz.symm] using hY

/-- The two comparisons expose exactly the half-open interval predicate as a flag on
the placed register, including arbitrary untouched qubits outside the placement. -/
theorem runPlaced_intervalFlag {n : ℕ} (width : ℕ) (lower upper : List Bool)
    (w : Fin (3 * width + 3) ↪ Fin n) (zero : Fin n) (x : Qubits n)
    (hLower : lower.length = width) (hUpper : upper.length = width)
    (hClean : ∀ j, width ≤ j → j ≤ 3 * width + 2 → restrictBasis w x j = false) :
    let flag : Fin (3 * width + 3) := ⟨3 * width + 2, by omega⟩
    runPlaced w zero (intervalFlagGates width lower upper) x (w flag) =
      decide (thresholdNumber lower ≤ ticketNumber (restrictBasis w x) 0 width ∧
        ticketNumber (restrictBasis w x) 0 width < thresholdNumber upper) := by
  dsimp only
  have hRange (g : ReversibleBitGate) (hg : g ∈ intervalFlagGates width lower upper)
      (i : ℕ) (hi : i ∈ g.wires) : i < 3 * width + 3 := by
    have := intervalFlagGates_wires width lower upper hLower.le hUpper.le g hg i hi
    omega
  have hRestrict := congrFun (runPlaced_restrict w zero (intervalFlagGates width lower upper) hRange x)
    (3 * width + 2)
  change restrictBasis w (runPlaced w zero (intervalFlagGates width lower upper) x) (3 * width + 2) = _
    at hRestrict
  rw [restrictBasis, dif_pos (by omega)] at hRestrict
  exact hRestrict.trans (intervalFlagGates_result width lower upper (restrictBasis w x) hLower hUpper hClean)

end QSampVerif.ReversibleBitGate

end


