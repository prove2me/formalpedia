-- Prove2me | Definitions.hex_49.hex_0a.Def_CVQC_Compiler_26311c596a
-- name    : CVQC_Compiler_26311c596a
-- status  : Definition
-- author  : @ethanlee515
-- created : 2026-12-16T16:43:43.310029+00:00
-- url     : https://prove2.me/theorems/490a1281-85a5-5a50-a990-b7d105e4c3d1
-- title:
--   Bounded stack computations for the real circuit compiler
-- statement:
--   The real circuit compiler uses bounded stack computations and finite alphabets to round angles, encode precision, and assemble string transducers. These lemmas identify the values read and written on a bounded window and preserve them through composition and clocking.
--
--   Lean source files are [Lem_QSampVerif_RealCompilerRounding](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCompilerRounding.lean), [Lem_QSampVerif_BoundedStackExecution](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackExecution.lean), [Lem_QSampVerif_BoundedStackLocality](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackLocality.lean), [Lem_QSampVerif_BoundedStackWindowAlignment](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackWindowAlignment.lean), [Lem_QSampVerif_BoundedStackBoolean](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_BoundedStackBoolean.lean), [Lem_QSampVerif_RealCompilerPrecision](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCompilerPrecision.lean), [Lem_QSampVerif_StackMachineComposition](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_StackMachineComposition.lean), [Lem_QSampVerif_StringTransducers](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_StringTransducers.lean), [Lem_QSampVerif_FiniteStackAlphabet](https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_FiniteStackAlphabet.lean).
-- source:
--   https://github.com/kmlabai2026/LeanCVQC/blob/e14aa94e74c21995a38ea0a34733c24d2d435e9b/Theorems/Lem_QSampVerif_RealCompilerRounding.lean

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

import Definitions.hex_ca.hex_4d.Def_QSampVerif_TargetCircuit
import Mathlib.NumberTheory.Real.Irrational
import Theorems.hex_11.hex_97.Thm_QAlgorithms_DeWolf_clocked_tm2_polytime
import Definitions.hex_6d.hex_ac.Def_QSampVerif_E261ClockStackGrowth
import Definitions.hex_00.hex_e0.Def_CVQC_QuantumCircuits_aa96dd9678
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Definitions.hex_67.hex_3b.Def_QSampVerif_tup
import Definitions.hex_36.hex_98.Def_CVQC_ExistingTheory_62d82235d2
import Definitions.hex_3e.hex_33.Def_QAlgorithms_ClassicalStringComputability


section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCompilerRounding


set_option autoImplicit false

namespace QSampVerif

open QAlgorithms QAlgorithms.Complexity

/-- Gate set of the real target used by the verification protocol in Sections 11 and 14. -/
inductive RealInstr (n : ℕ) where
  | h (i : Fin n)
  | ccz (i j k : Fin n)

namespace RealInstr

/-- Hadamard evaluation and the sign applied by controlled-controlled Z. -/
noncomputable def apply {n : ℕ} (g : RealInstr n) (ψ : Qubits n → ℝ) : Qubits n → ℝ :=
  match g with
  | .h i => fun x => (Real.sqrt 2)⁻¹ *
      (ψ (Function.update x i false) + if x i then -ψ (Function.update x i true)
        else ψ (Function.update x i true))
  | .ccz i j k => fun x => if x i && x j && x k then -ψ x else ψ x

private def cvqcPrivate1_integerStep {n : ℕ} (g : RealInstr n) (ψ : Qubits n → ℤ) : Qubits n → ℤ :=
  match g with
  | .h i => fun x => ψ (Function.update x i false) +
      if x i then -ψ (Function.update x i true) else ψ (Function.update x i true)
  | .ccz i j k => fun x => if x i && x j && x k then -ψ x else ψ x

private def cvqcPrivate1_hadamardCount {n : ℕ} (g : RealInstr n) : ℕ :=
  match g with
  | .h _ => 1
  | .ccz _ _ _ => 0

private theorem cvqcPrivate1_apply_integer_scaled {n : ℕ} (g : RealInstr n) (h : ℕ) (ψ : Qubits n → ℤ) :
    g.apply (fun x => (Real.sqrt 2)⁻¹ ^ h * ψ x) =
      fun x => (Real.sqrt 2)⁻¹ ^ (h + g.cvqcPrivate1_hadamardCount) * (g.cvqcPrivate1_integerStep ψ x : ℝ) := by
  funext x
  cases g with
  | h i =>
    cases hx : x i <;>
      simp [apply, cvqcPrivate1_integerStep, cvqcPrivate1_hadamardCount, hx, pow_succ] <;> ring
  | ccz i j k =>
    simp only [apply, cvqcPrivate1_integerStep, cvqcPrivate1_hadamardCount, add_zero]
    split <;> push_cast <;> ring

/-- Evaluate a real gate sequence from a computational-basis input. -/
noncomputable def run {n : ℕ} (c : List (RealInstr n)) (input : Qubits n) : Qubits n → ℝ :=
  c.foldl (fun ψ g => g.apply ψ) (fun x => if x = input then 1 else 0)

private theorem cvqcPrivate1_run_integer_scaled {n : ℕ} (c : List (RealInstr n)) (input : Qubits n) :
    ∃ (h : ℕ) (num : Qubits n → ℤ), run c input = fun x => (Real.sqrt 2)⁻¹ ^ h * num x := by
  induction c using List.reverseRecOn with
  | nil =>
    refine ⟨0, fun x => if x = input then 1 else 0, ?_⟩
    funext x
    by_cases hx : x = input <;> simp [run, hx]
  | append_singleton c g ih =>
    obtain ⟨h, num, hNum⟩ := ih
    refine ⟨h + g.cvqcPrivate1_hadamardCount, g.cvqcPrivate1_integerStep num, ?_⟩
    rw [run, List.foldl_append, List.foldl_cons, List.foldl_nil]
    change g.apply (run c input) = _
    rw [hNum, cvqcPrivate1_apply_integer_scaled]

/-- Any event that depends on computational-basis output bits of an H/CCZ circuit started
in a computational basis state has a dyadic probability. Extra wires may be discarded by
including their outcomes in the event sum. -/
theorem event_probability_dyadic {n : ℕ} (c : List (RealInstr n)) (input : Qubits n)
    (E : Finset (Qubits n)) :
    ∃ (a : ℤ) (h : ℕ), (∑ x ∈ E, (run c input x) ^ 2) = (a : ℝ) / 2 ^ h := by
  obtain ⟨h, num, hNum⟩ := cvqcPrivate1_run_integer_scaled c input
  refine ⟨∑ x ∈ E, (num x) ^ 2, h, ?_⟩
  have hScale : ((Real.sqrt 2)⁻¹ ^ h) ^ 2 = (2 : ℝ)⁻¹ ^ h := by
    rw [← pow_mul, mul_comm h, pow_mul, inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  simp_rw [hNum, mul_pow, hScale, ← Finset.mul_sum, Int.cast_sum, Int.cast_pow]
  rw [inv_pow, div_eq_inv_mul]

end RealInstr

/-- The one-qubit, three-instruction target H–T–H, measured in the computational basis. -/
def hthTarget : TargetCircuit where
  n := 1
  circ := [[.h 0], [.t 0], [.h 0]]
  outW := [0]

theorem hthTarget_valid : hthTarget.Valid := by
  change ([0] : List (Fin 1)).Nodup ∧
    ∀ l ∈ ([[.h 0], [.t 0], [.h 0]] : Layered 1), LayerOk l
  simp [LayerOk]

private theorem cvqcPrivate1_hth_amplitude : runLayered hthTarget.circ (zeroState hthTarget.n) (fun _ => false) =
    (1 + Complex.exp (Complex.I * Real.pi / 4)) / 2 := by
  simp [hthTarget, runLayered, runLayer, Instr.apply, apply1, hMat, tMat, zeroState,
    Function.update]
  have hSq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hNe : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp
  ring_nf
  rw [hSq]
  ring

/-- The probability of zero for H–T–H is `(2 + √2) / 4`. -/
theorem hthTarget_output_zero : hthTarget.outputDist (fun _ => false) = (2 + Real.sqrt 2) / 4 := by
  let first : Fin hthTarget.outW.length := ⟨0, by decide⟩
  have hRead (w : Qubits hthTarget.n) : (∀ j, w (hthTarget.outW.get j) = false) ↔
      w = fun _ => false := by
    constructor
    · intro h
      funext i
      have hi : i = hthTarget.outW.get first := by
        apply Fin.ext
        have hiLt := i.isLt
        change i.val < 1 at hiLt
        change i.val = 0
        omega
      rw [hi]
      exact h first
    · rintro rfl
      exact fun _ => rfl
  change (∑ w : Qubits hthTarget.n, if (∀ j, w (hthTarget.outW.get j) = false) then
    ‖runLayered hthTarget.circ (zeroState hthTarget.n) w‖ ^ 2 else 0) = _
  simp_rw [hRead, Fintype.sum_ite_eq', cvqcPrivate1_hth_amplitude, Complex.sq_norm, Complex.normSq_apply]
  rw [show Complex.I * (Real.pi : ℂ) / 4 = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Complex.mul_re, Complex.mul_im, Real.cos_pi_div_four, Real.sin_pi_div_four]
  nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- Exact compilation to H/CCZ cannot preserve even this single output event. The obstruction
also holds with extra wires and arbitrary deterministic processing of the measured bits. -/
theorem hthTarget_no_exact_real_output {n : ℕ} (c : List (RealInstr n)) (input : Qubits n)
    (E : Finset (Qubits n)) :
    (∑ x ∈ E, (RealInstr.run c input x) ^ 2) ≠ hthTarget.outputDist (fun _ => false) := by
  obtain ⟨a, h, hDyadic⟩ := RealInstr.event_probability_dyadic c input E
  have hIrrational : Irrational ((2 + Real.sqrt 2) / 4) := by
    simpa using ((irrational_sqrt_two.ratCast_add 2).div_ratCast (q := 4) (by decide))
  rw [hDyadic, hthTarget_output_zero]
  intro hEq
  apply hIrrational
  refine ⟨(a : ℚ) / 2 ^ h, ?_⟩
  simpa using hEq

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackExecution


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing Turing.TM2 StateTransition
open E261Clock (pushCount pushMax)

section Registers

variable {K Λ σ : Type} {Γ : K → Type} {cap : ℕ}

/-- Each stack is a finite bank of optional symbols, starting at its top. -/
abbrev Bank (Γ : K → Type) (cap : ℕ) := ∀ k : K, Fin cap → Option (Γ k)

/-- The same finite label and variable state, with finite stack registers. -/
structure Registers (Γ : K → Type) (Λ σ : Type) (cap : ℕ) where
  label : Option Λ
  state : σ
  bank : Bank Γ cap

/-- A stack shorter than its register size is padded with absent entries. -/
def writeBank (S : ∀ k, List (Γ k)) : Bank Γ cap := fun k i => (S k)[i.val]?

def writeRegisters (c : TM2.Cfg Γ Λ σ) : Registers Γ Λ σ cap :=
  ⟨c.l, c.var, writeBank c.stk⟩

/-- An out-of-bounds entry is absent. This also handles empty register banks. -/
def readCell {α : Type} (S : Fin cap → Option α) (i : ℕ) : Option α :=
  if h : i < cap then S ⟨i, h⟩ else none

private theorem cvqcPrivate2_readCell_writeBank (S : ∀ k, List (Γ k)) (k : K) (hSize : (S k).length ≤ cap) (i : ℕ) :
    readCell (writeBank S k : Fin cap → Option (Γ k)) i = (S k)[i]? := by
  unfold readCell
  split
  · rfl
  · exact (List.getElem?_eq_none (by omega)).symm

/-- Pushing shifts old cells one place from the top. -/
def pushCell {α : Type} (a : α) (S : Fin cap → Option α) (i : Fin cap) : Option α :=
  if i.val = 0 then some a else readCell S (i.val - 1)

/-- Popping shifts old cells one place toward the top, leaving the last cell absent. -/
def popCell {α : Type} (S : Fin cap → Option α) (i : Fin cap) : Option α :=
  readCell S (i.val + 1)

variable [DecidableEq K]

private theorem cvqcPrivate2_writeBank_update (S : ∀ k, List (Γ k)) (k : K) (s : List (Γ k)) :
    (writeBank (Function.update S k s) : Bank Γ cap) =
      Function.update (writeBank S) k (fun i => s[i.val]?) := by
  funext j i
  by_cases hj : j = k
  · subst j
    simp [writeBank]
  · simp [writeBank, Function.update_of_ne hj]

private theorem cvqcPrivate2_writeBank_push (S : ∀ k, List (Γ k)) (k : K) (a : Γ k) (hSize : (S k).length ≤ cap) :
    (writeBank (Function.update S k (a :: S k)) : Bank Γ cap) =
      Function.update (writeBank S) k (pushCell a (writeBank S k)) := by
  rw [cvqcPrivate2_writeBank_update]
  congr 1
  funext i
  simp only [List.getElem?_cons, pushCell, cvqcPrivate2_readCell_writeBank S k hSize]

private theorem cvqcPrivate2_writeBank_pop (S : ∀ k, List (Γ k)) (k : K) (hSize : (S k).length ≤ cap) :
    (writeBank (Function.update S k (S k).tail) : Bank Γ cap) =
      Function.update (writeBank S) k (popCell (writeBank S k)) := by
  rw [cvqcPrivate2_writeBank_update]
  congr 1
  funext i
  simp only [List.getElem?_tail, popCell, cvqcPrivate2_readCell_writeBank S k hSize]

/-- Execute one stack-machine statement using only bounded registers. Each push
or pop shifts a single bank, and each read looks only at cell zero. -/
def runStmt : TM2.Stmt Γ Λ σ → σ → Bank Γ cap → Registers Γ Λ σ cap
  | .push k f q, v, B => runStmt q v (Function.update B k (pushCell (f v) (B k)))
  | .peek k f q, v, B => runStmt q (f v (readCell (B k) 0)) B
  | .pop k f q, v, B => runStmt q (f v (readCell (B k) 0)) (Function.update B k (popCell (B k)))
  | .load f q, v, B => runStmt q (f v) B
  | .branch f q₁ q₂, v, B => cond (f v) (runStmt q₁ v B) (runStmt q₂ v B)
  | .goto f, v, B => ⟨some (f v), v, B⟩
  | .halt, v, B => ⟨none, v, B⟩

/-- The bounded register semantics is exact if there is room for the possible
pushes in every stack through this statement. -/
theorem runStmt_correct (q : TM2.Stmt Γ Λ σ) (v : σ) (S : ∀ k, List (Γ k))
    (hFit : ∀ k, (S k).length + pushCount q ≤ cap) :
    (runStmt q v (writeBank S) : Registers Γ Λ σ cap) = writeRegisters (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    have hSpace (j : K) : (Function.update S k (f v :: S k) j).length + pushCount q ≤ cap := by
      have hj := hFit j
      simp only [pushCount] at hj
      by_cases he : j = k
      · subst j
        simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hj
      · rw [Function.update_of_ne he]
        omega
    have hSize : (S k).length ≤ cap := by have := hFit k; omega
    simp only [runStmt, TM2.stepAux, ← cvqcPrivate2_writeBank_push S k (f v) hSize]
    exact ih _ _ hSpace
  | peek k f q ih =>
    have hSize : (S k).length ≤ cap := by have := hFit k; omega
    simp only [runStmt, TM2.stepAux, cvqcPrivate2_readCell_writeBank S k hSize, List.head?_eq_getElem?]
    exact ih _ _ hFit
  | pop k f q ih =>
    have hSpace (j : K) : (Function.update S k (S k).tail j).length + pushCount q ≤ cap := by
      have hj := hFit j
      simp only [pushCount] at hj
      by_cases he : j = k
      · subst j
        simp only [Function.update_self]
        exact (Nat.add_le_add_right (show (S k).tail.length ≤ (S k).length by simp) _).trans hj
      · simpa only [Function.update_of_ne he] using hj
    have hSize : (S k).length ≤ cap := by have := hFit k; omega
    simp only [runStmt, TM2.stepAux, cvqcPrivate2_readCell_writeBank S k hSize, List.head?_eq_getElem?, ← cvqcPrivate2_writeBank_pop S k hSize]
    exact ih _ _ hSpace
  | load f q ih => exact ih _ _ hFit
  | branch f q₁ q₂ ih₁ ih₂ =>
    have h₁ (k : K) : (S k).length + pushCount q₁ ≤ cap :=
      (Nat.add_le_add_left (le_max_left _ _) _).trans (hFit k)
    have h₂ (k : K) : (S k).length + pushCount q₂ ≤ cap :=
      (Nat.add_le_add_left (le_max_right _ _) _).trans (hFit k)
    cases he : f v with
    | true => simpa only [runStmt, TM2.stepAux, he, Bool.cond_true] using ih₁ _ _ h₁
    | false => simpa only [runStmt, TM2.stepAux, he, Bool.cond_false] using ih₂ _ _ h₂
  | goto _ | halt => rfl

end Registers

section Iteration

variable {K Λ σ : Type} {Γ : K → Type} {cap : ℕ}
variable [DecidableEq K]

/-- A halting stack machine stays at its last configuration when the fixed
schedule has more steps left. -/
def holdStep (M : Λ → TM2.Stmt Γ Λ σ) (c : TM2.Cfg Γ Λ σ) : TM2.Cfg Γ Λ σ :=
  (TM2.step M c).getD c

/-- A fixed transition on the registers, including the identity after halting. -/
def stepRegisters (M : Λ → TM2.Stmt Γ Λ σ) (c : Registers Γ Λ σ cap) : Registers Γ Λ σ cap :=
  match c.label with
  | none => c
  | some l => runStmt (M l) c.state c.bank

private theorem cvqcPrivate2_stepRegisters_correct [Fintype Λ] (M : Λ → TM2.Stmt Γ Λ σ)
    (c : TM2.Cfg Γ Λ σ) (hFit : ∀ k, (c.stk k).length + pushMax M ≤ cap) :
    (stepRegisters M (writeRegisters c) : Registers Γ Λ σ cap) = writeRegisters (holdStep M c) := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l =>
    have hMax : pushCount (M l) ≤ pushMax M := Finset.le_sup (f := pushCount ∘ M) (Finset.mem_univ l)
    exact runStmt_correct (M l) v S (fun k => (Nat.add_le_add_left hMax _).trans (hFit k))

private theorem cvqcPrivate2_holdStep_growth [Fintype K] [Fintype Λ] (M : Λ → TM2.Stmt Γ Λ σ)
    (c : TM2.Cfg Γ Λ σ) :
    E261Clock.tot (holdStep M c).stk ≤ E261Clock.tot c.stk + pushMax M := by
  rcases c with ⟨l, v, S⟩
  cases l with
  | none => exact Nat.le_add_right _ _
  | some l =>
    have hMax : pushCount (M l) ≤ pushMax M := Finset.le_sup (f := pushCount ∘ M) (Finset.mem_univ l)
    exact (E261Clock.tot_stepAux (M l) v S).trans (Nat.add_le_add_left hMax _)

/-- Enough room for initial cells plus the possible pushes permits exactly the same
fixed number of register transitions as native TM2 transitions. -/
theorem iterateRegisters_correct [Fintype K] [Fintype Λ] (M : Λ → TM2.Stmt Γ Λ σ)
    (t : ℕ) (c : TM2.Cfg Γ Λ σ) (hCap : E261Clock.tot c.stk + t * pushMax M ≤ cap) :
    ((stepRegisters M)^[t] (writeRegisters c) : Registers Γ Λ σ cap) =
      writeRegisters ((holdStep M)^[t] c) := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have hGrowth := cvqcPrivate2_holdStep_growth M c
    have hBudget : E261Clock.tot c.stk + (t * pushMax M + pushMax M) ≤ cap := by
      simpa only [Nat.succ_mul] using hCap
    have hFit (k : K) : (c.stk k).length + pushMax M ≤ cap := by
      have hTotal : (c.stk k).length ≤ E261Clock.tot c.stk :=
        Finset.single_le_sum (f := fun j => (c.stk j).length) (fun j _ => Nat.zero_le _) (Finset.mem_univ k)
      omega
    rw [cvqcPrivate2_stepRegisters_correct M c hFit]
    exact ih _ (by omega)

private theorem cvqcPrivate2_holdIter_exact (M : Λ → TM2.Stmt Γ Λ σ) (t : ℕ) (a b : TM2.Cfg Γ Λ σ)
    (hRun : (flip bind (TM2.step M))^[t] (some a) = some b) : (holdStep M)^[t] a = b := by
  induction t generalizing a with
  | zero => exact Option.some.inj hRun
  | succ t ih =>
    rw [Function.iterate_succ_apply] at hRun ⊢
    cases hs : TM2.step M a with
    | none =>
      change (flip bind (TM2.step M))^[t] (TM2.step M a) = some b at hRun
      rw [hs, Function.iterate_fixed (show (flip bind (TM2.step M)) none = none from rfl)] at hRun
      cases hRun
    | some a' =>
      apply ih
      have ha : holdStep M a = a' := by simp [holdStep, hs]
      rwa [ha, ← hs]

private theorem cvqcPrivate2_holdIter_pad (M : Λ → TM2.Stmt Γ Λ σ) (a b : TM2.Cfg Γ Λ σ)
    (hHalt : b.l = none) (t : ℕ) (hRun : EvalsToInTime (TM2.step M) a (some b) t) :
    (holdStep M)^[t] a = b := by
  have hExact := cvqcPrivate2_holdIter_exact M hRun.steps a b hRun.evals_in_steps
  have hFix : holdStep M b = b := by cases b; simp_all [holdStep]
  have he : t - hRun.steps + hRun.steps = t := Nat.sub_add_cancel hRun.steps_le_m
  rw [← he, Function.iterate_add_apply, hExact, Function.iterate_fixed hFix]

end Iteration

section Witness

attribute [local instance] FinTM2.kFin FinTM2.ΛFin

private theorem cvqcPrivate2_initBank_size (tm : FinTM2) (w : List (tm.Γ tm.k₀)) : E261Clock.tot (initList tm w).stk = w.length := by
  unfold E261Clock.tot
  rw [Finset.sum_eq_single tm.k₀]
  · simp [initList]
  · intro k _ hk
    simp [initList, hk]
  · simp

/-- Fixed-time bounded registers for any Boolean-string TM2 witness. The time budget
may be chosen as an upper bound for all input lengths used by the enclosing circuit. -/
theorem run_witness {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    (w : List Bool) (t cap : ℕ) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) :
    let input := initList M.tm (w.map M.inputAlphabet.invFun)
    let output := haltList M.tm ((f w).map M.outputAlphabet.invFun)
    ((stepRegisters M.tm.m)^[t] (writeRegisters input) : Registers M.tm.Γ M.tm.Λ M.tm.σ cap) =
      writeRegisters output := by
  dsimp only
  refine (iterateRegisters_correct M.tm.m t _ (by simpa only [cvqcPrivate2_initBank_size, List.length_map] using hCap)).trans ?_
  have hRun := M.outputsFun w
  change EvalsToInTime (TM2.step M.tm.m) _ (some _) (M.time.eval w.length) at hRun
  exact congrArg writeRegisters (cvqcPrivate2_holdIter_pad M.tm.m _ _ rfl t
    ⟨hRun.toEvalsTo, hRun.steps_le_m.trans hTime⟩)

/-- The same bank capacity that fits the execution also fits its entire output. -/
theorem witness_output_fits {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id f)
    (w : List Bool) (t cap : ℕ) (hTime : M.time.eval w.length ≤ t)
    (hCap : w.length + t * pushMax M.tm.m ≤ cap) : (f w).length ≤ cap := by
  have hRun := M.outputsFun w
  have hOut : E261Clock.tot (haltList M.tm ((f w).map M.outputAlphabet.invFun)).stk = (f w).length := by
    unfold E261Clock.tot
    rw [Finset.sum_eq_single M.tm.k₁]
    · simp [haltList]
    · intro k _ hk
      simp [haltList, hk]
    · simp
  have hGrowth := E261Clock.tot_iter M.tm.m hRun.steps _ _ hRun.evals_in_steps
  simp only [id_eq, hOut, cvqcPrivate2_initBank_size, List.length_map] at hGrowth
  exact hGrowth.trans ((Nat.add_le_add_left (Nat.mul_le_mul_right _ (hRun.steps_le_m.trans hTime)) _).trans hCap)


end Witness

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackLocality


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2

variable {K Λ σ : Type} {Γ : K → Type} {cap : ℕ}

/-- A statement can move a requested cell by at most this many positions and
inspect only this many entries from the tops of the stacks. -/
def readDepth : Stmt Γ Λ σ → ℕ
  | .push _ _ q | .peek _ _ q | .pop _ _ q => readDepth q + 1
  | .load _ q => readDepth q
  | .branch _ q₁ q₂ => max (readDepth q₁) (readDepth q₂)
  | .goto _ | .halt => 0

/-- Cells that can affect one bank position: a prefix for branch decisions and
a window around the requested cell for shifts. -/
def Relevant (radius pos index : ℕ) : Prop :=
  index < radius ∨ (pos ≤ index + radius ∧ index ≤ pos + radius)

private theorem cvqcPrivate3_relevant_mono {r r' p j : ℕ} (h : r ≤ r') (hj : Relevant r p j) : Relevant r' p j := by
  unfold Relevant at *
  omega

private theorem cvqcPrivate3_relevant_pred {r p j : ℕ} (hj : Relevant r p j) : Relevant (r + 1) p (j - 1) := by
  unfold Relevant at *
  omega

private theorem cvqcPrivate3_relevant_succ {r p j : ℕ} (hj : Relevant r p j) : Relevant (r + 1) p (j + 1) := by
  unfold Relevant at *
  omega

/-- An explicit list of dependencies for one output cell. The list length is
independent of the overall stack capacity. -/
def relevantCells (radius pos : ℕ) : List ℕ :=
  List.range radius ++ (List.range (2 * radius + 1)).map (fun j => pos - radius + j)

theorem relevant_mem {radius pos index : ℕ} (h : Relevant radius pos index) :
    index ∈ relevantCells radius pos := by
  rcases h with hp | ⟨hl, hr⟩
  · exact List.mem_append_left _ (List.mem_range.mpr hp)
  · apply List.mem_append_right
    exact List.mem_map.mpr ⟨index - (pos - radius), List.mem_range.mpr (by omega), by omega⟩

theorem relevantCells_length (radius pos : ℕ) : (relevantCells radius pos).length = 3 * radius + 1 := by
  simp only [relevantCells, List.length_append, List.length_range, List.length_map]
  omega

private def cvqcPrivate3_agree (B C : Bank Γ cap) (radius pos : ℕ) : Prop :=
  ∀ k i, Relevant radius pos i → readCell (B k) i = readCell (C k) i

private theorem cvqcPrivate3_agree_mono {B C : Bank Γ cap} {r r' p : ℕ} (h : cvqcPrivate3_agree B C r' p) (hr : r ≤ r') :
    cvqcPrivate3_agree B C r p := fun k i hi => h k i (cvqcPrivate3_relevant_mono hr hi)

private theorem cvqcPrivate3_agree_head {B C : Bank Γ cap} {r p : ℕ} (h : cvqcPrivate3_agree B C (r + 1) p) (k : K) :
    readCell (B k) 0 = readCell (C k) 0 := h k 0 (.inl (Nat.zero_lt_succ r))

private theorem cvqcPrivate3_readCell_congr {α : Type} (B C : Fin cap → Option α) (i : ℕ)
    (h : ∀ hi : i < cap, B ⟨i, hi⟩ = C ⟨i, hi⟩) :
    readCell B i = readCell C i := by
  by_cases hi : i < cap
  · simpa only [readCell, dif_pos hi] using h hi
  · simp only [readCell, dif_neg hi]

variable [DecidableEq K]

private theorem cvqcPrivate3_agree_push {B C : Bank Γ cap} {r p : ℕ} (h : cvqcPrivate3_agree B C (r + 1) p)
    (k : K) (a : Γ k) :
    cvqcPrivate3_agree (Function.update B k (pushCell a (B k))) (Function.update C k (pushCell a (C k))) r p := by
  intro j i hi
  by_cases he : j = k
  · subst j
    simp only [Function.update_self]
    apply cvqcPrivate3_readCell_congr
    intro hIn
    simp only [pushCell]
    split
    · rfl
    · exact h k (i - 1) (cvqcPrivate3_relevant_pred hi)
  · simp only [Function.update_of_ne he]
    exact (cvqcPrivate3_agree_mono h (Nat.le_succ _)) j i hi

private theorem cvqcPrivate3_agree_pop {B C : Bank Γ cap} {r p : ℕ} (h : cvqcPrivate3_agree B C (r + 1) p) (k : K) :
    cvqcPrivate3_agree (Function.update B k (popCell (B k))) (Function.update C k (popCell (C k))) r p := by
  intro j i hi
  by_cases he : j = k
  · subst j
    simp only [Function.update_self]
    apply cvqcPrivate3_readCell_congr
    intro hIn
    exact h k (i + 1) (cvqcPrivate3_relevant_succ hi)
  · simp only [Function.update_of_ne he]
    exact (cvqcPrivate3_agree_mono h (Nat.le_succ _)) j i hi

/-- Exact locality of a bounded machine statement. One finite truth table for
its label, state, and each output cell needs only the local window and a prefix
from each stack, irrespective of the number of cells allocated to that stack. -/
theorem runStmt_local (q : Stmt Γ Λ σ) (v : σ) (B C : Bank Γ cap) (pos : ℕ)
    (h : ∀ k i, i ∈ relevantCells (readDepth q) pos → readCell (B k) i = readCell (C k) i) :
    let a := runStmt q v B
    let b := runStmt q v C
    a.label = b.label ∧ a.state = b.state ∧ ∀ k, readCell (a.bank k) pos = readCell (b.bank k) pos := by
  suffices hLocal : ∀ (q : Stmt Γ Λ σ) (v : σ) (B C : Bank Γ cap),
      cvqcPrivate3_agree B C (readDepth q) pos →
      let a := runStmt q v B
      let b := runStmt q v C
      a.label = b.label ∧ a.state = b.state ∧ ∀ k, readCell (a.bank k) pos = readCell (b.bank k) pos by
    exact hLocal q v B C (fun k i hi => h k i (relevant_mem hi))
  intro q
  induction q with
  | push k f q ih =>
    intro v B C h
    exact ih v _ _ (cvqcPrivate3_agree_push h k (f v))
  | peek k f q ih =>
    intro v B C h
    simp only [runStmt, cvqcPrivate3_agree_head h k]
    exact ih _ _ _ (cvqcPrivate3_agree_mono h (Nat.le_succ _))
  | pop k f q ih =>
    intro v B C h
    simp only [runStmt, cvqcPrivate3_agree_head h k]
    exact ih _ _ _ (cvqcPrivate3_agree_pop h k)
  | load f q ih =>
    intro v B C h
    exact ih (f v) B C h
  | branch f q₁ q₂ ih₁ ih₂ =>
    intro v B C h
    cases he : f v with
    | true => simpa only [runStmt, he, Bool.cond_true] using ih₁ v B C (cvqcPrivate3_agree_mono h (le_max_left _ _))
    | false => simpa only [runStmt, he, Bool.cond_false] using ih₂ v B C (cvqcPrivate3_agree_mono h (le_max_right _ _))
  | goto _ | halt =>
    intro v B C h
    exact ⟨rfl, rfl, fun k => h k pos (.inr ⟨by simp, by simp⟩)⟩

/-- A fixed-size sample of every bank around one requested cell. -/
abbrev Window (Γ : K → Type) (radius : ℕ) :=
  ∀ k : K, Fin (3 * radius + 1) → Option (Γ k)

def sampleWindow (B : Bank Γ cap) (radius pos : ℕ) : Window Γ radius :=
  fun k j => readCell (B k) ((relevantCells radius pos).get
    (Fin.cast (relevantCells_length radius pos).symm j))

def extendWindow (radius pos : ℕ) (W : Window Γ radius) : Bank Γ cap :=
  fun k i =>
    if h : i.val ∈ relevantCells radius pos then
      W k (Fin.cast (relevantCells_length radius pos)
        ⟨(relevantCells radius pos).idxOf i.val, List.idxOf_lt_length_iff.mpr h⟩)
    else none

omit [DecidableEq K] in
private theorem cvqcPrivate3_readCell_extendSample (B : Bank Γ cap) (radius pos : ℕ) (k : K) (i : ℕ)
    (hi : i ∈ relevantCells radius pos) :
    readCell (extendWindow (cap := cap) radius pos (sampleWindow B radius pos) k) i = readCell (B k) i := by
  apply cvqcPrivate3_readCell_congr
  intro hIn
  simp only [extendWindow, dif_pos hi, sampleWindow, Fin.cast_cast, Fin.cast_eq_self,
    List.get_eq_getElem, List.getElem_idxOf, readCell, dif_pos hIn]

/-- A label-independent bound on the number of positions needed from each bank. -/
def maxReadDepth [Fintype Λ] (M : Λ → Stmt Γ Λ σ) : ℕ := Finset.univ.sup (readDepth ∘ M)

private theorem cvqcPrivate3_runStmt_local_ge (q : Stmt Γ Λ σ) (v : σ) (B C : Bank Γ cap) (radius pos : ℕ)
    (hSize : readDepth q ≤ radius)
    (h : ∀ k i, i ∈ relevantCells radius pos → readCell (B k) i = readCell (C k) i) :
    let a := runStmt q v B
    let b := runStmt q v C
    a.label = b.label ∧ a.state = b.state ∧ ∀ k, readCell (a.bank k) pos = readCell (b.bank k) pos := by
  apply runStmt_local
  intro k i hi
  apply h k i
  simp only [relevantCells, List.mem_append, List.mem_map, List.mem_range] at hi ⊢
  rcases hi with hi | ⟨j, hj, rfl⟩
  · exact .inl (hi.trans_le hSize)
  · exact .inr ⟨pos - readDepth q + j - (pos - radius), by omega, by omega⟩

/-- The next label, finite state, and one cell in each stack, decoded from a
sample with dimensions independent of the total number of cells allocated. -/
def windowStep [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (cap pos : ℕ) (label : Option Λ) (state : σ)
    (W : Window Γ (maxReadDepth M)) : Option Λ × σ × (∀ k, Option (Γ k)) :=
  let next := stepRegisters M (⟨label, state, extendWindow (cap := cap) (maxReadDepth M) pos W⟩)
  (next.label, next.state, fun k => readCell (next.bank k) pos)

/-- Every transition output can be computed by a truth table on the local state
and a fixed number of input symbols, for any stack register capacity. -/
theorem windowStep_correct [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (pos : ℕ) :
    let next := stepRegisters M R
    windowStep M cap pos R.label R.state (sampleWindow R.bank (maxReadDepth M) pos) =
      (next.label, next.state, fun k => readCell (next.bank k) pos) := by
  rcases R with ⟨label, v, B⟩
  cases label with
  | none =>
    have h : ∀ k, readCell (extendWindow (cap := cap) (maxReadDepth M) pos
        (sampleWindow B (maxReadDepth M) pos) k) pos = readCell (B k) pos :=
      fun k => cvqcPrivate3_readCell_extendSample B (maxReadDepth M) pos k pos (relevant_mem (.inr ⟨by omega, by omega⟩))
    exact Prod.ext rfl (Prod.ext rfl (funext h))
  | some l =>
    have hMax : readDepth (M l) ≤ maxReadDepth M :=
      Finset.le_sup (f := readDepth ∘ M) (Finset.mem_univ l)
    have h := cvqcPrivate3_runStmt_local_ge (M l) v _ B (maxReadDepth M) pos hMax
      (cvqcPrivate3_readCell_extendSample B (maxReadDepth M) pos)
    exact Prod.ext h.1 (Prod.ext h.2.1 (funext h.2.2))

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackWindowAlignment


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2

variable {K Λ σ : Type} {Γ : K → Type} {cap₁ cap₂ : ℕ}

/-- The correspondence preserves the boundaries that a finite stack operation can
observe, as well as each addressed cell's value. -/
def CellsAgree (A : Bank Γ cap₁) (B : Bank Γ cap₂) (i j : ℕ) : Prop :=
  (i < cap₁ ↔ j < cap₂) ∧ (i = 0 ↔ j = 0) ∧
    ∀ k, readCell (A k) i = readCell (B k) j

/-- Two positions have aligned prefix and surrounding window. Positions near
zero have the same index, and positions farther away can differ. -/
structure WindowsAgree (A : Bank Γ cap₁) (B : Bank Γ cap₂) (radius p q : ℕ) : Prop where
  centers : p = q ∨ (radius ≤ p ∧ radius ≤ q)
  prefixCells : ∀ i, i < radius → CellsAgree A B i i
  windowCells : ∀ i, i ≤ 2 * radius → CellsAgree A B (p - radius + i) (q - radius + i)

private theorem WindowsAgree.cvqcPrivate4_mono {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r R p q : ℕ}
    (h : WindowsAgree A B R p q) (hr : r ≤ R) : WindowsAgree A B r p q where
  centers := h.centers.imp_right fun hEq => ⟨hr.trans hEq.1, hr.trans hEq.2⟩
  prefixCells i hi := h.prefixCells i (hi.trans_le hr)
  windowCells i hi := by
    rcases h.centers with hNear | ⟨hp, hq⟩
    · subst q
      let k := p - r + i - (p - R)
      have hIndex : p - R + k = p - r + i := by dsimp [k]; omega
      have hk : k ≤ 2 * R := by dsimp [k]; omega
      simpa only [hIndex] using h.windowCells k hk
    · have hIndexP : p - R + (R - r + i) = p - r + i := by omega
      have hIndexQ : q - R + (R - r + i) = q - r + i := by omega
      simpa only [hIndexP, hIndexQ] using h.windowCells (R - r + i) (by omega)

private theorem WindowsAgree.cvqcPrivate4_before {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q i : ℕ}
    (h : WindowsAgree A B (r + 1) p q) (hi : i ≤ 2 * r) :
    CellsAgree A B ((p - r + i) - 1) ((q - r + i) - 1) := by
  rcases h.centers with hNear | ⟨hp, hq⟩
  · subst q
    let k := (p - r + i) - 1 - (p - (r + 1))
    have hIndex : p - (r + 1) + k = (p - r + i) - 1 := by dsimp [k]; omega
    have hk : k ≤ 2 * (r + 1) := by dsimp [k]; omega
    simpa only [hIndex] using h.windowCells k hk
  · have hIndexP : p - (r + 1) + i = (p - r + i) - 1 := by omega
    have hIndexQ : q - (r + 1) + i = (q - r + i) - 1 := by omega
    simpa only [hIndexP, hIndexQ] using h.windowCells i (by omega)

private theorem WindowsAgree.cvqcPrivate4_after {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q i : ℕ}
    (h : WindowsAgree A B (r + 1) p q) (hi : i ≤ 2 * r) :
    CellsAgree A B (p - r + i + 1) (q - r + i + 1) := by
  rcases h.centers with hNear | ⟨hp, hq⟩
  · subst q
    let k := p - r + i + 1 - (p - (r + 1))
    have hIndex : p - (r + 1) + k = p - r + i + 1 := by dsimp [k]; omega
    have hk : k ≤ 2 * (r + 1) := by dsimp [k]; omega
    simpa only [hIndex] using h.windowCells k hk
  · have hIndexP : p - (r + 1) + (i + 2) = p - r + i + 1 := by omega
    have hIndexQ : q - (r + 1) + (i + 2) = q - r + i + 1 := by omega
    simpa only [hIndexP, hIndexQ] using h.windowCells (i + 2) (by omega)

private theorem WindowsAgree.cvqcPrivate4_atCenter {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q : ℕ}
    (h : WindowsAgree A B r p q) : CellsAgree A B p q := by
  rcases h.centers with hNear | ⟨hp, hq⟩
  · subst q
    have hi : p - r + min p r = p := by omega
    simpa only [hi] using h.windowCells (min p r) (by omega)
  · have hi : p - r + r = p := Nat.sub_add_cancel hp
    have hj : q - r + r = q := Nat.sub_add_cancel hq
    simpa only [hi, hj] using h.windowCells r (by omega)

variable [DecidableEq K]

private theorem CellsAgree.cvqcPrivate4_push {A : Bank Γ cap₁} {B : Bank Γ cap₂} {i j : ℕ}
    (h : CellsAgree A B i j) (hPrev : CellsAgree A B (i - 1) (j - 1)) (k : K) (a : Γ k) :
    CellsAgree (Function.update A k (pushCell a (A k))) (Function.update B k (pushCell a (B k))) i j := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro l
  by_cases hl : l = k
  · subst l
    simp only [Function.update_self]
    by_cases hi : i < cap₁
    · have hj := h.1.mp hi
      rw [readCell, readCell, dif_pos hi, dif_pos hj]
      change (if i = 0 then some a else readCell (A k) (i - 1)) =
        (if j = 0 then some a else readCell (B k) (j - 1))
      by_cases h0 : i = 0
      · rw [if_pos h0, if_pos (h.2.1.mp h0)]
      · rw [if_neg h0, if_neg (fun hj0 => h0 (h.2.1.mpr hj0))]
        exact hPrev.2.2 k
    · have hj := fun hj => hi (h.1.mpr hj)
      simp only [readCell, dif_neg hi, dif_neg hj]
  · simpa only [Function.update_of_ne hl] using h.2.2 l

private theorem CellsAgree.cvqcPrivate4_pop {A : Bank Γ cap₁} {B : Bank Γ cap₂} {i j : ℕ}
    (h : CellsAgree A B i j) (hNext : CellsAgree A B (i + 1) (j + 1)) (k : K) :
    CellsAgree (Function.update A k (popCell (A k))) (Function.update B k (popCell (B k))) i j := by
  refine ⟨h.1, h.2.1, ?_⟩
  intro l
  by_cases hl : l = k
  · subst l
    simp only [Function.update_self]
    by_cases hi : i < cap₁
    · have hj := h.1.mp hi
      rw [readCell, readCell, dif_pos hi, dif_pos hj]
      exact hNext.2.2 k
    · have hj := fun hj => hi (h.1.mpr hj)
      simp only [readCell, dif_neg hi, dif_neg hj]
  · simpa only [Function.update_of_ne hl] using h.2.2 l

private theorem WindowsAgree.cvqcPrivate4_push {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q : ℕ}
    (h : WindowsAgree A B (r + 1) p q) (k : K) (a : Γ k) :
    WindowsAgree (Function.update A k (pushCell a (A k))) (Function.update B k (pushCell a (B k))) r p q := by
  have hR := h.cvqcPrivate4_mono (Nat.le_succ r)
  exact ⟨hR.centers, fun i hi => (hR.prefixCells i hi).cvqcPrivate4_push (h.prefixCells (i - 1) (by omega)) k a,
    fun i hi => (hR.windowCells i hi).cvqcPrivate4_push (h.cvqcPrivate4_before hi) k a⟩

private theorem WindowsAgree.cvqcPrivate4_pop {A : Bank Γ cap₁} {B : Bank Γ cap₂} {r p q : ℕ}
    (h : WindowsAgree A B (r + 1) p q) (k : K) :
    WindowsAgree (Function.update A k (popCell (A k))) (Function.update B k (popCell (B k))) r p q := by
  have hR := h.cvqcPrivate4_mono (Nat.le_succ r)
  exact ⟨hR.centers, fun i hi => (hR.prefixCells i hi).cvqcPrivate4_pop (h.prefixCells (i + 1) (by omega)) k,
    fun i hi => (hR.windowCells i hi).cvqcPrivate4_pop (h.cvqcPrivate4_after hi) k⟩

/-- The output of one machine statement at a requested cell only uses the
aligned input prefix and window, even across different capacities. -/
theorem runStmt_aligned (s : Stmt Γ Λ σ) (v : σ) (A : Bank Γ cap₁) (B : Bank Γ cap₂) (p q : ℕ)
    (h : WindowsAgree A B (readDepth s) p q) :
    let a := runStmt s v A
    let b := runStmt s v B
    a.label = b.label ∧ a.state = b.state ∧ ∀ k, readCell (a.bank k) p = readCell (b.bank k) q := by
  induction s generalizing v A B with
  | push k f s ih =>
    exact ih v _ _ (h.cvqcPrivate4_push k (f v))
  | peek k f s ih =>
    have hv := (h.prefixCells 0 (Nat.zero_lt_succ _)).2.2 k
    simp only [runStmt, hv]
    exact ih _ _ _ (h.cvqcPrivate4_mono (Nat.le_succ _))
  | pop k f s ih =>
    have hv := (h.prefixCells 0 (Nat.zero_lt_succ _)).2.2 k
    simp only [runStmt, hv]
    exact ih _ _ _ (h.cvqcPrivate4_pop k)
  | load f s ih => exact ih (f v) A B h
  | branch f s₁ s₂ ih₁ ih₂ =>
    cases he : f v with
    | true => simpa only [runStmt, he, Bool.cond_true] using ih₁ v A B (h.cvqcPrivate4_mono (le_max_left _ _))
    | false => simpa only [runStmt, he, Bool.cond_false] using ih₂ v A B (h.cvqcPrivate4_mono (le_max_right _ _))
  | goto _ | halt =>
    exact ⟨rfl, rfl, h.cvqcPrivate4_atCenter.2.2⟩

/-- Finite representatives for all windows of a fixed radius. -/
abbrev WindowClass (radius : ℕ) := Fin (4 * radius + 3) × Fin (2 * radius + 2)

/-- Keep positions near the bottom unchanged and cap their capacity. For
positions farther from zero, encode only the visible distance to the top. -/
def windowClass (radius cap pos : ℕ) : WindowClass radius :=
  if h : pos < 2 * radius + 1 then
    (⟨min cap (4 * radius + 2), by omega⟩, ⟨pos, by omega⟩)
  else
    (⟨2 * radius + 1 + min (cap - pos) (radius + 1), by omega⟩,
      ⟨2 * radius + 1, by omega⟩)

private theorem cvqcPrivate4_range_map_add_nodup (n j : ℕ) :
    ((List.range n).map (j + ·)).Nodup := by
  exact List.nodup_range.map (fun _ _ h => Nat.add_left_cancel h)

private theorem cvqcPrivate4_relevantCells_idx_prefix (radius pos i : ℕ) (hi : i < radius) :
    (relevantCells radius pos).idxOf i = i := by
  rw [relevantCells, List.idxOf_append_of_mem (List.mem_range.mpr hi)]
  have h := List.nodup_range (n := radius) |>.idxOf_getElem i (by simpa using hi)
  simpa only [List.getElem_range] using h

private theorem cvqcPrivate4_relevantCells_idx_far (radius pos i : ℕ) (hp : 2 * radius + 1 ≤ pos)
    (hi : i ≤ 2 * radius) :
    (relevantCells radius pos).idxOf (pos - radius + i) = radius + i := by
  have hn : pos - radius + i ∉ List.range radius := by
    rw [List.mem_range]
    omega
  rw [relevantCells, List.idxOf_append_of_notMem hn, List.length_range]
  have hx := (cvqcPrivate4_range_map_add_nodup (2 * radius + 1) (pos - radius)).idxOf_getElem i (by
    simp
    omega)
  simpa only [List.getElem_map, List.getElem_range] using congrArg (radius + ·) hx

omit [DecidableEq K] in
private theorem cvqcPrivate4_extendWindow_read_aligned
    (radius p q i j : ℕ) (W : Window Γ radius)
    (hCap : i < cap₁ ↔ j < cap₂) (hZero : i = 0 ↔ j = 0)
    (hi : i ∈ relevantCells radius p) (hj : j ∈ relevantCells radius q)
    (hIndex : (relevantCells radius p).idxOf i = (relevantCells radius q).idxOf j) :
    CellsAgree (extendWindow radius p W : Bank Γ cap₁) (extendWindow radius q W : Bank Γ cap₂) i j := by
  refine ⟨hCap, hZero, fun k => ?_⟩
  by_cases hIn : i < cap₁
  · have hjIn := hCap.mp hIn
    simp only [readCell, dif_pos hIn, dif_pos hjIn, extendWindow, dif_pos hi, dif_pos hj]
    congr 1
    apply Fin.ext
    exact hIndex
  · have hjIn := fun hjIn => hIn (hCap.mpr hjIn)
    simp only [readCell, dif_neg hIn, dif_neg hjIn]

omit [DecidableEq K] in
private theorem cvqcPrivate4_extendWindow_class_aligned (radius cap pos : ℕ) (W : Window Γ radius)
    (hPos : pos = 0 ∨ pos < cap) :
    let c := windowClass radius cap pos
    WindowsAgree (extendWindow radius pos W : Bank Γ cap)
      (extendWindow radius c.2 W : Bank Γ c.1) radius pos c.2 := by
  dsimp only
  by_cases hNear : pos < 2 * radius + 1
  · rw [show windowClass radius cap pos =
        (⟨min cap (4 * radius + 2), by omega⟩, ⟨pos, by omega⟩) from by simp [windowClass, hNear]]
    have cmp : ∀ i, i < 4 * radius + 2 → (i < cap ↔ i < min cap (4 * radius + 2)) := by
      intro i hi
      omega
    refine ⟨Or.inl rfl, fun i hi => ?_, fun i hi => ?_⟩
    · have hm : i ∈ relevantCells radius pos := by
        simp only [relevantCells, List.mem_append, List.mem_range]
        exact .inl hi
      exact cvqcPrivate4_extendWindow_read_aligned radius pos pos i i W (cmp i (by omega)) Iff.rfl hm hm rfl
    · let j := pos - radius + i
      have hm : j ∈ relevantCells radius pos := by
        simp only [relevantCells, List.mem_append, List.mem_map, List.mem_range]
        exact .inr ⟨i, by omega, rfl⟩
      exact cvqcPrivate4_extendWindow_read_aligned radius pos pos j j W (cmp j (by dsimp [j]; omega))
        Iff.rfl hm hm rfl
  · rw [show windowClass radius cap pos =
        (⟨2 * radius + 1 + min (cap - pos) (radius + 1), by omega⟩,
          ⟨2 * radius + 1, by omega⟩) from by simp [windowClass, hNear]]
    have hp : 2 * radius + 1 ≤ pos := by omega
    have hc : pos < cap := hPos.resolve_left (by omega)
    let q := 2 * radius + 1
    have hq : 2 * radius + 1 ≤ q := le_rfl
    let d := q + min (cap - pos) (radius + 1)
    change WindowsAgree (extendWindow radius pos W : Bank Γ cap)
      (extendWindow radius q W : Bank Γ d) radius pos q
    refine ⟨.inr ⟨by omega, by omega⟩, fun i hi => ?_, fun i hi => ?_⟩
    · have hm : ∀ p, i ∈ relevantCells radius p := by
        intro p
        simp only [relevantCells, List.mem_append, List.mem_range]
        exact .inl hi
      apply cvqcPrivate4_extendWindow_read_aligned radius pos q i i W (by dsimp [d]; omega) Iff.rfl (hm pos) (hm q)
      rw [cvqcPrivate4_relevantCells_idx_prefix _ _ _ hi, cvqcPrivate4_relevantCells_idx_prefix _ _ _ hi]
    · have hm : ∀ p, p - radius + i ∈ relevantCells radius p := by
        intro p
        simp only [relevantCells, List.mem_append, List.mem_map, List.mem_range]
        exact .inr ⟨i, by omega, rfl⟩
      have hCap : pos - radius + i < cap ↔ q - radius + i < d := by
        dsimp [d]
        omega
      have hZero : pos - radius + i = 0 ↔ q - radius + i = 0 := by omega
      have hIndex : (relevantCells radius pos).idxOf (pos - radius + i) =
          (relevantCells radius q).idxOf (q - radius + i) := by
        rw [cvqcPrivate4_relevantCells_idx_far _ _ _ hp hi, cvqcPrivate4_relevantCells_idx_far _ _ _ hq hi]
      exact cvqcPrivate4_extendWindow_read_aligned radius pos q (pos - radius + i) (q - radius + i) W
        hCap hZero (hm pos) (hm q) hIndex

/-- Every local transition table can be selected from a finite collection indexed
by the stack operation's maximum window radius, for all capacities. -/
theorem windowStep_eq_class [Fintype Λ] (M : Λ → Stmt Γ Λ σ) (cap pos : ℕ)
    (label : Option Λ) (state : σ) (W : Window Γ (maxReadDepth M))
    (hPos : pos = 0 ∨ pos < cap) :
    let c := windowClass (maxReadDepth M) cap pos
    windowStep M cap pos label state W = windowStep M c.1 c.2 label state W := by
  have hAligned := cvqcPrivate4_extendWindow_class_aligned (maxReadDepth M) cap pos W hPos
  dsimp only at hAligned ⊢
  cases label with
  | none => exact Prod.ext rfl (Prod.ext rfl (funext hAligned.cvqcPrivate4_atCenter.2.2))
  | some l =>
    have hDepth : readDepth (M l) ≤ maxReadDepth M :=
      Finset.le_sup (f := readDepth ∘ M) (Finset.mem_univ l)
    have h := runStmt_aligned (M l) state _ _ _ _ (hAligned.cvqcPrivate4_mono hDepth)
    exact Prod.ext h.1 (Prod.ext h.2.1 (funext h.2.2))

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_BoundedStackBoolean


set_option autoImplicit false

namespace QSampVerif.BoundedStackExecution

open Turing.TM2
open scoped Classical

noncomputable section

variable {K Λ σ : Type} {Γ : K → Type} {cap : ℕ}

/-- One-hot wires for the running label, finite state and each occupied stack cell.
Absent labels and absent symbols have all-zero codes. -/
abbrev Field (Γ : K → Type) (Λ σ : Type) (cap : ℕ) :=
  Λ ⊕ σ ⊕ (Σ k : K, Fin cap × Γ k)

def fieldBit (R : Registers Γ Λ σ cap) : Field Γ Λ σ cap → Bool
  | .inl l => decide (R.label = some l)
  | .inr (.inl v) => decide (some R.state = some v)
  | .inr (.inr ⟨k, i, a⟩) => decide (R.bank k i = some a)

private def cvqcPrivate5_decode {α : Type} (f : α → Bool) : Option α :=
  if h : ∃ a, f a = true then some h.choose else none

private theorem cvqcPrivate5_decode_option {α : Type} (a : Option α) : cvqcPrivate5_decode (fun x => decide (a = some x)) = a := by
  cases a with
  | none => simp [cvqcPrivate5_decode]
  | some a =>
    have h : ∃ x, decide (some a = some x) = true := ⟨a, by simp⟩
    rw [cvqcPrivate5_decode, dif_pos h]
    exact (of_decide_eq_true h.choose_spec).symm

/-- Label and state use the first-cell window. Each stack output uses its own
cell's window. -/
def fieldPosition : Field Γ Λ σ cap → ℕ
  | .inl _ | .inr (.inl _) => 0
  | .inr (.inr ⟨_, i, _⟩) => i.val

variable [Fintype Λ] [DecidableEq K]

private def cvqcPrivate5_localRegister (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (pos : ℕ) :
    Registers Γ Λ σ (3 * maxReadDepth M + 1) :=
  ⟨R.label, R.state, sampleWindow R.bank (maxReadDepth M) pos⟩

/-- Each input of a fixed-arity slot is one configuration bit or the constant zero
for a cell outside the allocated register. -/
def fieldRoute (M : Λ → Stmt Γ Λ σ) (o : Field Γ Λ σ cap) :
    Field Γ Λ σ (3 * maxReadDepth M + 1) → Option (Field Γ Λ σ cap)
  | .inl l => some (.inl l)
  | .inr (.inl v) => some (.inr (.inl v))
  | .inr (.inr ⟨k, j, a⟩) =>
    let p := (relevantCells (maxReadDepth M) (fieldPosition o)).get
      (Fin.cast (relevantCells_length (maxReadDepth M) (fieldPosition o)).symm j)
    if h : p < cap then some (.inr (.inr ⟨k, ⟨p, h⟩, a⟩)) else none

omit [DecidableEq K] in
private theorem cvqcPrivate5_fieldRoute_correct (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (o : Field Γ Λ σ cap)
    (i : Field Γ Λ σ (3 * maxReadDepth M + 1)) :
    ((fieldRoute M o i).map (fieldBit R)).getD false = fieldBit (cvqcPrivate5_localRegister M R (fieldPosition o)) i := by
  rcases i with l | (v | ⟨k, j, a⟩)
  · rfl
  · rfl
  · simp only [fieldRoute, fieldBit, cvqcPrivate5_localRegister, sampleWindow, readCell]
    split
    · simp only [Option.map_some, Option.getD_some, fieldBit]
    · simp only [Option.map_none, Option.getD_none, reduceCtorEq, decide_false]

/-- The meaning of a wire independently of the register position it targets. -/
abbrev FieldKind (Γ : K → Type) (Λ σ : Type) := Λ ⊕ σ ⊕ (Σ k : K, Γ k)

def fieldKind : Field Γ Λ σ cap → FieldKind Γ Λ σ
  | .inl l => .inl l
  | .inr (.inl v) => .inr (.inl v)
  | .inr (.inr ⟨k, _, a⟩) => .inr (.inr ⟨k, a⟩)

/-- A single Boolean lookup table. The local view of the starting configuration
has fixed width, and the requested output is identified by position and kind. -/
def fieldTableAt (M : Λ → Stmt Γ Λ σ) (cap pos : ℕ) (o : FieldKind Γ Λ σ)
    (r : Field Γ Λ σ (3 * maxReadDepth M + 1) → Bool) : Bool :=
  let label := cvqcPrivate5_decode (fun l => r (.inl l))
  let state := cvqcPrivate5_decode (fun v => r (.inr (.inl v)))
  match state with
  | none => false
  | some v =>
    let window : Window Γ (maxReadDepth M) := fun k j => cvqcPrivate5_decode (fun a => r (.inr (.inr ⟨k, j, a⟩)))
    let next := windowStep M cap pos label v window
    match o with
    | .inl l => decide (next.1 = some l)
    | .inr (.inl a) => decide (some next.2.1 = some a)
    | .inr (.inr ⟨k, a⟩) => decide (next.2.2 k = some a)

def fieldTable (M : Λ → Stmt Γ Λ σ) (o : Field Γ Λ σ cap)
    (r : Field Γ Λ σ (3 * maxReadDepth M + 1) → Bool) : Bool :=
  fieldTableAt M cap (fieldPosition o) (fieldKind o) r

theorem fieldTableAt_eq_class (M : Λ → Stmt Γ Λ σ) (cap pos : ℕ)
    (o : FieldKind Γ Λ σ) (r : Field Γ Λ σ (3 * maxReadDepth M + 1) → Bool)
    (hPos : pos = 0 ∨ pos < cap) :
    let c := windowClass (maxReadDepth M) cap pos
    fieldTableAt M cap pos o r = fieldTableAt M c.1 c.2 o r := by
  dsimp only [fieldTableAt]
  split
  next => rfl
  next v _ =>
    rw [windowStep_eq_class M cap pos _ v _ hPos]

omit [Fintype Λ] [DecidableEq K] in
theorem fieldPosition_valid (o : Field Γ Λ σ cap) : fieldPosition o = 0 ∨ fieldPosition o < cap := by
  rcases o with l | (v | ⟨k, i, a⟩)
  · exact .inl rfl
  · exact .inl rfl
  · exact .inr i.isLt

theorem fieldTable_correct (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (o : Field Γ Λ σ cap) :
    fieldTable M o (fun i => ((fieldRoute M o i).map (fieldBit R)).getD false) =
      fieldBit (stepRegisters M R) o := by
  let pos := fieldPosition o
  let loc := cvqcPrivate5_localRegister M R pos
  have he : (fun i => ((fieldRoute M o i).map (fieldBit R)).getD false) = fieldBit loc :=
    funext (cvqcPrivate5_fieldRoute_correct M R o)
  have hLabel : cvqcPrivate5_decode (fun l => fieldBit loc (.inl l)) = R.label := cvqcPrivate5_decode_option _
  have hState : cvqcPrivate5_decode (fun v => fieldBit loc (.inr (.inl v))) = some R.state := cvqcPrivate5_decode_option _
  have hStack : (fun k j => cvqcPrivate5_decode (fun a => fieldBit loc (.inr (.inr ⟨k, j, a⟩)))) =
      sampleWindow R.bank (maxReadDepth M) pos := by
    funext k j
    exact cvqcPrivate5_decode_option _
  rw [he, fieldTable, fieldTableAt, hLabel, hState]
  simp only [hStack]
  have hNext := windowStep_correct M R pos
  change (match fieldKind o with
    | .inl l => decide ((windowStep M cap pos R.label R.state (sampleWindow R.bank (maxReadDepth M) pos)).1 = some l)
    | .inr (.inl a) =>
      decide (some (windowStep M cap pos R.label R.state (sampleWindow R.bank (maxReadDepth M) pos)).2.1 = some a)
    | .inr (.inr ⟨k, a⟩) =>
      decide ((windowStep M cap pos R.label R.state (sampleWindow R.bank (maxReadDepth M) pos)).2.2 k = some a)) = _
  rw [hNext]
  rcases o with l | (v | ⟨k, j, a⟩)
  · rfl
  · rfl
  · change decide (readCell ((stepRegisters M R).bank k) j.val = some a) = _
    simp only [readCell, dif_pos j.isLt, fieldBit]

variable [Fintype K] [Fintype σ] [∀ k, Fintype (Γ k)]

/-- Number of Boolean wires representing the configuration. -/
def fieldCount (Γ : K → Type) (Λ σ : Type) [Fintype Λ] [Fintype σ] [∀ k, Fintype (Γ k)] (cap : ℕ) : ℕ :=
  Fintype.card (Field Γ Λ σ cap)

omit [DecidableEq K] in
theorem fieldCount_eq (cap : ℕ) :
    fieldCount Γ Λ σ cap = Fintype.card Λ + Fintype.card σ + cap * ∑ k, Fintype.card (Γ k) := by
  simp [fieldCount, Field, Fintype.card_sum, Fintype.card_sigma, Fintype.card_prod, Finset.mul_sum, Nat.add_assoc]

private def cvqcPrivate5_cellFieldEquiv (cap : ℕ) :
    (Σ k : K, Fin cap × Γ k) ≃ Fin cap × (Σ k : K, Γ k) where
  toFun x := (x.2.1, ⟨x.1, x.2.2⟩)
  invFun x := ⟨x.2.1, (x.1, x.2.2)⟩
  left_inv x := by rcases x with ⟨k,i,a⟩; rfl
  right_inv x := by rcases x with ⟨i,k,a⟩; rfl

private def cvqcPrivate5_indexedCell (cap : ℕ) :
    (Σ k : K, Fin cap × Γ k) ≃ Fin (cap * Fintype.card (Σ k : K, Γ k)) :=
  (cvqcPrivate5_cellFieldEquiv (Γ := Γ) cap).trans
    (((Equiv.refl (Fin cap)).prodCongr (Fintype.equivFin (Σ k : K, Γ k))).trans finProdFinEquiv)

/-- Wire numbers use fixed enumerations of the labels, local states and symbols.
Stack cells are ordered by increasing position within the configuration. -/
def fieldIndex (cap : ℕ) : Field Γ Λ σ cap ≃ Fin (fieldCount Γ Λ σ cap) :=
  ((Fintype.equivFin Λ).sumCongr
    (((Fintype.equivFin σ).sumCongr (cvqcPrivate5_indexedCell (Γ := Γ) cap)).trans finSumFinEquiv)).trans
      (finSumFinEquiv.trans (Fin.castOrderIso (by
        simp [fieldCount_eq (Γ := Γ) (Λ := Λ) (σ := σ), Fintype.card_sigma, Nat.add_assoc])).toEquiv)

omit [DecidableEq K] in
theorem fieldIndex_label (cap : ℕ) (l : Λ) :
    (fieldIndex (Γ := Γ) (Λ := Λ) (σ := σ) cap (.inl l)).val = (Fintype.equivFin Λ l).val := rfl

omit [DecidableEq K] in
theorem fieldIndex_state (cap : ℕ) (s : σ) :
    (fieldIndex (Γ := Γ) (Λ := Λ) (σ := σ) cap (.inr (.inl s))).val =
      Fintype.card Λ + (Fintype.equivFin σ s).val := rfl

omit [DecidableEq K] in
theorem fieldIndex_cell (cap : ℕ) (k : K) (i : Fin cap) (a : Γ k) :
    (fieldIndex (Γ := Γ) (Λ := Λ) (σ := σ) cap (.inr (.inr ⟨k, i, a⟩))).val =
      Fintype.card Λ + (Fintype.card σ +
        ((Fintype.equivFin (Σ k : K, Γ k) ⟨k, a⟩).val + Fintype.card (Σ k : K, Γ k) * i.val)) := rfl

/-- Numerical wiring for the local truth table. Its slot width is fixed by the
machine, while the routed register scales with the stack capacity. -/
def bitRoute (M : Λ → Stmt Γ Λ σ) (cap : ℕ)
    (o : Fin (fieldCount Γ Λ σ cap)) (i : Fin (fieldCount Γ Λ σ (3 * maxReadDepth M + 1))) :
    Option (Fin (fieldCount Γ Λ σ cap)) :=
  (fieldRoute M ((fieldIndex cap).symm o) ((fieldIndex (3 * maxReadDepth M + 1)).symm i)).map (fieldIndex cap)

/-- Numerical Boolean table for each output bit of a transition. -/
def bitTable (M : Λ → Stmt Γ Λ σ) (cap : ℕ) (o : Fin (fieldCount Γ Λ σ cap))
    (r : Fin (fieldCount Γ Λ σ (3 * maxReadDepth M + 1)) → Bool) : Bool :=
  fieldTable M ((fieldIndex cap).symm o) (r ∘ fieldIndex (3 * maxReadDepth M + 1))

/-- Packaged numerical truth tables available as fixed circuit templates. -/
def classBitTable (M : Λ → Stmt Γ Λ σ)
    (c : WindowClass (maxReadDepth M)) (o : FieldKind Γ Λ σ)
    (r : Fin (fieldCount Γ Λ σ (3 * maxReadDepth M + 1)) → Bool) : Bool :=
  fieldTableAt M c.1 c.2 o (r ∘ fieldIndex (3 * maxReadDepth M + 1))

theorem bitTable_eq_class (M : Λ → Stmt Γ Λ σ) (cap : ℕ) (o : Fin (fieldCount Γ Λ σ cap))
    (r : Fin (fieldCount Γ Λ σ (3 * maxReadDepth M + 1)) → Bool) :
    let f := (fieldIndex cap).symm o
    bitTable M cap o r =
      classBitTable M (windowClass (maxReadDepth M) cap (fieldPosition f)) (fieldKind f) r :=
  fieldTableAt_eq_class M cap _ _ _ (fieldPosition_valid ((fieldIndex cap).symm o))

/-- The numerical encoding of a configuration. -/
def pack (R : Registers Γ Λ σ cap) : Fin (fieldCount Γ Λ σ cap) → Bool :=
  fieldBit R ∘ (fieldIndex cap).symm

theorem bitTable_correct (M : Λ → Stmt Γ Λ σ) (R : Registers Γ Λ σ cap) (o : Fin (fieldCount Γ Λ σ cap)) :
    bitTable M cap o (fun i => ((bitRoute M cap o i).map (pack R)).getD false) =
      pack (stepRegisters M R) o := by
  unfold bitTable pack
  rw [show (fun i => ((bitRoute M cap o i).map (fieldBit R ∘ (fieldIndex cap).symm)).getD false) ∘
        fieldIndex (3 * maxReadDepth M + 1) =
      fun j => ((fieldRoute M ((fieldIndex cap).symm o) j).map (fieldBit R)).getD false from by
    funext j
    simp only [bitRoute, Function.comp_apply, Equiv.symm_apply_apply, Option.map_map,
      Function.comp_def]]
  exact fieldTable_correct M R _

end

end QSampVerif.BoundedStackExecution

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_RealCompilerPrecision


set_option autoImplicit false

namespace QSampVerif

/-- Ticket bits for a real compilation with total variation accuracy at most `2^(-lam)`. -/
def realCompilerTicketBits (lam g : ℕ) : ℕ :=
  2 * (lam + Nat.clog 2 (g + 1) + 5)

theorem realCompilerTicketBits_pos (lam g : ℕ) : 1 ≤ realCompilerTicketBits lam g := by
  unfold realCompilerTicketBits
  omega

/-- The initialized H/CCZ approximation error for one T gate is at most
`sqrt(240 / 2^bits)`. The sum of at most `g` such errors fits the target precision
with a number of ticket bits linear in `lam + log(g+1)`. -/
theorem realCompilerTicketBits_error (lam g : ℕ) :
    (g : ℝ) * Real.sqrt (240 / (2 : ℝ) ^ realCompilerTicketBits lam g) ≤ ((2 : ℝ) ^ lam)⁻¹ := by
  let k := Nat.clog 2 (g + 1)
  let w := lam + k + 5
  have hWidth : realCompilerTicketBits lam g = w + w := by
    simp only [realCompilerTicketBits, w, k, two_mul]
  have hg : (g : ℝ) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast (Nat.le_succ g).trans (Nat.le_pow_clog (by decide) (g + 1))
  have hPer : Real.sqrt (240 / (2 : ℝ) ^ realCompilerTicketBits lam g) ≤ 32 / (2 : ℝ) ^ w := by
    apply (Real.sqrt_le_left (by positivity)).mpr
    rw [hWidth, pow_add, div_pow]
    ring_nf
    exact mul_le_mul_of_nonneg_left (by norm_num) (by positivity)
  calc
    _ ≤ (g : ℝ) * (32 / (2 : ℝ) ^ w) := mul_le_mul_of_nonneg_left hPer (by positivity)
    _ ≤ (2 : ℝ) ^ k * (32 / (2 : ℝ) ^ w) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by
      dsimp [w]
      rw [pow_add, pow_add]
      norm_num
      field_simp

/-- Doubling the binary accuracy exponent fits the exponential budget used in Section 14. -/
theorem realCompilerTicketBits_protocol_error (μ g : ℕ) :
    (g : ℝ) * Real.sqrt (240 / (2 : ℝ) ^ realCompilerTicketBits (2 * μ) g) ≤ Real.exp (-(μ : ℝ)) := by
  refine (realCompilerTicketBits_error (2 * μ) g).trans ?_
  rw [pow_mul, Real.exp_neg, show Real.exp (μ : ℝ) = Real.exp 1 ^ μ by
    simpa only [mul_one] using Real.exp_nat_mul 1 μ]
  have hBase : Real.exp 1 ≤ (2 : ℝ) ^ 2 := Real.exp_one_lt_three.le.trans (by norm_num)
  have hPow : Real.exp 1 ^ μ ≤ ((2 : ℝ) ^ 2) ^ μ := pow_le_pow_left₀ (Real.exp_pos _).le hBase _
  exact inv_anti₀ (by positivity) hPow

end QSampVerif

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_StackMachineComposition


set_option autoImplicit false

namespace QSampVerif.StackMachineComposition

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

variable (A B : FinTM2)

private abbrev cvqcPrivate7_Stack := A.K ⊕ (B.K ⊕ Unit)
private abbrev cvqcPrivate7_Label := A.Λ ⊕ (B.Λ ⊕ Bool)
private abbrev cvqcPrivate7_State := (A.σ × B.σ) × Option Bool

private abbrev cvqcPrivate7_Alphabet : cvqcPrivate7_Stack A B → Type
  | .inl k => A.Γ k
  | .inr (.inl k) => B.Γ k
  | .inr (.inr _) => Bool

private abbrev cvqcPrivate7_Stacks := (k : cvqcPrivate7_Stack A B) → List (cvqcPrivate7_Alphabet A B k)
private abbrev cvqcPrivate7_Config := TM2.Cfg (cvqcPrivate7_Alphabet A B) (cvqcPrivate7_Label A B) (cvqcPrivate7_State A B)
private abbrev cvqcPrivate7_Cmd := TM2.Stmt (cvqcPrivate7_Alphabet A B) (cvqcPrivate7_Label A B) (cvqcPrivate7_State A B)

private def cvqcPrivate7_joined (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k)) (middle : List Bool) :
    cvqcPrivate7_Stacks A B
  | .inl k => S k
  | .inr (.inl k) => T k
  | .inr (.inr _) => middle

private theorem cvqcPrivate7_joined_update_left (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k))
    (middle : List Bool) (k : A.K) (v : List (A.Γ k)) :
    Function.update (cvqcPrivate7_joined A B S T middle) (.inl k) v =
      cvqcPrivate7_joined A B (Function.update S k v) T middle := by
  funext j
  cases j with
  | inr j => cases j <;> simp [cvqcPrivate7_joined]
  | inl j =>
    by_cases h : j = k
    · subst j
      simp [cvqcPrivate7_joined]
    · rw [Function.update_of_ne (by exact Sum.inl_injective.ne h)]
      simp [cvqcPrivate7_joined, Function.update_of_ne h]

private theorem cvqcPrivate7_joined_update_right (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k))
    (middle : List Bool) (k : B.K) (v : List (B.Γ k)) :
    Function.update (cvqcPrivate7_joined A B S T middle) (.inr (.inl k)) v =
      cvqcPrivate7_joined A B S (Function.update T k v) middle := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    cases j with
    | inr j => rfl
    | inl j =>
      by_cases h : j = k
      · subst j
        simp [cvqcPrivate7_joined]
      · rw [Function.update_of_ne (by exact Sum.inr_injective.ne (Sum.inl_injective.ne h))]
        simp [cvqcPrivate7_joined, Function.update_of_ne h]

private theorem cvqcPrivate7_joined_update_middle (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k))
    (middle v : List Bool) :
    Function.update (cvqcPrivate7_joined A B S T middle) (.inr (.inr ())) v = cvqcPrivate7_joined A B S T v := by
  funext j
  cases j with
  | inl j => rfl
  | inr j =>
    cases j with
    | inl j => rfl
    | inr j =>
      cases j
      simp [cvqcPrivate7_joined]

private def cvqcPrivate7_liftLeft : A.Stmt → cvqcPrivate7_Cmd A B
  | .push k f q => .push (.inl k) (fun s => f s.1.1) (cvqcPrivate7_liftLeft q)
  | .peek k f q => .peek (.inl k) (fun s b => ((f s.1.1 b, s.1.2), s.2)) (cvqcPrivate7_liftLeft q)
  | .pop k f q => .pop (.inl k) (fun s b => ((f s.1.1 b, s.1.2), s.2)) (cvqcPrivate7_liftLeft q)
  | .load f q => .load (fun s => ((f s.1.1, s.1.2), s.2)) (cvqcPrivate7_liftLeft q)
  | .branch f q r => .branch (fun s => f s.1.1) (cvqcPrivate7_liftLeft q) (cvqcPrivate7_liftLeft r)
  | .goto f => .goto (fun s => .inl (f s.1.1))
  | .halt => .goto (fun _ => .inr (.inr false))

private def cvqcPrivate7_liftRight : B.Stmt → cvqcPrivate7_Cmd A B
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.1.2) (cvqcPrivate7_liftRight q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s b => ((s.1.1, f s.1.2 b), s.2)) (cvqcPrivate7_liftRight q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s b => ((s.1.1, f s.1.2 b), s.2)) (cvqcPrivate7_liftRight q)
  | .load f q => .load (fun s => ((s.1.1, f s.1.2), s.2)) (cvqcPrivate7_liftRight q)
  | .branch f q r => .branch (fun s => f s.1.2) (cvqcPrivate7_liftRight q) (cvqcPrivate7_liftRight r)
  | .goto f => .goto (fun s => .inr (.inl (f s.1.2)))
  | .halt => .halt

private def cvqcPrivate7_leftConfig (c : A.Cfg) : cvqcPrivate7_Config A B :=
  ⟨some (c.l.elim (.inr (.inr false)) Sum.inl), ((c.var, B.initialState), none),
    cvqcPrivate7_joined A B c.stk (fun _ => []) []⟩

private def cvqcPrivate7_rightConfig (c : B.Cfg) : cvqcPrivate7_Config A B :=
  ⟨c.l.map (fun l => .inr (.inl l)), ((A.initialState, c.var), none),
    cvqcPrivate7_joined A B (fun _ => []) c.stk []⟩

private theorem cvqcPrivate7_stepAux_left (q : A.Stmt) (s : A.σ) (S : ∀ k, List (A.Γ k)) :
    stepAux (cvqcPrivate7_liftLeft A B q) ((s, B.initialState), none) (cvqcPrivate7_joined A B S (fun _ => []) []) =
      cvqcPrivate7_leftConfig A B (stepAux q s S) := by
  induction q generalizing s S with
  | push k f q ih =>
    rw [cvqcPrivate7_liftLeft, stepAux, cvqcPrivate7_joined_update_left]
    exact ih s (Function.update S k (f s :: S k))
  | peek k f q ih => exact ih (f s (S k).head?) S
  | pop k f q ih =>
    rw [cvqcPrivate7_liftLeft, stepAux, cvqcPrivate7_joined_update_left]
    exact ih (f s (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => exact ih (f s) S
  | branch f q r ihQ ihR =>
    cases h : f s <;> simp [cvqcPrivate7_liftLeft, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

private theorem cvqcPrivate7_stepAux_right (q : B.Stmt) (s : B.σ) (T : ∀ k, List (B.Γ k)) :
    stepAux (cvqcPrivate7_liftRight A B q) ((A.initialState, s), none) (cvqcPrivate7_joined A B (fun _ => []) T []) =
      cvqcPrivate7_rightConfig A B (stepAux q s T) := by
  induction q generalizing s T with
  | push k f q ih =>
    rw [cvqcPrivate7_liftRight, stepAux, cvqcPrivate7_joined_update_right]
    exact ih s (Function.update T k (f s :: T k))
  | peek k f q ih => exact ih (f s (T k).head?) T
  | pop k f q ih =>
    rw [cvqcPrivate7_liftRight, stepAux, cvqcPrivate7_joined_update_right]
    exact ih (f s (T k).head?) (Function.update T k (T k).tail)
  | load f q ih => exact ih (f s) T
  | branch f q r ihQ ihR =>
    cases h : f s <;> simp [cvqcPrivate7_liftRight, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

private theorem cvqcPrivate7_simulate_iter {X Y : Type} {f : X → Option X} {g : Y → Option Y}
    (lift : X → Y) (hLift : ∀ x x', f x = some x' → g (lift x) = some (lift x'))
    (steps : ℕ) (x x' : X) (hRun : (flip bind f)^[steps] (some x) = some x') :
    (flip bind g)^[steps] (some (lift x)) = some (lift x') := by
  induction steps generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id, Option.some.injEq] at hRun
    subst x'
    rfl
  | succ n ih =>
    rw [E261Clock.iter_some] at hRun ⊢
    cases hStep : f x with
    | none =>
      rw [hStep, E261Clock.iter_none] at hRun
      cases hRun
    | some y =>
      rw [hLift x y hStep]
      exact ih y (hStep ▸ hRun)

private def cvqcPrivate7_simulate {X Y : Type} {f : X → Option X} {g : Y → Option Y}
    (lift : X → Y) (hLift : ∀ x x', f x = some x' → g (lift x) = some (lift x'))
    {x x' : X} {cap : ℕ} (hRun : EvalsToInTime f x (some x') cap) :
    EvalsToInTime g (lift x) (some (lift x')) cap where
  steps := hRun.steps
  evals_in_steps := cvqcPrivate7_simulate_iter lift hLift _ _ _ hRun.evals_in_steps
  steps_le_m := hRun.steps_le_m

private def cvqcPrivate7_singleStep {X : Type} {f : X → Option X} {a b : X} (h : f a = some b) :
    EvalsToInTime f a (some b) 1 where
  steps := 1
  evals_in_steps := h
  steps_le_m := le_rfl

private def cvqcPrivate7_appendRun {X : Type} {f : X → Option X} {a b c : X} {u v : ℕ}
    (r₁ : EvalsToInTime f a (some b) u) (r₂ : EvalsToInTime f b (some c) v) :
    EvalsToInTime f a (some c) (u + v) := by
  rw [Nat.add_comm]
  exact EvalsToInTime.trans _ _ _ _ _ _ r₁ r₂

section Move

variable {K Λ σ : Type} [DecidableEq K] {Γ : K → Type}

private abbrev cvqcPrivate7_MoveStmt := TM2.Stmt Γ Λ (σ × Option Bool)

private def cvqcPrivate7_moveCmd (src dst : K) (toBit : Γ src → Bool) (fromBit : Bool → Γ dst)
    (again done : Λ) : cvqcPrivate7_MoveStmt (Γ := Γ) (σ := σ) (Λ := Λ) :=
  .pop src (fun s b => (s.1, b.map toBit))
    (.branch (fun s => s.2.isSome)
      (.push dst (fun s => fromBit (s.2.getD false))
        (.load (fun s => (s.1, none)) (.goto fun _ => again)))
      (.goto fun _ => done))

private def cvqcPrivate7_moveCfg (label : Λ) (v : σ) (data : ∀ k, List (Γ k)) :
    TM2.Cfg Γ Λ (σ × Option Bool) := ⟨some label, (v, none), data⟩

private theorem cvqcPrivate7_move_step (program : Λ → cvqcPrivate7_MoveStmt (Γ := Γ) (σ := σ) (Λ := Λ))
    (src dst : K) (toBit : Γ src → Bool) (fromBit : Bool → Γ dst) (again done : Λ)
    (hProg : program again = cvqcPrivate7_moveCmd src dst toBit fromBit again done) (hNe : dst ≠ src)
    (v : σ) (S : ∀ k, List (Γ k)) :
    TM2.step program (cvqcPrivate7_moveCfg again v S) =
      some (match S src with
        | [] => cvqcPrivate7_moveCfg done v S
        | x :: xs => cvqcPrivate7_moveCfg again v (Function.update (Function.update S src xs) dst
            (fromBit (toBit x) :: S dst))) := by
  change some (stepAux (program again) (v, none) S) = _
  rw [hProg]
  cases h : S src with
  | nil =>
    have hUpdate : Function.update S src [] = S := by rw [← h, Function.update_eq_self]
    simp [cvqcPrivate7_moveCmd, h, hUpdate, cvqcPrivate7_moveCfg]
  | cons x xs => simp [cvqcPrivate7_moveCmd, h, Function.update_of_ne hNe, cvqcPrivate7_moveCfg]

private def cvqcPrivate7_moveRunAux (program : Λ → cvqcPrivate7_MoveStmt (Γ := Γ) (σ := σ) (Λ := Λ))
    (src dst : K) (toBit : Γ src → Bool) (fromBit : Bool → Γ dst) (again done : Λ)
    (hProg : program again = cvqcPrivate7_moveCmd src dst toBit fromBit again done) (hNe : dst ≠ src)
    (v : σ) (xs : List (Γ src)) (S : ∀ k, List (Γ k)) (hS : S src = xs) :
    EvalsToInTime (TM2.step program) (cvqcPrivate7_moveCfg again v S)
      (some (cvqcPrivate7_moveCfg done v (Function.update (Function.update S src []) dst
        ((xs.map (fromBit ∘ toBit)).reverse ++ S dst)))) (xs.length + 1) := by
  induction xs generalizing S with
  | nil =>
    apply cvqcPrivate7_singleStep
    rw [cvqcPrivate7_move_step program src dst toBit fromBit again done hProg hNe, hS]
    have hUpdate : Function.update S src [] = S := by rw [← hS, Function.update_eq_self]
    simp [hUpdate, Function.update_eq_self]
  | cons x xs ih =>
    let bit := fromBit (toBit x)
    let S' := Function.update (Function.update S src xs) dst (bit :: S dst)
    have hSrc : S' src = xs := by
      simp [S', Function.update_of_ne hNe.symm]
    have hDst : S' dst = bit :: S dst := by simp [S']
    have hStep : TM2.step program (cvqcPrivate7_moveCfg again v S) = some (cvqcPrivate7_moveCfg again v S') := by
      rw [cvqcPrivate7_move_step program src dst toBit fromBit again done hProg hNe, hS]
    have hTail := ih S' hSrc
    have hClear : Function.update S' src [] =
        Function.update (Function.update S src []) dst (bit :: S dst) := by
      dsimp only [S']
      rw [Function.update_comm hNe, Function.update_idem]
    rw [hClear, hDst, Function.update_idem] at hTail
    have hRun := cvqcPrivate7_appendRun (cvqcPrivate7_singleStep hStep) hTail
    simpa only [List.map_cons, List.reverse_cons, List.append_assoc, List.singleton_append,
      Function.comp_apply, bit, List.length_cons, Nat.add_comm 1] using hRun

private def cvqcPrivate7_moveRun (program : Λ → cvqcPrivate7_MoveStmt (Γ := Γ) (σ := σ) (Λ := Λ))
    (src dst : K) (toBit : Γ src → Bool) (fromBit : Bool → Γ dst) (again done : Λ)
    (hProg : program again = cvqcPrivate7_moveCmd src dst toBit fromBit again done) (hNe : dst ≠ src)
    (v : σ) (S : ∀ k, List (Γ k)) :
    EvalsToInTime (TM2.step program) (cvqcPrivate7_moveCfg again v S)
      (some (cvqcPrivate7_moveCfg done v (Function.update (Function.update S src []) dst
        (((S src).map (fromBit ∘ toBit)).reverse ++ S dst)))) ((S src).length + 1) :=
  cvqcPrivate7_moveRunAux program src dst toBit fromBit again done hProg hNe v (S src) S rfl

end Move

variable (out : A.Γ A.k₁ ≃ Bool) (inp : B.Γ B.k₀ ≃ Bool)

private def cvqcPrivate7_program : cvqcPrivate7_Label A B → cvqcPrivate7_Cmd A B
  | .inl l => cvqcPrivate7_liftLeft A B (A.m l)
  | .inr (.inl l) => cvqcPrivate7_liftRight A B (B.m l)
  | .inr (.inr false) => cvqcPrivate7_moveCmd (.inl A.k₁) (.inr (.inr ())) out id
      (.inr (.inr false)) (.inr (.inr true))
  | .inr (.inr true) => cvqcPrivate7_moveCmd (.inr (.inr ())) (.inr (.inl B.k₀)) id inp.symm
      (.inr (.inr true)) (.inr (.inl B.main))

private theorem cvqcPrivate7_step_left (c c' : A.Cfg) (hc : A.step c = some c') :
    TM2.step (cvqcPrivate7_program A B out inp) (cvqcPrivate7_leftConfig A B c) = some (cvqcPrivate7_leftConfig A B c') := by
  rcases c with ⟨(_ | l), s, S⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (A.m l) s S) = _ at hc
    obtain rfl := Option.some.inj hc
    change some (stepAux (cvqcPrivate7_liftLeft A B (A.m l)) ((s, B.initialState), none)
      (cvqcPrivate7_joined A B S (fun _ => []) [])) = _
    exact congrArg some (cvqcPrivate7_stepAux_left A B (A.m l) s S)

private theorem cvqcPrivate7_step_right (c c' : B.Cfg) (hc : B.step c = some c') :
    TM2.step (cvqcPrivate7_program A B out inp) (cvqcPrivate7_rightConfig A B c) = some (cvqcPrivate7_rightConfig A B c') := by
  rcases c with ⟨(_ | l), s, S⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (B.m l) s S) = _ at hc
    obtain rfl := Option.some.inj hc
    change some (stepAux (cvqcPrivate7_liftRight A B (B.m l)) ((A.initialState, s), none)
      (cvqcPrivate7_joined A B (fun _ => []) S [])) = _
    exact congrArg some (cvqcPrivate7_stepAux_right A B (B.m l) s S)

private theorem cvqcPrivate7_init_stacks (m : FinTM2) (word : List (m.Γ m.k₀)) :
    (initList m word).stk = Function.update (fun _ => []) m.k₀ word := by
  funext k
  by_cases h : k = m.k₀
  · subst k
    simp [initList]
  · simp [initList, h]

private theorem cvqcPrivate7_halt_stacks (m : FinTM2) (word : List (m.Γ m.k₁)) :
    (haltList m word).stk = Function.update (fun _ => []) m.k₁ word := by
  funext k
  by_cases h : k = m.k₁
  · subst k
    simp [haltList]
  · simp [haltList, h]

private def cvqcPrivate7_between (bits : Str) :
    EvalsToInTime (TM2.step (cvqcPrivate7_program A B out inp))
      (cvqcPrivate7_leftConfig A B (haltList A (bits.map out.symm)))
      (some (cvqcPrivate7_rightConfig A B (initList B (bits.map inp.symm)))) (2 * (bits.length + 1)) := by
  let L : ∀ k, List (A.Γ k) := fun _ => []
  let R : ∀ k, List (B.Γ k) := fun _ => []
  let L' := Function.update L A.k₁ (bits.map out.symm)
  let S := cvqcPrivate7_joined A B L' R []
  let T := cvqcPrivate7_joined A B L R bits.reverse
  let v := (A.initialState, B.initialState)
  let tmp : cvqcPrivate7_Stack A B := .inr (.inr ())
  let src : cvqcPrivate7_Stack A B := .inl A.k₁
  let dst : cvqcPrivate7_Stack A B := .inr (.inl B.k₀)
  let start : cvqcPrivate7_Label A B := .inr (.inr false)
  let next : cvqcPrivate7_Label A B := .inr (.inr true)
  let done : cvqcPrivate7_Label A B := .inr (.inl B.main)
  have hF := cvqcPrivate7_moveRun (cvqcPrivate7_program A B out inp) src tmp out id start next rfl
    (by simp [tmp, src]) v S
  have hSrc : S src = bits.map out.symm := by
    change L' A.k₁ = _
    rw [show L' = Function.update L A.k₁ (bits.map out.symm) from rfl, Function.update_self]
  have hTmp : S tmp = [] := rfl
  rw [hSrc, hTmp, List.append_nil, List.length_map] at hF
  have hRecode : (List.map (id ∘ ⇑out) (List.map (⇑out.symm) bits)) = bits := by
    simp [List.map_map, Function.comp_def]
  rw [hRecode] at hF
  have hStore : Function.update (Function.update S src []) tmp bits.reverse = T := by
    dsimp only [S, src, tmp, T, L']
    rw [cvqcPrivate7_joined_update_left, cvqcPrivate7_joined_update_middle, Function.update_idem]
    have hClear : Function.update L A.k₁ [] = L := Function.update_eq_self A.k₁ L
    rw [hClear]
  rw [hStore] at hF
  have hS := cvqcPrivate7_moveRun (cvqcPrivate7_program A B out inp) tmp dst id inp.symm next done rfl
    (by simp [tmp, dst]) v T
  have hTmp' : T tmp = bits.reverse := rfl
  have hDst : T dst = [] := rfl
  rw [hTmp', hDst, List.append_nil, List.length_reverse, List.map_reverse, List.reverse_reverse] at hS
  have hMap : ⇑inp.symm ∘ id = ⇑inp.symm := rfl
  rw [hMap] at hS
  have hTransfer : Function.update (Function.update T tmp []) dst (bits.map inp.symm) =
      cvqcPrivate7_joined A B L (Function.update R B.k₀ (bits.map inp.symm)) [] := by
    simp only [T, tmp, dst, cvqcPrivate7_joined_update_middle, cvqcPrivate7_joined_update_right]
  rw [hTransfer] at hS
  have hStart : cvqcPrivate7_leftConfig A B (haltList A (bits.map out.symm)) = cvqcPrivate7_moveCfg start v S := by
    unfold cvqcPrivate7_leftConfig
    rw [cvqcPrivate7_halt_stacks]
    rfl
  have hEnd : cvqcPrivate7_rightConfig A B (initList B (bits.map inp.symm)) =
      cvqcPrivate7_moveCfg done v (cvqcPrivate7_joined A B L (Function.update R B.k₀ (bits.map inp.symm)) []) := by
    unfold cvqcPrivate7_rightConfig
    rw [cvqcPrivate7_init_stacks]
    rfl
  rw [hStart, hEnd, two_mul]
  exact cvqcPrivate7_appendRun hF hS

private def cvqcPrivate7_composedMachine : FinTM2 where
  K := cvqcPrivate7_Stack A B
  k₀ := .inl A.k₀
  k₁ := .inr (.inl B.k₁)
  Γ := cvqcPrivate7_Alphabet A B
  Λ := cvqcPrivate7_Label A B
  main := .inl A.main
  σ := cvqcPrivate7_State A B
  initialState := ((A.initialState, B.initialState), none)
  m := cvqcPrivate7_program A B out inp

private theorem cvqcPrivate7_joined_empty :
    cvqcPrivate7_joined A B (fun _ => []) (fun _ => []) [] = (fun _ => []) := by
  funext k
  rcases k with k | k | k <;> rfl

private theorem cvqcPrivate7_init_composed (bits : List (A.Γ A.k₀)) :
    initList (cvqcPrivate7_composedMachine A B out inp) bits = cvqcPrivate7_leftConfig A B (initList A bits) := by
  change (⟨some (.inl A.main), ((A.initialState, B.initialState), none),
      (initList (cvqcPrivate7_composedMachine A B out inp) bits).stk⟩ : cvqcPrivate7_Config A B) =
    ⟨some (.inl A.main), ((A.initialState, B.initialState), none),
      cvqcPrivate7_joined A B (initList A bits).stk (fun _ => []) []⟩
  congr 1
  calc
    _ = Function.update (fun k : cvqcPrivate7_Stack A B => ([] : List (cvqcPrivate7_Alphabet A B k))) (.inl A.k₀) bits :=
      cvqcPrivate7_init_stacks (cvqcPrivate7_composedMachine A B out inp) bits
    _ = cvqcPrivate7_joined A B (initList A bits).stk (fun _ => []) [] := by
      rw [cvqcPrivate7_init_stacks, ← cvqcPrivate7_joined_update_left, cvqcPrivate7_joined_empty]

private theorem cvqcPrivate7_halt_composed (bits : List (B.Γ B.k₁)) :
    haltList (cvqcPrivate7_composedMachine A B out inp) bits = cvqcPrivate7_rightConfig A B (haltList B bits) := by
  change (⟨none, ((A.initialState, B.initialState), none),
      (haltList (cvqcPrivate7_composedMachine A B out inp) bits).stk⟩ : cvqcPrivate7_Config A B) =
    ⟨none, ((A.initialState, B.initialState), none),
      cvqcPrivate7_joined A B (fun _ => []) (haltList B bits).stk []⟩
  congr 1
  calc
    _ = Function.update (fun k : cvqcPrivate7_Stack A B => ([] : List (cvqcPrivate7_Alphabet A B k))) (.inr (.inl B.k₁)) bits :=
      cvqcPrivate7_halt_stacks (cvqcPrivate7_composedMachine A B out inp) bits
    _ = cvqcPrivate7_joined A B (fun _ => []) (haltList B bits).stk [] := by
      rw [cvqcPrivate7_halt_stacks, ← cvqcPrivate7_joined_update_right, cvqcPrivate7_joined_empty]

private theorem cvqcPrivate7_total_updated_empty (m : FinTM2) (k : m.K) (bits : List (m.Γ k)) :
    E261Clock.tot (Function.update (fun j => ([] : List (m.Γ j))) k bits) = bits.length := by
  have h := E261Clock.tot_update (fun j => ([] : List (m.Γ j))) k bits
  have hEmpty : E261Clock.tot (fun j => ([] : List (m.Γ j))) = 0 := by simp [E261Clock.tot]
  simpa only [hEmpty, List.length_nil, Nat.add_zero, Nat.zero_add] using h

private theorem cvqcPrivate7_output_length_bound (m : FinTM2) (initial : List (m.Γ m.k₀))
    (final : List (m.Γ m.k₁)) (t : ℕ)
    (run : EvalsToInTime m.step (initList m initial) (some (haltList m final)) t) :
    final.length ≤ initial.length + E261Clock.pushMax m.m * t := by
  have h := E261Clock.tot_iter m.m run.steps _ _ run.evals_in_steps
  rw [cvqcPrivate7_init_stacks, cvqcPrivate7_halt_stacks, cvqcPrivate7_total_updated_empty, cvqcPrivate7_total_updated_empty] at h
  rw [Nat.mul_comm]
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ run.steps_le_m) _)

private theorem cvqcPrivate7_eval_monotone (p : Polynomial ℕ) : Monotone p.eval := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    intro a b h
    simpa only [Polynomial.eval_add] using Nat.add_le_add (hp h) (hq h)
  | monomial k c =>
    intro a b h
    simpa only [Polynomial.eval_monomial] using Nat.mul_le_mul_left c (Nat.pow_le_pow_left h k)

/-- A concrete witness for sequential composition of two binary string machines.
The intermediate string uses the first machine's output alphabet equivalence and
the second machine's input alphabet equivalence. -/
noncomputable def computation {f g : Str → Str}
    (hF : TM2ComputableInPolyTime (id : Str → Str) id f)
    (hG : TM2ComputableInPolyTime (id : Str → Str) id g) :
    TM2ComputableInPolyTime (id : Str → Str) id (g ∘ f) := by
  let M := hF.tm
  let N := hG.tm
  let out := hF.outputAlphabet
  let inp := hG.inputAlphabet
  let middleLength := Polynomial.X + Polynomial.C (E261Clock.pushMax M.m) * hF.time
  refine {
    tm := cvqcPrivate7_composedMachine M N out inp
    inputAlphabet := hF.inputAlphabet
    outputAlphabet := hG.outputAlphabet
    time := hF.time + 2 * (middleLength + 1) + hG.time.comp middleLength
    outputsFun := ?_
  }
  intro w
  let inner := f w
  let y := (g ∘ f) w
  let I := w.map hF.inputAlphabet.symm
  let O := y.map hG.outputAlphabet.symm
  have h₁ : EvalsToInTime M.step (initList M I) (some (haltList M (inner.map out.symm)))
      (hF.time.eval w.length) := hF.outputsFun w
  have h₂ : EvalsToInTime N.step (initList N (inner.map inp.symm)) (some (haltList N O))
      (hG.time.eval inner.length) := hG.outputsFun inner
  have hFirst := cvqcPrivate7_simulate (cvqcPrivate7_leftConfig M N) (cvqcPrivate7_step_left M N out inp) h₁
  have hTransfer := cvqcPrivate7_between M N out inp inner
  have hLast := cvqcPrivate7_simulate (cvqcPrivate7_rightConfig M N) (cvqcPrivate7_step_right M N out inp) h₂
  have hOut := cvqcPrivate7_appendRun (cvqcPrivate7_appendRun hFirst hTransfer) hLast
  have hLength : inner.length ≤ middleLength.eval w.length := by
    have hBound := cvqcPrivate7_output_length_bound M I (inner.map out.symm) _ h₁
    simpa [I, middleLength] using hBound
  have hLastTime := cvqcPrivate7_eval_monotone hG.time hLength
  change hG.time.eval inner.length ≤ hG.time.eval (middleLength.eval w.length) at hLastTime
  change EvalsToInTime (TM2.step (cvqcPrivate7_program M N out inp)) (initList (cvqcPrivate7_composedMachine M N out inp) I)
    (some (haltList (cvqcPrivate7_composedMachine M N out inp) O)) _
  rw [cvqcPrivate7_init_composed, cvqcPrivate7_halt_composed]
  refine ⟨hOut.toEvalsTo, hOut.steps_le_m.trans ?_⟩
  simp only [id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat,
    Polynomial.eval_one, Polynomial.eval_comp]
  omega

namespace Parallel

private inductive cvqcPrivate7_Stage where
  | reverseInput | splitInput | frameLeft | frameRight | output
  deriving DecidableEq

private instance cvqcPrivate7_instFintypeStage : Fintype cvqcPrivate7_Stage where
  elems := {.reverseInput, .splitInput, .frameLeft, .frameRight, .output}
  complete k := by cases k <;> decide

private abbrev cvqcPrivate7_PLabel := A.Λ ⊕ (B.Λ ⊕ cvqcPrivate7_Stage)
private abbrev cvqcPrivate7_PConfig := TM2.Cfg (cvqcPrivate7_Alphabet A B) (cvqcPrivate7_PLabel A B) (cvqcPrivate7_State A B)
private abbrev cvqcPrivate7_PCmd := TM2.Stmt (cvqcPrivate7_Alphabet A B) (cvqcPrivate7_PLabel A B) (cvqcPrivate7_State A B)

private abbrev cvqcPrivate7_temp : cvqcPrivate7_Stack A B := .inr (.inr ())
private def cvqcPrivate7_stage (s : cvqcPrivate7_Stage) : cvqcPrivate7_PLabel A B := .inr (.inr s)
private def cvqcPrivate7_first (s : A.Λ) : cvqcPrivate7_PLabel A B := .inl s
private def cvqcPrivate7_second (s : B.Λ) : cvqcPrivate7_PLabel A B := .inr (.inl s)

private def cvqcPrivate7_liftF : A.Stmt → cvqcPrivate7_PCmd A B
  | .push k f q => .push (.inl k) (fun s => f s.1.1) (cvqcPrivate7_liftF q)
  | .peek k f q => .peek (.inl k) (fun s b => ((f s.1.1 b, s.1.2), s.2)) (cvqcPrivate7_liftF q)
  | .pop k f q => .pop (.inl k) (fun s b => ((f s.1.1 b, s.1.2), s.2)) (cvqcPrivate7_liftF q)
  | .load f q => .load (fun s => ((f s.1.1, s.1.2), s.2)) (cvqcPrivate7_liftF q)
  | .branch f q r => .branch (fun s => f s.1.1) (cvqcPrivate7_liftF q) (cvqcPrivate7_liftF r)
  | .goto f => .goto (fun s => cvqcPrivate7_first A B (f s.1.1))
  | .halt => .goto (fun _ => cvqcPrivate7_second A B B.main)

private def cvqcPrivate7_liftG : B.Stmt → cvqcPrivate7_PCmd A B
  | .push k f q => .push (.inr (.inl k)) (fun s => f s.1.2) (cvqcPrivate7_liftG q)
  | .peek k f q => .peek (.inr (.inl k)) (fun s b => ((s.1.1, f s.1.2 b), s.2)) (cvqcPrivate7_liftG q)
  | .pop k f q => .pop (.inr (.inl k)) (fun s b => ((s.1.1, f s.1.2 b), s.2)) (cvqcPrivate7_liftG q)
  | .load f q => .load (fun s => ((s.1.1, f s.1.2), s.2)) (cvqcPrivate7_liftG q)
  | .branch f q r => .branch (fun s => f s.1.2) (cvqcPrivate7_liftG q) (cvqcPrivate7_liftG r)
  | .goto f => .goto (fun s => cvqcPrivate7_second A B (f s.1.2))
  | .halt => .goto (fun _ => cvqcPrivate7_stage A B .frameLeft)

private def cvqcPrivate7_fConfig (T : ∀ k, List (B.Γ k)) (c : A.Cfg) : cvqcPrivate7_PConfig A B :=
  ⟨some (c.l.elim (cvqcPrivate7_second A B B.main) (cvqcPrivate7_first A B)), ((c.var, B.initialState), none),
    cvqcPrivate7_joined A B c.stk T []⟩

private def cvqcPrivate7_gConfig (S : ∀ k, List (A.Γ k)) (c : B.Cfg) : cvqcPrivate7_PConfig A B :=
  ⟨some (c.l.elim (cvqcPrivate7_stage A B .frameLeft) (cvqcPrivate7_second A B)), ((A.initialState, c.var), none),
    cvqcPrivate7_joined A B S c.stk []⟩

private theorem cvqcPrivate7_stepAux_f (q : A.Stmt) (s : A.σ) (S : ∀ k, List (A.Γ k))
    (T : ∀ k, List (B.Γ k)) :
    stepAux (cvqcPrivate7_liftF A B q) ((s, B.initialState), none) (cvqcPrivate7_joined A B S T []) =
      cvqcPrivate7_fConfig A B T (stepAux q s S) := by
  induction q generalizing s S with
  | push k f q ih =>
    rw [cvqcPrivate7_liftF, stepAux, cvqcPrivate7_joined_update_left]
    exact ih s (Function.update S k (f s :: S k))
  | peek k f q ih => exact ih (f s (S k).head?) S
  | pop k f q ih =>
    rw [cvqcPrivate7_liftF, stepAux, cvqcPrivate7_joined_update_left]
    exact ih (f s (S k).head?) (Function.update S k (S k).tail)
  | load f q ih => exact ih (f s) S
  | branch f q r ihQ ihR => cases h : f s <;> simp [cvqcPrivate7_liftF, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

private theorem cvqcPrivate7_stepAux_g (q : B.Stmt) (s : B.σ) (S : ∀ k, List (A.Γ k))
    (T : ∀ k, List (B.Γ k)) :
    stepAux (cvqcPrivate7_liftG A B q) ((A.initialState, s), none) (cvqcPrivate7_joined A B S T []) =
      cvqcPrivate7_gConfig A B S (stepAux q s T) := by
  induction q generalizing s T with
  | push k f q ih =>
    rw [cvqcPrivate7_liftG, stepAux, cvqcPrivate7_joined_update_right]
    exact ih s (Function.update T k (f s :: T k))
  | peek k f q ih => exact ih (f s (T k).head?) T
  | pop k f q ih =>
    rw [cvqcPrivate7_liftG, stepAux, cvqcPrivate7_joined_update_right]
    exact ih (f s (T k).head?) (Function.update T k (T k).tail)
  | load f q ih => exact ih (f s) T
  | branch f q r ihQ ihR => cases h : f s <;> simp [cvqcPrivate7_liftG, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

variable (aIn : A.Γ A.k₀ ≃ Bool) (bIn : B.Γ B.k₀ ≃ Bool)
variable (aOut : A.Γ A.k₁ ≃ Bool) (bOut : B.Γ B.k₁ ≃ Bool)

private def cvqcPrivate7_splitCmd : cvqcPrivate7_PCmd A B :=
  .pop (cvqcPrivate7_temp A B) (fun s b => (s.1, b))
    (.branch (fun s => s.2.isSome)
      (.push (.inl A.k₀) (fun s => aIn.symm (s.2.getD false))
        (.push (.inr (.inl B.k₀)) (fun s => bIn.symm (s.2.getD false))
          (.load (fun s => (s.1, none)) (.goto fun _ => cvqcPrivate7_stage A B .splitInput))))
      (.goto fun _ => cvqcPrivate7_first A B A.main))

private def cvqcPrivate7_frameCmd (src : cvqcPrivate7_Stack A B) (readBit : cvqcPrivate7_Alphabet A B src → Bool)
    (again done : cvqcPrivate7_Stage) : cvqcPrivate7_PCmd A B :=
  .pop src (fun s b => (s.1, b.map readBit))
    (.branch (fun s => s.2.isSome)
      (.push (cvqcPrivate7_temp A B) (fun _ => true)
        (.push (cvqcPrivate7_temp A B) (fun s => s.2.getD false)
          (.load (fun s => (s.1, none)) (.goto fun _ => cvqcPrivate7_stage A B again))))
      (.push (cvqcPrivate7_temp A B) (fun _ => false) (.goto fun _ => cvqcPrivate7_stage A B done)))

private def cvqcPrivate7_program : cvqcPrivate7_PLabel A B → cvqcPrivate7_PCmd A B
  | .inl l => cvqcPrivate7_liftF A B (A.m l)
  | .inr (.inl l) => cvqcPrivate7_liftG A B (B.m l)
  | .inr (.inr .reverseInput) => cvqcPrivate7_moveCmd (.inl A.k₀) (cvqcPrivate7_temp A B) aIn id
      (cvqcPrivate7_stage A B .reverseInput) (cvqcPrivate7_stage A B .splitInput)
  | .inr (.inr .splitInput) => cvqcPrivate7_splitCmd A B aIn bIn
  | .inr (.inr .frameLeft) => cvqcPrivate7_frameCmd A B (.inl A.k₁) aOut .frameLeft .frameRight
  | .inr (.inr .frameRight) => cvqcPrivate7_frameCmd A B (.inr (.inl B.k₁)) bOut .frameRight .output
  | .inr (.inr .output) => .pop (cvqcPrivate7_temp A B) (fun s b => (s.1, b))
      (.branch (fun s => s.2.isSome)
        (.push (.inr (.inl B.k₁)) (fun s => bOut.symm (s.2.getD false))
          (.load (fun s => (s.1, none)) (.goto fun _ => cvqcPrivate7_stage A B .output))) .halt)

private abbrev cvqcPrivate7_PRun (a b : cvqcPrivate7_PConfig A B) (n : ℕ) :=
  EvalsToInTime (TM2.step (cvqcPrivate7_program A B aIn bIn aOut bOut)) a (some b) n

private def cvqcPrivate7_reset := (A.initialState, B.initialState)

private theorem cvqcPrivate7_step_f (T : ∀ k, List (B.Γ k)) (c c' : A.Cfg) (hc : A.step c = some c') :
    TM2.step (cvqcPrivate7_program A B aIn bIn aOut bOut) (cvqcPrivate7_fConfig A B T c) = some (cvqcPrivate7_fConfig A B T c') := by
  rcases c with ⟨(_ | l), s, S⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (A.m l) s S) = _ at hc
    obtain rfl := Option.some.inj hc
    exact congrArg some (cvqcPrivate7_stepAux_f A B (A.m l) s S T)

private theorem cvqcPrivate7_step_g (S : ∀ k, List (A.Γ k)) (c c' : B.Cfg) (hc : B.step c = some c') :
    TM2.step (cvqcPrivate7_program A B aIn bIn aOut bOut) (cvqcPrivate7_gConfig A B S c) = some (cvqcPrivate7_gConfig A B S c') := by
  rcases c with ⟨(_ | l), s, T⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (B.m l) s T) = _ at hc
    obtain rfl := Option.some.inj hc
    exact congrArg some (cvqcPrivate7_stepAux_g A B (B.m l) s S T)

private def cvqcPrivate7_splitRun (xs : Str) (S : ∀ k, List (A.Γ k)) (T : ∀ k, List (B.Γ k)) :
    cvqcPrivate7_PRun A B aIn bIn aOut bOut
      (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B .splitInput) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B S T xs))
      (cvqcPrivate7_moveCfg (cvqcPrivate7_first A B A.main) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B
        (Function.update S A.k₀ ((xs.map aIn.symm).reverse ++ S A.k₀))
        (Function.update T B.k₀ ((xs.map bIn.symm).reverse ++ T B.k₀)) [])) (xs.length + 1) := by
  induction xs generalizing S T with
  | nil =>
    apply cvqcPrivate7_singleStep
    change some (stepAux (cvqcPrivate7_splitCmd A B aIn bIn) _ _) = _
    simp [cvqcPrivate7_splitCmd, cvqcPrivate7_temp, cvqcPrivate7_joined_update_middle, cvqcPrivate7_joined, Function.update_eq_self, cvqcPrivate7_moveCfg]
  | cons bit xs ih =>
    let S' := Function.update S A.k₀ (aIn.symm bit :: S A.k₀)
    let T' := Function.update T B.k₀ (bIn.symm bit :: T B.k₀)
    have h : cvqcPrivate7_PRun A B aIn bIn aOut bOut
        (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B .splitInput) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B S T (bit :: xs)))
        (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B .splitInput) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B S' T' xs)) 1 := by
      apply cvqcPrivate7_singleStep
      change some (stepAux (cvqcPrivate7_splitCmd A B aIn bIn) _ _) = _
      simp [cvqcPrivate7_splitCmd, cvqcPrivate7_temp, cvqcPrivate7_joined_update_middle, cvqcPrivate7_joined_update_left, cvqcPrivate7_joined_update_right,
        cvqcPrivate7_joined, S', T', cvqcPrivate7_moveCfg]
    have hTail := ih S' T'
    have hRun := cvqcPrivate7_appendRun h hTail
    simpa [S', T', List.reverse_cons, List.append_assoc, Nat.add_comm 1] using hRun

private def cvqcPrivate7_frameRun (src : cvqcPrivate7_Stack A B) (readBit : cvqcPrivate7_Alphabet A B src → Bool) (again done : cvqcPrivate7_Stage)
    (hProg : cvqcPrivate7_program A B aIn bIn aOut bOut (cvqcPrivate7_stage A B again) = cvqcPrivate7_frameCmd A B src readBit again done)
    (hNe : cvqcPrivate7_temp A B ≠ src) (xs : List (cvqcPrivate7_Alphabet A B src)) (S : cvqcPrivate7_Stacks A B) (hS : S src = xs) :
    cvqcPrivate7_PRun A B aIn bIn aOut bOut (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B again) (cvqcPrivate7_reset A B) S)
      (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B done) (cvqcPrivate7_reset A B) (Function.update (Function.update S src []) (cvqcPrivate7_temp A B)
        ((selfDelim (xs.map readBit)).reverse ++ S (cvqcPrivate7_temp A B)))) (xs.length + 1) := by
  induction xs generalizing S with
  | nil =>
    apply cvqcPrivate7_singleStep
    change some (stepAux (cvqcPrivate7_program A B aIn bIn aOut bOut (cvqcPrivate7_stage A B again)) _ _) = _
    rw [hProg]
    simp [cvqcPrivate7_frameCmd, stepAux, hS, selfDelim, cvqcPrivate7_moveCfg, Function.update_of_ne hNe]
  | cons x xs ih =>
    let tmp := cvqcPrivate7_temp A B
    let b := readBit x
    let U := Function.update (Function.update S src xs) tmp (b :: true :: S tmp)
    have hStep : cvqcPrivate7_PRun A B aIn bIn aOut bOut (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B again) (cvqcPrivate7_reset A B) S)
        (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B again) (cvqcPrivate7_reset A B) U) 1 := by
      apply cvqcPrivate7_singleStep
      change some (stepAux (cvqcPrivate7_program A B aIn bIn aOut bOut (cvqcPrivate7_stage A B again)) _ _) = _
      rw [hProg]
      simp [cvqcPrivate7_frameCmd, stepAux, U, tmp, b, hS, cvqcPrivate7_moveCfg, Function.update_of_ne hNe, Function.update_idem]
    have hSrc : U src = xs := by simp [U, tmp, Function.update_of_ne hNe.symm]
    have hTmp : U tmp = b :: true :: S tmp := Function.update_self tmp _ _
    have hTail := ih U hSrc
    have hErase : Function.update U src [] =
        Function.update (Function.update S src []) tmp (b :: true :: S tmp) := by
      dsimp only [U]
      rw [Function.update_comm hNe, Function.update_idem]
    rw [hErase, hTmp, Function.update_idem] at hTail
    have h := cvqcPrivate7_appendRun hStep hTail
    simpa [selfDelim, List.flatMap_cons, List.reverse_append, List.append_assoc, Nat.add_comm 1, b, tmp] using h

private def cvqcPrivate7_outputRun (xs : Str) (T : ∀ k, List (B.Γ k)) :
    cvqcPrivate7_PRun A B aIn bIn aOut bOut
      (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B .output) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B (fun _ => []) T xs))
      ⟨none, (cvqcPrivate7_reset A B, none), cvqcPrivate7_joined A B (fun _ => [])
        (Function.update T B.k₁ ((xs.map bOut.symm).reverse ++ T B.k₁)) []⟩ (xs.length + 1) := by
  induction xs generalizing T with
  | nil =>
    apply cvqcPrivate7_singleStep
    change some (stepAux (cvqcPrivate7_program A B aIn bIn aOut bOut (cvqcPrivate7_stage A B .output)) _ _) = _
    simp [cvqcPrivate7_program, cvqcPrivate7_stage, cvqcPrivate7_temp, cvqcPrivate7_joined_update_middle, cvqcPrivate7_joined, Function.update_eq_self]
  | cons bit xs ih =>
    let T' := Function.update T B.k₁ (bOut.symm bit :: T B.k₁)
    have hStep : cvqcPrivate7_PRun A B aIn bIn aOut bOut
        (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B .output) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B (fun _ => []) T (bit :: xs)))
        (cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B .output) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B (fun _ => []) T' xs)) 1 := by
      apply cvqcPrivate7_singleStep
      change some (stepAux (cvqcPrivate7_program A B aIn bIn aOut bOut (cvqcPrivate7_stage A B .output)) _ _) = _
      simp [cvqcPrivate7_program, cvqcPrivate7_stage, cvqcPrivate7_temp, cvqcPrivate7_joined_update_middle, cvqcPrivate7_joined_update_right, cvqcPrivate7_joined, cvqcPrivate7_moveCfg, T']
    have h := cvqcPrivate7_appendRun hStep (ih T')
    simpa [T', List.reverse_cons, List.append_assoc, Nat.add_comm 1] using h

private def cvqcPrivate7_pairedMachine : FinTM2 where
  K := cvqcPrivate7_Stack A B
  k₀ := .inl A.k₀
  k₁ := .inr (.inl B.k₁)
  Γ := cvqcPrivate7_Alphabet A B
  Λ := cvqcPrivate7_PLabel A B
  main := cvqcPrivate7_stage A B .reverseInput
  σ := cvqcPrivate7_State A B
  initialState := (cvqcPrivate7_reset A B, none)
  m := cvqcPrivate7_program A B aIn bIn aOut bOut

private def cvqcPrivate7_inputRun (w : Str) :
    cvqcPrivate7_PRun A B aIn bIn aOut bOut (initList (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut) (w.map aIn.symm))
      (cvqcPrivate7_fConfig A B (initList B (w.map bIn.symm)).stk (initList A (w.map aIn.symm)))
      (2 * (w.length + 1)) := by
  let S := (initList A (w.map aIn.symm)).stk
  let T := (initList B (w.map bIn.symm)).stk
  let L : ∀ k, List (A.Γ k) := fun _ => []
  let R : ∀ k, List (B.Γ k) := fun _ => []
  have hStart : initList (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut) (w.map aIn.symm) =
      cvqcPrivate7_moveCfg (cvqcPrivate7_stage A B .reverseInput) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B S R []) := by
    have hStores : (initList (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut) (w.map aIn.symm)).stk =
        cvqcPrivate7_joined A B S R [] := by
      rw [cvqcPrivate7_init_stacks]
      change Function.update (fun k : cvqcPrivate7_Stack A B => ([] : List (cvqcPrivate7_Alphabet A B k))) (.inl A.k₀) (w.map aIn.symm) = _
      rw [show S = Function.update L A.k₀ (w.map aIn.symm) from cvqcPrivate7_init_stacks ..,
        ← cvqcPrivate7_joined_update_left, cvqcPrivate7_joined_empty]
    simp only [initList, cvqcPrivate7_pairedMachine] at hStores ⊢
    rw [cvqcPrivate7_moveCfg, hStores]
  let src : cvqcPrivate7_Stack A B := .inl A.k₀
  let tmp : cvqcPrivate7_Stack A B := .inr (.inr ())
  have hRev := cvqcPrivate7_moveRun (cvqcPrivate7_program A B aIn bIn aOut bOut) src tmp aIn id
    (cvqcPrivate7_stage A B .reverseInput) (cvqcPrivate7_stage A B .splitInput) rfl (by simp [src, tmp])
    (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B S R [])
  have hSrc : cvqcPrivate7_joined A B S R [] src = w.map aIn.symm := by
    change S A.k₀ = _
    rw [show S = Function.update L A.k₀ (w.map aIn.symm) from cvqcPrivate7_init_stacks .., Function.update_self]
  have hTmp : cvqcPrivate7_joined A B S R [] tmp = [] := rfl
  rw [hSrc, hTmp, List.length_map, List.append_nil] at hRev
  have hBits : (w.map aIn.symm).map (id ∘ aIn) = w := by simp [List.map_map, Function.comp_def]
  dsimp only [src, tmp] at hRev
  rw [hBits] at hRev
  have hReverse : Function.update (Function.update (cvqcPrivate7_joined A B S R []) src []) tmp w.reverse =
      cvqcPrivate7_joined A B L R w.reverse := by
    rw [show S = Function.update L A.k₀ (w.map aIn.symm) from cvqcPrivate7_init_stacks ..]
    simp only [src, tmp, cvqcPrivate7_joined_update_left, cvqcPrivate7_joined_update_middle, Function.update_idem]
    rw [Function.update_eq_self]
  rw [hReverse] at hRev
  have hSplit := cvqcPrivate7_splitRun A B aIn bIn aOut bOut w.reverse L R
  simp only [List.length_reverse, List.map_reverse, List.reverse_reverse, L, R, List.append_nil] at hSplit
  have hEnd : cvqcPrivate7_fConfig A B (initList B (w.map bIn.symm)).stk (initList A (w.map aIn.symm)) =
      cvqcPrivate7_moveCfg (cvqcPrivate7_first A B A.main) (cvqcPrivate7_reset A B) (cvqcPrivate7_joined A B
        (Function.update L A.k₀ (w.map aIn.symm)) (Function.update R B.k₀ (w.map bIn.symm)) []) := by
    unfold cvqcPrivate7_fConfig
    rw [cvqcPrivate7_init_stacks, cvqcPrivate7_init_stacks]
    rfl
  rw [hStart, hEnd, two_mul]
  exact cvqcPrivate7_appendRun hRev hSplit

private def cvqcPrivate7_outputFinish (left right : Str) :
    cvqcPrivate7_PRun A B aIn bIn aOut bOut
      (cvqcPrivate7_gConfig A B (haltList A (left.map aOut.symm)).stk (haltList B (right.map bOut.symm)))
      (haltList (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut) ((tup [left, right]).map bOut.symm))
      (3 * (left.length + right.length) + 5) := by
  let L : ∀ k, List (A.Γ k) := fun _ => []
  let R : ∀ k, List (B.Γ k) := fun _ => []
  let S := (haltList A (left.map aOut.symm)).stk
  let T := (haltList B (right.map bOut.symm)).stk
  let fleft := selfDelim left
  let fright := selfDelim right
  let ls : cvqcPrivate7_Stack A B := .inl A.k₁
  let rs : cvqcPrivate7_Stack A B := .inr (.inl B.k₁)
  have hL : cvqcPrivate7_joined A B S T [] ls = left.map aOut.symm := by
    change S A.k₁ = _
    rw [show S = Function.update L A.k₁ (left.map aOut.symm) from cvqcPrivate7_halt_stacks .., Function.update_self]
  have hR : cvqcPrivate7_joined A B L T fleft.reverse rs = right.map bOut.symm := by
    change T B.k₁ = _
    rw [show T = Function.update R B.k₁ (right.map bOut.symm) from cvqcPrivate7_halt_stacks .., Function.update_self]
  have hFirst := cvqcPrivate7_frameRun A B aIn bIn aOut bOut ls aOut .frameLeft .frameRight rfl
    (by simp [ls, cvqcPrivate7_temp]) (left.map aOut.symm) (cvqcPrivate7_joined A B S T []) hL
  have hSecond := cvqcPrivate7_frameRun A B aIn bIn aOut bOut rs bOut .frameRight .output rfl
    (by simp [rs, cvqcPrivate7_temp]) (right.map bOut.symm) (cvqcPrivate7_joined A B L T fleft.reverse) hR
  have hLeftBits : (left.map aOut.symm).map aOut = left := by simp [List.map_map, Function.comp_def]
  have hRightBits : (right.map bOut.symm).map bOut = right := by simp [List.map_map, Function.comp_def]
  have hClearL : Function.update (cvqcPrivate7_joined A B S T []) ls [] = cvqcPrivate7_joined A B L T [] := by
    rw [show S = Function.update L A.k₁ (left.map aOut.symm) from cvqcPrivate7_halt_stacks ..]
    simp only [ls, cvqcPrivate7_joined_update_left, Function.update_idem]
    rw [Function.update_eq_self]
  have hClearR : Function.update (cvqcPrivate7_joined A B L T fleft.reverse) rs [] =
      cvqcPrivate7_joined A B L R fleft.reverse := by
    rw [show T = Function.update R B.k₁ (right.map bOut.symm) from cvqcPrivate7_halt_stacks ..]
    simp only [rs, cvqcPrivate7_joined_update_right, Function.update_idem]
    rw [Function.update_eq_self]
  rw [hLeftBits, hClearL, List.length_map] at hFirst
  rw [hRightBits, hClearR, List.length_map] at hSecond
  have hTmpL : cvqcPrivate7_joined A B S T [] (cvqcPrivate7_temp A B) = [] := rfl
  have hTmpR : cvqcPrivate7_joined A B L T fleft.reverse (cvqcPrivate7_temp A B) = fleft.reverse := rfl
  rw [hTmpL, List.append_nil] at hFirst
  rw [hTmpR] at hSecond
  simp only [cvqcPrivate7_temp, cvqcPrivate7_joined_update_middle] at hFirst hSecond
  have hFinish := cvqcPrivate7_outputRun A B aIn bIn aOut bOut (fright.reverse ++ fleft.reverse) R
  have hEnd : haltList (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut) ((tup [left, right]).map bOut.symm) =
      ⟨none, (cvqcPrivate7_reset A B, none), cvqcPrivate7_joined A B L
        (Function.update R B.k₁ ((tup [left, right]).map bOut.symm)) []⟩ := by
    have hStores : (haltList (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut)
        ((tup [left, right]).map bOut.symm)).stk =
        cvqcPrivate7_joined A B L (Function.update R B.k₁ ((tup [left, right]).map bOut.symm)) [] := by
      calc
        _ = Function.update (fun k : cvqcPrivate7_Stack A B => ([] : List (cvqcPrivate7_Alphabet A B k)))
              (.inr (.inl B.k₁)) ((tup [left, right]).map bOut.symm) :=
          cvqcPrivate7_halt_stacks (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut) _
        _ = _ := by rw [← cvqcPrivate7_joined_update_right, cvqcPrivate7_joined_empty]
    simp only [haltList, cvqcPrivate7_pairedMachine] at hStores ⊢
    rw [hStores]
  have hFinal := cvqcPrivate7_appendRun (cvqcPrivate7_appendRun hFirst hSecond) hFinish
  have hLength (w : Str) : (selfDelim w).length = 2 * w.length + 1 := by
    induction w with
    | nil => rfl
    | cons b w ih => simp [selfDelim, List.flatMap_cons] at ih ⊢; omega
  have hTime : left.length + 1 + (right.length + 1) +
      ((fright.reverse ++ fleft.reverse).length + 1) = 3 * (left.length + right.length) + 5 := by
    simp only [List.length_append, List.length_reverse, fleft, fright, hLength]
    omega
  have hBytes : ((List.map bOut.symm (fright.reverse ++ fleft.reverse)).reverse ++ R B.k₁) =
      (tup [left, right]).map bOut.symm := by
    simp only [R, fleft, fright, tup, List.flatMap_cons, List.flatMap_nil, List.map_append,
      List.map_reverse, List.reverse_append, List.reverse_reverse, List.append_nil]
  rw [hBytes] at hFinal
  rw [hEnd, ← hTime]
  exact hFinal

/-- Pair two binary string computations on the same input. The output uses the
published self-delimiting encoding of a two-field tuple. -/
noncomputable def computation {f g : Str → Str}
    (hF : TM2ComputableInPolyTime (id : Str → Str) id f)
    (hG : TM2ComputableInPolyTime (id : Str → Str) id g) :
    TM2ComputableInPolyTime (id : Str → Str) id (fun w => tup [f w, g w]) := by
  let A := hF.tm
  let B := hG.tm
  let aIn := hF.inputAlphabet
  let bIn := hG.inputAlphabet
  let aOut := hF.outputAlphabet
  let bOut := hG.outputAlphabet
  let lBound := Polynomial.X + Polynomial.C (E261Clock.pushMax A.m) * hF.time
  let rBound := Polynomial.X + Polynomial.C (E261Clock.pushMax B.m) * hG.time
  refine {
    tm := cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut
    inputAlphabet := aIn
    outputAlphabet := bOut
    time := 2 * (Polynomial.X + 1) + hF.time + hG.time + (3 * (lBound + rBound) + 5)
    outputsFun := ?_
  }
  intro w
  let initA := w.map aIn.symm
  let initB := w.map bIn.symm
  let finalA := (f w).map aOut.symm
  let finalB := (g w).map bOut.symm
  let T := (initList B initB).stk
  let S := (haltList A finalA).stk
  have r₁ : EvalsToInTime A.step (initList A initA) (some (haltList A finalA))
      (hF.time.eval w.length) := hF.outputsFun w
  have r₂ : EvalsToInTime B.step (initList B initB) (some (haltList B finalB))
      (hG.time.eval w.length) := hG.outputsFun w
  have hBegin := cvqcPrivate7_inputRun A B aIn bIn aOut bOut w
  have hFirst := cvqcPrivate7_simulate (cvqcPrivate7_fConfig A B T) (cvqcPrivate7_step_f A B aIn bIn aOut bOut T) r₁
  have hSecond := cvqcPrivate7_simulate (cvqcPrivate7_gConfig A B S) (cvqcPrivate7_step_g A B aIn bIn aOut bOut S) r₂
  have hEnd := cvqcPrivate7_outputFinish A B aIn bIn aOut bOut (f w) (g w)
  have hMiddle : cvqcPrivate7_fConfig A B T (haltList A finalA) = cvqcPrivate7_gConfig A B S (initList B initB) := rfl
  rw [hMiddle] at hFirst
  have hRun := cvqcPrivate7_appendRun (cvqcPrivate7_appendRun (cvqcPrivate7_appendRun hBegin hFirst) hSecond) hEnd
  have hLeft : (f w).length ≤ lBound.eval w.length := by
    simpa [initA, finalA, lBound] using cvqcPrivate7_output_length_bound A initA finalA _ r₁
  have hRight : (g w).length ≤ rBound.eval w.length := by
    simpa [initB, finalB, rBound] using cvqcPrivate7_output_length_bound B initB finalB _ r₂
  change EvalsToInTime (TM2.step (cvqcPrivate7_program A B aIn bIn aOut bOut))
    (initList (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut) initA)
    (some (haltList (cvqcPrivate7_pairedMachine A B aIn bIn aOut bOut) ((tup [f w, g w]).map bOut.symm))) _
  refine ⟨hRun.toEvalsTo, hRun.steps_le_m.trans ?_⟩
  simp only [id, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X,
    Polynomial.eval_one]
  omega

end Parallel

namespace TupleMap

private inductive cvqcPrivate7_Tape where
  | source | field | reversed | output
  deriving DecidableEq

private instance cvqcPrivate7_instFintypeTape : Fintype cvqcPrivate7_Tape where
  elems := {.source, .field, .reversed, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate7_Stage where
  | read | prepare | collect | finish | halt | frameState | separator | frameRecord
  deriving DecidableEq

private instance cvqcPrivate7_instFintypeStage : Fintype cvqcPrivate7_Stage where
  elems := {.read, .prepare, .collect, .finish, .halt, .frameState, .separator, .frameRecord}
  complete k := by cases k <;> decide

private abbrev cvqcPrivate7_MStack := A.K ⊕ cvqcPrivate7_Tape
private abbrev cvqcPrivate7_MLabel := A.Λ ⊕ cvqcPrivate7_Stage
private abbrev cvqcPrivate7_MAlphabet : cvqcPrivate7_MStack A → Type
  | .inl k => A.Γ k
  | .inr _ => Bool

private abbrev cvqcPrivate7_MStore := (k : cvqcPrivate7_MStack A) → List (cvqcPrivate7_MAlphabet A k)
private abbrev cvqcPrivate7_MState := A.σ × Option Bool
private abbrev cvqcPrivate7_MConfig := TM2.Cfg (cvqcPrivate7_MAlphabet A) (cvqcPrivate7_MLabel A) (cvqcPrivate7_MState A)
private abbrev cvqcPrivate7_MCmd := TM2.Stmt (cvqcPrivate7_MAlphabet A) (cvqcPrivate7_MLabel A) (cvqcPrivate7_MState A)

private def cvqcPrivate7_store (F : ∀ k, List (A.Γ k)) (source field rev out : Str) : cvqcPrivate7_MStore A
  | .inl k => F k
  | .inr .source => source
  | .inr .field => field
  | .inr .reversed => rev
  | .inr .output => out

private theorem cvqcPrivate7_update_inner (F : ∀ k, List (A.Γ k)) (source field rev out : Str)
    (i : A.K) (v : List (A.Γ i)) : Function.update (cvqcPrivate7_store A F source field rev out) (.inl i) v =
      cvqcPrivate7_store A (Function.update F i v) source field rev out := by
  funext k
  cases k with
  | inr k => cases k <;> rfl
  | inl k =>
    by_cases h : k = i
    · subst k
      simp [cvqcPrivate7_store]
    · rw [Function.update_of_ne (Sum.inl_injective.ne h)]
      simp [cvqcPrivate7_store, Function.update_of_ne h]

private theorem cvqcPrivate7_update_source (F : ∀ k, List (A.Γ k)) (source field rev out s : Str) :
    Function.update (cvqcPrivate7_store A F source field rev out) (.inr .source) s = cvqcPrivate7_store A F s field rev out := by
  funext k
  rcases k with k | k
  · rfl
  · cases k <;> rfl

private theorem cvqcPrivate7_update_field (F : ∀ k, List (A.Γ k)) (source field rev out s : Str) :
    Function.update (cvqcPrivate7_store A F source field rev out) (.inr .field) s = cvqcPrivate7_store A F source s rev out := by
  funext k
  rcases k with k | k
  · rfl
  · cases k <;> rfl

private theorem cvqcPrivate7_update_reversed (F : ∀ k, List (A.Γ k)) (source field rev out s : Str) :
    Function.update (cvqcPrivate7_store A F source field rev out) (.inr .reversed) s = cvqcPrivate7_store A F source field s out := by
  funext k
  rcases k with k | k
  · rfl
  · cases k <;> rfl

private theorem cvqcPrivate7_update_output (F : ∀ k, List (A.Γ k)) (source field rev out s : Str) :
    Function.update (cvqcPrivate7_store A F source field rev out) (.inr .output) s = cvqcPrivate7_store A F source field rev s := by
  funext k
  rcases k with k | k
  · rfl
  · cases k <;> rfl

private def cvqcPrivate7_lift : A.Stmt → cvqcPrivate7_MCmd A
  | .push k f q => .push (.inl k) (fun s => f s.1) (cvqcPrivate7_lift q)
  | .peek k f q => .peek (.inl k) (fun s b => (f s.1 b, s.2)) (cvqcPrivate7_lift q)
  | .pop k f q => .pop (.inl k) (fun s b => (f s.1 b, s.2)) (cvqcPrivate7_lift q)
  | .load f q => .load (fun s => (f s.1, s.2)) (cvqcPrivate7_lift q)
  | .branch f q r => .branch (fun s => f s.1) (cvqcPrivate7_lift q) (cvqcPrivate7_lift r)
  | .goto f => .goto (fun s => .inl (f s.1))
  | .halt => .goto (fun _ => .inr .collect)

private def cvqcPrivate7_subconfig (source rev : Str) (c : A.Cfg) : cvqcPrivate7_MConfig A :=
  ⟨some (c.l.elim (.inr .collect) (fun l => .inl l)), (c.var, none), cvqcPrivate7_store A c.stk source [] rev []⟩

private theorem cvqcPrivate7_stepAux_lift (q : A.Stmt) (s : A.σ) (F : ∀ k, List (A.Γ k)) (source rev : Str) :
    stepAux (cvqcPrivate7_lift A q) (s, none) (cvqcPrivate7_store A F source [] rev []) =
      cvqcPrivate7_subconfig A source rev (stepAux q s F) := by
  induction q generalizing s F with
  | push k f q ih =>
    rw [cvqcPrivate7_lift, stepAux, cvqcPrivate7_update_inner]
    exact ih s (Function.update F k (f s :: F k))
  | peek k f q ih => exact ih (f s (F k).head?) F
  | pop k f q ih =>
    rw [cvqcPrivate7_lift, stepAux, cvqcPrivate7_update_inner]
    exact ih (f s (F k).head?) (Function.update F k (F k).tail)
  | load f q ih => exact ih (f s) F
  | branch f q r ihQ ihR => cases h : f s <;> simp [cvqcPrivate7_lift, h, ihQ, ihR]
  | goto f => rfl
  | halt => rfl

variable (inEq : A.Γ A.k₀ ≃ Bool) (outEq : A.Γ A.k₁ ≃ Bool)

private def cvqcPrivate7_readCommand : cvqcPrivate7_MCmd A :=
  .pop (.inr .source) (fun s b => (s.1, b))
    (.branch (fun s => s.2.isSome)
      (.branch (fun s => s.2.getD false)
        (.pop (.inr .source) (fun s b => (s.1, b))
          (.push (.inr .field) (fun s => s.2.getD false)
            (.load (fun s => (s.1, none)) (.goto (fun _ => .inr .read)))))
        (.load (fun s => (s.1, none)) (.goto (fun _ => .inr .prepare))))
      (.goto (fun _ => .inr .finish)))

private def cvqcPrivate7_program : cvqcPrivate7_MLabel A → cvqcPrivate7_MCmd A
  | .inl l => cvqcPrivate7_lift A (A.m l)
  | .inr .read => cvqcPrivate7_readCommand A
  | .inr .prepare => cvqcPrivate7_moveCmd (.inr cvqcPrivate7_Tape.field) (.inl A.k₀) id inEq.symm (.inr .prepare) (.inl A.main)
  | .inr .collect => cvqcPrivate7_moveCmd (.inl A.k₁) (.inr cvqcPrivate7_Tape.reversed) outEq id (.inr .collect) (.inr .read)
  | .inr .finish => cvqcPrivate7_moveCmd (.inr cvqcPrivate7_Tape.reversed) (.inr cvqcPrivate7_Tape.output) id id (.inr .finish) (.inr .halt)
  | .inr .halt | .inr .frameState | .inr .separator | .inr .frameRecord => .halt

private abbrev cvqcPrivate7_MRun (a b : cvqcPrivate7_MConfig A) (n : ℕ) :=
  EvalsToInTime (TM2.step (cvqcPrivate7_program A inEq outEq)) a (some b) n

private def cvqcPrivate7_cfg (l : cvqcPrivate7_Stage) (F : ∀ k, List (A.Γ k)) (source field rev out : Str) : cvqcPrivate7_MConfig A :=
  cvqcPrivate7_moveCfg (.inr l) A.initialState (cvqcPrivate7_store A F source field rev out)

private def cvqcPrivate7_live (l : cvqcPrivate7_Stage) (source field rev : Str) : cvqcPrivate7_MConfig A := cvqcPrivate7_cfg A l (fun _ => []) source field rev []

private def cvqcPrivate7_final (out : Str) : cvqcPrivate7_MConfig A := ⟨none, (A.initialState, none), cvqcPrivate7_store A (fun _ => []) [] [] [] out⟩

private theorem cvqcPrivate7_step_lift (source rev : Str) (c c' : A.Cfg) (hc : A.step c = some c') :
    TM2.step (cvqcPrivate7_program A inEq outEq) (cvqcPrivate7_subconfig A source rev c) = some (cvqcPrivate7_subconfig A source rev c') := by
  rcases c with ⟨(_ | l), s, F⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (A.m l) s F) = _ at hc
    obtain rfl := Option.some.inj hc
    exact congrArg some (cvqcPrivate7_stepAux_lift A (A.m l) s F source rev)

private abbrev cvqcPrivate7_RunWith (machine : cvqcPrivate7_MLabel A → cvqcPrivate7_MCmd A) (p q : cvqcPrivate7_MConfig A) (time : ℕ) :=
  EvalsToInTime (TM2.step machine) p (some q) time

private def cvqcPrivate7_readOneWith (machine : cvqcPrivate7_MLabel A → cvqcPrivate7_MCmd A)
    (hRead : machine (.inr .read) = cvqcPrivate7_readCommand A) (w source field rev : Str) :
    cvqcPrivate7_RunWith A machine (cvqcPrivate7_live A .read (selfDelim w ++ source) field rev)
      (cvqcPrivate7_live A .prepare source (w.reverse ++ field) rev) (w.length + 1) := by
  induction w generalizing field with
  | nil =>
    apply cvqcPrivate7_singleStep
    change some (stepAux (machine (.inr .read)) (A.initialState, none)
      (cvqcPrivate7_store A (fun _ => []) (false :: source) field rev [])) = _
    rw [hRead]
    simp [cvqcPrivate7_readCommand, stepAux, cvqcPrivate7_store, cvqcPrivate7_update_source, cvqcPrivate7_live, cvqcPrivate7_cfg, cvqcPrivate7_moveCfg]
  | cons b w ih =>
    let tail := selfDelim w ++ source
    have hStep : cvqcPrivate7_RunWith A machine (cvqcPrivate7_live A .read (selfDelim (b :: w) ++ source) field rev)
        (cvqcPrivate7_live A .read tail (b :: field) rev) 1 := by
      apply cvqcPrivate7_singleStep
      change some (stepAux (machine (.inr .read)) (A.initialState, none)
        (cvqcPrivate7_store A (fun _ => []) (true :: b :: tail) field rev [])) = _
      rw [hRead]
      simp [cvqcPrivate7_readCommand, stepAux, cvqcPrivate7_store, cvqcPrivate7_update_source, cvqcPrivate7_update_field, cvqcPrivate7_live, cvqcPrivate7_cfg, cvqcPrivate7_moveCfg]
    have h := cvqcPrivate7_appendRun hStep (ih (b :: field))
    simpa only [List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons,
      Nat.add_comm 1] using h

private def cvqcPrivate7_readOne (w source field rev : Str) :
    cvqcPrivate7_MRun A inEq outEq (cvqcPrivate7_live A .read (selfDelim w ++ source) field rev)
      (cvqcPrivate7_live A .prepare source (w.reverse ++ field) rev) (w.length + 1) :=
  cvqcPrivate7_readOneWith A (cvqcPrivate7_program A inEq outEq) rfl w source field rev

private def cvqcPrivate7_prepareRun (w source rev : Str) :
    cvqcPrivate7_MRun A inEq outEq (cvqcPrivate7_live A .prepare source w.reverse rev)
      (cvqcPrivate7_subconfig A source rev (initList A (w.map inEq.symm))) (w.length + 1) := by
  let empty : ∀ k, List (A.Γ k) := fun _ => []
  let S := cvqcPrivate7_store A empty source w.reverse rev []
  let src : cvqcPrivate7_MStack A := .inr .field
  let dst : cvqcPrivate7_MStack A := .inl A.k₀
  have h := cvqcPrivate7_moveRun (cvqcPrivate7_program A inEq outEq) src dst id inEq.symm (.inr .prepare) (.inl A.main) rfl
    (by simp [src, dst]) A.initialState S
  have hSource : S src = w.reverse := rfl
  have hTarget : S dst = [] := rfl
  rw [hSource, hTarget, List.length_reverse, List.append_nil, List.map_reverse, List.reverse_reverse] at h
  have hMove : Function.update (Function.update S src []) dst (w.map (inEq.symm ∘ id)) =
      cvqcPrivate7_store A (initList A (w.map inEq.symm)).stk source [] rev [] := by
    dsimp only [S, src, dst]
    rw [cvqcPrivate7_update_field, cvqcPrivate7_update_inner, cvqcPrivate7_init_stacks]
    rfl
  rw [hMove] at h
  exact h

private def cvqcPrivate7_collectRunWith (machine : cvqcPrivate7_MLabel A → cvqcPrivate7_MCmd A)
    (hCollect : machine (.inr .collect) = cvqcPrivate7_moveCmd (.inl A.k₁) (.inr cvqcPrivate7_Tape.reversed) outEq id
      (.inr .collect) (.inr .read)) (w source rev : Str) :
    cvqcPrivate7_RunWith A machine (cvqcPrivate7_subconfig A source rev (haltList A (w.map outEq.symm)))
      (cvqcPrivate7_live A .read source [] (w.reverse ++ rev)) (w.length + 1) := by
  let empty : ∀ k, List (A.Γ k) := fun _ => []
  let C := (haltList A (w.map outEq.symm)).stk
  let S := cvqcPrivate7_store A C source [] rev []
  let src : cvqcPrivate7_MStack A := .inl A.k₁
  let dst : cvqcPrivate7_MStack A := .inr .reversed
  have h := cvqcPrivate7_moveRun machine src dst outEq id (.inr .collect) (.inr .read) hCollect
    (by simp [src, dst]) A.initialState S
  have hSource : S src = w.map outEq.symm := by
    change C A.k₁ = _
    rw [show C = Function.update empty A.k₁ (w.map outEq.symm) from cvqcPrivate7_halt_stacks .., Function.update_self]
  have hTarget : S dst = rev := rfl
  rw [hSource, hTarget, List.length_map] at h
  dsimp only [src, dst] at h
  have hBits : (w.map outEq.symm).map (id ∘ outEq) = w := by simp [List.map_map, Function.comp_def]
  rw [hBits] at h
  have hMove : Function.update (Function.update S src []) dst (w.reverse ++ rev) =
      cvqcPrivate7_store A empty source [] (w.reverse ++ rev) [] := by
    dsimp only [S, src, dst]
    rw [cvqcPrivate7_update_inner, cvqcPrivate7_update_reversed,
      show C = Function.update empty A.k₁ (w.map outEq.symm) from cvqcPrivate7_halt_stacks ..,
      Function.update_idem, Function.update_eq_self]
  rwa [hMove] at h

private def cvqcPrivate7_collectRun (w source rev : Str) :
    cvqcPrivate7_MRun A inEq outEq (cvqcPrivate7_subconfig A source rev (haltList A (w.map outEq.symm)))
      (cvqcPrivate7_live A .read source [] (w.reverse ++ rev)) (w.length + 1) :=
  cvqcPrivate7_collectRunWith A outEq (cvqcPrivate7_program A inEq outEq) rfl w source rev

private def cvqcPrivate7_finishRunWith (machine : cvqcPrivate7_MLabel A → cvqcPrivate7_MCmd A)
    (hRead : machine (.inr .read) = cvqcPrivate7_readCommand A)
    (hFinish : machine (.inr .finish) = cvqcPrivate7_moveCmd (.inr cvqcPrivate7_Tape.reversed) (.inr cvqcPrivate7_Tape.output) id id
      (.inr .finish) (.inr .halt))
    (hHalt : machine (.inr .halt) = .halt) (out : Str) :
    cvqcPrivate7_RunWith A machine (cvqcPrivate7_live A .read [] [] out.reverse) (cvqcPrivate7_final A out) (out.length + 3) := by
  let empty : ∀ k, List (A.Γ k) := fun _ => []
  let S := cvqcPrivate7_store A empty [] [] out.reverse []
  let src : cvqcPrivate7_MStack A := .inr .reversed
  let dst : cvqcPrivate7_MStack A := .inr .output
  have hStart : cvqcPrivate7_RunWith A machine (cvqcPrivate7_live A .read [] [] out.reverse)
      (cvqcPrivate7_live A .finish [] [] out.reverse) 1 := by
    apply cvqcPrivate7_singleStep
    change some (stepAux (machine (.inr .read)) _ _) = _
    rw [hRead]
    simp [cvqcPrivate7_readCommand, stepAux, cvqcPrivate7_store, cvqcPrivate7_update_source, cvqcPrivate7_live, cvqcPrivate7_cfg, cvqcPrivate7_moveCfg]
  have h := cvqcPrivate7_moveRun machine src dst id id (.inr .finish) (.inr .halt) hFinish
    (by simp [src, dst]) A.initialState S
  have hSource : S src = out.reverse := rfl
  have hTarget : S dst = [] := rfl
  rw [hSource, hTarget, List.length_reverse, List.append_nil] at h
  dsimp only [src, dst] at h
  have hBits : (out.reverse.map (id ∘ id)).reverse = out := by simp
  rw [hBits] at h
  have hMove : Function.update (Function.update S src []) dst out = cvqcPrivate7_store A empty [] [] [] out := by
    dsimp only [S, src, dst]
    rw [cvqcPrivate7_update_reversed, cvqcPrivate7_update_output]
  rw [hMove] at h
  have hStop : cvqcPrivate7_RunWith A machine (cvqcPrivate7_cfg A .halt empty [] [] [] out) (cvqcPrivate7_final A out) 1 := by
    apply cvqcPrivate7_singleStep
    change some (stepAux (machine (.inr .halt)) _ _) = _
    rw [hHalt]
    rfl
  have hRun := cvqcPrivate7_appendRun (cvqcPrivate7_appendRun hStart h) hStop
  have hTime : 1 + (out.length + 1) + 1 = out.length + 3 := by omega
  rwa [hTime] at hRun

private def cvqcPrivate7_finishRun (out : Str) :
    cvqcPrivate7_MRun A inEq outEq (cvqcPrivate7_live A .read [] [] out.reverse) (cvqcPrivate7_final A out) (out.length + 3) :=
  cvqcPrivate7_finishRunWith A (cvqcPrivate7_program A inEq outEq) rfl rfl rfl out

private def cvqcPrivate7_recordBudget (p q : Polynomial ℕ) (L : ℕ) : ℕ := 2 * (L + 1) + p.eval L + (q.eval L + 1)

private noncomputable def cvqcPrivate7_recordRun {f : Str → Str} (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (w source rev : Str) (L : ℕ) (hLen : w.length ≤ L) :
    let p := F.time
    let q := Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * p
    cvqcPrivate7_MRun F.tm F.inputAlphabet F.outputAlphabet
      (cvqcPrivate7_live F.tm .read (selfDelim w ++ source) [] rev)
      (cvqcPrivate7_live F.tm .read source [] ((f w).reverse ++ rev)) (cvqcPrivate7_recordBudget p q L) := by
  let A := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let p := F.time
  let q := Polynomial.X + Polynomial.C (E261Clock.pushMax A.m) * p
  let wIn := w.map a.symm
  let wOut := (f w).map b.symm
  have hEval : EvalsToInTime A.step (initList A wIn) (some (haltList A wOut)) (p.eval w.length) := F.outputsFun w
  have hMain := cvqcPrivate7_simulate (cvqcPrivate7_subconfig A source rev) (cvqcPrivate7_step_lift A a b source rev) hEval
  have hRead := cvqcPrivate7_readOne A a b w source [] rev
  rw [List.append_nil] at hRead
  have h := cvqcPrivate7_appendRun (cvqcPrivate7_appendRun (cvqcPrivate7_appendRun hRead (cvqcPrivate7_prepareRun A a b w source rev)) hMain)
    (cvqcPrivate7_collectRun A a b (f w) source rev)
  have hTime : p.eval w.length ≤ p.eval L := cvqcPrivate7_eval_monotone p hLen
  have hOut : (f w).length ≤ q.eval w.length := by
    simpa [q, wIn, wOut] using cvqcPrivate7_output_length_bound A wIn wOut _ hEval
  have hOut' : (f w).length ≤ q.eval L := hOut.trans (cvqcPrivate7_eval_monotone q hLen)
  refine ⟨h.toEvalsTo, h.steps_le_m.trans ?_⟩
  unfold cvqcPrivate7_recordBudget
  change w.length + 1 + (w.length + 1) + p.eval w.length + ((f w).length + 1) ≤
    2 * (L + 1) + p.eval L + (q.eval L + 1)
  omega

private noncomputable def cvqcPrivate7_recordsRun {f : Str → Str} (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (fields : List Str) (rev : Str) (L : ℕ) (hLen : ∀ w ∈ fields, w.length ≤ L) :
    let p := F.time
    let q := Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * p
    cvqcPrivate7_MRun F.tm F.inputAlphabet F.outputAlphabet (cvqcPrivate7_live F.tm .read (tup fields) [] rev)
      (cvqcPrivate7_live F.tm .read [] [] ((fields.flatMap f).reverse ++ rev)) (fields.length * cvqcPrivate7_recordBudget p q L) := by
  induction fields generalizing rev with
  | nil =>
    simp only [tup, List.flatMap_nil, List.reverse_nil, List.nil_append, List.length_nil, Nat.zero_mul]
    exact EvalsToInTime.refl _ _
  | cons w fields ih =>
    have hFirst := cvqcPrivate7_recordRun F w (tup fields) rev L (hLen w List.mem_cons_self)
    have hTail := ih ((f w).reverse ++ rev) (fun x hx => hLen x (List.mem_cons_of_mem _ hx))
    have h := cvqcPrivate7_appendRun hFirst hTail
    simp only [tup, List.flatMap_cons, List.reverse_append, List.append_assoc, List.length_cons,
      Nat.add_mul, Nat.one_mul]
    rwa [Nat.add_comm (fields.length * _)]

private theorem cvqcPrivate7_polynomial_clock (p : Polynomial ℕ) :
    ∃ k d : ℕ, ∀ L : ℕ, p.eval L ≤ (L + k) ^ d := by
  let c := ∑ j ∈ p.support, p.coeff j
  refine ⟨c + 1, p.natDegree + 1, fun L => ?_⟩
  calc
    p.eval L = ∑ j ∈ p.support, p.coeff j * L ^ j := by
      rw [Polynomial.eval_eq_sum]
      rfl
    _ ≤ ∑ j ∈ p.support, p.coeff j * (L + 1) ^ p.natDegree := by
      apply Finset.sum_le_sum
      intro j hj
      apply Nat.mul_le_mul_left
      have hDegree := Polynomial.le_natDegree_of_ne_zero (Polynomial.mem_support_iff.mp hj)
      exact (Nat.pow_le_pow_left (by omega : L ≤ L + 1) _).trans
        (Nat.pow_le_pow_right (by omega) hDegree)
    _ = c * (L + 1) ^ p.natDegree := (Finset.sum_mul ..).symm
    _ ≤ (L + (c + 1)) ^ (p.natDegree + 1) := by
      rw [pow_succ']
      exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left (by omega) _)

private theorem cvqcPrivate7_framed_length (w : Str) : (selfDelim w).length = 2 * w.length + 1 := by
  induction w with
  | nil => rfl
  | cons b w ih => simp [selfDelim, List.flatMap_cons] at ih ⊢; omega

private theorem cvqcPrivate7_tuple_length_bounds (fields : List Str) :
    fields.length ≤ (tup fields).length ∧ (∀ w ∈ fields, w.length ≤ (tup fields).length) := by
  induction fields with
  | nil => simp [tup]
  | cons w fields ih =>
    have hLen : (tup (w :: fields)).length = 2 * w.length + 1 + (tup fields).length := by
      simp [tup, cvqcPrivate7_framed_length]
    constructor
    · rw [hLen, List.length_cons]
      have := ih.1
      omega
    · intro v hv
      rw [hLen]
      rcases List.mem_cons.mp hv with rfl | hV
      · omega
      · have := ih.2 v hV
        omega

private theorem cvqcPrivate7_output_size {f : Str → Str} (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (fields : List Str) (L : ℕ) (hLen : ∀ w ∈ fields, w.length ≤ L) :
    let q := Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * F.time
    (fields.flatMap f).length ≤ fields.length * q.eval L := by
  let q := Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * F.time
  induction fields with
  | nil => simp
  | cons w fields ih =>
    have hWord : (f w).length ≤ q.eval w.length := by
      have h := cvqcPrivate7_output_length_bound F.tm (w.map F.inputAlphabet.symm) ((f w).map F.outputAlphabet.symm)
        _ (F.outputsFun w)
      simpa [q] using h
    have hBound : (f w).length ≤ q.eval L := hWord.trans (cvqcPrivate7_eval_monotone q (hLen w List.mem_cons_self))
    have hTail : (fields.flatMap f).length ≤ fields.length * q.eval L :=
      ih (fun x hx => hLen x (List.mem_cons_of_mem _ hx))
    change (f w ++ fields.flatMap f).length ≤ (fields.length + 1) * q.eval L
    simp only [List.length_append, Nat.add_mul, Nat.one_mul]
    omega

/-- Apply one certified string machine to every field of a framed tuple, in order,
and concatenate its outputs. The runtime accounts for all input and output symbols. -/
theorem map_polytime {f : Str → Str} (hF : PolyTimeComputable f) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ fields : List Str, g (tup fields) = fields.flatMap f := by
  obtain ⟨F⟩ := hF
  let A := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let p := F.time
  let q := Polynomial.X + Polynomial.C (E261Clock.pushMax A.m) * p
  let time := Polynomial.X * (2 * (Polynomial.X + 1) + p + (q + 1)) + (Polynomial.X * q + 3)
  obtain ⟨k, d, hClockBound⟩ := cvqcPrivate7_polynomial_clock time
  let inp := tup
  let out := fun fields : List Str => fields.flatMap f
  have hClock (fields : List Str) :
      ∃ t ≤ ((inp fields).length + k) ^ d, ∃ c : cvqcPrivate7_MConfig A,
        (flip bind (TM2.step (cvqcPrivate7_program A a b)))^[t + 1] (some (cvqcPrivate7_live A .read (inp fields) [] [])) = some c ∧
          c.l = none ∧ c.stk (.inr .output) = out fields := by
    let L := (inp fields).length
    obtain ⟨hNum, hSizes⟩ := cvqcPrivate7_tuple_length_bounds fields
    have hRecords := cvqcPrivate7_recordsRun F fields [] L hSizes
    rw [List.append_nil] at hRecords
    have hRun := cvqcPrivate7_appendRun hRecords (cvqcPrivate7_finishRun A a b (out fields))
    have hOut : (out fields).length ≤ L * q.eval L :=
      (cvqcPrivate7_output_size F fields L hSizes).trans (Nat.mul_le_mul_right _ hNum)
    have hRecordsBound := Nat.mul_le_mul_right (cvqcPrivate7_recordBudget p q L) hNum
    have hTime : fields.length * cvqcPrivate7_recordBudget p q L + ((out fields).length + 3) ≤ time.eval L := by
      simp only [time, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_ofNat, Polynomial.eval_one]
      exact Nat.add_le_add hRecordsBound (Nat.add_le_add_right hOut 3)
    have hPos : hRun.steps ≠ 0 := by
      intro hz
      have he := hRun.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero hPos
    have he := hRun.evals_in_steps
    rw [ht] at he
    have hBound : hRun.steps ≤ ((inp fields).length + k) ^ d :=
      hRun.steps_le_m.trans (hTime.trans (hClockBound L))
    exact ⟨t, by omega, cvqcPrivate7_final A (out fields), he, rfl, rfl⟩
  obtain ⟨g, hg, hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate7_MStack A) (Γ := cvqcPrivate7_MAlphabet A) (.inr .source) (.inr .output)
    (cvqcPrivate7_program A a b) (.inr .read) k d (A.initialState, none) (Equiv.refl Bool) (Equiv.refl Bool) inp out (by
      intro fields
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun k : cvqcPrivate7_MStack A => ([] : List (cvqcPrivate7_MAlphabet A k)))
          (.inr .source) (inp fields) = cvqcPrivate7_store A (fun _ => []) (inp fields) [] [] [] := by
        funext key
        rcases key with key | key
        · rfl
        · cases key <;> rfl
      simpa only [Equiv.refl_symm, hId, List.map_id, cvqcPrivate7_live, cvqcPrivate7_cfg, cvqcPrivate7_moveCfg, hInit] using hClock fields)
  exact ⟨g, hg, hs⟩

private def cvqcPrivate7_foldFrame (src : cvqcPrivate7_Tape) (again done : cvqcPrivate7_MLabel A) : cvqcPrivate7_MCmd A :=
  .pop (.inr src) (fun s b => (s.1,b))
    (.branch (fun s => s.2.isSome)
      (.push (.inl A.k₀) (fun s => inEq.symm (s.2.getD false))
        (.push (.inl A.k₀) (fun _ => inEq.symm true)
          (.load (fun s => (s.1,none)) (.goto fun _ => again))))
      (.goto fun _ => done))

private def cvqcPrivate7_foldDelimiter (done : cvqcPrivate7_Stage) : cvqcPrivate7_MCmd A :=
  .push (.inl A.k₀) (fun _ => inEq.symm false) (.goto fun _ => .inr done)

private def cvqcPrivate7_foldProgram : cvqcPrivate7_MLabel A → cvqcPrivate7_MCmd A
  | .inr .prepare => cvqcPrivate7_foldDelimiter A inEq .frameState
  | .inr .frameState => cvqcPrivate7_foldFrame A inEq .reversed (.inr .frameState) (.inr .separator)
  | .inr .separator => cvqcPrivate7_foldDelimiter A inEq .frameRecord
  | .inr .frameRecord => cvqcPrivate7_foldFrame A inEq .field (.inr .frameRecord) (.inl A.main)
  | l => cvqcPrivate7_program A inEq outEq l

private abbrev cvqcPrivate7_FRun (a b : cvqcPrivate7_MConfig A) (n : ℕ) :=
  EvalsToInTime (TM2.step (cvqcPrivate7_foldProgram A inEq outEq)) a (some b) n

private def cvqcPrivate7_framePairs (w : Str) : Str := w.flatMap fun b => [true,b]

private theorem cvqcPrivate7_foldFrame_step (src : cvqcPrivate7_Tape) (again done : cvqcPrivate7_MLabel A)
    (hProg : cvqcPrivate7_foldProgram A inEq outEq again = cvqcPrivate7_foldFrame A inEq src again done)
    (S : cvqcPrivate7_MStore A) :
    TM2.step (cvqcPrivate7_foldProgram A inEq outEq) (cvqcPrivate7_moveCfg again A.initialState S) =
      some (match S (.inr src) with
        | [] => cvqcPrivate7_moveCfg done A.initialState S
        | b :: bs => cvqcPrivate7_moveCfg again A.initialState
          (Function.update (Function.update S (.inr src) bs) (.inl A.k₀)
            (inEq.symm true :: inEq.symm b :: S (.inl A.k₀)))) := by
  change some (stepAux (cvqcPrivate7_foldProgram A inEq outEq again) (A.initialState,none) S) = _
  rw [hProg]
  cases h : S (.inr src) with
  | nil =>
    have hClear : Function.update S (.inr src) [] = S := by rw [← h,Function.update_eq_self]
    simp [cvqcPrivate7_foldFrame,stepAux,h,hClear,cvqcPrivate7_moveCfg]
  | cons b bs =>
    simp [cvqcPrivate7_foldFrame,stepAux,h,Function.update_idem,cvqcPrivate7_moveCfg]

private def cvqcPrivate7_foldFrame_run (src : cvqcPrivate7_Tape) (again done : cvqcPrivate7_MLabel A)
    (hProg : cvqcPrivate7_foldProgram A inEq outEq again = cvqcPrivate7_foldFrame A inEq src again done)
    (bits : Str) (S : cvqcPrivate7_MStore A) (hBits : S (.inr src) = bits) :
    cvqcPrivate7_FRun A inEq outEq (cvqcPrivate7_moveCfg again A.initialState S)
      (cvqcPrivate7_moveCfg done A.initialState
        (Function.update (Function.update S (.inr src) []) (.inl A.k₀)
          ((cvqcPrivate7_framePairs bits.reverse).map inEq.symm ++ S (.inl A.k₀)))) (bits.length+1) := by
  let src' : cvqcPrivate7_MStack A := .inr src
  let dst : cvqcPrivate7_MStack A := .inl A.k₀
  have hNe : dst ≠ src' := by simp [src',dst]
  change S src' = bits at hBits
  change cvqcPrivate7_FRun A inEq outEq (cvqcPrivate7_moveCfg again A.initialState S)
    (cvqcPrivate7_moveCfg done A.initialState
      (Function.update (Function.update S src' []) dst
        ((cvqcPrivate7_framePairs bits.reverse).map inEq.symm ++ S dst))) (bits.length+1)
  induction bits generalizing S with
  | nil =>
    apply cvqcPrivate7_singleStep
    rw [cvqcPrivate7_foldFrame_step A inEq outEq src again done hProg]
    change (some (match S src' with | [] => _ | b :: bs => _)) = _
    rw [hBits]
    have hClear : Function.update S src' [] = S := by rw [← hBits,Function.update_eq_self]
    simp [cvqcPrivate7_framePairs,hClear,Function.update_eq_self]
  | cons b bits ih =>
    let U := Function.update (Function.update S src' bits) dst (inEq.symm true :: inEq.symm b :: S dst)
    have hStep : cvqcPrivate7_FRun A inEq outEq (cvqcPrivate7_moveCfg again A.initialState S) (cvqcPrivate7_moveCfg again A.initialState U) 1 := by
      apply cvqcPrivate7_singleStep
      rw [cvqcPrivate7_foldFrame_step A inEq outEq src again done hProg]
      change (some (match S src' with | [] => _ | b :: bs => _)) = _
      rw [hBits]
    have hSrc : U src' = bits := by simp [U]
    have hDst : U dst = inEq.symm true :: inEq.symm b :: S dst := Function.update_self dst _ _
    have hTail := ih U hSrc
    have hClear : Function.update U src' [] =
        Function.update (Function.update S src' []) dst (inEq.symm true :: inEq.symm b :: S dst) := by
      dsimp only [U]
      rw [Function.update_comm hNe,Function.update_idem]
    rw [hClear,hDst,Function.update_idem] at hTail
    simpa [cvqcPrivate7_framePairs,List.flatMap_append,List.map_append,List.reverse_cons,List.append_assoc,Nat.add_comm 1]
      using cvqcPrivate7_appendRun hStep hTail

private def cvqcPrivate7_foldPrepareRun (record state source : Str) :
    cvqcPrivate7_FRun A inEq outEq (cvqcPrivate7_live A .prepare source record.reverse state.reverse)
      (cvqcPrivate7_subconfig A source [] (initList A ((tup [record,state]).map inEq.symm))) (state.length+record.length+4) := by
  let empty : ∀ k, List (A.Γ k) := fun _ => []
  let worker (w : Str) : ∀ k, List (A.Γ k) := Function.update empty A.k₀ (w.map inEq.symm)
  let cd (l : cvqcPrivate7_Stage) (w recordCodes stateCodes : Str) := cvqcPrivate7_cfg A l (worker w) source recordCodes stateCodes []
  let stateCode := selfDelim state
  have hStart : cvqcPrivate7_FRun A inEq outEq (cvqcPrivate7_live A .prepare source record.reverse state.reverse)
      (cd .frameState [false] record.reverse state.reverse) 1 := by
    apply cvqcPrivate7_singleStep
    change some (stepAux (cvqcPrivate7_foldDelimiter A inEq .frameState) (A.initialState,none)
      (cvqcPrivate7_store A empty source record.reverse state.reverse [])) = _
    simp [cvqcPrivate7_foldDelimiter,stepAux,cvqcPrivate7_update_inner,cvqcPrivate7_store,cd,worker,empty,cvqcPrivate7_cfg,cvqcPrivate7_moveCfg]
  have hState : cvqcPrivate7_FRun A inEq outEq (cd .frameState [false] record.reverse state.reverse)
      (cd .separator stateCode record.reverse []) (state.length+1) := by
    let S := cvqcPrivate7_store A (worker [false]) source record.reverse state.reverse []
    have hRun := cvqcPrivate7_foldFrame_run A inEq outEq .reversed (.inr .frameState) (.inr .separator)
      rfl state.reverse S rfl
    have hStore : Function.update (Function.update S (.inr .reversed) []) (.inl A.k₀)
        ((cvqcPrivate7_framePairs state.reverse.reverse).map inEq.symm ++ S (.inl A.k₀)) =
        cvqcPrivate7_store A (worker stateCode) source record.reverse [] [] := by
      dsimp only [S]
      rw [cvqcPrivate7_update_reversed,cvqcPrivate7_update_inner]
      simp only [List.reverse_reverse,worker,cvqcPrivate7_store,Function.update_self,Function.update_idem,stateCode,
        cvqcPrivate7_framePairs,selfDelim,List.map_append,List.map_cons,List.map_nil]
    simpa only [hStore,S,cd,cvqcPrivate7_cfg,List.length_reverse] using hRun
  have hSeparator : cvqcPrivate7_FRun A inEq outEq (cd .separator stateCode record.reverse [])
      (cd .frameRecord (false :: stateCode) record.reverse []) 1 := by
    apply cvqcPrivate7_singleStep
    change some (stepAux (cvqcPrivate7_foldDelimiter A inEq .frameRecord) (A.initialState,none)
      (cvqcPrivate7_store A (worker stateCode) source record.reverse [] [])) = _
    simp [cvqcPrivate7_foldDelimiter,stepAux,cvqcPrivate7_update_inner,cvqcPrivate7_store,cd,worker,empty,cvqcPrivate7_cfg,cvqcPrivate7_moveCfg,Function.update_idem]
  have hRecord : cvqcPrivate7_FRun A inEq outEq (cd .frameRecord (false :: stateCode) record.reverse [])
      (cvqcPrivate7_subconfig A source [] (initList A ((tup [record,state]).map inEq.symm))) (record.length+1) := by
    let S := cvqcPrivate7_store A (worker (false :: stateCode)) source record.reverse [] []
    have hRun := cvqcPrivate7_foldFrame_run A inEq outEq .field (.inr .frameRecord) (.inl A.main)
      rfl record.reverse S rfl
    have hStore : Function.update (Function.update S (.inr .field) []) (.inl A.k₀)
        ((cvqcPrivate7_framePairs record.reverse.reverse).map inEq.symm ++ S (.inl A.k₀)) =
        cvqcPrivate7_store A (initList A ((tup [record,state]).map inEq.symm)).stk source [] [] [] := by
      dsimp only [S]
      rw [cvqcPrivate7_update_field,cvqcPrivate7_update_inner,cvqcPrivate7_init_stacks]
      simp only [List.reverse_reverse,worker,cvqcPrivate7_store,Function.update_self,Function.update_idem,stateCode,
        cvqcPrivate7_framePairs,selfDelim,tup,List.flatMap_cons,List.flatMap_nil,List.map_append,List.map_cons,List.map_nil,
        List.append_nil,List.append_assoc,List.singleton_append]
      rfl
    simpa only [hStore,S,cd,cvqcPrivate7_cfg,List.length_reverse,cvqcPrivate7_subconfig,cvqcPrivate7_moveCfg,initList,Option.elim] using hRun
  have h := cvqcPrivate7_appendRun (cvqcPrivate7_appendRun (cvqcPrivate7_appendRun hStart hState) hSeparator) hRecord
  have hTime : 1+(state.length+1)+1+(record.length+1) = state.length+record.length+4 := by omega
  rwa [hTime] at h

private def cvqcPrivate7_foldReadOne (w source field rev : Str) :
    cvqcPrivate7_FRun A inEq outEq (cvqcPrivate7_live A .read (selfDelim w ++ source) field rev)
      (cvqcPrivate7_live A .prepare source (w.reverse ++ field) rev) (w.length+1) :=
  cvqcPrivate7_readOneWith A (cvqcPrivate7_foldProgram A inEq outEq) rfl w source field rev

private def cvqcPrivate7_foldCollectRun (w source : Str) :
    cvqcPrivate7_FRun A inEq outEq (cvqcPrivate7_subconfig A source [] (haltList A (w.map outEq.symm)))
      (cvqcPrivate7_live A .read source [] w.reverse) (w.length+1) := by
  simpa only [List.append_nil] using cvqcPrivate7_collectRunWith A outEq (cvqcPrivate7_foldProgram A inEq outEq) rfl w source []

private def cvqcPrivate7_foldFinishRun (out : Str) :
    cvqcPrivate7_FRun A inEq outEq (cvqcPrivate7_live A .read [] [] out.reverse) (cvqcPrivate7_final A out) (out.length+3) :=
  cvqcPrivate7_finishRunWith A (cvqcPrivate7_foldProgram A inEq outEq) rfl rfl rfl out

private theorem cvqcPrivate7_foldStep_lift (source : Str) (c c' : A.Cfg) (hc : A.step c = some c') :
    TM2.step (cvqcPrivate7_foldProgram A inEq outEq) (cvqcPrivate7_subconfig A source [] c) =
      some (cvqcPrivate7_subconfig A source [] c') := by
  rcases c with ⟨(_ | l),s,F⟩
  · simp [FinTM2.step] at hc
  · change some (stepAux (A.m l) s F) = _ at hc
    obtain rfl := Option.some.inj hc
    exact congrArg some (cvqcPrivate7_stepAux_lift A (A.m l) s F source [])

private def cvqcPrivate7_foldBudget (p : Polynomial ℕ) (L B : ℕ) : ℕ :=
  2*L+2*B+6+p.eval (2*(L+B)+2)

private noncomputable def cvqcPrivate7_foldRecordRun {f : Str → Str}
    (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (record state source : Str) (L B : ℕ)
    (hRecord : record.length ≤ L) (hState : state.length ≤ B)
    (hOut : (f (tup [record,state])).length ≤ B) :
    cvqcPrivate7_FRun F.tm F.inputAlphabet F.outputAlphabet
      (cvqcPrivate7_live F.tm .read (selfDelim record ++ source) [] state.reverse)
      (cvqcPrivate7_live F.tm .read source [] (f (tup [record,state])).reverse) (cvqcPrivate7_foldBudget F.time L B) := by
  let A := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let input := tup [record,state]
  let out := f input
  have hEval := F.outputsFun input
  have hMain := cvqcPrivate7_simulate (cvqcPrivate7_subconfig A source []) (cvqcPrivate7_foldStep_lift A a b source) hEval
  have hRead := cvqcPrivate7_foldReadOne A a b record source [] state.reverse
  rw [List.append_nil] at hRead
  have hCollect := cvqcPrivate7_foldCollectRun A a b out source
  have h := cvqcPrivate7_appendRun (cvqcPrivate7_appendRun (cvqcPrivate7_appendRun hRead (cvqcPrivate7_foldPrepareRun A a b record state source)) hMain) hCollect
  have hInput : input.length ≤ 2*(L+B)+2 := by
    simp only [input,tup,List.flatMap_cons,List.flatMap_nil,List.append_nil,List.length_append,cvqcPrivate7_framed_length]
    omega
  have hTime : F.time.eval input.length ≤ F.time.eval (2*(L+B)+2) := cvqcPrivate7_eval_monotone F.time hInput
  refine ⟨h.toEvalsTo,h.steps_le_m.trans ?_⟩
  unfold cvqcPrivate7_foldBudget
  change record.length+1+(state.length+record.length+4)+F.time.eval input.length+(out.length+1) ≤ _
  change out.length ≤ B at hOut
  omega

private def cvqcPrivate7_nextState (f : Str → Str) (state record : Str) : Str := f (tup [record,state])

private noncomputable def cvqcPrivate7_foldRecordsRun {f : Str → Str}
    (F : TM2ComputableInPolyTime (id : Str → Str) id f)
    (records : List Str) (state : Str) (L B : ℕ)
    (hRecord : ∀ w ∈ records, w.length ≤ L)
    (hStates : ∀ i ≤ records.length, ((records.take i).foldl (cvqcPrivate7_nextState f) state).length ≤ B) :
    cvqcPrivate7_FRun F.tm F.inputAlphabet F.outputAlphabet
      (cvqcPrivate7_live F.tm .read (tup records) [] state.reverse)
      (cvqcPrivate7_live F.tm .read [] [] (records.foldl (cvqcPrivate7_nextState f) state).reverse)
      (records.length*cvqcPrivate7_foldBudget F.time L B) := by
  induction records generalizing state with
  | nil =>
    simp only [tup,List.flatMap_nil,List.length_nil,Nat.zero_mul,List.foldl_nil]
    exact EvalsToInTime.refl _ _
  | cons r tail ih =>
    have hState : state.length ≤ B := hStates 0 (Nat.zero_le _)
    have hOut : (cvqcPrivate7_nextState f state r).length ≤ B := hStates 1 (by simp)
    have hFirst := cvqcPrivate7_foldRecordRun F r state (tup tail) L B (hRecord r List.mem_cons_self) hState hOut
    have hTail := ih (cvqcPrivate7_nextState f state r) (fun w hw => hRecord w (List.mem_cons_of_mem r hw))
      (fun i hi => hStates (i+1) (Nat.succ_le_succ hi))
    change cvqcPrivate7_FRun F.tm F.inputAlphabet F.outputAlphabet
      (cvqcPrivate7_live F.tm .read (selfDelim r ++ tup tail) [] state.reverse)
      (cvqcPrivate7_live F.tm .read [] [] (tail.foldl (cvqcPrivate7_nextState f) (cvqcPrivate7_nextState f state r)).reverse)
      ((tail.length+1)*cvqcPrivate7_foldBudget F.time L B)
    rw [Nat.add_mul,Nat.one_mul,Nat.add_comm]
    exact cvqcPrivate7_appendRun hFirst hTail

/-- Iterate a polynomial-time string transition over a framed tuple.
A polynomial bound on the states of each modeled prefix suffices. The
clocked wrapper gives a total polynomial-time string program even on
inputs outside the modeled family. -/
theorem boundedFoldl_polytime {D : Type} {f : Str → Str} (hF : PolyTimeComputable f)
    (records : D → List Str) (bound : Polynomial ℕ)
    (hBound : ∀ (d : D) (i : ℕ), i ≤ (records d).length →
      (((records d).take i).foldl (fun s r => f (tup [r,s])) []).length ≤
        bound.eval (tup (records d)).length) :
    ∃ g : Str → Str, PolyTimeComputable g ∧ ∀ d : D,
      g (tup (records d)) = (records d).foldl (fun s r => f (tup [r,s])) [] := by
  obtain ⟨F⟩ := hF
  let A := F.tm
  let a := F.inputAlphabet
  let b := F.outputAlphabet
  let p := F.time
  let input (d : D) := tup (records d)
  let output (d : D) := (records d).foldl (cvqcPrivate7_nextState f) []
  let size := Polynomial.X + bound
  let time := Polynomial.X*(2*size+6+p.comp (2*size+2))+bound+3
  obtain ⟨k,degree,hClockBound⟩ := cvqcPrivate7_polynomial_clock time
  have hClock (d : D) :
      ∃ t ≤ ((input d).length+k)^degree, ∃ c : cvqcPrivate7_MConfig A,
        (flip bind (TM2.step (cvqcPrivate7_foldProgram A a b)))^[t+1] (some (cvqcPrivate7_live A .read (input d) [] [])) = some c ∧
          c.l = none ∧ c.stk (.inr .output) = output d := by
    let L := (input d).length
    let B := bound.eval L
    obtain ⟨hNum,hRecords⟩ := cvqcPrivate7_tuple_length_bounds (records d)
    have hRun := cvqcPrivate7_foldRecordsRun F (records d) [] L B hRecords (hBound d)
    change cvqcPrivate7_FRun A a b (cvqcPrivate7_live A .read (input d) [] [])
      (cvqcPrivate7_live A .read [] [] (output d).reverse) ((records d).length*cvqcPrivate7_foldBudget p L B) at hRun
    have hDone := cvqcPrivate7_appendRun hRun (cvqcPrivate7_foldFinishRun A a b (output d))
    have hOut : (output d).length ≤ B := by
      have h := hBound d (records d).length le_rfl
      rw [List.take_length] at h
      exact h
    have hTime : (records d).length*cvqcPrivate7_foldBudget p L B + ((output d).length+3) ≤ time.eval L := by
      simp only [time,size,Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_X,
        Polynomial.eval_ofNat,Polynomial.eval_comp]
      change _ ≤ L*(2*(L+B)+6+p.eval (2*(L+B)+2))+B+3
      have hBudget : 2*(L+B)+6+p.eval (2*(L+B)+2) = cvqcPrivate7_foldBudget p L B := by
        unfold cvqcPrivate7_foldBudget
        omega
      rw [hBudget, Nat.add_assoc]
      exact Nat.add_le_add (Nat.mul_le_mul_right (cvqcPrivate7_foldBudget p L B) hNum) (Nat.add_le_add_right hOut 3)
    have hPositive : hDone.steps ≠ 0 := by
      intro hz
      have he := hDone.evals_in_steps
      rw [hz] at he
      cases Option.some.inj he
    obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hPositive
    have he := hDone.evals_in_steps
    rw [ht] at he
    have hSteps : hDone.steps ≤ ((input d).length+k)^degree :=
      hDone.steps_le_m.trans (hTime.trans (hClockBound L))
    rw [ht] at hSteps
    exact ⟨t,(Nat.le_succ t).trans hSteps,cvqcPrivate7_final A (output d),he,rfl,rfl⟩
  obtain ⟨g,hg,hs⟩ := QAlgorithms.DeWolf.clocked_tm2_polytime
    (K := cvqcPrivate7_MStack A) (Γ := cvqcPrivate7_MAlphabet A) (.inr .source) (.inr .output)
    (cvqcPrivate7_foldProgram A a b) (.inr .read) k degree (A.initialState,none) (Equiv.refl Bool) (Equiv.refl Bool)
    input output (by
      intro d
      have hId : (Equiv.refl Bool : Bool → Bool) = id := rfl
      have hInit : Function.update (fun k : cvqcPrivate7_MStack A => ([] : List (cvqcPrivate7_MAlphabet A k)))
          (.inr .source) (input d) = cvqcPrivate7_store A (fun _ => []) (input d) [] [] [] := by
        funext key
        rcases key with key | key
        · rfl
        · cases key <;> rfl
      simpa only [Equiv.refl_symm,hId,List.map_id,cvqcPrivate7_live,cvqcPrivate7_cfg,cvqcPrivate7_moveCfg,hInit] using hClock d)
  exact ⟨g,hg,hs⟩

end TupleMap

end QSampVerif.StackMachineComposition

namespace QAlgorithms.Complexity

open Turing

attribute [local instance] FinTM2.kFin FinTM2.ΛFin FinTM2.σFin FinTM2.Γk₀Fin

/-- Polynomial-time binary string functions are closed under sequential composition. -/
theorem PolyTimeComputable.comp {f g : Str → Str} (hG : PolyTimeComputable g)
    (hF : PolyTimeComputable f) : PolyTimeComputable (g ∘ f) := by
  obtain ⟨F⟩ := hF
  obtain ⟨G⟩ := hG
  exact ⟨QSampVerif.StackMachineComposition.computation F G⟩

/-- Polynomial-time binary string functions are closed under self-delimiting tuple pairing. -/
theorem PolyTimeComputable.tup2 {f g : Str → Str} (hF : PolyTimeComputable f)
    (hG : PolyTimeComputable g) : PolyTimeComputable (fun w => QSampVerif.tup [f w, g w]) := by
  obtain ⟨F⟩ := hF
  obtain ⟨G⟩ := hG
  exact ⟨QSampVerif.StackMachineComposition.Parallel.computation F G⟩

/-- The binary output of a finite-stack computation is bounded by its input size
and the maximum number of symbols written in all scheduled steps. -/
theorem PolyTimeComputable.output_length_polynomial {f : Str → Str} (hF : PolyTimeComputable f) :
    ∃ p : Polynomial ℕ, ∀ w, (f w).length ≤ p.eval w.length := by
  obtain ⟨F⟩ := hF
  refine ⟨Polynomial.X + Polynomial.C (E261Clock.pushMax F.tm.m) * F.time, fun w => ?_⟩
  have h := QSampVerif.StackMachineComposition.cvqcPrivate7_output_length_bound F.tm
    (w.map F.inputAlphabet.symm) ((f w).map F.outputAlphabet.symm) _ (F.outputsFun w)
  simpa using h

end QAlgorithms.Complexity

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_StringTransducers


set_option autoImplicit false

namespace QSampVerif.StringTransducers

open QAlgorithms.Complexity
open StateTransition Turing Turing.TM2
open QSampVerif.Steane.UnaryTM2
open QSampVerif.BinaryTM2 (transferExecution)

/-- Add fixed framing and replace each input bit by a fixed word. -/
def rewriteBits (header trailer : Str) (writeBit : Bool → Str) (input : Str) : Str :=
  header ++ input.flatMap writeBit ++ trailer

/-- Concatenate the fully read bits from a stream of self-delimiting fields. -/
def unpackTuple : Str → Str
  | [] => []
  | false :: rest => unpackTuple rest
  | true :: b :: rest => b :: unpackTuple rest
  | [true] => []

private theorem cvqcPrivate8_unpackTuple_append (field tail : Str) :
    unpackTuple (selfDelim field ++ tail) = field ++ unpackTuple tail := by
  induction field with
  | nil => rfl
  | cons bit field ih =>
    change bit :: unpackTuple (selfDelim field ++ tail) = _
    rw [ih]
    rfl

theorem unpackTuple_tup (fields : List Str) :
    unpackTuple (tup fields) = fields.flatten := by
  induction fields with
  | nil => rfl
  | cons field fields ih =>
    change unpackTuple (selfDelim field ++ tup fields) = field ++ fields.flatten
    rw [cvqcPrivate8_unpackTuple_append, ih]

private theorem cvqcPrivate8_unpackTuple_length (inWord : Str) : (unpackTuple inWord).length ≤ inWord.length := by
  induction inWord using List.twoStepInduction with
  | nil => simp [unpackTuple]
  | singleton x => cases x <;> simp [unpackTuple]
  | cons_cons x y xs ih ih₂ =>
    cases x <;> simp only [unpackTuple, List.length_cons]
    · have h := ih₂ y
      simp only [List.length_cons] at h
      omega
    · omega

private inductive cvqcPrivate8_Stack where
  | input | rev | output
  deriving DecidableEq

private instance cvqcPrivate8_instFintypeStack : Fintype cvqcPrivate8_Stack where
  elems := {.input, .rev, .output}
  complete k := by cases k <;> decide

private inductive cvqcPrivate8_Label where
  | start | scan | unpack | finish
  deriving DecidableEq

private instance cvqcPrivate8_instFintypeLabel : Fintype cvqcPrivate8_Label where
  elems := {.start, .scan, .unpack, .finish}
  complete l := by cases l <;> decide

private def cvqcPrivate8_writes (word : Str) : List (cvqcPrivate8_Stack × Bool) := word.map fun b => (.rev, b)

private def cvqcPrivate8_program (header trailer : Str) (writeBit : Bool → Str) : cvqcPrivate8_Label → Stmt cvqcPrivate8_Stack cvqcPrivate8_Label
  | .start => write (cvqcPrivate8_writes header) (jump .scan)
  | .scan => sweep .input (fun b => cvqcPrivate8_writes (writeBit b)) .scan (write (cvqcPrivate8_writes trailer) (jump .finish))
  | .unpack => onPop .input (fun lead =>
      if lead then onPop .input (fun b => write [(.rev, b)] (jump .unpack)) (jump .finish)
      else jump .unpack) (jump .finish)
  | .finish => sweep .rev (fun b => [(.output, b)]) .finish .halt

private abbrev cvqcPrivate8_Config := Cfg cvqcPrivate8_Stack cvqcPrivate8_Label
private abbrev cvqcPrivate8_Run (prog : cvqcPrivate8_Label → Stmt cvqcPrivate8_Stack cvqcPrivate8_Label) (a b : cvqcPrivate8_Config) (t : ℕ) :=
  EvalsToInTime (TM2.step prog) a (some b) t

private def cvqcPrivate8_store (input rev out : Str) : Stacks cvqcPrivate8_Stack
  | .input => input
  | .rev => rev
  | .output => out

private def cvqcPrivate8_final (out : Str) : cvqcPrivate8_Config := ⟨none, none, cvqcPrivate8_store [] [] out⟩

private theorem cvqcPrivate8_update_input (input rev out new : Str) :
    Function.update (cvqcPrivate8_store input rev out) .input new = cvqcPrivate8_store new rev out := by
  funext k
  cases k <;> rfl

private theorem cvqcPrivate8_deposit_writes (word input rev out : Str) :
    deposit (cvqcPrivate8_writes word) (cvqcPrivate8_store input rev out) = cvqcPrivate8_store input (word.reverse ++ rev) out := by
  funext k
  rw [deposit_apply]
  cases k <;> simp [cvqcPrivate8_writes, cvqcPrivate8_store, List.filterMap_map]

private def cvqcPrivate8_finishRun (header trailer : Str) (writeBit : Bool → Str) (rev : Str) :
    cvqcPrivate8_Run (cvqcPrivate8_program header trailer writeBit) (cfg .finish (cvqcPrivate8_store [] rev [])) (cvqcPrivate8_final rev.reverse)
      (rev.length + 1) := by
  let S := cvqcPrivate8_store [] rev []
  have h := transferExecution (cvqcPrivate8_program header trailer writeBit) cvqcPrivate8_Stack.rev cvqcPrivate8_Stack.output .finish
    .halt rfl (by decide) S
  have hSt : Function.update (Function.update S .rev []) .output
      ((S .rev).reverse ++ S .output) = cvqcPrivate8_store [] [] rev.reverse := by
    funext k
    cases k <;> simp [S, cvqcPrivate8_store]
  rwa [hSt] at h

private theorem cvqcPrivate8_rewriteCopies (input header : Str) (writeBit : Bool → Str) :
    deposit (input.flatMap fun bit => cvqcPrivate8_writes (writeBit bit))
        (Function.update (cvqcPrivate8_store input header.reverse []) .input []) =
      cvqcPrivate8_store [] ((input.flatMap writeBit).reverse ++ header.reverse) [] := by
  have hWrites : (input.flatMap fun bit => cvqcPrivate8_writes (writeBit bit)) = cvqcPrivate8_writes (input.flatMap writeBit) := by
    unfold cvqcPrivate8_writes
    rw [List.map_flatMap]
  rw [hWrites]
  have hSt : Function.update (cvqcPrivate8_store input header.reverse []) .input [] = cvqcPrivate8_store [] header.reverse [] :=
    funext fun k => by cases k <;> rfl
  rw [hSt, cvqcPrivate8_deposit_writes]

private theorem cvqcPrivate8_rewrittenLength (writeBit : Bool → Str) (l : Str) :
    (l.flatMap writeBit).length ≤ l.length * max (writeBit false).length (writeBit true).length := by
  induction l with
  | nil => simp
  | cons b bs ih =>
    have h : (writeBit b).length ≤ max (writeBit false).length (writeBit true).length := by
      cases b
      · exact le_max_left _ _
      · exact le_max_right _ _
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

private def cvqcPrivate8_rewriteRun (header trailer : Str) (writeBit : Bool → Str) (input : Str) :
    cvqcPrivate8_Run (cvqcPrivate8_program header trailer writeBit) (cfg .start (cvqcPrivate8_store input [] []))
      (cvqcPrivate8_final (rewriteBits header trailer writeBit input))
      ((header.length + trailer.length + 3 + max (writeBit false).length (writeBit true).length) *
        (input.length + 1)) := by
  let prog := cvqcPrivate8_program header trailer writeBit
  let S := cvqcPrivate8_store input header.reverse []
  let word := rewriteBits header trailer writeBit input
  have hStart : cvqcPrivate8_Run prog (cfg .start (cvqcPrivate8_store input [] [])) (cfg .scan S) 1 := by
    apply oneStep
    change some (stepAux (write (cvqcPrivate8_writes header) (jump cvqcPrivate8_Label.scan)) none _) = _
    rw [stepAux_write, stepAux_jump, cvqcPrivate8_deposit_writes]
    simp [S]
  have hRead := sweepExecution prog cvqcPrivate8_Stack.input (fun bit => cvqcPrivate8_writes (writeBit bit)) .scan
    (write (cvqcPrivate8_writes trailer) (jump .finish)) rfl (by
      intro bit letter hLetter
      obtain ⟨value, _, rfl⟩ := List.mem_map.mp hLetter
      change cvqcPrivate8_Stack.rev ≠ cvqcPrivate8_Stack.input
      decide) S
  change cvqcPrivate8_Run prog (cfg .scan S) (stepAux (write (cvqcPrivate8_writes trailer) (jump .finish)) none
    (deposit (input.flatMap fun bit => cvqcPrivate8_writes (writeBit bit)) (Function.update S .input [])))
    (input.length + 1) at hRead
  rw [show S = cvqcPrivate8_store input header.reverse [] from rfl,
    cvqcPrivate8_rewriteCopies input header writeBit, stepAux_write, stepAux_jump, cvqcPrivate8_deposit_writes] at hRead
  have hStore : cvqcPrivate8_store [] (trailer.reverse ++ ((input.flatMap writeBit).reverse ++ header.reverse)) [] =
      cvqcPrivate8_store [] word.reverse [] := by
    simp [word, rewriteBits, List.reverse_append, List.append_assoc]
  rw [hStore] at hRead
  have hRun := thenRun (thenRun hStart hRead) (cvqcPrivate8_finishRun header trailer writeBit word.reverse)
  rw [List.reverse_reverse] at hRun
  apply weaken hRun
  have hBound := cvqcPrivate8_rewrittenLength writeBit input
  let n := input.length
  let m := max (writeBit false).length (writeBit true).length
  let c := header.length + trailer.length + 3
  have hCoeff : 1 + m ≤ c + m := by dsimp [c]; omega
  simp only [word, rewriteBits, List.length_reverse, List.length_append]
  change _ ≤ (c + m) * (n + 1)
  calc
    _ ≤ n + c + n * m := by dsimp [n, m, c]; omega
    _ = (1 + m) * n + c := by ring
    _ ≤ (c + m) * (n + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      exact Nat.add_le_add (Nat.mul_le_mul_right n hCoeff) (Nat.le_add_right _ _)

private theorem cvqcPrivate8_step_unpack (input rev : Str) :
    TM2.step (cvqcPrivate8_program [] [] (fun _ => [])) (cfg .unpack (cvqcPrivate8_store input rev [])) =
      some (match input with
        | [] | [true] => cfg .finish (cvqcPrivate8_store [] rev [])
        | false :: rest => cfg .unpack (cvqcPrivate8_store rest rev [])
        | true :: bit :: rest => cfg .unpack (cvqcPrivate8_store rest (bit :: rev) [])) := by
  change some (stepAux (cvqcPrivate8_program [] [] (fun _ => []) .unpack) none _) = _
  rw [cvqcPrivate8_program, stepAux_onPop]
  cases input with
  | nil => rfl
  | cons bit rest =>
    cases bit with
    | false =>
      change some (stepAux (jump cvqcPrivate8_Label.unpack) (some false)
        (Function.update (cvqcPrivate8_store (false :: rest) rev []) .input rest)) = _
      rw [cvqcPrivate8_update_input, stepAux_jump]
    | true =>
      change some (stepAux (onPop cvqcPrivate8_Stack.input
        (fun b => write [(.rev, b)] (jump cvqcPrivate8_Label.unpack)) (jump cvqcPrivate8_Label.finish)) (some true)
        (Function.update (cvqcPrivate8_store (true :: rest) rev []) .input rest)) = _
      rw [cvqcPrivate8_update_input, stepAux_onPop]
      cases rest with
      | nil => rfl
      | cons val tail =>
        change some (stepAux (write (cvqcPrivate8_writes [val]) (jump cvqcPrivate8_Label.unpack)) (some val)
          (Function.update (cvqcPrivate8_store (val :: tail) rev []) .input tail)) = _
        rw [cvqcPrivate8_update_input, stepAux_write, stepAux_jump, cvqcPrivate8_deposit_writes]
        rfl

private def cvqcPrivate8_unpackRun (input rev : Str) :
    cvqcPrivate8_Run (cvqcPrivate8_program [] [] (fun _ => [])) (cfg .unpack (cvqcPrivate8_store input rev []))
      (cfg .finish (cvqcPrivate8_store [] ((unpackTuple input).reverse ++ rev) [])) (input.length + 1) := by
  induction input using List.twoStepInduction generalizing rev with
  | nil =>
    apply oneStep
    rw [cvqcPrivate8_step_unpack]
    rfl
  | singleton bit =>
    have h : cvqcPrivate8_Run (cvqcPrivate8_program [] [] (fun _ => [])) (cfg .unpack (cvqcPrivate8_store [bit] rev []))
        (cfg .finish (cvqcPrivate8_store [] rev [])) 2 := by
      cases bit
      · have h₁ : cvqcPrivate8_Run (cvqcPrivate8_program [] [] (fun _ => [])) (cfg .unpack (cvqcPrivate8_store [false] rev []))
            (cfg .unpack (cvqcPrivate8_store [] rev [])) 1 := oneStep (cvqcPrivate8_step_unpack [false] rev)
        exact thenRun h₁ (oneStep (cvqcPrivate8_step_unpack [] rev))
      · exact weaken (oneStep (cvqcPrivate8_step_unpack [true] rev)) (by decide)
    cases bit <;> exact h
  | cons_cons lead bit rest ih ih₁ =>
    cases lead
    · have hStep : cvqcPrivate8_Run (cvqcPrivate8_program [] [] (fun _ => [])) (cfg .unpack (cvqcPrivate8_store (false :: bit :: rest) rev []))
          (cfg .unpack (cvqcPrivate8_store (bit :: rest) rev [])) 1 :=
        oneStep (cvqcPrivate8_step_unpack (false :: bit :: rest) rev)
      have h := thenRun hStep (ih₁ bit rev)
      simp only [unpackTuple, List.length_cons]
      exact weaken h (by simp only [List.length_cons]; omega)
    · have hStep : cvqcPrivate8_Run (cvqcPrivate8_program [] [] (fun _ => [])) (cfg .unpack (cvqcPrivate8_store (true :: bit :: rest) rev []))
          (cfg .unpack (cvqcPrivate8_store rest (bit :: rev) [])) 1 := oneStep (cvqcPrivate8_step_unpack (true :: bit :: rest) rev)
      have h := thenRun hStep (ih (bit :: rev))
      simp only [unpackTuple, List.reverse_cons, List.append_assoc, List.singleton_append, List.length_cons]
      exact weaken h (by omega)

private def cvqcPrivate8_machine (label : cvqcPrivate8_Label) (header trailer : Str) (writeBit : Bool → Str) : FinTM2 where
  K := cvqcPrivate8_Stack
  Γ _ := Bool
  k₀ := .input
  k₁ := .output
  Λ := cvqcPrivate8_Label
  main := label
  σ := Option Bool
  initialState := none
  m := cvqcPrivate8_program header trailer writeBit

private theorem cvqcPrivate8_init_machine (label : cvqcPrivate8_Label) (header trailer : Str) (writeBit : Bool → Str) (input : Str) :
    initList (cvqcPrivate8_machine label header trailer writeBit) input = cfg label (cvqcPrivate8_store input [] []) := by
  change (⟨some label, none, (initList (cvqcPrivate8_machine label header trailer writeBit) input).stk⟩ : cvqcPrivate8_Config) =
    ⟨some label, none, cvqcPrivate8_store input [] []⟩
  congr 1
  funext k
  cases k <;> rfl

private theorem cvqcPrivate8_halt_machine (label : cvqcPrivate8_Label) (header trailer : Str) (writeBit : Bool → Str) (out : Str) :
    haltList (cvqcPrivate8_machine label header trailer writeBit) out = cvqcPrivate8_final out := by
  change (⟨none, none, (haltList (cvqcPrivate8_machine label header trailer writeBit) out).stk⟩ : cvqcPrivate8_Config) =
    ⟨none, none, cvqcPrivate8_store [] [] out⟩
  congr 1
  funext k
  cases k <;> rfl

/-- Fixed framing and per-bit rewriting are linear-time string operations. -/
theorem rewriteBits_polytime (header trailer : Str) (writeBit : Bool → Str) :
    PolyTimeComputable (rewriteBits header trailer writeBit) := by
  let C := header.length + trailer.length + 3 + max (writeBit false).length (writeBit true).length
  refine ⟨{ tm := cvqcPrivate8_machine .start header trailer writeBit
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := Polynomial.C C * (Polynomial.X + 1)
            outputsFun := ?_ }⟩
  intro input
  change cvqcPrivate8_Run (cvqcPrivate8_program header trailer writeBit) (initList (cvqcPrivate8_machine .start header trailer writeBit) (input.map id))
    (haltList (cvqcPrivate8_machine .start header trailer writeBit) ((rewriteBits header trailer writeBit input).map id))
    ((Polynomial.C C * (Polynomial.X + 1)).eval input.length)
  simpa [id, cvqcPrivate8_init_machine, cvqcPrivate8_halt_machine, C] using cvqcPrivate8_rewriteRun header trailer writeBit input

theorem prepend_polytime (header : Str) : PolyTimeComputable (fun w => header ++ w) := by
  have h : rewriteBits header [] (fun b => [b]) = fun w => header ++ w := by
    funext w
    simp [rewriteBits]
  rw [← h]
  exact rewriteBits_polytime _ _ _

theorem selfDelim_polytime : PolyTimeComputable selfDelim := by
  have h : rewriteBits [] [false] (fun b => [true, b]) = selfDelim := rfl
  rw [← h]
  exact rewriteBits_polytime _ _ _

/-- A linear-time string map concatenates the fields of any encoded tuple. -/
theorem unpackTuple_polytime : PolyTimeComputable unpackTuple := by
  refine ⟨{ tm := cvqcPrivate8_machine .unpack [] [] (fun _ => [])
            inputAlphabet := Equiv.refl Bool
            outputAlphabet := Equiv.refl Bool
            time := 2 * (Polynomial.X + 1)
            outputsFun := ?_ }⟩
  intro input
  change cvqcPrivate8_Run (cvqcPrivate8_program [] [] (fun _ => [])) (initList (cvqcPrivate8_machine .unpack [] [] (fun _ => [])) (input.map id))
    (haltList (cvqcPrivate8_machine .unpack [] [] (fun _ => [])) ((unpackTuple input).map id))
    ((2 * (Polynomial.X + 1) : Polynomial ℕ).eval input.length)
  have hRead := cvqcPrivate8_unpackRun input []
  simp only [List.append_nil] at hRead
  have hRun := thenRun hRead (cvqcPrivate8_finishRun [] [] (fun _ => []) (unpackTuple input).reverse)
  rw [List.reverse_reverse] at hRun
  have hLen := cvqcPrivate8_unpackTuple_length input
  have h := weaken hRun (show _ ≤ 2 * (input.length + 1) from by
    simp only [List.length_reverse]
    omega)
  simpa [id, cvqcPrivate8_init_machine, cvqcPrivate8_halt_machine] using h

end QSampVerif.StringTransducers

namespace QAlgorithms.Complexity

/-- Concatenate the outputs of two polynomial-time functions on the same input. -/
theorem PolyTimeComputable.append {f g : Str → Str} (hF : PolyTimeComputable f)
    (hG : PolyTimeComputable g) : PolyTimeComputable (fun w => f w ++ g w) := by
  open QSampVerif QSampVerif.StringTransducers in
  have h : unpackTuple ∘ (fun w => tup [f w, g w]) = fun w => f w ++ g w := by
    funext w
    simp [unpackTuple_tup]
  rw [← h]
  exact QSampVerif.StringTransducers.unpackTuple_polytime.comp (hF.tup2 hG)

end QAlgorithms.Complexity

end

section
-- LeanCVQC source module Theorems.Lem_QSampVerif_FiniteStackAlphabet


set_option autoImplicit false

namespace QSampVerif.FiniteStackAlphabet

open Turing Turing.TM2

noncomputable section

attribute [local instance] FinTM2.σFin FinTM2.ΛFin

variable {tm : FinTM2}

noncomputable local instance (k : tm.K) : DecidableEq (tm.Γ k) := Classical.decEq _

/-- All symbols pushed by a statement, including both branches and every possible
finite local state at each push. -/
noncomputable def statementSymbols : TM2.Stmt tm.Γ tm.Λ tm.σ → ∀ k, Finset (tm.Γ k)
  | .push j f q, k =>
    statementSymbols q k ∪ (if h : j = k then Finset.univ.image (fun v => h ▸ f v) else ∅)
  | .peek _ _ q, k | .pop _ _ q, k | .load _ q, k => statementSymbols q k
  | .branch _ q₁ q₂, k => statementSymbols q₁ k ∪ statementSymbols q₂ k
  | .goto _, _ | .halt, _ => ∅

/-- It suffices for a restricted alphabet to contain the values of each push. -/
def Fits (A : ∀ k, Finset (tm.Γ k)) : TM2.Stmt tm.Γ tm.Λ tm.σ → Prop
  | .push k f q => (∀ v, f v ∈ A k) ∧ Fits A q
  | .peek _ _ q | .pop _ _ q | .load _ q => Fits A q
  | .branch _ q₁ q₂ => Fits A q₁ ∧ Fits A q₂
  | .goto _ | .halt => True

private theorem cvqcPrivate9_fits_mono {A B : ∀ k, Finset (tm.Γ k)}
    (h : ∀ k, A k ⊆ B k) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) : Fits A q → Fits B q := by
  induction q with
  | push k f q ih => exact fun hA => ⟨fun v => h k (hA.1 v), ih hA.2⟩
  | pop _ _ _ ih | peek _ _ _ ih | load _ _ ih => exact ih
  | branch _ _ _ ih₁ ih₂ => exact fun hA => ⟨ih₁ hA.1, ih₂ hA.2⟩
  | goto _ | halt => exact id

private theorem cvqcPrivate9_fits_statementSymbols (q : TM2.Stmt tm.Γ tm.Λ tm.σ) : Fits (statementSymbols q) q := by
  induction q with
  | push k f q ih =>
    refine ⟨fun v => ?_, cvqcPrivate9_fits_mono (fun j => Finset.subset_union_left) q ih⟩
    simp only [statementSymbols, Finset.mem_union]
    exact .inr (Finset.mem_image_of_mem _ (Finset.mem_univ v))
  | pop _ _ _ ih | peek _ _ _ ih | load _ _ ih => exact ih
  | branch _ q₁ q₂ ih₁ ih₂ =>
    exact ⟨cvqcPrivate9_fits_mono (fun j => Finset.subset_union_left) q₁ ih₁,
      cvqcPrivate9_fits_mono (fun j => Finset.subset_union_right) q₂ ih₂⟩
  | goto _ | halt => trivial

/-- Every symbol reachable from a stack whose initial contents lie in the seed is
in the finite set obtained by adding the machine's possible writes. -/
noncomputable def pool (tm : FinTM2) (seed : ∀ k, Finset (tm.Γ k)) (k : tm.K) : Finset (tm.Γ k) :=
  seed k ∪ Finset.univ.biUnion (fun l => statementSymbols (tm.m l) k)

theorem seed_subset_pool (tm : FinTM2) (seed : ∀ k, Finset (tm.Γ k)) (k : tm.K) :
    seed k ⊆ pool tm seed k := Finset.subset_union_left

theorem fits_pool (tm : FinTM2) (seed : ∀ k, Finset (tm.Γ k)) (l : tm.Λ) :
    Fits (pool tm seed) (tm.m l) := by
  apply cvqcPrivate9_fits_mono _ _ (cvqcPrivate9_fits_statementSymbols (tm.m l))
  intro k x hx
  exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨l, Finset.mem_univ l, hx⟩)

/-- A finite alphabet represented by a finite set of symbols of the original machine. -/
abbrev Restricted (A : ∀ k, Finset (tm.Γ k)) (k : tm.K) := {x : tm.Γ k // x ∈ A k}

/-- The program keeps its finite labels and local state, and uses finite subtypes
for its stack symbols. Reads send each symbol to its original value. -/
def restrict (A : ∀ k, Finset (tm.Γ k)) :
    (q : TM2.Stmt tm.Γ tm.Λ tm.σ) → Fits A q → TM2.Stmt (Restricted A) tm.Λ tm.σ
  | .push k f q, h => .push k (fun v => ⟨f v, h.1 v⟩) (restrict A q h.2)
  | .peek k f q, h => .peek k (fun v b => f v (b.map Subtype.val)) (restrict A q h)
  | .pop k f q, h => .pop k (fun v b => f v (b.map Subtype.val)) (restrict A q h)
  | .load f q, h => .load f (restrict A q h)
  | .branch f q₁ q₂, h => .branch f (restrict A q₁ h.1) (restrict A q₂ h.2)
  | .goto f, _ => .goto f
  | .halt, _ => .halt

private def cvqcPrivate9_eraseStacks (A : ∀ k, Finset (tm.Γ k)) (S : ∀ k, List (Restricted A k)) :
    ∀ k, List (tm.Γ k) := fun k => (S k).map Subtype.val

private theorem cvqcPrivate9_eraseStacks_update (A : ∀ k, Finset (tm.Γ k)) (S : ∀ k, List (Restricted A k))
    (k : tm.K) (xs : List (Restricted A k)) :
    cvqcPrivate9_eraseStacks A (Function.update S k xs) = Function.update (cvqcPrivate9_eraseStacks A S) k (xs.map Subtype.val) := by
  funext j
  by_cases hj : j = k
  · subst j
    simp [cvqcPrivate9_eraseStacks]
  · simp [cvqcPrivate9_eraseStacks, Function.update_of_ne hj]

/-- Forget the restriction on the alphabet, preserving symbols, order, state and labels. -/
def erase (A : ∀ k, Finset (tm.Γ k)) (cfg : TM2.Cfg (Restricted A) tm.Λ tm.σ) : tm.Cfg :=
  ⟨cfg.l, cfg.var, cvqcPrivate9_eraseStacks A cfg.stk⟩

theorem erase_stepAux (A : ∀ k, Finset (tm.Γ k)) (q : TM2.Stmt tm.Γ tm.Λ tm.σ) (h : Fits A q) (v : tm.σ)
    (S : ∀ k, List (Restricted A k)) :
    erase A (TM2.stepAux (restrict A q h) v S) = TM2.stepAux q v (cvqcPrivate9_eraseStacks A S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [restrict, TM2.stepAux]
    rw [ih, cvqcPrivate9_eraseStacks_update]
    rfl
  | peek k f q ih =>
    simp only [restrict, TM2.stepAux]
    rw [ih h]
    simp only [cvqcPrivate9_eraseStacks, List.head?_map]
    rfl
  | pop k f q ih =>
    simp only [restrict, TM2.stepAux]
    rw [ih h, cvqcPrivate9_eraseStacks_update]
    simp only [cvqcPrivate9_eraseStacks, List.head?_map, List.map_tail]
    rfl
  | load f q ih => exact ih _ _ _
  | branch f q₁ q₂ ih₁ ih₂ =>
    cases he : f v with
    | false => simpa only [restrict, TM2.stepAux, he, Bool.cond_false] using ih₂ h.2 v S
    | true => simpa only [restrict, TM2.stepAux, he, Bool.cond_true] using ih₁ h.1 v S
  | goto f | halt => rfl

/-- On each step, forgetting the finite subtype gives the exact original transition. -/
theorem erase_step (A : ∀ k, Finset (tm.Γ k)) (h : ∀ l, Fits A (tm.m l))
    (cfg : TM2.Cfg (Restricted A) tm.Λ tm.σ) :
    (TM2.step (fun l => restrict A (tm.m l) (h l)) cfg).map (erase A) = tm.step (erase A cfg) := by
  rcases cfg with ⟨l, v, S⟩
  cases l with
  | none => rfl
  | some l =>
    change some (erase A (TM2.stepAux (restrict A (tm.m l) (h l)) v S)) = _
    exact congrArg some (erase_stepAux A (tm.m l) (h l) v S)

theorem erase_injective (A : ∀ k, Finset (tm.Γ k)) : Function.Injective (erase A) := by
  rintro ⟨l, v, S⟩ ⟨l', v', S'⟩ h
  have hLabel : l = l' := congrArg (fun c : tm.Cfg => c.l) h
  have hState : v = v' := congrArg (fun c : tm.Cfg => c.var) h
  have hS : S = S' := by
    funext k
    apply (List.map_injective_iff (f := Subtype.val)).mpr Subtype.val_injective
    exact congrArg (fun c : tm.Cfg => c.stk k) h
  cases hLabel
  cases hState
  cases hS
  rfl

@[instance_reducible] private def cvqcPrivate9_finiteAlphabet (A : ∀ k, Finset (tm.Γ k)) (k : tm.K) : Fintype (Restricted A k) :=
  Fintype.ofFinset (A k) fun _ => Iff.rfl

private def cvqcPrivate9_transportStep (A : ∀ k, Finset (tm.Γ k)) (h : ∀ l, Fits A (tm.m l)) :=
  TM2.step (fun l => restrict A (tm.m l) (h l))

private theorem cvqcPrivate9_erase_iterate (A : ∀ k, Finset (tm.Γ k)) (h : ∀ l, Fits A (tm.m l)) (t : ℕ)
    (a : Option (TM2.Cfg (Restricted A) tm.Λ tm.σ)) :
    ((flip bind (cvqcPrivate9_transportStep A h))^[t] a).map (erase A) =
      (flip bind tm.step)^[t] (a.map (erase A)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← ih]
    generalize (flip bind (cvqcPrivate9_transportStep A h))^[t] a = b
    cases b with
    | none => rfl
    | some cfg => exact erase_step A h cfg

/-- A restriction simulates the original bounded execution with the same number
of steps whenever the initial and terminal configurations are represented. -/
def restrictExecution (A : ∀ k, Finset (tm.Γ k)) (h : ∀ l, Fits A (tm.m l))
    (a b : TM2.Cfg (Restricted A) tm.Λ tm.σ) (t : ℕ)
    (run : StateTransition.EvalsToInTime tm.step (erase A a) (some (erase A b)) t) :
    StateTransition.EvalsToInTime (cvqcPrivate9_transportStep A h) a (some b) t := by
  refine ⟨⟨run.steps, ?_⟩, run.steps_le_m⟩
  apply Option.map_injective (erase_injective A)
  exact (cvqcPrivate9_erase_iterate A h run.steps (some a)).trans run.evals_in_steps

private def cvqcPrivate9_boolSymbols (M : TM2ComputableAux Bool Bool) (k : M.tm.K) : Finset (M.tm.Γ k) :=
  (if h : M.tm.k₀ = k then Finset.univ.image (fun b => h ▸ M.inputAlphabet.symm b) else ∅) ∪
    (if h : M.tm.k₁ = k then Finset.univ.image (fun b => h ▸ M.outputAlphabet.symm b) else ∅)

private abbrev cvqcPrivate9_boolPool (M : TM2ComputableAux Bool Bool) := pool M.tm (cvqcPrivate9_boolSymbols M)

private theorem cvqcPrivate9_input_mem (M : TM2ComputableAux Bool Bool) (x : M.tm.Γ M.tm.k₀) :
    x ∈ cvqcPrivate9_boolPool M M.tm.k₀ := by
  apply seed_subset_pool M.tm (cvqcPrivate9_boolSymbols M) M.tm.k₀
  simp only [cvqcPrivate9_boolSymbols, Finset.mem_union]
  left
  exact Finset.mem_image.mpr ⟨M.inputAlphabet x, Finset.mem_univ _, M.inputAlphabet.symm_apply_apply x⟩

private theorem cvqcPrivate9_output_mem (M : TM2ComputableAux Bool Bool) (x : M.tm.Γ M.tm.k₁) :
    x ∈ cvqcPrivate9_boolPool M M.tm.k₁ := by
  apply seed_subset_pool M.tm (cvqcPrivate9_boolSymbols M) M.tm.k₁
  simp only [cvqcPrivate9_boolSymbols, Finset.mem_union]
  right
  exact Finset.mem_image.mpr ⟨M.outputAlphabet x, Finset.mem_univ _, M.outputAlphabet.symm_apply_apply x⟩

private def cvqcPrivate9_restrictEquiv {α : Type} {A : Finset α} (e : α ≃ Bool) (h : ∀ x, x ∈ A) :
    {x : α // x ∈ A} ≃ Bool where
  toFun x := e x.val
  invFun b := ⟨e.symm b, h _⟩
  left_inv x := by ext; exact e.symm_apply_apply x.val
  right_inv b := e.apply_symm_apply b

private def cvqcPrivate9_finiteMachine (M : TM2ComputableAux Bool Bool) : FinTM2 where
  K := M.tm.K
  kDecidableEq := M.tm.kDecidableEq
  kFin := M.tm.kFin
  k₀ := M.tm.k₀
  k₁ := M.tm.k₁
  Γ := Restricted (cvqcPrivate9_boolPool M)
  Λ := M.tm.Λ
  main := M.tm.main
  ΛFin := M.tm.ΛFin
  σ := M.tm.σ
  initialState := M.tm.initialState
  σFin := M.tm.σFin
  Γk₀Fin := cvqcPrivate9_finiteAlphabet (cvqcPrivate9_boolPool M) M.tm.k₀
  m l := restrict (cvqcPrivate9_boolPool M) (M.tm.m l) (fits_pool _ _ l)

/-- Restrict every work stack to its finite alphabet, keeping the input and output
identifications with bits unchanged. -/
def finiteAux (M : TM2ComputableAux Bool Bool) : TM2ComputableAux Bool Bool where
  tm := cvqcPrivate9_finiteMachine M
  inputAlphabet := cvqcPrivate9_restrictEquiv M.inputAlphabet (cvqcPrivate9_input_mem M)
  outputAlphabet := cvqcPrivate9_restrictEquiv M.outputAlphabet (cvqcPrivate9_output_mem M)

/-- Every machine produced by finite alphabet normalization has finite work stacks' alphabets. -/
@[instance_reducible] def finiteAuxAlphabet (M : TM2ComputableAux Bool Bool) (k : (finiteAux M).tm.K) :
    Fintype ((finiteAux M).tm.Γ k) := cvqcPrivate9_finiteAlphabet (cvqcPrivate9_boolPool M) k

private theorem cvqcPrivate9_init_input (M : FinTM2) (w : List (M.Γ M.k₀)) :
    (initList M w).stk M.k₀ = w := by
  simp [initList]

private theorem cvqcPrivate9_halt_output (M : FinTM2) (w : List (M.Γ M.k₁)) :
    (haltList M w).stk M.k₁ = w := by
  simp [haltList]

private theorem cvqcPrivate9_erase_input (M : TM2ComputableAux Bool Bool) (w : List Bool) :
    erase (cvqcPrivate9_boolPool M) (initList (finiteAux M).tm (w.map (finiteAux M).inputAlphabet.invFun)) =
      initList M.tm (w.map M.inputAlphabet.invFun) := by
  change TM2.Cfg.mk (some M.tm.main) M.tm.initialState (cvqcPrivate9_eraseStacks (cvqcPrivate9_boolPool M) _) = _
  congr 1
  funext k
  by_cases h : k = M.tm.k₀
  · subst k
    change List.map Subtype.val ((initList (finiteAux M).tm _).stk (finiteAux M).tm.k₀) =
      (initList M.tm _).stk M.tm.k₀
    rw [cvqcPrivate9_init_input (finiteAux M).tm, cvqcPrivate9_init_input M.tm]
    change List.map Subtype.val (w.map (fun b =>
      (⟨M.inputAlphabet.symm b, cvqcPrivate9_input_mem M _⟩ : Restricted (cvqcPrivate9_boolPool M) M.tm.k₀))) = _
    rw [List.map_map]
    rfl
  · simp [cvqcPrivate9_eraseStacks, initList, finiteAux, cvqcPrivate9_finiteMachine, h]

private theorem cvqcPrivate9_erase_output (M : TM2ComputableAux Bool Bool) (w : List Bool) :
    erase (cvqcPrivate9_boolPool M) (haltList (finiteAux M).tm (w.map (finiteAux M).outputAlphabet.invFun)) =
      haltList M.tm (w.map M.outputAlphabet.invFun) := by
  change TM2.Cfg.mk none M.tm.initialState (cvqcPrivate9_eraseStacks (cvqcPrivate9_boolPool M) _) = _
  congr 1
  funext k
  by_cases h : k = M.tm.k₁
  · subst k
    change List.map Subtype.val ((haltList (finiteAux M).tm _).stk (finiteAux M).tm.k₁) =
      (haltList M.tm _).stk M.tm.k₁
    rw [cvqcPrivate9_halt_output (finiteAux M).tm, cvqcPrivate9_halt_output M.tm]
    change List.map Subtype.val (w.map (fun b =>
      (⟨M.outputAlphabet.symm b, cvqcPrivate9_output_mem M _⟩ : Restricted (cvqcPrivate9_boolPool M) M.tm.k₁))) = _
    rw [List.map_map]
    rfl
  · simp [cvqcPrivate9_eraseStacks, haltList, finiteAux, cvqcPrivate9_finiteMachine, h]

/-- A polynomial-time witness over Boolean strings admits a machine with finite
alphabets on all stacks, with its original time polynomial. -/
def normalize {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id f) :
    TM2ComputableInPolyTime (id : List Bool → List Bool) id f where
  toTM2ComputableAux := finiteAux M.toTM2ComputableAux
  time := M.time
  outputsFun w := by
    apply restrictExecution (cvqcPrivate9_boolPool M.toTM2ComputableAux)
      (fits_pool _ _)
    rw [cvqcPrivate9_erase_input, cvqcPrivate9_erase_output]
    exact M.outputsFun w

/-- The value alphabets on all stacks of the normalized witness are finite. -/
@[instance_reducible] def normalizeAlphabet {f : List Bool → List Bool}
    (M : TM2ComputableInPolyTime (id : List Bool → List Bool) id f) (k : (normalize M).tm.K) :
    Fintype ((normalize M).tm.Γ k) := finiteAuxAlphabet M.toTM2ComputableAux k

end

end QSampVerif.FiniteStackAlphabet

end


