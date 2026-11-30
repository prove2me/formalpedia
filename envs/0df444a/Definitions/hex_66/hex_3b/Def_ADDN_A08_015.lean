-- Prove2me | Definitions.hex_66.hex_3b.Def_ADDN_A08_015
-- name    : ADDN_A08_015
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:33:31.697786+00:00
-- url     : https://prove2.me/theorems/663bd91e-1c28-581a-936d-ba655e3f7ba8
-- title:
--   ADDN library part A08_015
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackGaussianOutput`, `Counting.StackGaussianActualBounds`, `Counting.StackGaussianComplete`, `Counting.MachineGaussian`, `Counting.MachineGaussianInputBounds`, `Counting.GaussianSolverPolynomial`, `Counting.StackGaussianCanonicalCalls`, `Counting.StackGaussianLinearPrefix`, `Counting.StackGaussianLinearCheck`, `Counting.StackGaussianLinearReturn`, `Counting.StackGaussianLinearComplete`, `Counting.GaussianLinearSizes`, `Counting.GaussianLinearPolynomial`, `Counting.StackRealizabilityRoundScan` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A07_012`, `Definitions.Def_ADDN_A07_050`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_2a.hex_df.Def_ADDN_A07_012
import Definitions.hex_59.hex_ba.Def_ADDN_A07_050

section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def rhsRoles : Fin 13 ↪ Fin 53 := ⟨![37,1,2,3,42,5,6,7,8,9,52,11,12],by decide⟩
abbrev readRhs : Routine 51 := sequence initializeOuter (relocate GaussianRhs.extract rhsRoles)
abbrev successOutput : Routine 51 := sequence readRhs (pushBit 1 true)
abbrev formatOutput : Routine 51 := branchRead 45 successOutput (pushBit 1 false)
abbrev complete : Routine 51 := sequence generateInput formatOutput
def solutionStore {q : Nat} (state : GaussianState q) (output : List Bool) : Fin 53 → List Bool :=
  Function.update (Function.update (outerStore state q []) 37 []) 1 output
def encodedSolution {q : Nat} (state : GaussianState q) : List Bool :=
  (Encoding.optional Encoding.rationalRow).encode (if state.ok then some (List.ofFn state.system.rhs) else none)
def outputStore {q : Nat} (state : GaussianState q) : Fin 53 → List Bool :=
  if state.ok then solutionStore state (encodedSolution state)
  else Function.update (outerStore state q []) 1 (encodedSolution state)
def rhsCost {q : Nat} (system : RationalSystem q) : Nat :=
  5*q+3+2000*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+q+2)^2
theorem readRhs_executes {q : Nat} (state : GaussianState q) :
    ∃ time ≤ rhsCost state.system,
      Executes readRhs (outerStore state q []) time
        (solutionStore state (Encoding.rationalRow.encode (List.ofFn state.system.rhs))) := by
  have initialized := initializeOuter_executes state q
  obtain ⟨time,bounded,ran⟩ := GaussianRhs.extract_augmented state.system
  have extracted : Executes (relocate GaussianRhs.extract rhsRoles)
      (outerStore state q (List.replicate q true)) time
      (solutionStore state (Encoding.rationalRow.encode (List.ofFn state.system.rhs))) := by
    apply relocate_executes_frame GaussianRhs.extract rhsRoles _ _ _ _ time _ _ _ ran
    · funext r;fin_cases r <;>
        simp [rhsRoles,outerStore,stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,
          GaussianRhs.state,GaussianRhs.file]
    · intro r;fin_cases r <;>
        simp [solutionStore,rhsRoles,outerStore,stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,
          GaussianRhs.state,GaussianRhs.file]
    · intro r outside
      have matrix := outside 0
      have output := outside 1
      have counter := outside 10
      fin_cases r <;> simp_all [solutionStore,rhsRoles,outerStore]
  exact ⟨_,by dsimp only [rhsCost];omega,initialized.sequence extracted⟩
@[simp] theorem solutionStore_output {q : Nat} (state : GaussianState q) (output : List Bool) :
    solutionStore state output 1=output := by simp [solutionStore]
theorem successOutput_executes {q : Nat} (state : GaussianState q) :
    ∃ time ≤ rhsCost state.system+2,
      Executes successOutput (outerStore state q []) time
        (solutionStore state (true::Encoding.rationalRow.encode (List.ofFn state.system.rhs))) := by
  obtain ⟨time,bounded,ran⟩ := readRhs_executes state
  have pushed := pushBit_executes (1 : Fin 53) true
    (solutionStore state (Encoding.rationalRow.encode (List.ofFn state.system.rhs)))
  simp only [solutionStore_output] at pushed
  have result : Function.update (solutionStore state (Encoding.rationalRow.encode (List.ofFn state.system.rhs))) 1
      (true::Encoding.rationalRow.encode (List.ofFn state.system.rhs))=
      solutionStore state (true::Encoding.rationalRow.encode (List.ofFn state.system.rhs)) := by
    simp [solutionStore]
  rw [result] at pushed
  exact ⟨_,by omega,ran.sequence pushed⟩
theorem formatOutput_executes {q : Nat} (state : GaussianState q) :
    ∃ time ≤ rhsCost state.system+5,
      Executes formatOutput (outerStore state q []) time (outputStore state) := by
  cases active : state.ok with
  | false =>
    have pushed := pushBit_executes (1 : Fin 53) false (outerStore state q [])
    have result : false::outerStore state q [] 1=encodedSolution state := by
      simp [encodedSolution,active,Encoding.optional,outerStore,stateStore,ready,bank,MatrixAxpy.file,RowAxpy.file]
    rw [result] at pushed
    have branch := branchRead_executes (45 : Fin 53) successOutput (pushBit 1 false) false []
      (outerStore state q []) (Function.update (outerStore state q []) 1 (encodedSolution state)) 1
      (by simp [outerStore,stateStore,stateSaved,ready,bank,active]) pushed
    refine ⟨4,by omega,?_⟩
    simpa only [outputStore,active,Bool.false_eq_true,if_false] using branch
  | true =>
    obtain ⟨time,bounded,ran⟩ := successOutput_executes state
    have result : true::Encoding.rationalRow.encode (List.ofFn state.system.rhs)=encodedSolution state := by
      simp [encodedSolution,active,Encoding.optional]
    rw [result] at ran
    have branch := branchRead_executes (45 : Fin 53) successOutput (pushBit 1 false) true []
      (outerStore state q []) (solutionStore state (encodedSolution state)) time
      (by simp [outerStore,stateStore,stateSaved,ready,bank,active]) ran
    refine ⟨time+3,by omega,?_⟩
    simpa only [outputStore,active,if_true] using branch
@[simp] theorem outputStore_output {q : Nat} (state : GaussianState q) :
    outputStore state 1=encodedSolution state := by
  unfold outputStore
  split <;> simp [solutionStore]
theorem encodedSolution_solve {q : Nat} (system : RationalSystem q) :
    encodedSolution (StoredGaussian.runGaussian system)=
      (Encoding.optional Encoding.rationalRow).encode ((StoredGaussian.solve? system).map List.ofFn) := by
  rw [StoredGaussian.solve_eq_direct]
  unfold encodedSolution
  split <;> rfl
end Counting.StackMachine.GaussianBank
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianBank
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem GaussianBits
open DirectedCounting.GaussianGeneratorCompleteness
set_option maxRecDepth 10000
private theorem eliminateCount_as_rows {q : Nat} (pivot : Fin q) (start count : Nat) (state : GaussianState q) :
    ∃ rows : List (Fin q),StoredGaussian.eliminateCount pivot start count state=
      StoredGaussian.eliminateRows pivot rows state := by
  induction count generalizing start state with
  | zero => exact ⟨[],rfl⟩
  | succ count ih =>
    obtain ⟨rows,tail⟩ := ih (start+1) (StoredGaussian.eliminateAt pivot state start)
    change StoredGaussian.eliminateCount pivot (start+1) count (StoredGaussian.eliminateAt pivot state start)=_ at tail
    by_cases inside : start<q
    · let row : Fin q := ⟨start,inside⟩
      refine ⟨row::rows,?_⟩
      simpa only [StoredGaussian.eliminateCount,StoredGaussian.eliminateAt,inside,↓reduceDIte,
        StoredGaussian.eliminateRows,List.foldl_cons,row] using tail
    · refine ⟨rows,?_⟩
      simpa only [StoredGaussian.eliminateCount,StoredGaussian.eliminateAt,inside,↓reduceDIte] using tail
theorem successfulCost_bound {q : Nat} (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c,(original i c).natAbs ≤ M) (state : GaussianState q) (pivot row : Fin q)
    (invariant : RunInvariant original M pivot.val state) (active : state.ok=true)
    (found : findPivot? state.system pivot=some row) :
    successfulCost state pivot row ≤ successBudget q (intermediateBound q M) := by
  obtain ⟨permutation,basis⟩ := invariant.active_basis active
  have rowProperty := findPivot?_some_property state.system pivot row found
  let swapped := StoredGaussian.emit state (.swap pivot row)
  let nextPermutation := permutation ∘ Equiv.swap pivot row
  have swappedBasis : BasisInvariant original nextPermutation pivot.val swapped.system := by
    simpa only [swapped,StoredGaussian.emit_eq,GaussianState.emit,nextPermutation] using
      basis.swap original permutation pivot.val state.system pivot row (Nat.le_refl _) rowProperty.1
  have swappedBound := swappedBasis.system_bound original nextPermutation pivot.val swapped.system M bounded
  have value : swapped.system.coeff pivot pivot=state.system.coeff row pivot := swapped_pivot_value state pivot row
  have nonzero : swapped.system.coeff pivot pivot≠0 := by rw [value];exact rowProperty.2
  have swappedActive : swapped.ok=true := active
  have prefixBound : ∀ k ≤ q,SystemBound (intermediateBound q M)
      (StoredGaussian.eliminateCount pivot 0 k (normalizedState state pivot row)).system := by
    intro k _
    obtain ⟨rows,equal⟩ := eliminateCount_as_rows pivot 0 k (normalizedState state pivot row)
    rw [equal]
    have bound := actual_partial_pivot_bound original nextPermutation swapped pivot rows
      swappedBasis swappedActive nonzero M bounded
    simpa only [StoredGaussian.eliminateRows_eq,normalizedState,StoredGaussian.emit_eq,swapped] using bound
  have rowsBound := rowsCost_bound pivot 0 q (normalizedState state pivot row)
    (intermediateBound q M) (by omega) prefixBound
  have allBound : allRowsCost (normalizedState state pivot row) pivot ≤ allRowsBudget q (intermediateBound q M) := by
    dsimp only [allRowsCost,allRowsBudget]
    omega
  have swapBound := recordedSwapCost_bound state.system pivot row (intermediateBound q M) invariant.safe.current
  have scaleBound := recordedScaleCost_bound swapped.system pivot (intermediateBound q M) swappedBound
  dsimp only [successfulCost,successBudget]
  gcongr
  exact Nat.le_of_lt row.isLt
theorem pivotStepCost_bound {q : Nat} (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c,(original i c).natAbs ≤ M) (state : GaussianState q) (pivot : Fin q)
    (invariant : RunInvariant original M pivot.val state) :
    pivotStepCost state pivot ≤ pivotBudget q (intermediateBound q M) := by
  have matrix := augmentedMatrix_encoded_bound state.system (intermediateBound q M) invariant.safe.current
  change _ ≤ matrixBudget q (intermediateBound q M) at matrix
  have searchBound : searchCost state ≤ 50000*(matrixBudget q (intermediateBound q M)+q+1)^2 := by
    dsimp only [searchCost]
    gcongr
  cases active : state.ok with
  | false => simp only [pivotStepCost,active,Bool.false_eq_true,if_false,pivotBudget];omega
  | true =>
    cases found : findPivot? state.system pivot with
    | none =>
      simp only [pivotStepCost,active,if_true,activePivotCost,foundCost,found,pivotBudget]
      omega
    | some row =>
      have succeeded := successfulCost_bound original M bounded state pivot row invariant active found
      simp only [pivotStepCost,active,if_true,activePivotCost,foundCost,found,pivotBudget]
      omega
theorem pivotsCost_bound {q : Nat} (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c,(original i c).natAbs ≤ M) (start count : Nat) (state : GaussianState q)
    (invariant : RunInvariant original M start state) (inside : start+count ≤ q) :
    pivotsCost start count state ≤ count*(pivotBudget q (intermediateBound q M)+4)+1 := by
  induction count generalizing start state with
  | zero => simp [pivotsCost]
  | succ count ih =>
    let pivot : Fin q := ⟨start,by omega⟩
    have head := pivotStepCost_bound original M bounded state pivot invariant
    have nextInvariant : RunInvariant original M (start+1) (StoredGaussian.pivotAt state start) := by
      have next := pivotStep_runInvariant original M bounded state pivot invariant
      simpa only [←StoredGaussian.pivotStep_eq,←StoredGaussian.pivotAt_fin] using next
    have tail := ih (start+1) (StoredGaussian.pivotAt state start) nextInvariant (by omega)
    have costAt : pivotCostAt state start=pivotStepCost state pivot := by simp [pivotCostAt,pivot.isLt,pivot]
    simp only [pivotsCost,costAt,Nat.add_mul,Nat.one_mul]
    omega
def generatorBudget (q bits : Nat) : Nat :=
  2000*(matrixBudget q bits+1)^3+1+(5*q+3+(q*(pivotBudget q bits+4)+1))
theorem generateInput_integral {q : Nat} (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c,(original i c).natAbs ≤ M) :
    ∃ time ≤ generatorBudget q (intermediateBound q M),
      Routine.Executes generateInput
        (inputFile (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (integralSystem original))) [] [] [] []) time
        (outerStore (StoredGaussian.runGaussian (integralSystem original)) q []) := by
  have invariant := runInvariant_initial original M bounded
  have matrix := augmentedMatrix_encoded_bound (integralSystem original) (intermediateBound q M) invariant.safe.current
  change _ ≤ matrixBudget q (intermediateBound q M) at matrix
  have costs := pivotsCost_bound original M bounded 0 q ⟨integralSystem original,[],true⟩ invariant (by omega)
  obtain ⟨time,timeBound,ran⟩ := generateInput_executes (integralSystem original)
  refine ⟨time,timeBound.trans ?_,ran⟩
  dsimp only [generatorBudget]
  gcongr
end Counting.StackMachine.GaussianBank
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianBank
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem GaussianBits
def solverBudget (q bits : Nat) : Nat := generatorBudget q bits+1+
  (5*q+3+2000*(matrixBudget q bits+q+2)^2+5)
theorem complete_halts_integral {q : Nat} (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c,(original i c).natAbs ≤ M) :
    ∃ steps output,steps ≤ solverBudget q (intermediateBound q M) ∧
      HaltsAt complete.program (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (integralSystem original))) steps output ∧
      output.store 1=(Encoding.optional Encoding.rationalRow).encode
        ((StoredGaussian.solve? (integralSystem original)).map List.ofFn) := by
  obtain ⟨generateTime,generateBound,generated⟩ := generateInput_integral original M bounded
  obtain ⟨formatTime,formatBound,formatted⟩ := formatOutput_executes (StoredGaussian.runGaussian (integralSystem original))
  have invariant := runGaussian_safe original M bounded
  have matrix := augmentedMatrix_encoded_bound _ _ invariant.current
  rw [←StoredGaussian.runGaussian_eq] at matrix
  change _ ≤ matrixBudget q (intermediateBound q M) at matrix
  have finalBound : rhsCost (StoredGaussian.runGaussian (integralSystem original)).system ≤
      5*q+3+2000*(matrixBudget q (intermediateBound q M)+q+2)^2 := by
    dsimp only [rhsCost]
    gcongr
  obtain ⟨last,ran,halted,stored⟩ := generated.sequence formatted
  refine ⟨generateTime+1+formatTime,last,?_,⟨?_,halted⟩,?_⟩
  · dsimp only [solverBudget]
    omega
  · have initialEqual : initial complete.program
        (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (integralSystem original)))=
        ⟨0,inputFile (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (integralSystem original))) [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r;fin_cases r <;> simp [inputFile]
    rw [initialEqual]
    exact ran
  · rw [stored,outputStore_output,encodedSolution_solve]
end Counting.StackMachine.GaussianBank
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
open StackMachine.GaussianBank GaussianBits
def gaussianProgram : Program := StackMachine.Compiler.compile complete.program
theorem gaussian_integral_clean {q : Nat} (original : Augmented q ℤ) (M : Nat)
    (bounded : ∀ i c,(original i c).natAbs ≤ M) :
    ∃ time output,
      time ≤ 20*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (integralSystem original))).length+
        55+solverBudget q (intermediateBound q M))^2 ∧
      HaltsAt gaussianProgram (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (integralSystem original))) time output ∧
      output.tape.denotes=Turing.Tape.mk₁
        (((Encoding.optional Encoding.rationalRow).encode
          ((StoredGaussian.solve? (integralSystem original)).map List.ofFn)).map bitSymbol) := by
  obtain ⟨steps,last,boundedSteps,halted,stored⟩ := complete_halts_integral original M bounded
  obtain ⟨time,output,timeBound,executed,tape⟩ := StackMachine.Compiler.compile_halts halted
  refine ⟨time,output,timeBound.trans ?_,executed,?_⟩
  · change 20*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (integralSystem original))).length+
        51+steps+4)^2 ≤ _
    exact Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left (by omega) 2)
  · rw [stored] at tape
    exact tape
theorem gaussian_system_clean {q : Nat} (system : RationalSystem q) (M : Nat)
    (integral : ∀ row column,(augmented system row column).den=1)
    (bounded : ∀ row column,(augmented system row column).num.natAbs ≤ M) :
    ∃ time output,
      time ≤ 20*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+
        55+solverBudget q (intermediateBound q M))^2 ∧
      HaltsAt gaussianProgram (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) time output ∧
      output.tape.denotes=Turing.Tape.mk₁
        (((Encoding.optional Encoding.rationalRow).encode ((StoredGaussian.solve? system).map List.ofFn)).map bitSymbol) := by
  have result := gaussian_integral_clean (integerEntries system) M bounded
  simpa only [integralSystem_integerEntries system integral] using result
end Counting.Machine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
theorem augmented_entry_encoded_le {q : Nat} (system : RationalSystem q) (row : Fin q) (column : Option (Fin q)) :
    (Encoding.rational.encode (augmented system row column)).length ≤
      (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length := by
  have rowBound := Encoding.framedList_member_length_le Encoding.rationalRow (StoredGaussian.augmentedMatrix system)
    (StoredGaussian.augmentedRow system row) (List.mem_ofFn.mpr ⟨row,rfl⟩)
  have member : augmented system row column∈StoredGaussian.augmentedRow system row := by
    cases column with
    | none => simp [augmented,StoredGaussian.augmentedRow]
    | some column =>
      simp only [augmented,StoredGaussian.augmentedRow,List.mem_append,List.mem_ofFn,List.mem_singleton]
      exact Or.inl ⟨column,rfl⟩
  exact (StackMachine.RowScale.member_row_length_le _ _ member).trans rowBound
theorem augmented_dimension_le_input {q : Nat} (system : RationalSystem q) :
    q ≤ (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length := by
  simpa only [StoredGaussian.augmentedMatrix_length,Encoding.rationalMatrix] using
    Encoding.framedList_count_le Encoding.rationalRow (StoredGaussian.augmentedMatrix system)
theorem augmented_numerator_lt_input_power {q : Nat} (system : RationalSystem q) (row : Fin q) (column : Option (Fin q)) :
    (augmented system row column).num.natAbs <
      2^((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length) := by
  have encoded := augmented_entry_encoded_le system row column
  rw [Encoding.rational_length] at encoded
  apply Nat.size_le.mp
  omega
theorem intermediateBound_input_le {q : Nat} (system : RationalSystem q) :
    intermediateBound q (2^((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length)) ≤
      6*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+1)^2 := by
  let length := (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length
  have dimension := augmented_dimension_le_input system
  change q ≤ length at dimension
  have dimensionBits : q.size ≤ q := Nat.size_le.mpr Nat.lt_two_pow_self
  have powerPositive : 1 ≤ 2^length := Nat.one_le_pow' length 1
  change intermediateBound q (2^length) ≤ 6*(length+1)^2
  simp only [intermediateBound,max_eq_left powerPositive,Nat.size_pow]
  nlinarith
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianBank
private inductive BudgetExpression where
  | constant (value : Nat)
  | dimension
  | bits
  | add (left right : BudgetExpression)
  | mul (left right : BudgetExpression)
  | pow (base : BudgetExpression) (exponent : Nat)
variable {n : Nat}
private instance : OfNat BudgetExpression n := ⟨.constant n⟩
private instance : Add BudgetExpression := ⟨.add⟩
private instance : Mul BudgetExpression := ⟨.mul⟩
private instance : Pow BudgetExpression Nat := ⟨.pow⟩
private def BudgetExpression.eval (q B : Nat) : BudgetExpression → Nat
  | .constant c => c
  | .dimension => q
  | .bits => B
  | .add a b => a.eval q B+b.eval q B
  | .mul a b => a.eval q B*b.eval q B
  | .pow a n => (a.eval q B)^n
private def BudgetExpression.degree : BudgetExpression → Nat
  | .constant _ => 0
  | .dimension => 1
  | .bits => 2
  | .add a b => max a.degree b.degree
  | .mul a b => a.degree+b.degree
  | .pow a n => a.degree*n
private theorem BudgetExpression.bound (expression : BudgetExpression) (q B D : Nat)
    (positive : 1 ≤ D) (dimension : q ≤ D) (bits : B ≤ 6*D^2) :
    expression.eval q B ≤ expression.eval 1 6*D^expression.degree := by
  induction expression with
  | constant c => simp only [eval,degree,pow_zero,Nat.mul_one,le_refl]
  | dimension => simpa only [eval,degree,pow_one,Nat.one_mul] using dimension
  | bits => exact bits
  | add a b ha hb =>
    have left : a.eval q B ≤ a.eval 1 6*D^(max a.degree b.degree) :=
      ha.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (le_max_left _ _)))
    have right : b.eval q B ≤ b.eval 1 6*D^(max a.degree b.degree) :=
      hb.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (le_max_right _ _)))
    change a.eval q B+b.eval q B ≤ (a.eval 1 6+b.eval 1 6)*D^(max a.degree b.degree)
    rw [Nat.add_mul]
    exact Nat.add_le_add left right
  | mul a b ha hb =>
    have product := Nat.mul_le_mul ha hb
    change a.eval q B*b.eval q B ≤ (a.eval 1 6*b.eval 1 6)*D^(a.degree+b.degree)
    rw [pow_add]
    nlinarith only [product]
  | pow a n ha =>
    have powered := Nat.pow_le_pow_left ha n
    change (a.eval q B)^n ≤ (a.eval 1 6)^n*D^(a.degree*n)
    simpa only [Nat.mul_pow,←pow_mul] using powered
private def budgetExpression : BudgetExpression :=
  let q : BudgetExpression := .dimension
  let labelBits : BudgetExpression := .bits
  let matrix := 40*(q+1)^2*(labelBits+1)
  let factor := 2*labelBits+3
  let add := (5*(q+1)+5*(q+1)+5)+1+
    (BudgetExpression.constant eliminationConstant*(6*(matrix+q+1))^16+1+
      (200*(q+q+factor+10)^2+1+(factor+1)))
  let row := 12*(q+1)+11+add+7
  let swap := (5*(q+1)+5*(q+1)+5)+1+(100*(matrix+1)+1+200*(q+q+15)^2)
  let scale := (10*(q+1)+5)+1+(70000000000*(6*(matrix+q+1))^4+1+
    (200*(q+factor+10)^2+1+(factor+1)))
  let rows := 5*q+4+1+(q*(row+4)+1+1+(q+2))
  let success := 2+1+(swap+1+(q+2+1+(scale+1+rows)))
  let pivot := 50000*(matrix+q+1)^2+1+(q+10+success+3)+3
  let generator := 2000*(matrix+1)^3+1+(5*q+3+(q*(pivot+4)+1))
  generator+1+(5*q+3+2000*(matrix+q+2)^2+5)
private theorem budgetExpression_eq (q B : Nat) : budgetExpression.eval q B=solverBudget q B := rfl
private theorem budgetExpression_degree : budgetExpression.degree ≤ 100 := by decide
def solverPolynomialCoefficient : Nat := solverBudget 1 6
def solverPhysicalCoefficient : Nat := 20*(56+solverPolynomialCoefficient)^2
theorem solverBudget_polynomial (q B L : Nat) (dimension : q ≤ L) (bits : B ≤ 6*(L+1)^2) :
    solverBudget q B ≤ solverPolynomialCoefficient*(L+1)^100 := by
  have bound := BudgetExpression.bound budgetExpression q B (L+1) (by omega) (by omega) bits
  rw [budgetExpression_eq,budgetExpression_eq] at bound
  exact bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) budgetExpression_degree))
theorem solverPhysical_polynomial (q B L : Nat) (dimension : q ≤ L) (bits : B ≤ 6*(L+1)^2) :
    20*(L+55+solverBudget q B)^2 ≤ solverPhysicalCoefficient*(L+1)^200 := by
  have bounded := solverBudget_polynomial q B L dimension bits
  have linear : L+1 ≤ (L+1)^100 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ (L+1)^100 := Nat.one_le_pow _ _ (by omega)
  have inside : L+55+solverBudget q B ≤ (56+solverPolynomialCoefficient)*(L+1)^100 := by
    nlinarith only [bounded,linear,one]
  have square := Nat.pow_le_pow_left inside 2
  have result := Nat.mul_le_mul_left 20 square
  simpa only [Nat.mul_pow,←pow_mul,solverPhysicalCoefficient,Nat.mul_assoc] using result
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianCalls
open Routine GaussianNormalMatrix GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
def file (input output original solution : List Bool) : Fin 56 → List Bool :=
  fun r => if r=0 then input else if r=1 then output else if r=53 then original
    else if r=54 then solution else []
def roles (registers : Nat) (fits : registers+2≤53) : Fin (registers+2) ↪ Fin 56 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 56=>r.val) equal)⟩
theorem lift_executes {registers : Nat} (routine : Routine registers) (fits : registers+2≤53)
    (input output original solution : List Bool) (time : Nat)
    (ran : Executes routine (inputStore registers input) time (outputStore registers output)) :
    Executes (relocate routine (roles registers fits)) (file input [] original solution) time
      (file [] output original solution) := by
  have zero : roles registers fits 0=0 := rfl
  have one : roles registers fits 1=1 := rfl
  apply relocate_executes_frame routine (roles registers fits) _ _ _ _ time _ _ _ ran
  · funext r
    have r53 : roles registers fits r≠53 := by
      intro equal;have value:=congrArg (fun r:Fin 56=>r.val) equal;dsimp [roles] at value;omega
    have r54 : roles registers fits r≠54 := by
      intro equal;have value:=congrArg (fun r:Fin 56=>r.val) equal;dsimp [roles] at value;omega
    have roleZero : roles registers fits r=0 ↔ r=0 := by rw [←zero];exact (roles registers fits).injective.eq_iff
    change file input [] original solution (roles registers fits r)=inputStore registers input r
    simp [file,inputStore,r53,r54,roleZero]
  · intro r
    have r53 : roles registers fits r≠53 := by
      intro equal;have value:=congrArg (fun r:Fin 56=>r.val) equal;dsimp [roles] at value;omega
    have r54 : roles registers fits r≠54 := by
      intro equal;have value:=congrArg (fun r:Fin 56=>r.val) equal;dsimp [roles] at value;omega
    have roleZero : roles registers fits r=0 ↔ r=0 := by rw [←zero];exact (roles registers fits).injective.eq_iff
    have roleOne : roles registers fits r=1 ↔ r=1 := by rw [←one];exact (roles registers fits).injective.eq_iff
    simp only [file,outputStore,r53,r54,if_false,roleZero,roleOne]
    by_cases atZero:r=0
    · subst r;simp
    · simp [atZero]
  · intro r outside
    have notZero : r≠0 := by intro equal;subst r;exact outside 0 zero
    have notOne : r≠1 := by intro equal;subst r;exact outside 1 one
    simp [file,notZero,notOne]
def normalCost (length : Nat) : Nat := 54*(GaussianNormal.normalPolynomialCoefficient*(length+1)^6+length+3)
def squareCost (length : Nat) : Nat := 54*(GaussianBank.solverPolynomialCoefficient*(length+1)^100+length+3)
abbrev normal : Routine 54 := relocate (isolate GaussianNormal.complete) (roles 51 (by decide))
abbrev square : Routine 54 := relocate (isolate GaussianBank.complete) (roles 51 (by decide))
theorem normal_executes (width : Nat) (equations : List Executable.Equation) (original solution : List Bool) :
    ∃ time ≤ normalCost (GaussianNormal.inputWord width (equationMatrix width equations)).length,
      Executes normal (file (GaussianNormal.inputWord width (equationMatrix width equations)) [] original solution) time
        (file [] (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations)))
          original solution) := by
  obtain ⟨time,bounded,ran⟩ := isolate_halts GaussianNormal.complete _ _ _
    (GaussianNormal.complete_halts_polynomial width equations)
  exact ⟨time,bounded,lift_executes _ _ _ _ original solution _ ran⟩
theorem square_halts {q : Nat} (system : RationalSystem q)
    (integral : ∀ row column,(augmented system row column).den=1) :
    ∃ time output,
      time≤ GaussianBank.solverPolynomialCoefficient*
        ((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+1)^100 ∧
      HaltsAt GaussianBank.complete.program (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) time output ∧
      output.store 1=(Encoding.optional Encoding.rationalRow).encode ((StoredGaussian.solve? system).map List.ofFn) := by
  let length := (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length
  have inputBound (row column) : ((integerEntries system) row column).natAbs≤2^length :=
    (augmented_numerator_lt_input_power system row column).le
  obtain ⟨time,output,bounded,halted,stored⟩ :=
    GaussianBank.complete_halts_integral (integerEntries system) (2^length) inputBound
  rw [integralSystem_integerEntries system integral] at halted stored
  have polynomial := GaussianBank.solverBudget_polynomial q (intermediateBound q (2^length)) length
    (augmented_dimension_le_input system) (intermediateBound_input_le system)
  exact ⟨time,output,bounded.trans polynomial,halted,stored⟩
theorem square_executes {q : Nat} (system : RationalSystem q)
    (integral : ∀ row column,(augmented system row column).den=1) (original solution : List Bool) :
    ∃ time ≤ squareCost (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length,
      Executes square (file (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) [] original solution) time
        (file [] ((Encoding.optional Encoding.rationalRow).encode ((StoredGaussian.solve? system).map List.ofFn))
          original solution) := by
  obtain ⟨time,bounded,ran⟩ := isolate_halts GaussianBank.complete _ _ _ (square_halts system integral)
  exact ⟨time,bounded,lift_executes _ _ _ _ original solution _ ran⟩
end Counting.StackMachine.GaussianCalls
end
section
namespace Counting.StackMachine.GaussianCalls
open Routine GaussianNormalMatrix GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
abbrev saveInput : Routine 54 := ofProgram (ListPrograms.copyProgram 53 0 53 55)
abbrev forward : Routine 54 := move 53 1 0 55
abbrev solverPrefix : Routine 54 := sequence saveInput (sequence normal (sequence forward square))
theorem saveInput_executes (input : List Bool) :
    Executes saveInput (file input [] [] []) (5*input.length+2) (file input [] input []) := by
  have ran := copy_executes 53 (0:Fin 56) 53 55 (by decide) (by decide) (by decide) (file input [] [] []) rfl
  have stored : Function.update (file input [] [] []) 53 (input++[])=file input [] input [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (5*input.length+2) (Function.update (file input [] [] []) 53 (input++[])) at ran
  rw [stored] at ran
  exact ran
theorem forward_executes (value original solution : List Bool) :
    Executes forward (file [] value original solution) (6*value.length+4) (file value [] original solution) := by
  have ran := move_executes 53 (1:Fin 56) 0 55 (by decide) (by decide) (by decide) (file [] value original solution) rfl
  have stored : Function.update (Function.update (file [] value original solution) 0 (value++[])) 1 []=
      file value [] original solution := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (6*value.length+4)
    (Function.update (Function.update (file [] value original solution) 0 (value++[])) 1 []) at ran
  rw [stored] at ran
  exact ran
def prefixCost (inputLength normalLength : Nat) : Nat :=
  5*inputLength+normalCost inputLength+6*normalLength+squareCost normalLength+9
theorem prefix_executes (width : Nat) (equations : List Executable.Equation)
    (integral : ∀ row column,(augmented (Executable.normalSystem width equations) row column).den=1) :
    ∃ time ≤ prefixCost (GaussianNormal.inputWord width (equationMatrix width equations)).length
        (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length,
      Executes solverPrefix (file (GaussianNormal.inputWord width (equationMatrix width equations)) [] [] []) time
        (file [] ((Encoding.optional Encoding.rationalRow).encode
          ((StoredGaussian.solve? (Executable.normalSystem width equations)).map List.ofFn))
          (GaussianNormal.inputWord width (equationMatrix width equations)) []) := by
  let input := GaussianNormal.inputWord width (equationMatrix width equations)
  let normalWord := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))
  have a := saveInput_executes input
  obtain ⟨normalTime,normalBound,b⟩ := normal_executes width equations input []
  have c := forward_executes normalWord input []
  obtain ⟨squareTime,squareBound,d⟩ := square_executes (Executable.normalSystem width equations) integral input []
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  dsimp only [prefixCost,input,normalWord]
  omega
end Counting.StackMachine.GaussianCalls
end
section
namespace Counting.StackMachine.GaussianCalls
open Routine EncodingPrograms GaussianNormalMatrix GaussianEquationCheck
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev saveSolution : Routine 54 := ofProgram (ListPrograms.copyProgram 53 1 54 55)
abbrev augmentVector : Routine 54 := relocate GaussianAugmentVector.routine (roles 3 (by decide))
abbrev assembleCheck : Routine 54 := sequence (ofProgram (unframeProgram 53 53 0 55))
  (sequence (clear 0) (sequence (move 53 53 0 55) (frameRoutine 53 1 0 55)))
abbrev check : Routine 54 := relocate (isolate GaussianCheck.complete) (roles 41 (by decide))
abbrev someCore : Routine 54 := sequence saveSolution
  (sequence forward (sequence augmentVector (sequence assembleCheck check)))
def checkCost (length : Nat) : Nat := 44*(1000000000000000*(length+1)^5+length+3)
theorem saveSolution_executes (solution original : List Bool) :
    Executes saveSolution (file [] solution original []) (5*solution.length+2)
      (file [] solution original solution) := by
  have ran := copy_executes 53 (1:Fin 56) 54 55 (by decide) (by decide) (by decide)
    (file [] solution original []) rfl
  have stored : Function.update (file [] solution original []) 54 (solution++[])=file [] solution original solution := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (5*solution.length+2) (Function.update (file [] solution original []) 54 (solution++[])) at ran
  rw [stored] at ran
  exact ran
theorem augmentVector_executes (values : List Rat) (original solution : List Bool) :
    ∃ time ≤ 100*((Encoding.rationalRow.encode values).length+1),
      Executes augmentVector (file (Encoding.rationalRow.encode values) [] original solution) time
        (file [] (Encoding.rationalRow.encode (vector values)) original solution) := by
  obtain ⟨time,bounded,ran⟩ := GaussianAugmentVector.executes values
  have input : GaussianAugmentVector.file (Encoding.rationalRow.encode values) [] []=
      inputStore 3 (Encoding.rationalRow.encode values) := by
    funext r;fin_cases r <;> simp [GaussianAugmentVector.file,inputStore]
  have output : GaussianAugmentVector.file [] (Encoding.rationalRow.encode (vector values)) []=
      outputStore 3 (Encoding.rationalRow.encode (vector values)) := by
    funext r;fin_cases r <;> simp [GaussianAugmentVector.file,outputStore]
  rw [input,output] at ran
  exact ⟨time,bounded,lift_executes _ _ _ _ original solution _ ran⟩
theorem assembleCheck_executes (width : Nat) (rows : List (List Rat)) (values : List Rat)
    (saved : List Bool) :
    Executes assembleCheck
      (file [] (Encoding.rationalRow.encode values) (GaussianNormal.inputWord width rows) saved)
      (6*width+6*(Encoding.rationalMatrix.encode rows).length+5*(Encoding.rationalRow.encode values).length+14)
      (file (GaussianCheck.inputCodec.encode (values,rows)) [] [] saved) := by
  let input := file [] (Encoding.rationalRow.encode values) (GaussianNormal.inputWord width rows) saved
  let parsed := file (List.replicate width true) (Encoding.rationalRow.encode values) (Encoding.rationalMatrix.encode rows) saved
  let erased := file [] (Encoding.rationalRow.encode values) (Encoding.rationalMatrix.encode rows) saved
  let moved := file (Encoding.rationalMatrix.encode rows) (Encoding.rationalRow.encode values) [] saved
  have a := unframe_canonical_executes 53 (53:Fin 56) 0 55 (by decide) (by decide) (by decide)
    input (List.replicate width true) (Encoding.rationalMatrix.encode rows) rfl rfl
  have parsedStore : Function.update (Function.update input 53 (Encoding.rationalMatrix.encode rows)) 0
      (List.replicate width true++[])=parsed := by
    funext r;fin_cases r <;> simp [input,parsed,file]
  change Executes _ input (5*(List.replicate width true).length+2)
    (Function.update (Function.update input 53 (Encoding.rationalMatrix.encode rows)) 0 (List.replicate width true++[])) at a
  rw [parsedStore,List.length_replicate] at a
  have b := clear_executes (registers:=54) 0 parsed
  have erasedStore : Function.update parsed 0 []=erased := by funext r;fin_cases r <;> simp [parsed,erased,file]
  rw [erasedStore] at b
  change Executes _ parsed ((List.replicate width true).length+1) erased at b
  rw [List.length_replicate] at b
  have c := move_executes 53 (53:Fin 56) 0 55 (by decide) (by decide) (by decide) erased rfl
  have movedStore : Function.update (Function.update erased 0 (erased 53++erased 0)) 53 []=moved := by
    funext r;fin_cases r <;> simp [erased,moved,file]
  rw [movedStore] at c
  change Executes _ erased (6*(Encoding.rationalMatrix.encode rows).length+4) moved at c
  have d := frame_executes 53 (1:Fin 56) 0 55 (by decide) (by decide) (by decide) moved rfl
  have finalStore : frameResult 53 1 0 55 moved=file (GaussianCheck.inputCodec.encode (values,rows)) [] [] saved := by
    funext r;fin_cases r <;> simp [frameResult,moved,file,GaussianCheck.inputCodec,Encoding.product,Encoding.framed]
  rw [finalStore] at d
  change Executes _ moved (5*(Encoding.rationalRow.encode values).length+4) _ at d
  convert a.sequence (b.sequence (c.sequence d)) using 1
  omega
theorem check_executes (rows : List (List Rat)) (values : List Rat)
    (same : ∀ row∈rows,row.length=values.length) (original solution : List Bool) :
    ∃ time ≤ checkCost (GaussianCheck.inputCodec.encode (values,rows)).length,
      Executes check (file (GaussianCheck.inputCodec.encode (values,rows)) [] original solution) time
        (file [] [accepts rows values] original solution) := by
  obtain ⟨time,bounded,ran⟩ := isolate_halts GaussianCheck.complete _ _ _ (GaussianCheck.complete_halts rows values same)
  exact ⟨time,bounded,lift_executes _ _ _ _ original solution _ ran⟩
def someCoreCost (width matrixLength solutionLength vectorLength checkerLength : Nat) : Nat :=
  11*solutionLength+100*(solutionLength+1)+6*width+6*matrixLength+5*vectorLength+checkCost checkerLength+24
theorem someCore_executes (width : Nat) (equations : List Executable.Equation) (solution : Fin width → Rat) :
    ∃ time ≤ someCoreCost width (Encoding.rationalMatrix.encode (equationMatrix width equations)).length
        (Encoding.rationalRow.encode (List.ofFn solution)).length
        (Encoding.rationalRow.encode (vector (List.ofFn solution))).length
        (GaussianCheck.inputCodec.encode (vector (List.ofFn solution),equationMatrix width equations)).length,
      Executes someCore
        (file [] (Encoding.rationalRow.encode (List.ofFn solution))
          (GaussianNormal.inputWord width (equationMatrix width equations)) []) time
        (file [] [accepts (equationMatrix width equations) (vector (List.ofFn solution))] []
          (Encoding.rationalRow.encode (List.ofFn solution))) := by
  let original := GaussianNormal.inputWord width (equationMatrix width equations)
  let word := Encoding.rationalRow.encode (List.ofFn solution)
  have a := saveSolution_executes word original
  have b := forward_executes word original word
  obtain ⟨augmentTime,augmentBound,c⟩ := augmentVector_executes (List.ofFn solution) original word
  have d := assembleCheck_executes width (equationMatrix width equations) (vector (List.ofFn solution)) word
  have same : ∀ row∈equationMatrix width equations,row.length=(vector (List.ofFn solution)).length := by
    intro row member
    obtain ⟨equation,_,rfl⟩ := List.mem_map.mp member
    simp
  obtain ⟨checkTime,checkBound,e⟩ := check_executes (equationMatrix width equations) (vector (List.ofFn solution)) same [] word
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  dsimp only [someCoreCost,word]
  omega
end Counting.StackMachine.GaussianCalls
end
section
namespace Counting.StackMachine.GaussianCalls
open Routine EncodingPrograms GaussianNormalMatrix GaussianEquationCheck
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev acceptSolution : Routine 54 := sequence (move 53 54 1 55) (pushBit 1 true)
abbrev rejectSolution : Routine 54 := sequence (clear 53) (sequence (clear 54) (pushBit 1 false))
abbrev checkedReturn : Routine 54 := branchRoutine 1 acceptSolution rejectSolution
abbrev someCase : Routine 54 := sequence someCore checkedReturn
abbrev handleSolution : Routine 54 := branchRoutine 1 someCase rejectSolution
theorem acceptSolution_executes (word : List Bool) :
    Executes acceptSolution (file [] [] [] word) (6*word.length+6) (file [] (true::word) [] []) := by
  have a := move_executes 53 (54:Fin 56) 1 55 (by decide) (by decide) (by decide) (file [] [] [] word) rfl
  have moved : Function.update (Function.update (file [] [] [] word) 1 (word++[])) 54 []=
      file [] word [] [] := by funext r;fin_cases r <;> simp [file]
  change Executes _ _ (6*word.length+4)
    (Function.update (Function.update (file [] [] [] word) 1 (word++[])) 54 []) at a
  rw [moved] at a
  have b := pushBit_executes (1:Fin 56) true (file [] word [] [])
  have tagged : Function.update (file [] word [] []) 1 (true::word)=file [] (true::word) [] [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ 1 (Function.update (file [] word [] []) 1 (true::word)) at b
  rw [tagged] at b
  convert a.sequence b using 1
theorem rejectSolution_executes (original solution : List Bool) :
    Executes rejectSolution (file [] [] original solution) (original.length+solution.length+5)
      (file [] [false] [] []) := by
  have a := clear_executes (registers:=54) 53 (file [] [] original solution)
  have cleared : Function.update (file [] [] original solution) 53 []=file [] [] [] solution := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (original.length+1) _ at a
  rw [cleared] at a
  have b := clear_executes (registers:=54) 54 (file [] [] [] solution)
  have erased : Function.update (file [] [] [] solution) 54 []=file [] [] [] [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (solution.length+1) _ at b
  rw [erased] at b
  have c := pushBit_executes (1:Fin 56) false (file [] [] [] [])
  have tagged : Function.update (file [] [] [] []) 1 [false]=file [] [false] [] [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ 1 (Function.update (file [] [] [] []) 1 [false]) at c
  rw [tagged] at c
  convert a.sequence (b.sequence c) using 1
  omega
theorem checkedReturn_executes (values : List Rat) (accepted : Bool) :
    ∃ time ≤ 6*(Encoding.rationalRow.encode values).length+7,
      Executes checkedReturn (file [] [accepted] [] (Encoding.rationalRow.encode values)) time
        (file [] ((Encoding.optional Encoding.rationalRow).encode (if accepted then some values else none)) [] []) := by
  have popped : Function.update (file [] [accepted] [] (Encoding.rationalRow.encode values)) 1 []=
      file [] [] [] (Encoding.rationalRow.encode values) := by funext r;fin_cases r <;> simp [file]
  cases accepted
  · have ran := branch_executes_false (1:Fin 56) acceptSolution rejectSolution
      (file [] [false] [] (Encoding.rationalRow.encode values)) (file [] [false] [] []) []
      ((Encoding.rationalRow.encode values).length+5) rfl
      (by rw [popped];simpa using rejectSolution_executes [] (Encoding.rationalRow.encode values))
    exact ⟨_,by omega,ran⟩
  · have ran := branch_executes_true (1:Fin 56) acceptSolution rejectSolution
      (file [] [true] [] (Encoding.rationalRow.encode values))
      (file [] (true::Encoding.rationalRow.encode values) [] []) []
      (6*(Encoding.rationalRow.encode values).length+6) rfl
      (by rw [popped];exact acceptSolution_executes (Encoding.rationalRow.encode values))
    exact ⟨_,by omega,ran⟩
def successCost (width : Nat) (equations : List Executable.Equation) (solution : Fin width → Rat) : Nat :=
  someCoreCost width (Encoding.rationalMatrix.encode (equationMatrix width equations)).length
    (Encoding.rationalRow.encode (List.ofFn solution)).length
    (Encoding.rationalRow.encode (vector (List.ofFn solution))).length
    (GaussianCheck.inputCodec.encode (vector (List.ofFn solution),equationMatrix width equations)).length+
      6*(Encoding.rationalRow.encode (List.ofFn solution)).length+8
theorem someCase_executes (width : Nat) (equations : List Executable.Equation) (solution : Fin width → Rat) :
    ∃ time ≤ successCost width equations solution,
      Executes someCase
        (file [] (Encoding.rationalRow.encode (List.ofFn solution))
          (GaussianNormal.inputWord width (equationMatrix width equations)) []) time
        (file [] ((Encoding.optional Encoding.rationalRow).encode
          (if accepts (equationMatrix width equations) (vector (List.ofFn solution)) then
            some (List.ofFn solution) else none)) [] []) := by
  obtain ⟨coreTime,coreBound,a⟩ := someCore_executes width equations solution
  obtain ⟨returnTime,returnBound,b⟩ := checkedReturn_executes (List.ofFn solution)
    (accepts (equationMatrix width equations) (vector (List.ofFn solution)))
  exact ⟨_,by dsimp only [successCost];omega,a.sequence b⟩
def handleCost (width : Nat) (equations : List Executable.Equation) : Nat :=
  match StoredGaussian.solve? (Executable.normalSystem width equations) with
  | none => (GaussianNormal.inputWord width (equationMatrix width equations)).length+6
  | some solution => successCost width equations solution+1
theorem handleSolution_executes (width : Nat) (equations : List Executable.Equation) :
    ∃ time ≤ handleCost width equations,
      Executes handleSolution
        (file [] ((Encoding.optional Encoding.rationalRow).encode
          ((StoredGaussian.solve? (Executable.normalSystem width equations)).map List.ofFn))
          (GaussianNormal.inputWord width (equationMatrix width equations)) []) time
        (file [] ((Encoding.optional Encoding.rationalRow).encode (GaussianSolveLinear.result width equations)) [] []) := by
  cases found : StoredGaussian.solve? (Executable.normalSystem width equations) with
  | none =>
    let original := GaussianNormal.inputWord width (equationMatrix width equations)
    have popped : Function.update (file [] [false] original []) 1 []=file [] [] original [] := by
      funext r;fin_cases r <;> simp [file]
    have ran := branch_executes_false (1:Fin 56) someCase rejectSolution
      (file [] [false] original []) (file [] [false] [] []) [] (original.length+5) rfl
      (by rw [popped];simpa using rejectSolution_executes original [])
    have result : GaussianSolveLinear.result width equations=none := by
      simp only [GaussianSolveLinear.result,found,bind,Option.bind_none]
    refine ⟨original.length+6,by simp only [handleCost,found];exact le_refl _,?_⟩
    rw [result]
    convert ran using 1
    all_goals first | rfl | omega
  | some solution =>
    let original := GaussianNormal.inputWord width (equationMatrix width equations)
    let word := Encoding.rationalRow.encode (List.ofFn solution)
    obtain ⟨time,bounded,ran⟩ := someCase_executes width equations solution
    have popped : Function.update (file [] (true::word) original []) 1 word=file [] word original [] := by
      funext r;fin_cases r <;> simp [file]
    have executed := branch_executes_true (1:Fin 56) someCase rejectSolution
      (file [] (true::word) original []) _ word time rfl (by rw [popped];exact ran)
    refine ⟨1+time,by simp only [handleCost,found];omega,?_⟩
    have result : GaussianSolveLinear.result width equations=
        if accepts (equationMatrix width equations) (vector (List.ofFn solution)) then some (List.ofFn solution) else none := by
      simp only [GaussianSolveLinear.result,found,bind,Option.bind_some]
    rw [result]
    exact executed
end Counting.StackMachine.GaussianCalls
end
section
namespace Counting.StackMachine.GaussianCalls
open Routine GaussianNormalMatrix GaussianBits
set_option backward.isDefEq.respectTransparency false
abbrev complete : Routine 54 := sequence solverPrefix handleSolution
def linearCost (width : Nat) (equations : List Executable.Equation) : Nat :=
  prefixCost (GaussianNormal.inputWord width (equationMatrix width equations)).length
    (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length+
      1+handleCost width equations
theorem complete_executes (width : Nat) (equations : List Executable.Equation)
    (integral : ∀ row column,(augmented (Executable.normalSystem width equations) row column).den=1) :
    ∃ time ≤ linearCost width equations,
      Executes complete (file (GaussianNormal.inputWord width (equationMatrix width equations)) [] [] []) time
        (file [] ((Encoding.optional Encoding.rationalRow).encode (GaussianSolveLinear.result width equations)) [] []) := by
  obtain ⟨prefixTime,prefixBound,a⟩ := prefix_executes width equations integral
  obtain ⟨handleTime,handleBound,b⟩ := handleSolution_executes width equations
  exact ⟨_,by dsimp only [linearCost];omega,a.sequence b⟩
theorem complete_halts (width : Nat) (equations : List Executable.Equation)
    (sized : Executable.RowsSized width equations)
    (coeffIntegral : ∀ r i,(Executable.rowMatrix width equations r i).den=1)
    (rhsIntegral : ∀ r,(Executable.rowRhs equations r).den=1) :
    ∃ time output,time≤ linearCost width equations ∧
      HaltsAt complete.program (GaussianNormal.inputWord width (equationMatrix width equations)) time output ∧
      output.store 1=(Encoding.optional Encoding.rationalRow).encode
        ((Executable.solveLinear? width equations).map Array.toList) := by
  obtain ⟨time,bounded,output,ran,halted,stored⟩ := complete_executes width equations
    (GaussianSolveLinear.normal_integral width equations coeffIntegral rhsIntegral)
  refine ⟨time,output,bounded,⟨?_,halted⟩,?_⟩
  · have initialStore : initial complete.program (GaussianNormal.inputWord width (equationMatrix width equations))=
        ⟨0,file (GaussianNormal.inputWord width (equationMatrix width equations)) [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r;fin_cases r <;> simp [file]
    rw [initialStore]
    exact ran
  · rw [stored]
    change (Encoding.optional Encoding.rationalRow).encode (GaussianSolveLinear.result width equations)=_
    rw [GaussianSolveLinear.result_eq_solveLinear width equations sized]
end Counting.StackMachine.GaussianCalls
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianCalls
open Routine GaussianNormalMatrix GaussianBits GaussianEquationCheck
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option maxRecDepth 20000
set_option exponentiation.threshold 4000
theorem normalWord_length_bound (width : Nat) (equations : List Executable.Equation) :
    (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length≤ 100*((GaussianNormal.inputWord width (equationMatrix width equations)).length+1)^3 := by
  let size := (Encoding.rationalMatrix.encode (equationMatrix width equations)).length
  let length := (GaussianNormal.inputWord width (equationMatrix width equations)).length
  have inputLength : length=2*width+1+size := by
    simp [length,GaussianNormal.inputWord,Encoding.frame_length,size]
  have streamBound := GaussianNormal.normalStream_encoded_bound width equations
  have headerBound : (Encoding.natural.encode width).length≤ 2*width+1 := by
    rw [Encoding.natural_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr Nat.lt_two_pow_self)) 1
  have encoded : (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length≤ 2*width+1+GaussianNormal.normalStreamBound width size := by
    change (Encoding.natural.encode (StoredGaussian.augmentedMatrix _).length++_).length≤ _
    rw [List.length_append,StoredGaussian.augmentedMatrix_length]
    dsimp only [size]
    omega
  have monotone : 2*width+1+GaussianNormal.normalStreamBound width size≤ 2*length+1+GaussianNormal.normalStreamBound length length := by
    dsimp only [GaussianNormal.normalStreamBound,GaussianNormal.normalRowBound]
    gcongr <;> omega
  apply encoded.trans (monotone.trans _)
  change 2*length+1+GaussianNormal.normalStreamBound length length≤ 100*(length+1)^3
  dsimp only [GaussianNormal.normalStreamBound,GaussianNormal.normalRowBound]
  ring_nf
  omega
theorem solutionWord_length_bound {q : Nat} (system : RationalSystem q)
    (integral : ∀ row column,(augmented system row column).den=1)
    (solution : Fin q → Rat) (found : StoredGaussian.solve? system=some solution) :
    (Encoding.rationalRow.encode (List.ofFn solution)).length≤ (GaussianBank.solverPolynomialCoefficient+1)*
        ((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+1)^100 := by
  obtain ⟨time,last,bounded,⟨ran,_⟩,stored⟩ := square_halts system integral
  have data := run_dataLength (initial GaussianBank.complete.program
    (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system))) last time ran
  rw [initial_dataLength] at data
  have localBound : (last.store 1).length≤ last.dataLength :=
    Finset.single_le_sum (f:=fun r=>(last.store r).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ 1)
  rw [stored,found] at localBound
  simp only [Option.map_some,Encoding.optional,List.length_cons] at localBound
  have linear := Nat.le_self_pow (by decide:100≠0)
    ((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+1)
  nlinarith
theorem vectorWord_length_bound (values : List Rat) :
    (Encoding.rationalRow.encode (vector values)).length≤ 3*(Encoding.rationalRow.encode values).length+18 := by
  let fields := Encoding.sequence (Encoding.framed Encoding.rational) values
  have appendFields : Encoding.sequence (Encoding.framed Encoding.rational) (values++[-1])=
      fields++Encoding.frame (Encoding.rational.encode (-1)) := by
    dsimp only [fields]
    clear fields
    induction values with
    | nil => rfl
    | cons value rest ih =>
      simpa only [List.cons_append,Encoding.sequence,List.append_assoc] using
        congrArg (fun xs=>(Encoding.framed Encoding.rational).encode value++xs) ih
  have count := Encoding.framedList_count_le Encoding.rational values
  change values.length≤ (Encoding.rationalRow.encode values).length at count
  have bits : (values.length+1).size≤ values.length+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  have oldLength : (Encoding.rationalRow.encode values).length=(Encoding.natural.encode values.length).length+fields.length := List.length_append
  have lastLength : (Encoding.frame (Encoding.rational.encode (-1))).length=15 := by decide
  change (Encoding.natural.encode (vector values).length++Encoding.sequence (Encoding.framed Encoding.rational) (values++[-1])).length≤ _
  rw [vector_length,List.length_append,appendFields,List.length_append,lastLength,Encoding.natural_length]
  omega
def solutionPolynomialCoefficient : Nat := (GaussianBank.solverPolynomialCoefficient+1)*101^100
theorem linearSolution_length_bound (width : Nat) (equations : List Executable.Equation)
    (integral : ∀ row column,(augmented (Executable.normalSystem width equations) row column).den=1)
    (solution : Fin width → Rat) (found : StoredGaussian.solve? (Executable.normalSystem width equations)=some solution) :
    (Encoding.rationalRow.encode (List.ofFn solution)).length≤ solutionPolynomialCoefficient*((GaussianNormal.inputWord width (equationMatrix width equations)).length+1)^300 := by
  let length := (GaussianNormal.inputWord width (equationMatrix width equations)).length
  have normalBound := normalWord_length_bound width equations
  change (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length≤
    100*(length+1)^3 at normalBound
  have positive := Nat.one_le_pow' 3 length
  have plus : (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length+1≤ 101*(length+1)^3 := by omega
  apply (solutionWord_length_bound _ integral solution found).trans
  calc
    _≤ (GaussianBank.solverPolynomialCoefficient+1)*(101*(length+1)^3)^100 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left plus 100)
    _=solutionPolynomialCoefficient*(length+1)^300 := by
      change (GaussianBank.solverPolynomialCoefficient+1)*(101*(length+1)^3)^100=
        ((GaussianBank.solverPolynomialCoefficient+1)*101^100)*(length+1)^300
      have power : ((length+1)^3)^100=(length+1)^300 := (pow_mul (length+1) 3 100).symm
      rw [mul_pow,power,Nat.mul_assoc]
end Counting.StackMachine.GaussianCalls
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianCalls
open GaussianNormalMatrix GaussianBits GaussianEquationCheck
set_option maxRecDepth 20000
set_option exponentiation.threshold 4000
def prefixPolynomialCoefficient : Nat :=
  5+54*(GaussianNormal.normalPolynomialCoefficient+4)+600+54*(solutionPolynomialCoefficient+103)+9
def successPolynomialCoefficient : Nat :=
  132*solutionPolynomialCoefficient+234+
    44*(1000000000000000*(6*solutionPolynomialCoefficient+39)^5+(6*solutionPolynomialCoefficient+41))
def linearPolynomialCoefficient : Nat := prefixPolynomialCoefficient+1+successPolynomialCoefficient+7
def linearPhysicalCoefficient : Nat := 20*(linearPolynomialCoefficient+59)^2
private theorem add_three_bounds (a b c A B C P : Nat)
    (ha : a≤ A*P) (hb : b≤ B*P) (hc : c≤ C*P) :
    a+b+c≤ (A+B+C)*P := by
  simpa only [Nat.add_mul] using Nat.add_le_add (Nat.add_le_add ha hb) hc
private theorem prefix_arithmetic (length normalLength C D E : Nat)
    (normalBound : normalLength≤ 100*(length+1)^3) (coefficient : D*101^100≤ E) :
    5*length+54*(C*(length+1)^6+length+3)+6*normalLength+
        54*(D*(normalLength+1)^100+normalLength+3)+9≤
      (5+54*(C+4)+600+54*(E+103)+9)*(length+1)^300 := by
  let power := (length+1)^300
  have positive : 1≤ power := Nat.one_le_pow' 300 length
  have linear : length≤ power := (Nat.le_add_right length 1).trans (Nat.le_self_pow (by decide:300≠0) _)
  have cube : (length+1)^3≤ power := Nat.pow_le_pow_right (by omega) (by omega)
  have sixth : (length+1)^6≤ power := Nat.pow_le_pow_right (by omega) (by omega)
  have small : 1≤ (length+1)^3 := Nat.one_le_pow' 3 length
  have hundred : (normalLength+1)^100≤ 101^100*power := by
    calc
      _≤ (101*(length+1)^3)^100 := Nat.pow_le_pow_left (by omega) 100
      _=_ := by rw [mul_pow,←pow_mul]
  have normalSize : normalLength≤ 100*power := normalBound.trans (Nat.mul_le_mul_left 100 cube)
  have normalInner : C*(length+1)^6+length+3≤ (C+4)*power := by
    exact add_three_bounds _ _ _ C 1 3 power (Nat.mul_le_mul_left C sixth)
      (by simpa only [Nat.one_mul] using linear) (Nat.mul_le_mul_left 3 positive)
  have normalTime : 54*(C*(length+1)^6+length+3)≤ (54*(C+4))*power := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 54 normalInner
  have multiplied : D*(normalLength+1)^100≤ E*power := by
    calc
      _≤ D*(101^100*power) := Nat.mul_le_mul_left D hundred
      _=(D*101^100)*power := (Nat.mul_assoc _ _ _).symm
      _≤ E*power := Nat.mul_le_mul_right power coefficient
  have squareInner : D*(normalLength+1)^100+normalLength+3≤ (E+103)*power :=
    add_three_bounds _ _ _ E 100 3 power multiplied normalSize (Nat.mul_le_mul_left 3 positive)
  have squareTime : 54*(D*(normalLength+1)^100+normalLength+3)≤ (54*(E+103))*power := by
    simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 54 squareInner
  have first : 5*length≤ 5*power := Nat.mul_le_mul_left 5 linear
  have third : 6*normalLength≤ 600*power := by
    simpa only [←Nat.mul_assoc] using Nat.mul_le_mul_left 6 normalSize
  have last : 9≤ 9*power := Nat.mul_le_mul_left 9 positive
  simpa only [Nat.add_mul] using
    Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add first normalTime) third) squareTime) last
theorem prefixCost_polynomial (length normalLength : Nat)
    (normalBound : normalLength≤ 100*(length+1)^3) :
    prefixCost length normalLength≤ prefixPolynomialCoefficient*(length+1)^300 := by
  apply prefix_arithmetic length normalLength _ _ _ normalBound
  exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
theorem successCost_polynomial (width : Nat) (equations : List Executable.Equation) (solution : Fin width → Rat)
    (integral : ∀ row column,(augmented (Executable.normalSystem width equations) row column).den=1)
    (found : StoredGaussian.solve? (Executable.normalSystem width equations)=some solution) :
    successCost width equations solution≤ successPolynomialCoefficient*
      ((GaussianNormal.inputWord width (equationMatrix width equations)).length+1)^1500 := by
  let length := (GaussianNormal.inputWord width (equationMatrix width equations)).length
  let matrixLength := (Encoding.rationalMatrix.encode (equationMatrix width equations)).length
  let solutionLength := (Encoding.rationalRow.encode (List.ofFn solution)).length
  let vectorLength := (Encoding.rationalRow.encode (vector (List.ofFn solution))).length
  let checkerLength := (GaussianCheck.inputCodec.encode (vector (List.ofFn solution),equationMatrix width equations)).length
  let power := (length+1)^300
  let high := (length+1)^1500
  have inputLength : length=2*width+1+matrixLength := by
    simp [length,GaussianNormal.inputWord,Encoding.frame_length,matrixLength]
  have checkerLengthEq : checkerLength=2*vectorLength+1+matrixLength := by
    change (Encoding.frame (Encoding.rationalRow.encode (vector (List.ofFn solution)))++
      Encoding.rationalMatrix.encode (equationMatrix width equations)).length=_
    simp [Encoding.frame_length,vectorLength,matrixLength]
  have solutionBound := linearSolution_length_bound width equations integral solution found
  have vectorBound := vectorWord_length_bound (List.ofFn solution)
  change solutionLength≤ solutionPolynomialCoefficient*power at solutionBound
  change vectorLength≤ 3*solutionLength+18 at vectorBound
  have positive : 1≤ power := Nat.one_le_pow' 300 length
  have linear : length+1≤ power := Nat.le_self_pow (by decide:300≠0) _
  have raised : power≤ high := Nat.pow_le_pow_right (by omega) (by omega)
  have checkerBound : checkerLength+1≤ (6*solutionPolynomialCoefficient+39)*power := by
    generalize power=P at *
    nlinarith only [solutionBound,vectorBound,checkerLengthEq,inputLength,linear,positive]
  have checkerPower : (checkerLength+1)^5≤ (6*solutionPolynomialCoefficient+39)^5*high := by
    calc
      _≤ ((6*solutionPolynomialCoefficient+39)*power)^5 := Nat.pow_le_pow_left checkerBound 5
      _=_ := by dsimp only [power,high];rw [mul_pow,←pow_mul]
  have checkTime : checkCost checkerLength≤ 44*(1000000000000000*(6*solutionPolynomialCoefficient+39)^5+(6*solutionPolynomialCoefficient+41))*high := by
    have extra : checkerLength+3≤ (6*solutionPolynomialCoefficient+41)*power := by
      generalize power=P at *
      nlinarith only [checkerBound,positive]
    have extraHigh := Nat.mul_le_mul_left (6*solutionPolynomialCoefficient+41) raised
    unfold checkCost
    generalize power=P at *
    generalize high=H at *
    generalize (checkerLength+1)^5=F at *
    nlinarith only [extra,extraHigh,checkerPower]
  have rest : 17*solutionLength+100*(solutionLength+1)+6*width+6*matrixLength+5*vectorLength+32≤ (132*solutionPolynomialCoefficient+234)*power := by
    generalize power=P at *
    nlinarith only [solutionBound,vectorBound,inputLength,linear,positive]
  have restHigh := Nat.mul_le_mul_left (132*solutionPolynomialCoefficient+234) raised
  change successCost width equations solution≤ successPolynomialCoefficient*high
  change 11*solutionLength+100*(solutionLength+1)+6*width+6*matrixLength+5*vectorLength+
    checkCost checkerLength+24+6*solutionLength+8≤ successPolynomialCoefficient*high
  unfold successPolynomialCoefficient
  generalize power=P at *
  generalize high=H at *
  nlinarith only [rest,restHigh,checkTime]
theorem linearCost_polynomial (width : Nat) (equations : List Executable.Equation)
    (integral : ∀ row column,(augmented (Executable.normalSystem width equations) row column).den=1) :
    linearCost width equations≤ linearPolynomialCoefficient*
      ((GaussianNormal.inputWord width (equationMatrix width equations)).length+1)^1500 := by
  let length := (GaussianNormal.inputWord width (equationMatrix width equations)).length
  have before := prefixCost_polynomial length
    (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length
    (normalWord_length_bound width equations)
  have raised : (length+1)^300≤ (length+1)^1500 := Nat.pow_le_pow_right (by omega) (by omega)
  have beforeHigh := Nat.mul_le_mul_left prefixPolynomialCoefficient raised
  have positive := Nat.one_le_pow' 1500 length
  have linear := Nat.le_self_pow (by decide:1500≠0) (length+1)
  have after : handleCost width equations≤ (successPolynomialCoefficient+7)*(length+1)^1500 := by
    cases found : StoredGaussian.solve? (Executable.normalSystem width equations) with
    | none =>
      simp only [handleCost,found]
      change length+6≤ _
      generalize (length+1)^1500=P at *
      nlinarith only [positive,linear]
    | some solution =>
      have bounded := successCost_polynomial width equations solution integral found
      simp only [handleCost,found]
      change successCost width equations solution≤ successPolynomialCoefficient*(length+1)^1500 at bounded
      generalize (length+1)^1500=P at *
      nlinarith only [bounded,positive]
  change linearCost width equations≤ linearPolynomialCoefficient*(length+1)^1500
  dsimp only [linearCost,linearPolynomialCoefficient]
  generalize (length+1)^300=P at *
  generalize (length+1)^1500=H at *
  nlinarith only [before,beforeHigh,after,positive]
end Counting.StackMachine.GaussianCalls
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine RealizabilityVerifier
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
set_option maxRecDepth 8000
def roundOuterData (counter : List Bool) (auxiliary : Fin 2→List Bool) : Fin 3→List Bool :=
  ![counter,auxiliary 0,auxiliary 1]
def roundScan : Routine 98 := forEach 97 roundItem
theorem roundScan_counter (nodes : List Executable.Node) (values : List Nat) (N r : Nat)
    (status counter next : List Bool) (auxiliary : Fin 2→List Bool) :
    Function.update (roundFile (roundInputData nodes values N r status (roundOuterData counter auxiliary)))
      97 next=roundFile (roundInputData nodes values N r status (roundOuterData next auxiliary)) := by
  change Function.update (roundFile _) (roundContext 17) next=_
  rw [roundFile_update]
  congr 1
  funext i
  fin_cases i <;> simp [roundInputData,roundOuterData]
theorem roundScan_executes (vista : Executable.Vista) (weights : Array Nat)
    (valid : vista.valid=true) (length : weights.size=vista.nodes.size)
    (N : Nat) (tail : List Bool) (auxiliary : Fin 2→List Bool) (bits : List Bool) (r : Nat) (accepted : Bool) :
    let S := massInputSize vista.nodes.toList weights.toList+N.size+vista.nodes.size+r+bits.length+4
    ∃ time ≤ bits.length*(2000000000000000000000000*S^24+2)+1,
      Executes roundScan
        (roundFile (roundInputData vista.nodes.toList weights.toList N r (accepted::tail)
          (roundOuterData bits auxiliary))) time
        (roundFile (roundInputData vista.nodes.toList weights.toList N (r+bits.length)
          ((accepted && (List.range' r bits.length).all (checkedRound vista weights N))::tail)
          (roundOuterData [] auxiliary))) := by
  dsimp only
  induction bits generalizing r accepted with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (97:Fin 100) roundItem
      (roundFile (roundInputData vista.nodes.toList weights.toList N r (accepted::tail)
        (roundOuterData [] auxiliary))) (by simp [roundFile,roundInputData,roundOuterData])
    exact ⟨1,by simp,⟨1,_⟩,ran,halted,by simp⟩
  | cons bit bits ih =>
    let nextAccepted := accepted && checkedRound vista weights N r
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalted,bodyStore⟩ :=
      roundItem_executes vista weights valid length N r accepted tail (roundOuterData bits auxiliary)
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalted,tailStore⟩ := ih (r+1) nextAccepted
    let original := roundFile (roundInputData vista.nodes.toList weights.toList N r (accepted::tail)
      (roundOuterData (bit::bits) auxiliary))
    have iteration := repeat_iteration (97:Fin 100) roundItem original bit bits
      (by simp [original,roundFile,roundInputData,roundOuterData]) bodyTime bodyFinish
      (by simpa only [original,roundScan_counter] using bodyRun) bodyHalted
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalted,?_⟩
    · let S := massInputSize vista.nodes.toList weights.toList+N.size+vista.nodes.size+r+(bit::bits).length+4
      have rSize : r.size ≤ r := Nat.size_le.mpr Nat.lt_two_pow_self
      have bodySmall : roundSize vista.nodes.toList weights.toList N r ≤ S := by
        dsimp only [roundSize,S]
        simp only [Array.length_toList,List.length_cons]
        omega
      have bodyLimit := bodyBound.trans (Nat.mul_le_mul_left 2000000000000000000000000
        (Nat.pow_le_pow_left bodySmall 24))
      have tailSize : massInputSize vista.nodes.toList weights.toList+N.size+vista.nodes.size+(r+1)+bits.length+4=S := by
        dsimp only [S];simp only [List.length_cons];omega
      rw [tailSize] at tailBound
      change bodyTime+2+tailTime ≤ (bit::bits).length*(2000000000000000000000000*S^24+2)+1
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · change Machine.run (step roundScan.program) (bodyTime+2) ⟨0,original⟩=some ⟨0,bodyFinish.store⟩ at iteration
      rw [Machine.run_add,iteration,Option.bind_some,bodyStore]
      exact tailRun
    · apply tailStore.trans
      congr 2
      · simp only [List.length_cons];omega
      · simp [nextAccepted,List.range'_succ,Bool.and_assoc]
end Counting.StackMachine.RealizabilityCheck
end


