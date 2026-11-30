-- Prove2me | Definitions.hex_2a.hex_df.Def_ADDN_A07_012
-- name    : ADDN_A07_012
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:31:17.534021+00:00
-- url     : https://prove2.me/theorems/2adf7e00-810c-546b-a3d5-645544652440
-- title:
--   ADDN library part A07_012
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackGaussianNormalBounds`, `Counting.StackGaussianNormalComplete`, `Counting.StackGaussianEliminationArithmetic`, `Counting.StackGaussianNormalizationArithmetic`, `Counting.StackGaussianPivotInput`, `Counting.StackGaussianPivot`, `Counting.StackGaussianFind`, `Counting.StackGaussianRegisters`, `Counting.StackGaussianState`, `Counting.StackGaussianRecord`, `Counting.StackGaussianRecordedAdd`, `Counting.StackGaussianControl`, `Counting.StackGaussianRowStep`, `Counting.StackGaussianRows`, `Counting.StackGaussianRecordedPivot`, `Counting.StackGaussianSuccess`, `Counting.StackGaussianStep`, `Counting.StackGaussianOuterBank`, `Counting.StackGaussianOuter`, `Counting.StackGaussianInput`, `Counting.StackGaussianCostBounds` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A06_009`, `Definitions.Def_ADDN_A06_013`, `Definitions.Def_ADDN_A06_014`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_c7.hex_36.Def_ADDN_A06_009
import Definitions.hex_9d.hex_b2.Def_ADDN_A06_013
import Definitions.hex_7b.hex_b2.Def_ADDN_A06_014
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianNormal
open Routine GaussianNormalMatrix
private theorem framed_sequence_bound {α : Type} (codec : Encoding.Codec α) (values : List α) (bound : Nat)
    (bounded : ∀ value∈values,(codec.encode value).length≤ bound) :
    (Encoding.sequence (Encoding.framed codec) values).length≤ values.length*(2*bound+1) := by
  induction values with
  | nil => simp [Encoding.sequence]
  | cons value rest ih =>
    have current := bounded value (by simp)
    have tailBound := ih (by intro x member;exact bounded x (List.mem_cons_of_mem value member))
    simp only [Encoding.sequence,List.length_append,Encoding.framed_length,List.length_cons]
    nlinarith
def normalRowBound (width size : Nat) : Nat := 2*(width+1)+1+(width+1)*(16*size+15)
def normalStreamBound (width size : Nat) : Nat := width*(2*normalRowBound width size+1)
theorem normalRow_encoded_bound (width : Nat) (equations : List Executable.Equation) (row : Fin width) :
    (Encoding.rationalRow.encode (StoredGaussian.augmentedRow (Executable.normalSystem width equations) row)).length ≤
      normalRowBound width (Encoding.rationalMatrix.encode (equationMatrix width equations)).length := by
  have fields := columnValues_fields_bound width equations row.val 0 (width+1) (by omega) (by omega)
  rw [columnValues_full width equations row] at fields
  have bits : (width+1).size≤ width+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  change (Encoding.natural.encode (StoredGaussian.augmentedRow (Executable.normalSystem width equations) row).length++_).length≤ _
  simp only [List.length_append,StoredGaussian.augmentedRow_length,Encoding.natural_length]
  unfold normalRowBound
  omega
theorem normalStream_encoded_bound (width : Nat) (equations : List Executable.Equation) :
    (Encoding.sequence (Encoding.framed Encoding.rationalRow)
      (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations))).length ≤
      normalStreamBound width (Encoding.rationalMatrix.encode (equationMatrix width equations)).length := by
  apply (framed_sequence_bound Encoding.rationalRow _
    (normalRowBound width (Encoding.rationalMatrix.encode (equationMatrix width equations)).length) ?_).trans_eq
    (by simp [normalStreamBound])
  intro row member
  change row∈List.ofFn (StoredGaussian.augmentedRow (Executable.normalSystem width equations)) at member
  obtain ⟨index,rfl⟩ := List.mem_ofFn.mp member
  exact normalRow_encoded_bound width equations index
def generatorBudget (width size : Nat) : Nat :=
  width*(rowBudget size width+2)+8*normalStreamBound width size+12*(2*width+1)+13
theorem generate_bounded (width : Nat) (equations : List Executable.Equation) :
    ∃ time ≤ generatorBudget width (Encoding.rationalMatrix.encode (equationMatrix width equations)).length,
      Executes generate (state width equations 0 0 [] (List.replicate width true) [] [] []) time
        (outputStore width equations) := by
  obtain ⟨time,bounded,ran⟩ := generate_executes width equations
  have streamBound := normalStream_encoded_bound width equations
  have headerBound : (Encoding.natural.encode width).length≤2*width+1 := by
    rw [Encoding.natural_length]
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 (Nat.size_le.mpr Nat.lt_two_pow_self)) 1
  exact ⟨time,by dsimp [generatorBudget];omega,ran⟩
end Counting.StackMachine.GaussianNormal
end
section
namespace Counting.StackMachine.GaussianNormal
open Routine GaussianNormalMatrix
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev complete : Routine 51 := sequence prepareInput generate
def normalBudget (width size : Nat) : Nat := 2200*(size+2*width+3)^3+1+generatorBudget width size
theorem complete_halts (width : Nat) (equations : List Executable.Equation) :
    ∃ time output,
      time ≤ normalBudget width (Encoding.rationalMatrix.encode (equationMatrix width equations)).length ∧
      HaltsAt complete.program (inputWord width (equationMatrix width equations)) time output ∧
      output.store 1=Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations)) := by
  obtain ⟨prepareTime,prepareBound,a⟩ := prepareInput_executes width equations
  obtain ⟨generateTime,generateBound,b⟩ := generate_bounded width equations
  obtain ⟨output,ran,halted,stored⟩ := a.sequence b
  refine ⟨prepareTime+1+generateTime,output,by dsimp [normalBudget];omega,⟨?_,halted⟩,?_⟩
  · have initialStore : initial complete.program (inputWord width (equationMatrix width equations))=
        ⟨0,inputBank (inputWord width (equationMatrix width equations)) [] [] [] [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r;fin_cases r <;> simp [inputBank]
    rw [initialStore]
    exact ran
  · rw [stored]
    simp [outputStore]
def normalPolynomialCoefficient : Nat := 1000000000000000000
theorem normalBudget_polynomial (width size length : Nat) (widthBound : width≤ length) (sizeBound : size≤ length) :
    normalBudget width size≤ normalPolynomialCoefficient*(length+1)^6 := by
  have monotone : normalBudget width size≤ normalBudget length length := by
    dsimp [normalBudget,generatorBudget,rowBudget,columnBudget,normalStreamBound,normalRowBound]
    gcongr
  apply monotone.trans
  dsimp [normalBudget,generatorBudget,rowBudget,columnBudget,normalStreamBound,normalRowBound,normalPolynomialCoefficient]
  ring_nf
  omega
theorem complete_halts_polynomial (width : Nat) (equations : List Executable.Equation) :
    ∃ time output,
      time ≤ normalPolynomialCoefficient*((inputWord width (equationMatrix width equations)).length+1)^6 ∧
      HaltsAt complete.program (inputWord width (equationMatrix width equations)) time output ∧
      output.store 1=Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (Executable.normalSystem width equations)) := by
  obtain ⟨time,output,bounded,ran,stored⟩ := complete_halts width equations
  have length : (inputWord width (equationMatrix width equations)).length=
      2*width+1+(Encoding.rationalMatrix.encode (equationMatrix width equations)).length := by
    simp [inputWord,Encoding.frame_length]
  exact ⟨time,output,bounded.trans (normalBudget_polynomial _ _ _ (by omega) (by omega)),ran,stored⟩
end Counting.StackMachine.GaussianNormal
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000
@[simp] theorem rational_neg_length (value : Rat) :
    (Encoding.rational.encode (-value)).length=(Encoding.rational.encode value).length := by
  simp [Encoding.rational_length]
abbrev eliminateArithmetic : Routine 50 := sequence readCoefficient (sequence negate add)
def eliminationConstant : Nat := 5001+(100000001+MatrixAxpy.costConstant)
theorem eliminateArithmetic_executes (rows : List (List Rat)) (target source : Fin rows.length)
    (value : Rat) (selected : rows[target.val][source.val]?=some value)
    (sameLength : rows[target.val].length=rows[source.val].length) (saved : Fin 10 → List Bool) :
    ∃ time ≤ eliminationConstant*(6*((Encoding.rationalMatrix.encode rows).length+rows.length+1))^16,
      Executes eliminateArithmetic
        (ready (Encoding.rationalMatrix.encode rows) [] (List.replicate (target.val+1) true)
          (List.replicate (source.val+1) true) saved) time
        (ready (Encoding.rationalMatrix.encode (rows.set target.val
          (List.zipWith (fun a b => a+(-value)*b) rows[target.val] rows[source.val])))
          (Encoding.rational.encode (-value)) [] [] saved) := by
  obtain ⟨a,ha,ra⟩ := readCoefficient_executes rows target source.val value selected saved
  obtain ⟨b,hb,rb⟩ := negate_executes value (Encoding.rationalMatrix.encode rows)
    (List.replicate (target.val+1) true) (List.replicate (source.val+1) true) saved
  obtain ⟨c,hc,rc⟩ := add_executes (-value) rows target source sameLength saved
  have coefficient := RowScale.member_row_length_le rows[target.val] value (List.mem_of_getElem? selected)
  have rowBound := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[target.val] (List.getElem_mem target.isLt)
  change _ ≤ (Encoding.rationalMatrix.encode rows).length at rowBound
  let base := 6*((Encoding.rationalMatrix.encode rows).length+rows.length+1)
  have positive : 1 ≤ base := by dsimp [base];omega
  have indexBound := target.isLt
  have sourceBound := source.isLt
  have readBase : (Encoding.rationalMatrix.encode rows).length+target.val+source.val+3 ≤ base := by dsimp [base];omega
  have factorBase : (Encoding.rational.encode value).length+1 ≤ base := by dsimp [base];omega
  have operationBase : MatrixAxpy.sizeBound (-value) rows ≤ base := by
    simp only [MatrixAxpy.sizeBound,rational_neg_length];dsimp [base];omega
  have linear := Nat.le_self_pow (by decide : 16≠0) base
  have readBound : a ≤ 5000*base^16 := by omega
  have factorPower := Nat.pow_le_pow_left factorBase 3
  have higher := Nat.pow_le_pow_right positive (by decide : 3≤16)
  have scalarBound : b ≤ 100000000*base^16 := by omega
  have operationPower := Nat.mul_le_mul_left MatrixAxpy.costConstant (Nat.pow_le_pow_left operationBase 16)
  refine ⟨_,?_,ra.sequence (rb.sequence rc)⟩
  change a+1+(b+1+c) ≤ eliminationConstant*base^16
  have one : 1 ≤ base^16 := by exact one_le_pow₀ positive
  change _ ≤ ((5000+1)+((100000000+1)+MatrixAxpy.costConstant))*base^16
  simp only [Nat.add_mul,one_mul]
  exact Nat.add_le_add (Nat.add_le_add readBound one)
    (Nat.add_le_add (Nat.add_le_add scalarBound one) (hc.trans operationPower))
theorem eliminateArithmetic_augmented {q : Nat} (system : RationalSystem q) (target pivot : Fin q)
    (saved : Fin 10 → List Bool) :
    ∃ time ≤ eliminationConstant*(6*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+q+1))^16,
      Executes eliminateArithmetic
        (ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) []
          (List.replicate (target.val+1) true) (List.replicate (pivot.val+1) true) saved) time
        (ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix
          (StoredGaussian.materialize (system.applyRowOp (.add target pivot (-system.coeff target pivot))))))
          (Encoding.rational.encode (-system.coeff target pivot)) [] [] saved) := by
  simpa only [StoredGaussian.add_augmentedMatrix,StoredGaussian.augmentedMatrix_getElem,
    StoredGaussian.augmentedMatrix_length] using
    eliminateArithmetic_executes (StoredGaussian.augmentedMatrix system)
      ⟨target.val,by simp [target.isLt]⟩ ⟨pivot.val,by simp [pivot.isLt]⟩ (system.coeff target pivot)
      (by simp [StoredGaussian.augmentedRow,pivot.isLt]) (by simp) saved
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
@[simp] theorem rational_inv_length (value : Rat) :
    (Encoding.rational.encode value⁻¹).length=(Encoding.rational.encode value).length := by
  by_cases zero : value=0
  · simp [zero]
  · have numerator : value.num≠0 := by simpa using zero
    simp [Encoding.rational_length,Rat.num_inv,Rat.den_inv,numerator,Int.natAbs_mul,
      Int.natAbs_sign_of_ne_zero numerator,Nat.add_comm]
theorem clearSecond_executes (matrix factor first second : List Bool) (saved : Fin 10 → List Bool) :
    Executes (clear (39 : Fin 52)) (ready matrix factor first second saved) (second.length+1)
      (ready matrix factor first [] saved) := by
  have ran := clear_executes (39 : Fin 52) (ready matrix factor first second saved)
  change Executes _ _ (second.length+1) _ at ran
  convert ran using 1
  funext r;fin_cases r <;> simp [ready,bank,MatrixAxpy.file,RowAxpy.file]
abbrev normalizeArithmetic : Routine 50 := sequence readCoefficient
  (sequence inverse (sequence (clear 39) scale))
theorem normalizeArithmetic_executes (rows : List (List Rat)) (pivot : Fin rows.length) (value : Rat)
    (selected : rows[pivot.val][pivot.val]?=some value) (saved : Fin 10 → List Bool) :
    ∃ time ≤ 70000000000*(6*((Encoding.rationalMatrix.encode rows).length+rows.length+1))^4,
      Executes normalizeArithmetic
        (ready (Encoding.rationalMatrix.encode rows) [] (List.replicate (pivot.val+1) true)
          (List.replicate (pivot.val+1) true) saved) time
        (ready (Encoding.rationalMatrix.encode (rows.set pivot.val (rows[pivot.val].map (value⁻¹*·))))
          (Encoding.rational.encode value⁻¹) [] [] saved) := by
  obtain ⟨a,ha,ra⟩ := readCoefficient_executes rows pivot pivot.val value selected saved
  obtain ⟨b,hb,rb⟩ := inverse_executes value (Encoding.rationalMatrix.encode rows)
    (List.replicate (pivot.val+1) true) (List.replicate (pivot.val+1) true) saved
  have rc := clearSecond_executes (Encoding.rationalMatrix.encode rows) (Encoding.rational.encode value⁻¹)
    (List.replicate (pivot.val+1) true) (List.replicate (pivot.val+1) true) saved
  obtain ⟨d,hd,rd⟩ := scale_executes value⁻¹ rows pivot saved
  have coefficient := RowScale.member_row_length_le rows[pivot.val] value (List.mem_of_getElem? selected)
  have rowBound := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[pivot.val] (List.getElem_mem pivot.isLt)
  change _ ≤ (Encoding.rationalMatrix.encode rows).length at rowBound
  let base := 6*((Encoding.rationalMatrix.encode rows).length+rows.length+1)
  have positive : 1 ≤ base := by dsimp [base];omega
  have indexBound := pivot.isLt
  have readBase : (Encoding.rationalMatrix.encode rows).length+pivot.val+pivot.val+3 ≤ base := by dsimp [base];omega
  have factorBase : (Encoding.rational.encode value).length+1 ≤ base := by dsimp [base];omega
  have scaleBase : 2*(Encoding.rational.encode value⁻¹).length+(Encoding.rationalMatrix.encode rows).length+2 ≤ base := by
    rw [rational_inv_length];dsimp [base];omega
  have linear := Nat.le_self_pow (by decide : 4≠0) base
  have readBound : a ≤ 5000*base^4 := by omega
  have factorPower := Nat.pow_le_pow_left factorBase 3
  have higher := Nat.pow_le_pow_right positive (by decide : 3≤4)
  have scalarBound : b ≤ 100000000*base^4 := by omega
  have scalePower := Nat.pow_le_pow_left scaleBase 4
  have indexBase : pivot.val+2 ≤ base := by dsimp [base];omega
  have indexPower : pivot.val+2 ≤ base^4 := indexBase.trans linear
  have one : 1 ≤ base^4 := one_le_pow₀ positive
  refine ⟨_,?_,ra.sequence (rb.sequence (rc.sequence rd))⟩
  simp only [List.length_replicate]
  change a+1+(b+1+(pivot.val+1+1+1+d)) ≤ 70000000000*base^4
  omega
theorem normalizeArithmetic_augmented {q : Nat} (system : RationalSystem q) (pivot : Fin q)
    (saved : Fin 10 → List Bool) :
    ∃ time ≤ 70000000000*(6*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+q+1))^4,
      Executes normalizeArithmetic
        (ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) []
          (List.replicate (pivot.val+1) true) (List.replicate (pivot.val+1) true) saved) time
        (ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix
          (StoredGaussian.materialize (system.applyRowOp (.scale pivot (system.coeff pivot pivot)⁻¹)))))
          (Encoding.rational.encode (system.coeff pivot pivot)⁻¹) [] [] saved) := by
  simpa only [StoredGaussian.scale_augmentedMatrix,StoredGaussian.augmentedMatrix_getElem,
    StoredGaussian.augmentedMatrix_length] using
    normalizeArithmetic_executes (StoredGaussian.augmentedMatrix system)
      ⟨pivot.val,by simp [pivot.isLt]⟩ (system.coeff pivot pivot)
      (by simp [StoredGaussian.augmentedRow,pivot.isLt]) saved
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianPivot
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev copyColumn : Routine 29 := ofProgram (ListPrograms.copyProgram 28 1 2 4)
abbrev copySkip : Routine 29 := ofProgram (ListPrograms.copyProgram 28 1 3 4)
abbrev subtractCount : Routine 29 := ofProgram (Lookup.dropProgram 29 29 3)
abbrev prepareCounters : Routine 29 := sequence copyColumn (sequence copySkip (sequence subtractCount
  (sequence (pushBit 1 true) (sequence (pushBit 2 true) (pushBit 30 true)))))
theorem prepareCounters_executes (matrix : List Bool) (count pivot : Nat) :
    Executes prepareCounters (seed matrix (List.replicate pivot true) (List.replicate count true))
      (12*pivot+13) (state matrix pivot pivot (List.replicate (count-pivot) true) true) := by
  let p := List.replicate pivot true
  let c := List.replicate count true
  let initial := seed matrix p c
  let first := file matrix p p [] [] [] [] [] c []
  let second := file matrix p p p [] [] [] [] c []
  let third := file matrix p p [] [] [] [] [] (List.replicate (count-pivot) true) []
  let fourth := file matrix (true::p) p [] [] [] [] [] (List.replicate (count-pivot) true) []
  let fifth := file matrix (true::p) (true::p) [] [] [] [] [] (List.replicate (count-pivot) true) []
  have copyFirst := copy_executes 28 (1 : Fin 31) 2 4 (by decide) (by decide) (by decide) initial rfl
  have firstResult : Function.update initial 2 (initial 1++initial 2)=first := by
    funext r;fin_cases r <;> simp [initial,first,file]
  rw [firstResult] at copyFirst
  have copySecond := copy_executes 28 (1 : Fin 31) 3 4 (by decide) (by decide) (by decide) first rfl
  have secondResult : Function.update first 3 (first 1++first 3)=second := by
    funext r;fin_cases r <;> simp [first,second,file]
  rw [secondResult] at copySecond
  have dropped := Lookup.drop_executes 29 (29 : Fin 31) 3 (by decide) second
  have thirdResult : Function.update (Function.update second 3 []) 29 ((second 29).drop (second 3).length)=third := by
    funext r;fin_cases r <;> simp [second,third,file,p,c]
  rw [thirdResult] at dropped
  have pushFirst := pushBit_executes (1 : Fin 31) true third
  have fourthResult : Function.update third 1 (true::third 1)=fourth := by
    funext r;fin_cases r <;> simp [third,fourth,file]
  rw [fourthResult] at pushFirst
  have pushSecond := pushBit_executes (2 : Fin 31) true fourth
  have fifthResult : Function.update fourth 2 (true::fourth 2)=fifth := by
    funext r;fin_cases r <;> simp [fourth,fifth,file]
  rw [fifthResult] at pushSecond
  have pushActive := pushBit_executes (30 : Fin 31) true fifth
  have final : Function.update fifth 30 (true::fifth 30)=state matrix pivot pivot (List.replicate (count-pivot) true) true := by
    funext r;fin_cases r <;> simp [fifth,p,state,file,List.replicate_succ]
  rw [final] at pushActive
  have firstRun : Executes copyColumn initial (5*pivot+2) first := by
    simpa [initial,p,file] using copyFirst
  have secondRun : Executes copySkip first (5*pivot+2) second := by
    simpa [first,p,file] using copySecond
  have dropRun : Executes subtractCount second (2*pivot+1) third := by
    simpa [second,p,file] using dropped
  convert firstRun.sequence (secondRun.sequence (dropRun.sequence (pushFirst.sequence (pushSecond.sequence pushActive)))) using 1
  omega
def inputWord (rows : List (List Rat)) (pivot : Nat) : List Bool :=
  Encoding.frame (List.replicate pivot true)++Encoding.rationalMatrix.encode rows
abbrev prepareInput : Routine 29 := sequence (ofProgram (unframeProgram 28 0 1 5))
  (sequence readCount prepareCounters)
theorem prepareInput_executes (rows : List (List Rat)) (pivot : Nat) :
    ∃ time ≤ 2000*((inputWord rows pivot).length+1)^3,
      Executes prepareInput (seed (inputWord rows pivot) [] []) time
        (state (Encoding.rationalMatrix.encode rows) pivot pivot (List.replicate (rows.length-pivot) true) true) := by
  have parsed := unframe_canonical_executes 28 (0 : Fin 31) 1 5 (by decide) (by decide) (by decide)
    (seed (inputWord rows pivot) [] []) (List.replicate pivot true) (Encoding.rationalMatrix.encode rows) rfl rfl
  have parseResult : Function.update (Function.update (seed (inputWord rows pivot) [] []) 0 (Encoding.rationalMatrix.encode rows))
      1 (List.replicate pivot true++seed (inputWord rows pivot) [] [] 1) = seed (Encoding.rationalMatrix.encode rows) (List.replicate pivot true) [] := by
    funext r;fin_cases r <;> simp [file]
  rw [parseResult] at parsed
  obtain ⟨countTime,countBound,counted⟩ := readCount_executes rows (List.replicate pivot true)
  have counters := prepareCounters_executes (Encoding.rationalMatrix.encode rows) rows.length pivot
  refine ⟨5*pivot+2+1+(countTime+1+(12*pivot+13)),?_,?_⟩
  · have length : (inputWord rows pivot).length=2*pivot+1+(Encoding.rationalMatrix.encode rows).length := by
      simp [inputWord,Encoding.frame_length]
    have power := Nat.pow_le_pow_left
      (show (Encoding.rationalMatrix.encode rows).length+1≤(inputWord rows pivot).length+1 by omega) 3
    have linear := Nat.le_self_pow (by decide : 3≠0) ((inputWord rows pivot).length+1)
    omega
  · simpa only [List.length_replicate] using parsed.sequence (counted.sequence counters)
end Counting.StackMachine.GaussianPivot
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianPivot
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem Routine
abbrev complete : Routine 29 := sequence prepareInput (sequence loop formatResult)
theorem search_index_le (value : Nat → Rat) (count start : Nat) :
    (search value count start).1 ≤ start+count := by
  induction count generalizing start with
  | zero => simp [search]
  | succ count ih =>
    by_cases zero : value start=0
    · simpa only [search,if_pos zero,show start+(count+1)=start+1+count by omega] using ih (start+1)
    · simp [search,zero]
theorem matrix_row_count_le (rows : List (List Rat)) :
    rows.length ≤ (Encoding.rationalMatrix.encode rows).length := by
  have fields : ∀ values : List (List Rat), values.length ≤ (Encoding.sequence (Encoding.framed Encoding.rationalRow) values).length := by
    intro values
    induction values with
    | nil => rfl
    | cons value values ih =>
      simp only [Encoding.sequence,Encoding.framed_length,List.length_append,List.length_cons]
      omega
  have bounded := fields rows
  change rows.length ≤ (Encoding.frame rows.length.bits++Encoding.sequence (Encoding.framed Encoding.rationalRow) rows).length
  simp only [List.length_append]
  omega
theorem complete_halts {q : Nat} (system : RationalSystem q) (pivot : Fin q) :
    ∃ steps output,
      steps  ≤  50000*((inputWord (StoredGaussian.augmentedMatrix system) pivot.val).length+1)^3 ∧
      HaltsAt complete.program (inputWord (StoredGaussian.augmentedMatrix system) pivot.val) steps output ∧
      output.store 1=Encoding.optionalNatural.encode ((findPivot? system pivot).map Fin.val) := by
  let rows := StoredGaussian.augmentedMatrix system
  let matrix := Encoding.rationalMatrix.encode rows
  let input := inputWord rows pivot.val
  let found := search (columnValue system pivot) (q-pivot.val) pivot.val
  obtain ⟨prepareTime,prepareBound,prepared⟩ := prepareInput_executes rows pivot.val
  obtain ⟨loopTime,loopBound,searched⟩ := loop_executes rows pivot.val (columnValue system pivot)
    (augmented_entries system pivot) (q-pivot.val) pivot.val (by simp [rows])
  simp only [rows,StoredGaussian.augmentedMatrix_length] at prepared loopBound
  obtain ⟨formatTime,formatBound,formatted⟩ := formatResult_executes matrix found.1 pivot.val found.2
  have exactResult : (if found.2 then none else some found.1)=(findPivot? system pivot).map Fin.val :=
    searchResult_findPivot system pivot
  rw [exactResult] at formatted
  obtain ⟨finish,ran,halted,stored⟩ := prepared.sequence (searched.sequence formatted)
  have countBound : q ≤ matrix.length := by simpa [rows] using matrix_row_count_le rows
  have inputLength : input.length=2*pivot.val+1+matrix.length := by simp [input,inputWord,Encoding.frame_length,matrix]
  have indexBound : found.1 ≤ q := by
    have bounded := search_index_le (columnValue system pivot) (q-pivot.val) pivot.val
    change found.1 ≤ pivot.val+(q-pivot.val) at bounded
    omega
  have candidateBound : q-pivot.val ≤ input.length := by omega
  have baseBound : matrix.length+q+pivot.val+(q-pivot.val)+7 ≤ 7*(input.length+1) := by omega
  have loopLimit : loopTime ≤ 40000*(input.length+1)^2 := by
    apply loopBound.trans
    change (q-pivot.val)*(5000*(matrix.length+q+pivot.val+(q-pivot.val)+7)+2)+1 ≤ _
    calc
      _  ≤  input.length*(5000*(7*(input.length+1))+2)+1 := by gcongr
      _  ≤  _ := by nlinarith
  have formatLimit : formatTime ≤ 80*(input.length+1)^2 := by
    apply formatBound.trans
    calc
      _  ≤ 20*(2*(input.length+1))^2 := by gcongr;omega
      _ = _ := by ring
  have quadratic : (input.length+1)^2 ≤ (input.length+1)^3 := by
    calc
      _  ≤ (input.length+1)^2*(input.length+1) := Nat.le_mul_of_pos_right _ (by omega)
      _ = _ := by ring
  refine ⟨prepareTime+1+(loopTime+1+formatTime),finish,?_,⟨?_,halted⟩,?_⟩
  · change prepareTime ≤ 2000*(input.length+1)^3 at prepareBound
    change _  ≤ 50000*(input.length+1)^3
    have positive := Nat.one_le_pow' 3 input.length
    omega
  · have start : initial complete.program input=⟨0,seed input [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r;fin_cases r <;> simp [file]
    rw [start]
    exact ran
  · rw [stored]
    rfl
end Counting.StackMachine.GaussianPivot
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
abbrev findPivot : Routine 50 := sequence prepareSearch (sequence searchLoop (clear 39))
theorem findPivot_executes {q : Nat} (system : RationalSystem q) (pivot : Fin q)
    (saved : Fin 10 → List Bool) (hp : saved 0=List.replicate (pivot.val+1) true)
    (hd : saved 1=List.replicate q true) :
    ∃ time result exhausted,
      time ≤ 50000*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+q+1)^2 ∧
      Executes findPivot
        (ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) [] [] []
          (searchSaved saved [] [] [])) time
        (ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) [] [] []
          (searchSaved saved (List.replicate (result+1) true) [] [exhausted])) ∧
      (if exhausted then none else some result)=(findPivot? system pivot).map Fin.val := by
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)
  have prepared := prepareSearch_executes matrix pivot.val q saved hp hd
  obtain ⟨time,result,exhausted,bounded,ran,correct⟩ := searchLoop_augmented system pivot saved
  have cleaned := clearSecond_executes matrix [] [] (List.replicate (pivot.val+1) true)
    (searchSaved saved (List.replicate (result+1) true) [] [exhausted])
  refine ⟨_,result,exhausted,?_,prepared.sequence (ran.sequence cleaned),correct⟩
  simp only [List.length_replicate]
  let size := matrix.length+q+1
  have indexBound := pivot.isLt
  have positive : 1 ≤ size := by dsimp [size];omega
  have countBound : q-pivot.val ≤ size := by dsimp [size];omega
  have pivotBound : pivot.val ≤ size := by dsimp [size];omega
  have dimensionBound : q ≤ size := by dsimp [size];omega
  have inner : matrix.length+q+pivot.val+(q-pivot.val)+7 ≤ 7*size := by dsimp [size];omega
  change time ≤ (q-pivot.val)*(5000*(matrix.length+q+pivot.val+(q-pivot.val)+7)+2)+1 at bounded
  change 17*pivot.val+5*q+32+1+(time+1+(pivot.val+1+1)) ≤ 50000*size^2
  have stepBound := Nat.mul_le_mul countBound (show
    5000*(matrix.length+q+pivot.val+(q-pivot.val)+7)+2 ≤ 35000*size+2 by omega)
  nlinarith
theorem findPivot_bounded_executes {q : Nat} (system : RationalSystem q) (pivot : Fin q)
    (saved : Fin 10 → List Bool) (hp : saved 0=List.replicate (pivot.val+1) true)
    (hd : saved 1=List.replicate q true) :
    ∃ time result exhausted,
      time ≤ 50000*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+q+1)^2 ∧
      result ≤ q ∧
      Executes findPivot
        (ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) [] [] []
          (searchSaved saved [] [] [])) time
        (ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) [] [] []
          (searchSaved saved (List.replicate (result+1) true) [] [exhausted])) ∧
      (if exhausted then none else some result)=(findPivot? system pivot).map Fin.val := by
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)
  let found := GaussianPivot.search (GaussianPivot.columnValue system pivot) (q-pivot.val) pivot.val
  have prepared := prepareSearch_executes matrix pivot.val q saved hp hd
  obtain ⟨time,bounded,ran⟩ := searchLoop_executes (StoredGaussian.augmentedMatrix system) pivot.val
    (GaussianPivot.columnValue system pivot) (GaussianPivot.augmented_entries system pivot)
    (q-pivot.val) pivot.val (by simp) saved
  have cleaned := clearSecond_executes matrix [] [] (List.replicate (pivot.val+1) true)
    (searchSaved saved (List.replicate (found.1+1) true) [] [found.2])
  have indexBound : found.1 ≤ q := by
    have upper := GaussianPivot.search_index_le (GaussianPivot.columnValue system pivot) (q-pivot.val) pivot.val
    have valid := pivot.isLt
    dsimp [found];omega
  refine ⟨_,found.1,found.2,?_,indexBound,prepared.sequence (ran.sequence cleaned),
    GaussianPivot.searchResult_findPivot system pivot⟩
  simp only [List.length_replicate]
  let size := matrix.length+q+1
  have pivotValid := pivot.isLt
  have positive : 1 ≤ size := by dsimp [size];omega
  have countBound : q-pivot.val ≤ size := by dsimp [size];omega
  have pivotBound : pivot.val ≤ size := by dsimp [size];omega
  have dimensionBound : q ≤ size := by dsimp [size];omega
  have inner : matrix.length+q+pivot.val+(q-pivot.val)+7 ≤ 7*size := by dsimp [size];omega
  simp only [StoredGaussian.augmentedMatrix_length] at bounded
  change time ≤ (q-pivot.val)*(5000*(matrix.length+q+pivot.val+(q-pivot.val)+7)+2)+1 at bounded
  change 17*pivot.val+5*q+32+1+(time+1+(pivot.val+1+1)) ≤ 50000*size^2
  have stepBound := Nat.mul_le_mul countBound (show
    5000*(matrix.length+q+pivot.val+(q-pivot.val)+7)+2 ≤ 35000*size+2 by omega)
  nlinarith
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine
set_option backward.isDefEq.respectTransparency false
def savedRole (index : Fin 10) : Fin 52 := ⟨index.val+42,by omega⟩
@[simp] theorem bank_saved (workspace : Fin 42 → List Bool) (saved : Fin 10 → List Bool) (index : Fin 10) :
    bank workspace saved (savedRole index)=saved index := by
  simp [bank,savedRole]
@[simp] theorem ready_saved (matrix factor first second : List Bool) (saved : Fin 10 → List Bool) (index : Fin 10) :
    ready matrix factor first second saved (savedRole index)=saved index := bank_saved _ _ _
theorem update_saved (matrix factor first second : List Bool) (saved : Fin 10 → List Bool)
    (index : Fin 10) (value : List Bool) :
    Function.update (ready matrix factor first second saved) (savedRole index) value=
      ready matrix factor first second (Function.update saved index value) := by
  funext r
  by_cases small : r.val < 42
  · have different : r≠savedRole index := by intro equal;have := congrArg Fin.val equal;simp only [savedRole] at this;omega
    simp [Function.update_of_ne different,ready,bank,small]
  · have equal : r=savedRole index ↔ (⟨r.val-42,by omega⟩ : Fin 10)=index := by
      simp only [Fin.ext_iff,savedRole];omega
    simp only [ready,bank,dif_neg small,Function.update_apply,equal]
abbrev loadFirst (source : Fin 10) : Routine 50 := ofProgram (ListPrograms.copyProgram 49 (savedRole source) 38 1)
abbrev loadSecond (source : Fin 10) : Routine 50 := ofProgram (ListPrograms.copyProgram 49 (savedRole source) 39 1)
theorem loadFirst_executes (source : Fin 10) (matrix factor second : List Bool) (saved : Fin 10 → List Bool) :
    Executes (loadFirst source) (ready matrix factor [] second saved) (5*(saved source).length+2)
      (ready matrix factor (saved source) second saved) := by
  have ran := copy_executes 49 (savedRole source) 38 1 (by simp [savedRole,Fin.ext_iff])
    (by simp [savedRole,Fin.ext_iff]) (by decide) (ready matrix factor [] second saved) rfl
  rw [ready_saved] at ran
  simp +instances only [ListPrograms.copyProgram] at ran
  convert ran using 1
  · rfl
  · funext r;fin_cases r <;> simp [ready,bank,MatrixAxpy.file,RowAxpy.file]
theorem loadSecond_executes (source : Fin 10) (matrix factor first : List Bool) (saved : Fin 10 → List Bool) :
    Executes (loadSecond source) (ready matrix factor first [] saved) (5*(saved source).length+2)
      (ready matrix factor first (saved source) saved) := by
  have ran := copy_executes 49 (savedRole source) 39 1 (by simp [savedRole,Fin.ext_iff])
    (by simp [savedRole,Fin.ext_iff]) (by decide) (ready matrix factor first [] saved) rfl
  rw [ready_saved] at ran
  simp +instances only [ListPrograms.copyProgram] at ran
  convert ran using 1
  · rfl
  · funext r;fin_cases r <;> simp [ready,bank,MatrixAxpy.file,RowAxpy.file]
abbrev loadPair (first second : Fin 10) : Routine 50 := sequence (loadFirst first) (loadSecond second)
theorem loadPair_executes (first second : Fin 10) (matrix factor : List Bool) (saved : Fin 10 → List Bool) :
    Executes (loadPair first second) (ready matrix factor [] [] saved)
      (5*(saved first).length+5*(saved second).length+5)
      (ready matrix factor (saved first) (saved second) saved) := by
  convert (loadFirst_executes first matrix factor [] saved).sequence
    (loadSecond_executes second matrix factor (saved first) saved) using 1
  omega
theorem clearFactor_executes (matrix factor first second : List Bool) (saved : Fin 10 → List Bool) :
    Executes (clear (0 : Fin 52)) (ready matrix factor first second saved) (factor.length+1)
      (ready matrix [] first second saved) := by
  have ran := clear_executes (0 : Fin 52) (ready matrix factor first second saved)
  change Executes _ _ (factor.length+1) _ at ran
  convert ran using 1
  funext r;fin_cases r <;> simp [ready,bank,MatrixAxpy.file,RowAxpy.file]
def comparisonRoles : Fin 6 ↪ Fin 52 := ⟨![42,48,50,1,2,3],by decide⟩
abbrev compareRow : Routine 50 := Compare.preservingEquality 46 comparisonRoles
theorem compareRow_executes (matrix : List Bool) (saved : Fin 10 → List Bool) (empty : saved 8=[]) :
    Executes compareRow (ready matrix [] [] [] saved) (Compare.preservingCost (saved 0) (saved 6))
      (ready matrix [] [] [] (Function.update saved 8 [decide (saved 0=saved 6)])) := by
  have ran := Compare.preservingEquality_executes 46 comparisonRoles (ready matrix [] [] [] saved) rfl rfl rfl
  have first : ready matrix [] [] [] saved (comparisonRoles 0)=saved 0 := by simp [comparisonRoles,ready,bank]
  have second : ready matrix [] [] [] saved (comparisonRoles 1)=saved 6 := by simp [comparisonRoles,ready,bank]
  rw [first,second] at ran
  convert ran using 1
  funext r;fin_cases r <;> simp [comparisonRoles,ready,bank,MatrixAxpy.file,RowAxpy.file,empty]
end Counting.StackMachine.GaussianBank
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
def stateSaved {q : Nat} (state : GaussianState q) (pivot : Nat)
    (candidate row counter flag : List Bool) : Fin 10 → List Bool :=
  ![List.replicate (pivot+1) true,List.replicate q true,candidate,[state.ok],
    Encoding.gaussianOpsRev (state.opsRev.map RawRowOp.ofRowOp),List.replicate state.opsRev.length true,
    row,counter,flag,[]]
def stateStore {q : Nat} (state : GaussianState q) (pivot : Nat)
    (candidate row counter flag : List Bool) : Fin 52 → List Bool :=
  ready (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)) [] [] []
    (stateSaved state pivot candidate row counter flag)
@[simp] theorem stateSaved_pivot {q : Nat} (state : GaussianState q) (pivot : Nat)
    (candidate row counter flag : List Bool) :
    stateSaved state pivot candidate row counter flag 0=List.replicate (pivot+1) true := rfl
@[simp] theorem stateSaved_dimension {q : Nat} (state : GaussianState q) (pivot : Nat)
    (candidate row counter flag : List Bool) :
    stateSaved state pivot candidate row counter flag 1=List.replicate q true := rfl
theorem searchSaved_stateSaved {q : Nat} (state : GaussianState q) (pivot : Nat)
    (oldCandidate row oldCounter oldFlag candidate counter flag : List Bool) :
    searchSaved (stateSaved state pivot oldCandidate row oldCounter oldFlag) candidate counter flag=
      stateSaved state pivot candidate row counter flag := by
  funext r;fin_cases r <;> simp [searchSaved,stateSaved]
theorem swapped_pivot_value {q : Nat} (state : GaussianState q) (pivot row : Fin q) :
    (StoredGaussian.emit state (.swap pivot row)).system.coeff pivot pivot=state.system.coeff row pivot := by
  simp [StoredGaussian.emit,applyRowOp,RowOp.transform]
theorem pivotStep_of_found {q : Nat} (state : GaussianState q) (pivot row : Fin q)
    (active : state.ok=true) (found : findPivot? state.system pivot=some row) :
    StoredGaussian.pivotStep state pivot=
      StoredGaussian.eliminateRows pivot (List.finRange q)
        (StoredGaussian.emit (StoredGaussian.emit state (.swap pivot row))
          (.scale pivot (state.system.coeff row pivot)⁻¹)) := by
  have nonzero := (DirectedCounting.GaussianGeneratorCompleteness.findPivot?_some_property state.system pivot row found).2
  simp only [StoredGaussian.pivotStep,active,if_true,found,swapped_pivot_value,if_neg nonzero]
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
def pivotLogRoles : GaussianTranscript.Workspace 43 := ⟨![42,44,0,46,47,1,2,3,4],by decide⟩
def rowLogRoles : GaussianTranscript.Workspace 43 := ⟨![48,42,0,46,47,1,2,3,4],by decide⟩
def logSaved (saved : Fin 10 → List Bool) (operation : RawRowOp) : Fin 10 → List Bool :=
  Function.update (Function.update saved 4 (Encoding.frame (Encoding.rawRowOp.encode operation)++saved 4))
    5 (true::saved 5)
abbrev recordSwap : Routine 50 := GaussianTranscript.emit .swap 43 pivotLogRoles
abbrev recordScale : Routine 50 := GaussianTranscript.emit .scale 43 pivotLogRoles
abbrev recordAdd : Routine 50 := GaussianTranscript.emit .add 43 rowLogRoles
theorem recordSwap_executes (matrix factor : List Bool) (pivot row : Nat) (saved : Fin 10 → List Bool)
    (hp : saved 0=List.replicate (pivot+1) true) (hr : saved 2=List.replicate (row+1) true) :
    ∃ time ≤ 200*(pivot+row+15)^2,
      Executes recordSwap (ready matrix factor [] [] saved) time
        (ready matrix factor [] [] (logSaved saved (.swap pivot row))) := by
  obtain ⟨time,bounded,ran⟩ := GaussianTranscript.emit_operation_executes .swap 43 pivotLogRoles
    (ready matrix factor [] [] saved) pivot row 0
    (by simpa [pivotLogRoles,ready,bank] using hp)
    (by intro _;simpa [pivotLogRoles,ready,bank] using hr)
    (by simp) rfl rfl rfl rfl
  refine ⟨time,?_,?_⟩
  · simpa [GaussianTranscript.factorWord,Encoding.rational_length] using bounded
  · convert ran using 1
    funext r;fin_cases r <;> simp [GaussianTranscript.result,GaussianTranscript.Kind.operation,
      logSaved,pivotLogRoles,ready,bank,MatrixAxpy.file,RowAxpy.file]
theorem recordScale_executes (matrix : List Bool) (factor : Rat) (pivot : Nat) (saved : Fin 10 → List Bool)
    (hp : saved 0=List.replicate (pivot+1) true) :
    ∃ time ≤ 200*(pivot+(Encoding.rational.encode factor).length+10)^2,
      Executes recordScale (ready matrix (Encoding.rational.encode factor) [] [] saved) time
        (ready matrix (Encoding.rational.encode factor) [] [] (logSaved saved (.scale pivot factor))) := by
  obtain ⟨time,bounded,ran⟩ := GaussianTranscript.emit_operation_executes .scale 43 pivotLogRoles
    (ready matrix (Encoding.rational.encode factor) [] [] saved) pivot 0 factor
    (by simpa [pivotLogRoles,ready,bank] using hp) (by simp) (by intro _;rfl) rfl rfl rfl rfl
  refine ⟨time,?_,?_⟩
  · simpa [GaussianTranscript.factorWord,pivotLogRoles,ready,bank,MatrixAxpy.file,RowAxpy.file] using bounded
  · convert ran using 1
    funext r;fin_cases r <;> simp [GaussianTranscript.result,GaussianTranscript.Kind.operation,
      logSaved,pivotLogRoles,ready,bank,MatrixAxpy.file,RowAxpy.file]
theorem recordAdd_executes (matrix : List Bool) (factor : Rat) (target source : Nat) (saved : Fin 10 → List Bool)
    (ht : saved 6=List.replicate (target+1) true) (hs : saved 0=List.replicate (source+1) true) :
    ∃ time ≤ 200*(target+source+(Encoding.rational.encode factor).length+10)^2,
      Executes recordAdd (ready matrix (Encoding.rational.encode factor) [] [] saved) time
        (ready matrix (Encoding.rational.encode factor) [] [] (logSaved saved (.add target source factor))) := by
  obtain ⟨time,bounded,ran⟩ := GaussianTranscript.emit_operation_executes .add 43 rowLogRoles
    (ready matrix (Encoding.rational.encode factor) [] [] saved) target source factor
    (by simpa [rowLogRoles,ready,bank] using ht)
    (by intro _;simpa [rowLogRoles,ready,bank] using hs) (by intro _;rfl) rfl rfl rfl rfl
  refine ⟨time,?_,?_⟩
  · simpa [GaussianTranscript.factorWord,rowLogRoles,ready,bank,MatrixAxpy.file,RowAxpy.file] using bounded
  · convert ran using 1
    funext r;fin_cases r <;> simp [GaussianTranscript.result,GaussianTranscript.Kind.operation,
      logSaved,rowLogRoles,ready,bank,MatrixAxpy.file,RowAxpy.file]
theorem logSaved_stateSaved {q : Nat} (state : GaussianState q) (pivot : Nat)
    (candidate row counter flag : List Bool) (operation : RowOp q) :
    logSaved (stateSaved state pivot candidate row counter flag) (RawRowOp.ofRowOp operation)=
      stateSaved (StoredGaussian.emit state operation) pivot candidate row counter flag := by
  funext r;fin_cases r <;> simp [logSaved,stateSaved,StoredGaussian.emit,List.replicate_succ]
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
abbrev eliminateRecorded : Routine 50 := sequence (loadPair 6 0)
  (sequence eliminateArithmetic (sequence recordAdd (clear 0)))
def recordedAddCost {q : Nat} (system : RationalSystem q) (target pivot : Fin q) : Nat :=
  let factor := Encoding.rational.encode (-system.coeff target pivot)
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)
  (5*(target.val+1)+5*(pivot.val+1)+5)+1+
    (eliminationConstant*(6*(matrix.length+q+1))^16+1+
      (200*(target.val+pivot.val+factor.length+10)^2+1+(factor.length+1)))
theorem eliminateRecorded_executes {q : Nat} (state : GaussianState q) (target pivot : Fin q)
    (counter : List Bool) :
    ∃ time ≤ recordedAddCost state.system target pivot,
      Executes eliminateRecorded
        (stateStore state pivot.val [] (List.replicate (target.val+1) true) counter []) time
        (stateStore (StoredGaussian.emit state (.add target pivot (-state.system.coeff target pivot)))
          pivot.val [] (List.replicate (target.val+1) true) counter []) := by
  let factor := Encoding.rational.encode (-state.system.coeff target pivot)
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)
  let operation : RowOp q := .add target pivot (-state.system.coeff target pivot)
  let updated := StoredGaussian.emit state operation
  let result := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix updated.system)
  let saved := stateSaved state pivot.val [] (List.replicate (target.val+1) true) counter []
  have loaded := loadPair_executes 6 0 matrix [] saved
  change Executes (loadPair 6 0) (ready matrix [] [] [] saved)
    (5*(List.replicate (target.val+1) true).length+5*(List.replicate (pivot.val+1) true).length+5)
    (ready matrix [] (List.replicate (target.val+1) true) (List.replicate (pivot.val+1) true) saved) at loaded
  simp only [List.length_replicate] at loaded
  obtain ⟨arithmeticTime,arithmeticBound,arithmetic⟩ := eliminateArithmetic_augmented state.system target pivot saved
  change Executes eliminateArithmetic _ arithmeticTime (ready result factor [] [] saved) at arithmetic
  obtain ⟨recordTime,recordBound,recorded⟩ := recordAdd_executes result (-state.system.coeff target pivot)
    target.val pivot.val saved rfl rfl
  change Executes recordAdd (ready result factor [] [] saved) recordTime
    (ready result factor [] [] (logSaved saved (RawRowOp.ofRowOp operation))) at recorded
  have erased := clearFactor_executes result factor [] [] (logSaved saved (RawRowOp.ofRowOp operation))
  have finalSaved : logSaved saved (RawRowOp.ofRowOp operation)=
      stateSaved updated pivot.val [] (List.replicate (target.val+1) true) counter [] :=
    logSaved_stateSaved state pivot.val [] (List.replicate (target.val+1) true) counter [] operation
  rw [finalSaved] at erased
  have combined := loaded.sequence (arithmetic.sequence (recorded.sequence (by simpa only [finalSaved] using erased)))
  refine ⟨_,?_,combined⟩
  unfold recordedAddCost
  exact Nat.add_le_add_left (Nat.add_le_add
    (Nat.add_le_add_right arithmeticBound 1)
    (Nat.add_le_add_right (Nat.add_le_add_right recordBound 1) (factor.length+1))) _
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
theorem clearSaved_executes (index : Fin 10) (matrix factor first second : List Bool)
    (saved : Fin 10 → List Bool) :
    Executes (clear (savedRole index)) (ready matrix factor first second saved) ((saved index).length+1)
      (ready matrix factor first second (Function.update saved index [])) := by
  have ran := clear_executes (savedRole index) (ready matrix factor first second saved)
  rw [ready_saved,update_saved] at ran
  exact ran
theorem pushSaved_executes (index : Fin 10) (bit : Bool) (matrix factor first second : List Bool)
    (saved : Fin 10 → List Bool) :
    Executes (pushBit (savedRole index) bit) (ready matrix factor first second saved) 1
      (ready matrix factor first second (Function.update saved index (bit::saved index))) := by
  have ran := pushBit_executes (savedRole index) bit (ready matrix factor first second saved)
  rw [ready_saved,update_saved] at ran
  exact ran
abbrev setSavedFlag (index : Fin 10) (bit : Bool) : Routine 50 :=
  sequence (clear (savedRole index)) (pushBit (savedRole index) bit)
theorem setSavedFlag_executes (index : Fin 10) (bit : Bool) (matrix factor first second : List Bool)
    (saved : Fin 10 → List Bool) :
    Executes (setSavedFlag index bit) (ready matrix factor first second saved) ((saved index).length+3)
      (ready matrix factor first second (Function.update saved index [bit])) := by
  have firstRun := clearSaved_executes index matrix factor first second saved
  have secondRun := pushSaved_executes index bit matrix factor first second (Function.update saved index [])
  simp only [Function.update_self,Function.update_idem] at secondRun
  convert firstRun.sequence secondRun using 1
abbrev failSearch : Routine 50 := sequence (clear 44) (sequence (clear 50) (setSavedFlag 3 false))
theorem failSearch_executes {q : Nat} (state : GaussianState q) (pivot result : Nat) :
    Executes failSearch (stateStore state pivot (List.replicate (result+1) true) [] [] [true])
      (result+10) (stateStore state.fail pivot [] [] [] []) := by
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)
  let saved := stateSaved state pivot (List.replicate (result+1) true) [] [] [true]
  have a := clearSaved_executes 2 matrix [] [] [] saved
  have aStore : Function.update saved 2 []=stateSaved state pivot [] [] [] [true] := by
    funext r;fin_cases r <;> simp [saved,stateSaved]
  rw [aStore] at a
  have b := clearSaved_executes 8 matrix [] [] [] (stateSaved state pivot [] [] [] [true])
  have bStore : Function.update (stateSaved state pivot [] [] [] [true]) 8 []=stateSaved state pivot [] [] [] [] := by
    funext r;fin_cases r <;> simp [stateSaved]
  rw [bStore] at b
  have c := setSavedFlag_executes 3 false matrix [] [] [] (stateSaved state pivot [] [] [] [])
  have cStore : Function.update (stateSaved state pivot [] [] [] []) 3 [false]=stateSaved state.fail pivot [] [] [] [] := by
    funext r;fin_cases r <;> simp [stateSaved,GaussianState.fail]
  rw [cStore] at c
  have aTime : (saved 2).length+1=result+2 := by simp [saved,stateSaved]
  rw [aTime] at a
  change Executes (clear 50) _ 2 _ at b
  change Executes (setSavedFlag 3 false) _ 4 _ at c
  convert a.sequence (b.sequence c) using 1
  all_goals rfl
abbrev initializeRows : Routine 50 := sequence
  (ofProgram (ListPrograms.copyProgram 49 43 49 1)) (pushBit 48 true)
theorem initializeRows_executes {q : Nat} (state : GaussianState q) (pivot : Nat) :
    Executes initializeRows (stateStore state pivot [] [] [] []) (5*q+4)
      (stateStore state pivot [] [true] (List.replicate q true) []) := by
  let initial := stateStore state pivot [] [] [] []
  let copied := stateStore state pivot [] [] (List.replicate q true) []
  have a := copy_executes 49 (43 : Fin 52) 49 1 (by decide) (by decide) (by decide) initial rfl
  have aStore : Function.update initial 49 (initial 43++initial 49)=copied := by
    funext r;fin_cases r <;> simp [initial,copied,stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file]
  rw [aStore] at a
  have aTime : (initial 43).length=q := by simp [initial,stateStore,stateSaved,ready,bank]
  rw [aTime] at a
  have b := pushBit_executes (48 : Fin 52) true copied
  have bStore : Function.update copied 48 (true::copied 48)=stateStore state pivot [] [true] (List.replicate q true) [] := by
    funext r;fin_cases r <;> simp [copied,stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file]
  rw [bStore] at b
  simp +instances only [ListPrograms.copyProgram] at a
  convert a.sequence b using 1
  all_goals rfl
theorem incrementRow_executes {q : Nat} (state : GaussianState q) (pivot row : Nat) (counter : List Bool) :
    Executes (pushBit (48 : Fin 52) true)
      (stateStore state pivot [] (List.replicate (row+1) true) counter []) 1
      (stateStore state pivot [] (List.replicate (row+2) true) counter []) := by
  have ran := pushBit_executes (48 : Fin 52) true
    (stateStore state pivot [] (List.replicate (row+1) true) counter [])
  convert ran using 1
  funext r;fin_cases r <;> simp [stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,List.replicate_succ]
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
abbrev rowStep : Routine 50 := sequence compareRow
  (branchRead 50 (clear 50) (sequence (clear 50) eliminateRecorded))
def rowStepCost {q : Nat} (system : RationalSystem q) (pivot row : Fin q) : Nat :=
  Compare.preservingCost (List.replicate (pivot.val+1) true) (List.replicate (row.val+1) true)+
    recordedAddCost system row pivot+7
theorem clearStateFlag_executes {q : Nat} (state : GaussianState q) (pivot : Nat)
    (candidate row counter : List Bool) (flag : Bool) :
    Executes (clear (50 : Fin 52)) (stateStore state pivot candidate row counter [flag]) 2
      (stateStore state pivot candidate row counter []) := by
  have ran := clearSaved_executes 8 (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)) [] [] []
    (stateSaved state pivot candidate row counter [flag])
  have updated : Function.update (stateSaved state pivot candidate row counter [flag]) 8 []=
      stateSaved state pivot candidate row counter [] := by
    funext r;fin_cases r <;> simp [stateSaved]
  rw [updated] at ran
  exact ran
theorem rowStep_executes {q : Nat} (state : GaussianState q) (pivot row : Fin q)
    (active : state.ok=true) (counter : List Bool) :
    ∃ time ≤ rowStepCost state.system pivot row,
      Executes rowStep (stateStore state pivot.val [] (List.replicate (row.val+1) true) counter []) time
        (stateStore (StoredGaussian.eliminateOne pivot state row) pivot.val [] (List.replicate (row.val+1) true) counter []) := by
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)
  let rowCode := List.replicate (row.val+1) true
  let pivotCode := List.replicate (pivot.val+1) true
  let saved := stateSaved state pivot.val [] rowCode counter []
  have compared := compareRow_executes matrix saved rfl
  have sameWords : pivotCode=rowCode ↔ row=pivot := by
    constructor
    · intro equal
      have lengths := congrArg List.length equal
      simp only [pivotCode,rowCode,List.length_replicate] at lengths
      apply Fin.ext;omega
    · intro equal;subst row;rfl
  have sameDecision : decide (pivotCode=rowCode)=decide (row=pivot) := by
    exact decide_eq_decide.mpr sameWords
  have comparisonResult : ready matrix [] [] [] (Function.update saved 8 [decide (saved 0=saved 6)])=
      stateStore state pivot.val [] rowCode counter [decide (row=pivot)] := by
    funext r;fin_cases r <;> simp [saved,stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,
      ←sameDecision,pivotCode,rowCode,matrix]
  rw [comparisonResult] at compared
  change Executes compareRow (stateStore state pivot.val [] rowCode counter [])
    (Compare.preservingCost pivotCode rowCode) (stateStore state pivot.val [] rowCode counter [decide (row=pivot)]) at compared
  by_cases same : row=pivot
  · have cleared := clearStateFlag_executes state pivot.val [] rowCode counter true
    have selected : Executes (if true then clear (50 : Fin 52) else sequence (clear 50) eliminateRecorded)
        (stateStore state pivot.val [] rowCode counter [true]) 2 (stateStore state pivot.val [] rowCode counter []) := cleared
    have branch := branchRead_executes (50 : Fin 52) (clear 50) (sequence (clear 50) eliminateRecorded)
      true [] _ _ 2 rfl selected
    simp only [same,decide_true] at compared
    have result : StoredGaussian.eliminateOne pivot state row=state := by simp [StoredGaussian.eliminateOne,active,same]
    rw [result]
    refine ⟨_,?_,compared.sequence branch⟩
    change Compare.preservingCost pivotCode rowCode+1+(2+3) ≤
      Compare.preservingCost pivotCode rowCode+recordedAddCost state.system row pivot+7
    exact Nat.le_trans (by omega : Compare.preservingCost pivotCode rowCode+1+(2+3) ≤
      Compare.preservingCost pivotCode rowCode+7)
      (by omega)
  · obtain ⟨time,bounded,ran⟩ := eliminateRecorded_executes state row pivot counter
    have cleared := clearStateFlag_executes state pivot.val [] rowCode counter false
    have selected : Executes (sequence (clear (50 : Fin 52)) eliminateRecorded)
        (stateStore state pivot.val [] rowCode counter [false]) (2+1+time)
        (stateStore (StoredGaussian.emit state (.add row pivot (-state.system.coeff row pivot))) pivot.val [] rowCode counter []) :=
      cleared.sequence ran
    have branch := branchRead_executes (50 : Fin 52) (clear 50) (sequence (clear 50) eliminateRecorded)
      false [] _ _ (2+1+time) rfl (by simpa only [Bool.false_eq_true,if_false] using selected)
    simp only [same,decide_false] at compared
    have result : StoredGaussian.eliminateOne pivot state row=StoredGaussian.emit state (.add row pivot (-state.system.coeff row pivot)) := by
      simp [StoredGaussian.eliminateOne,active,same]
    rw [result]
    refine ⟨_,?_,compared.sequence branch⟩
    dsimp only [rowStepCost]
    change Compare.preservingCost pivotCode rowCode+1+(2+1+time+3) ≤
      Compare.preservingCost pivotCode rowCode+recordedAddCost state.system row pivot+7
    omega
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
def rowCostAt {q : Nat} (pivot : Fin q) (state : GaussianState q) (index : Nat) : Nat :=
  if inside : index<q then rowStepCost state.system pivot ⟨index,inside⟩ else 0
def rowsCost {q : Nat} (pivot : Fin q) : Nat → Nat → GaussianState q → Nat
  | _,0,_ => 1
  | start,count+1,state => rowCostAt pivot state start+4+
      rowsCost pivot (start+1) count (StoredGaussian.eliminateAt pivot state start)
abbrev rowIteration : Routine 50 := sequence rowStep (pushBit 48 true)
abbrev rowsLoop : Routine 50 := forEach 49 rowIteration
abbrev eliminateAll : Routine 50 := sequence initializeRows (sequence rowsLoop (clear 48))
theorem rowsLoop_executes {q : Nat} (pivot : Fin q) (start count : Nat) (state : GaussianState q)
    (active : state.ok=true) (inside : start+count ≤ q) :
    ∃ time ≤ rowsCost pivot start count state,
      Executes rowsLoop (stateStore state pivot.val [] (List.replicate (start+1) true) (List.replicate count true) []) time
        (stateStore (StoredGaussian.eliminateCount pivot start count state) pivot.val []
          (List.replicate (start+count+1) true) [] []) := by
  induction count generalizing start state with
  | zero =>
    have ran := repeat_empty (49 : Fin 52) rowIteration
      (stateStore state pivot.val [] (List.replicate (start+1) true) [] []) rfl
    exact ⟨1,by simp [rowsCost],⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | succ count ih =>
    let row : Fin q := ⟨start,by omega⟩
    let next := StoredGaussian.eliminateOne pivot state row
    let initial := stateStore state pivot.val [] (List.replicate (start+1) true) (true::List.replicate count true) []
    have popped : Function.update initial 49 (List.replicate count true)=
        stateStore state pivot.val [] (List.replicate (start+1) true) (List.replicate count true) [] := by
      funext r;fin_cases r <;> simp [initial,stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file]
    obtain ⟨bodyTime,bodyBound,bodyRun⟩ := rowStep_executes state pivot row active (List.replicate count true)
    have increment := incrementRow_executes next pivot.val start (List.replicate count true)
    have body := bodyRun.sequence increment
    obtain ⟨bodyFinish,bodyRan,bodyHalt,bodyStore⟩ := body
    have first := repeat_iteration (49 : Fin 52) rowIteration initial true (List.replicate count true) rfl
      (bodyTime+1+1) bodyFinish (by rw [popped];exact bodyRan) bodyHalt
    have nextActive : next.ok=true := by
      change (StoredGaussian.eliminateOne pivot state row).ok=true
      rw [←StoredGaussian.eliminateAt_fin pivot row state]
      exact (StoredGaussian.eliminateAt_ok pivot state row.val).trans active
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ := ih (start+1) next nextActive (by omega)
    refine ⟨bodyTime+1+1+2+tailTime,?_,⟨tailFinish,?_,tailHalt,?_⟩⟩
    · have atNext : StoredGaussian.eliminateAt pivot state start=next := by
        exact StoredGaussian.eliminateAt_fin pivot row state
      simp only [rowsCost,atNext]
      have costAt : rowCostAt pivot state start=rowStepCost state.system pivot row := by simp [rowCostAt,row.isLt,row]
      rw [costAt]
      omega
    · have combined := Machine.run_add (step rowsLoop.program) (bodyTime+1+1+2) tailTime ⟨0,initial⟩
      rw [first,Option.bind_some,bodyStore] at combined
      have shifted : start+2=(start+1)+1 := by omega
      rw [shifted,tailRun] at combined
      simpa only [initial,List.replicate_succ] using combined
    · have atNext : StoredGaussian.eliminateAt pivot state start=next := StoredGaussian.eliminateAt_fin pivot row state
      simpa only [StoredGaussian.eliminateCount,atNext,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tailStore
theorem eliminateAll_executes {q : Nat} (state : GaussianState q) (pivot : Fin q) (active : state.ok=true) :
    ∃ time ≤ 5*q+4+1+(rowsCost pivot 0 q state+1+(q+2)),
      Executes eliminateAll (stateStore state pivot.val [] [] [] []) time
        (stateStore (StoredGaussian.eliminateRows pivot (List.finRange q) state) pivot.val [] [] [] []) := by
  have initialized := initializeRows_executes state pivot.val
  obtain ⟨loopTime,loopBound,loopRun⟩ := rowsLoop_executes pivot 0 q state active (by omega)
  simp only [Nat.zero_add] at loopRun
  have cleaned := clearSaved_executes 6
    (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix (StoredGaussian.eliminateCount pivot 0 q state).system))
    [] [] [] (stateSaved (StoredGaussian.eliminateCount pivot 0 q state) pivot.val [] (List.replicate (q+1) true) [] [])
  have cleanStore : Function.update (stateSaved (StoredGaussian.eliminateCount pivot 0 q state) pivot.val []
      (List.replicate (q+1) true) [] []) 6 []=
      stateSaved (StoredGaussian.eliminateCount pivot 0 q state) pivot.val [] [] [] [] := by
    funext r;fin_cases r <;> simp [stateSaved]
  rw [cleanStore] at cleaned
  have cleanTime : (stateSaved (StoredGaussian.eliminateCount pivot 0 q state) pivot.val []
      (List.replicate (q+1) true) [] [] 6).length+1=q+2 := by simp [stateSaved]
  rw [cleanTime] at cleaned
  change Executes (clear (48 : Fin 52))
    (stateStore (StoredGaussian.eliminateCount pivot 0 q state) pivot.val [] (List.replicate (q+1) true) [] [])
    (q+2) (stateStore (StoredGaussian.eliminateCount pivot 0 q state) pivot.val [] [] [] []) at cleaned
  have composed := initialized.sequence (loopRun.sequence cleaned)
  rw [StoredGaussian.eliminateCount_full] at composed
  exact ⟨_,by omega,composed⟩
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
abbrev swapRecorded : Routine 50 := sequence (loadPair 0 2) (sequence swap recordSwap)
abbrev normalizeRecorded : Routine 50 := sequence (loadPair 0 0)
  (sequence normalizeArithmetic (sequence recordScale (clear 0)))
def recordedSwapCost {q : Nat} (system : RationalSystem q) (pivot row : Fin q) : Nat :=
  (5*(pivot.val+1)+5*(row.val+1)+5)+1+
    (100*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+1)+1+
      200*(pivot.val+row.val+15)^2)
theorem swapRecorded_executes {q : Nat} (state : GaussianState q) (pivot row : Fin q) :
    ∃ time ≤ recordedSwapCost state.system pivot row,
      Executes swapRecorded (stateStore state pivot.val (List.replicate (row.val+1) true) [] [] []) time
        (stateStore (StoredGaussian.emit state (.swap pivot row)) pivot.val (List.replicate (row.val+1) true) [] [] []) := by
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)
  let updated := StoredGaussian.emit state (.swap pivot row)
  let result := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix updated.system)
  let saved := stateSaved state pivot.val (List.replicate (row.val+1) true) [] [] []
  have loaded := loadPair_executes 0 2 matrix [] saved
  change Executes (loadPair 0 2) (ready matrix [] [] [] saved)
    (5*(List.replicate (pivot.val+1) true).length+5*(List.replicate (row.val+1) true).length+5)
    (ready matrix [] (List.replicate (pivot.val+1) true) (List.replicate (row.val+1) true) saved) at loaded
  simp only [List.length_replicate] at loaded
  obtain ⟨swapTime,swapBound,swapped⟩ := swap_executes (StoredGaussian.augmentedMatrix state.system)
    ⟨pivot.val,by simp [pivot.isLt]⟩ ⟨row.val,by simp [row.isLt]⟩ [] saved
  have resultMatrix : result=Encoding.rationalMatrix.encode
      (((StoredGaussian.augmentedMatrix state.system).set pivot.val (StoredGaussian.augmentedRow state.system row)).set
        row.val (StoredGaussian.augmentedRow state.system pivot)) := by
    dsimp [result,updated,StoredGaussian.emit]
    rw [StoredGaussian.swap_augmentedMatrix]
  simp only [StoredGaussian.augmentedMatrix_getElem] at swapped
  rw [←resultMatrix] at swapped
  obtain ⟨recordTime,recordBound,recorded⟩ := recordSwap_executes result [] pivot.val row.val saved rfl rfl
  have finalSaved : logSaved saved (.swap pivot.val row.val)=
      stateSaved updated pivot.val (List.replicate (row.val+1) true) [] [] [] :=
    logSaved_stateSaved state pivot.val (List.replicate (row.val+1) true) [] [] [] (.swap pivot row)
  rw [finalSaved] at recorded
  refine ⟨_,?_,loaded.sequence (swapped.sequence recorded)⟩
  unfold recordedSwapCost
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right swapBound 1) recordBound) _
def recordedScaleCost {q : Nat} (system : RationalSystem q) (pivot : Fin q) : Nat :=
  let factor := Encoding.rational.encode (system.coeff pivot pivot)⁻¹
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)
  (10*(pivot.val+1)+5)+1+
    (70000000000*(6*(matrix.length+q+1))^4+1+
      (200*(pivot.val+factor.length+10)^2+1+(factor.length+1)))
theorem normalizeRecorded_executes {q : Nat} (state : GaussianState q) (pivot : Fin q)
    (candidate row counter : List Bool) :
    ∃ time ≤ recordedScaleCost state.system pivot,
      Executes normalizeRecorded (stateStore state pivot.val candidate row counter []) time
        (stateStore (StoredGaussian.emit state (.scale pivot (state.system.coeff pivot pivot)⁻¹))
          pivot.val candidate row counter []) := by
  let factor := Encoding.rational.encode (state.system.coeff pivot pivot)⁻¹
  let matrix := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)
  let operation : RowOp q := .scale pivot (state.system.coeff pivot pivot)⁻¹
  let updated := StoredGaussian.emit state operation
  let result := Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix updated.system)
  let saved := stateSaved state pivot.val candidate row counter []
  have loaded := loadPair_executes 0 0 matrix [] saved
  change Executes (loadPair 0 0) (ready matrix [] [] [] saved)
    (5*(List.replicate (pivot.val+1) true).length+5*(List.replicate (pivot.val+1) true).length+5)
    (ready matrix [] (List.replicate (pivot.val+1) true) (List.replicate (pivot.val+1) true) saved) at loaded
  simp only [List.length_replicate] at loaded
  obtain ⟨arithmeticTime,arithmeticBound,arithmetic⟩ := normalizeArithmetic_augmented state.system pivot saved
  change Executes normalizeArithmetic _ arithmeticTime (ready result factor [] [] saved) at arithmetic
  obtain ⟨recordTime,recordBound,recorded⟩ := recordScale_executes result (state.system.coeff pivot pivot)⁻¹ pivot.val saved rfl
  change Executes recordScale (ready result factor [] [] saved) recordTime
    (ready result factor [] [] (logSaved saved (RawRowOp.ofRowOp operation))) at recorded
  have erased := clearFactor_executes result factor [] [] (logSaved saved (RawRowOp.ofRowOp operation))
  have finalSaved : logSaved saved (RawRowOp.ofRowOp operation)=
      stateSaved updated pivot.val candidate row counter [] :=
    logSaved_stateSaved state pivot.val candidate row counter [] operation
  rw [finalSaved] at erased
  have combined := loaded.sequence (arithmetic.sequence (recorded.sequence (by simpa only [finalSaved] using erased)))
  refine ⟨_,?_,combined⟩
  have loadedTime : 5*(pivot.val+1)+5*(pivot.val+1)+5=10*(pivot.val+1)+5 := by omega
  rw [loadedTime]
  unfold recordedScaleCost
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right arithmeticBound 1)
    (Nat.add_le_add_right (Nat.add_le_add_right recordBound 1) (factor.length+1))) _
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
abbrev successfulPivot : Routine 50 := sequence (clear 50)
  (sequence swapRecorded (sequence (clear 44) (sequence normalizeRecorded eliminateAll)))
def normalizedState {q : Nat} (state : GaussianState q) (pivot row : Fin q) : GaussianState q :=
  let swapped := StoredGaussian.emit state (.swap pivot row)
  StoredGaussian.emit swapped (.scale pivot (swapped.system.coeff pivot pivot)⁻¹)
def allRowsCost {q : Nat} (state : GaussianState q) (pivot : Fin q) : Nat :=
  5*q+4+1+(rowsCost pivot 0 q state+1+(q+2))
def successfulCost {q : Nat} (state : GaussianState q) (pivot row : Fin q) : Nat :=
  let swapped := StoredGaussian.emit state (.swap pivot row)
  2+1+(recordedSwapCost state.system pivot row+1+
    (row.val+2+1+(recordedScaleCost swapped.system pivot+1+allRowsCost (normalizedState state pivot row) pivot)))
theorem clearCandidate_executes {q : Nat} (state : GaussianState q) (pivot : Nat) (candidate : List Bool) :
    Executes (clear (44 : Fin 52)) (stateStore state pivot candidate [] [] []) (candidate.length+1)
      (stateStore state pivot [] [] [] []) := by
  have ran := clearSaved_executes 2 (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)) [] [] []
    (stateSaved state pivot candidate [] [] [])
  have updated : Function.update (stateSaved state pivot candidate [] [] []) 2 []=stateSaved state pivot [] [] [] [] := by
    funext r;fin_cases r <;> simp [stateSaved]
  rw [updated] at ran
  exact ran
theorem successfulPivot_executes {q : Nat} (state : GaussianState q) (pivot row : Fin q)
    (active : state.ok=true) (found : findPivot? state.system pivot=some row) :
    ∃ time ≤ successfulCost state pivot row,
      Executes successfulPivot (stateStore state pivot.val (List.replicate (row.val+1) true) [] [] [false]) time
        (stateStore (StoredGaussian.pivotStep state pivot) pivot.val [] [] [] []) := by
  let swapped := StoredGaussian.emit state (.swap pivot row)
  let scaled := normalizedState state pivot row
  have a := clearStateFlag_executes state pivot.val (List.replicate (row.val+1) true) [] [] false
  obtain ⟨swapTime,swapBound,swappedRun⟩ := swapRecorded_executes state pivot row
  have c := clearCandidate_executes swapped pivot.val (List.replicate (row.val+1) true)
  simp only [List.length_replicate] at c
  obtain ⟨scaleTime,scaleBound,scaledRun⟩ := normalizeRecorded_executes swapped pivot [] [] []
  have scaledActive : scaled.ok=true := by simp [scaled,normalizedState,StoredGaussian.emit,active]
  obtain ⟨rowsTime,rowsBound,rowsRun⟩ := eliminateAll_executes scaled pivot scaledActive
  have final : StoredGaussian.eliminateRows pivot (List.finRange q) scaled=StoredGaussian.pivotStep state pivot := by
    rw [pivotStep_of_found state pivot row active found]
    dsimp only [scaled,normalizedState]
    rw [swapped_pivot_value]
  rw [final] at rowsRun
  have composed := a.sequence (swappedRun.sequence (c.sequence (scaledRun.sequence rowsRun)))
  refine ⟨_,?_,composed⟩
  unfold successfulCost
  exact Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right swapBound 1)
    (Nat.add_le_add_left (Nat.add_le_add (Nat.add_le_add_right scaleBound 1) rowsBound) _)) _
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
abbrev activePivot : Routine 50 := sequence findPivot (branchRead 50 failSearch successfulPivot)
abbrev pivotStepRoutine : Routine 50 := branchRead 45 activePivot (skip 50)
def searchCost {q : Nat} (state : GaussianState q) : Nat :=
  50000*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix state.system)).length+q+1)^2
def foundCost {q : Nat} (state : GaussianState q) (pivot : Fin q) : Nat :=
  match findPivot? state.system pivot with
  | none => q+10
  | some row => successfulCost state pivot row
def activePivotCost {q : Nat} (state : GaussianState q) (pivot : Fin q) : Nat :=
  searchCost state+1+(foundCost state pivot+3)
def pivotStepCost {q : Nat} (state : GaussianState q) (pivot : Fin q) : Nat :=
  if state.ok then activePivotCost state pivot+3 else 3
theorem activePivot_executes {q : Nat} (state : GaussianState q) (pivot : Fin q)
    (active : state.ok=true) :
    ∃ time ≤ activePivotCost state pivot,
      Executes activePivot (stateStore state pivot.val [] [] [] []) time
        (stateStore (StoredGaussian.pivotStep state pivot) pivot.val [] [] [] []) := by
  obtain ⟨searchTime,result,exhausted,searchBound,indexBound,searched,correct⟩ :=
    findPivot_bounded_executes state.system pivot (stateSaved state pivot.val [] [] [] []) rfl rfl
  simp only [searchSaved_stateSaved] at searched
  change Executes findPivot (stateStore state pivot.val [] [] [] []) searchTime
    (stateStore state pivot.val (List.replicate (result+1) true) [] [] [exhausted]) at searched
  cases exhausted with
  | true =>
    have missing : findPivot? state.system pivot=none := by
      cases choice : findPivot? state.system pivot with
      | none => rfl
      | some row => simp [choice] at correct
    have failed := failSearch_executes state pivot.val result
    have chosen : Executes (if true then failSearch else successfulPivot)
        (stateStore state pivot.val (List.replicate (result+1) true) [] [] [true]) (result+10)
        (stateStore state.fail pivot.val [] [] [] []) := failed
    have branch := branchRead_executes (50 : Fin 52) failSearch successfulPivot true [] _ _ (result+10) rfl chosen
    have final : StoredGaussian.pivotStep state pivot=state.fail := by simp [StoredGaussian.pivotStep,active,missing]
    rw [final]
    refine ⟨_,?_,searched.sequence branch⟩
    simp only [activePivotCost,foundCost,missing]
    exact Nat.add_le_add (Nat.add_le_add_right searchBound 1) (by omega)
  | false =>
    cases found : findPivot? state.system pivot with
    | none => simp [found] at correct
    | some row =>
      have equal : result=row.val := by simpa [found] using correct
      subst result
      obtain ⟨successTime,successBound,succeeded⟩ := successfulPivot_executes state pivot row active found
      have branch := branchRead_executes (50 : Fin 52) failSearch successfulPivot false [] _ _ successTime rfl
        (by simpa only [Bool.false_eq_true,if_false] using succeeded)
      refine ⟨_,?_,searched.sequence branch⟩
      simp only [activePivotCost,foundCost,found]
      exact Nat.add_le_add (Nat.add_le_add_right searchBound 1) (Nat.add_le_add_right successBound 3)
theorem pivotStep_executes {q : Nat} (state : GaussianState q) (pivot : Fin q) :
    ∃ time ≤ pivotStepCost state pivot,
      Executes pivotStepRoutine (stateStore state pivot.val [] [] [] []) time
        (stateStore (StoredGaussian.pivotStep state pivot) pivot.val [] [] [] []) := by
  cases active : state.ok with
  | false =>
    have unchanged : StoredGaussian.pivotStep state pivot=state := by simp [StoredGaussian.pivotStep,active]
    have ran := skip_executes (stateStore state pivot.val [] [] [] [])
    have branch := branchRead_executes (45 : Fin 52) activePivot (skip 50) false []
      (stateStore state pivot.val [] [] [] []) (stateStore state pivot.val [] [] [] []) 0
      (by simp [stateStore,stateSaved,ready,bank,active])
      (by simpa only [Bool.false_eq_true,if_false] using ran)
    refine ⟨3,?_,?_⟩
    · simp [pivotStepCost,active]
    · simpa only [unchanged] using branch
  | true =>
    obtain ⟨time,bounded,ran⟩ := activePivot_executes state pivot active
    have branch := branchRead_executes (45 : Fin 52) activePivot (skip 50) true []
      (stateStore state pivot.val [] [] [] [])
      (stateStore (StoredGaussian.pivotStep state pivot) pivot.val [] [] [] []) time
      (by simp [stateStore,stateSaved,ready,bank,active]) (by simpa only [if_true] using ran)
    refine ⟨time+3,?_,branch⟩
    simp only [pivotStepCost,active,if_true]
    omega
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def outerRoles : Fin 52 ↪ Fin 53 := ⟨fun r => ⟨r.val,by omega⟩,
  fun _ _ equal => Fin.ext (congrArg (fun r : Fin 53 => r.val) equal)⟩
def outerStore {q : Nat} (state : GaussianState q) (pivot : Nat) (counter : List Bool) : Fin 53 → List Bool :=
  fun r => if inside : r.val<52 then stateStore state pivot [] [] [] [] ⟨r.val,inside⟩ else counter
@[simp] theorem outerStore_at {q : Nat} (state : GaussianState q) (pivot : Nat) (counter : List Bool) (r : Fin 52) :
    outerStore state pivot counter (outerRoles r)=stateStore state pivot [] [] [] [] r := by
  simp [outerStore,outerRoles,r.isLt]
@[simp] theorem outerStore_last {q : Nat} (state : GaussianState q) (pivot : Nat) (counter : List Bool) :
    outerStore state pivot counter 52=counter := rfl
theorem outerStore_restrict {q : Nat} (state : GaussianState q) (pivot : Nat) (counter : List Bool) :
    outerStore state pivot counter ∘ outerRoles=stateStore state pivot [] [] [] [] := by
  funext r;exact outerStore_at state pivot counter r
theorem outerStore_relocate {q : Nat} (state result : GaussianState q) (pivot : Nat) (counter : List Bool) :
    relocatedStore outerRoles (outerStore state pivot counter) (stateStore result pivot [] [] [] [])=
      outerStore result pivot counter := by
  funext r
  by_cases inside : r.val<52
  · let localIndex : Fin 52 := ⟨r.val,inside⟩
    have equal : r=outerRoles localIndex := Fin.ext rfl
    rw [equal,relocatedStore_at,outerStore_at]
  · have outside : ∀ i,outerRoles i≠r := by
      intro i same
      have equal := congrArg Fin.val same
      simp only [outerRoles,Function.Embedding.coeFn_mk] at equal
      omega
    rw [relocatedStore_outside _ _ _ _ outside]
    simp [outerStore,inside]
abbrev outerPivot : Routine 51 := relocate pivotStepRoutine outerRoles
theorem outerPivot_executes {q : Nat} (state : GaussianState q) (pivot : Fin q) (counter : List Bool) :
    ∃ time ≤ pivotStepCost state pivot,
      Executes outerPivot (outerStore state pivot.val counter) time
        (outerStore (StoredGaussian.pivotStep state pivot) pivot.val counter) := by
  obtain ⟨time,bounded,ran⟩ := pivotStep_executes state pivot
  have localRun : Executes pivotStepRoutine (outerStore state pivot.val counter ∘ outerRoles) time
      (stateStore (StoredGaussian.pivotStep state pivot) pivot.val [] [] [] []) := by
    rw [outerStore_restrict];exact ran
  have result := relocate_executes pivotStepRoutine outerRoles (outerStore state pivot.val counter) time _ localRun
  rw [outerStore_relocate] at result
  exact ⟨time,bounded,result⟩
theorem outerStore_update_counter {q : Nat} (state : GaussianState q) (pivot : Nat) (before after : List Bool) :
    Function.update (outerStore state pivot before) 52 after=outerStore state pivot after := by
  funext r
  by_cases equal : r=52
  · subst r;simp
  · have inside : r.val<52 := by have bound := r.isLt;have different : r.val≠52 := fun h => equal (Fin.ext h);omega
    simp [Function.update_of_ne equal,outerStore,inside]
theorem incrementPivot_executes {q : Nat} (state : GaussianState q) (pivot : Nat) (counter : List Bool) :
    Executes (pushBit (42 : Fin 53) true) (outerStore state pivot counter) 1
      (outerStore state (pivot+1) counter) := by
  have ran := pushBit_executes (42 : Fin 53) true (outerStore state pivot counter)
  convert ran using 1
  funext r;fin_cases r <;>
    simp [outerStore,stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,List.replicate_succ]
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def pivotCostAt {q : Nat} (state : GaussianState q) (index : Nat) : Nat :=
  if inside : index<q then pivotStepCost state ⟨index,inside⟩ else 0
variable {q : Nat}
def pivotsCost : Nat → Nat → GaussianState q → Nat
  | _,0,_ => 1
  | start,count+1,state => pivotCostAt state start+4+
      pivotsCost (start+1) count (StoredGaussian.pivotAt state start)
abbrev outerIteration : Routine 51 := sequence outerPivot (pushBit 42 true)
abbrev outerLoop : Routine 51 := forEach 52 outerIteration
abbrev initializeOuter : Routine 51 := ofProgram (ListPrograms.copyProgram 50 43 52 1)
abbrev generate : Routine 51 := sequence initializeOuter outerLoop
theorem outerLoop_executes {q : Nat} (start count : Nat) (state : GaussianState q)
    (inside : start+count ≤ q) :
    ∃ time ≤ pivotsCost start count state,
      Executes outerLoop (outerStore state start (List.replicate count true)) time
        (outerStore (StoredGaussian.pivotCount start count state) (start+count) []) := by
  induction count generalizing start state with
  | zero =>
    have ran := repeat_empty (52 : Fin 53) outerIteration (outerStore state start []) rfl
    exact ⟨1,by simp [pivotsCost],⟨⟨1,_⟩,ran.1,ran.2,rfl⟩⟩
  | succ count ih =>
    let pivot : Fin q := ⟨start,by omega⟩
    let next := StoredGaussian.pivotStep state pivot
    let initial := outerStore state start (true::List.replicate count true)
    have popped : Function.update initial 52 (List.replicate count true)=
        outerStore state start (List.replicate count true) := outerStore_update_counter state start _ _
    obtain ⟨bodyTime,bodyBound,bodyRun⟩ := outerPivot_executes state pivot (List.replicate count true)
    have increment := incrementPivot_executes next start (List.replicate count true)
    obtain ⟨bodyFinish,bodyRan,bodyHalt,bodyStore⟩ := bodyRun.sequence increment
    have first := repeat_iteration (52 : Fin 53) outerIteration initial true (List.replicate count true) rfl
      (bodyTime+1+1) bodyFinish (by rw [popped];exact bodyRan) bodyHalt
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ := ih (start+1) next (by omega)
    refine ⟨bodyTime+1+1+2+tailTime,?_,⟨tailFinish,?_,tailHalt,?_⟩⟩
    · have atNext : StoredGaussian.pivotAt state start=next := StoredGaussian.pivotAt_fin state pivot
      simp only [pivotsCost,atNext]
      have costAt : pivotCostAt state start=pivotStepCost state pivot := by simp [pivotCostAt,pivot.isLt,pivot]
      rw [costAt]
      omega
    · have combined := Machine.run_add (step outerLoop.program) (bodyTime+1+1+2) tailTime ⟨0,initial⟩
      rw [first,Option.bind_some,bodyStore,tailRun] at combined
      simpa only [initial,List.replicate_succ] using combined
    · have atNext : StoredGaussian.pivotAt state start=next := StoredGaussian.pivotAt_fin state pivot
      simpa only [StoredGaussian.pivotCount,atNext,Nat.succ_eq_add_one,Nat.add_assoc,Nat.add_left_comm,Nat.add_comm] using tailStore
theorem initializeOuter_executes {q : Nat} (state : GaussianState q) (pivot : Nat) :
    Executes initializeOuter (outerStore state pivot []) (5*q+2)
      (outerStore state pivot (List.replicate q true)) := by
  have ran := copy_executes 50 (43 : Fin 53) 52 1 (by decide) (by decide) (by decide)
    (outerStore state pivot []) rfl
  have source : outerStore state pivot [] 43=List.replicate q true := rfl
  rw [source,outerStore_last,List.append_nil,outerStore_update_counter,List.length_replicate] at ran
  exact ran
theorem generate_executes {q : Nat} (system : RationalSystem q) :
    ∃ time ≤ 5*q+3+pivotsCost 0 q ⟨system,[],true⟩,
      Executes generate (outerStore ⟨system,[],true⟩ 0 []) time
        (outerStore (StoredGaussian.runGaussian system) q []) := by
  have initial := initializeOuter_executes (⟨system,[],true⟩ : GaussianState q) 0
  obtain ⟨time,bounded,ran⟩ := outerLoop_executes 0 q (⟨system,[],true⟩ : GaussianState q) (by omega)
  rw [StoredGaussian.pivotCount_runGaussian] at ran
  simp only [Nat.zero_add] at ran
  refine ⟨_,?_,initial.sequence ran⟩
  omega
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 20000
def inputFile (input matrix pivot dimension active : List Bool) : Fin 53 → List Bool :=
  fun r => if r=0 then input else if r=37 then matrix else if r=42 then pivot
    else if r=43 then dimension else if r=45 then active else []
def dimensionRoles : Fin 31 ↪ Fin 53 :=
  ⟨![37,42,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,43,30],by decide⟩
abbrev readDimension : Routine 51 := relocate GaussianPivot.readCount dimensionRoles
abbrev prepareInput : Routine 51 := sequence (move 50 0 37 1)
  (sequence (pushBit 42 true) (sequence (pushBit 45 true) readDimension))
abbrev generateInput : Routine 51 := sequence prepareInput generate
theorem readDimension_executes (rows : List (List Rat)) :
    ∃ time ≤ 1900*((Encoding.rationalMatrix.encode rows).length+1)^3,
      Executes readDimension (inputFile [] (Encoding.rationalMatrix.encode rows) [true] [] [true]) time
        (inputFile [] (Encoding.rationalMatrix.encode rows) [true] (List.replicate rows.length true) [true]) := by
  obtain ⟨time,bounded,ran⟩ := GaussianPivot.readCount_executes rows [true]
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame GaussianPivot.readCount dimensionRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [inputFile,dimensionRoles,GaussianPivot.file]
  · intro r;fin_cases r <;> simp [inputFile,dimensionRoles,GaussianPivot.file]
  · intro r outside
    by_cases same : r=43
    · subst r;exact False.elim (outside 29 rfl)
    · simp [inputFile,same]
theorem prepareInput_executes (rows : List (List Rat)) :
    ∃ time ≤ 2000*((Encoding.rationalMatrix.encode rows).length+1)^3,
      Executes prepareInput (inputFile (Encoding.rationalMatrix.encode rows) [] [] [] []) time
        (inputFile [] (Encoding.rationalMatrix.encode rows) [true] (List.replicate rows.length true) [true]) := by
  let matrix := Encoding.rationalMatrix.encode rows
  let initial := inputFile matrix [] [] [] []
  let moved := inputFile [] matrix [] [] []
  let positioned := inputFile [] matrix [true] [] []
  let activated := inputFile [] matrix [true] [] [true]
  have a := move_executes 50 (0 : Fin 53) 37 1 (by decide) (by decide) (by decide) initial rfl
  have aStore : Function.update (Function.update initial 37 (initial 0++initial 37)) 0 []=moved := by
    funext r;fin_cases r <;> simp [initial,moved,inputFile]
  rw [aStore] at a
  change Executes _ initial (6*matrix.length+4) moved at a
  have b := pushBit_executes (42 : Fin 53) true moved
  have bStore : Function.update moved 42 (true::moved 42)=positioned := by
    funext r;fin_cases r <;> simp [moved,positioned,inputFile]
  rw [bStore] at b
  have c := pushBit_executes (45 : Fin 53) true positioned
  have cStore : Function.update positioned 45 (true::positioned 45)=activated := by
    funext r;fin_cases r <;> simp [positioned,activated,inputFile]
  rw [cStore] at c
  obtain ⟨countTime,countBound,counted⟩ := readDimension_executes rows
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence counted))⟩
  have linear := Nat.le_self_pow (by decide : 3≠0) (matrix.length+1)
  change countTime ≤ 1900*(matrix.length+1)^3 at countBound
  change _≤2000*(matrix.length+1)^3
  omega
theorem inputFile_initial {q : Nat} (system : RationalSystem q) :
    inputFile [] (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system))
      [true] (List.replicate q true) [true]=outerStore ⟨system,[],true⟩ 0 [] := by
  funext r;fin_cases r <;>
    simp [inputFile,outerStore,stateStore,stateSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,
      Encoding.gaussianOpsRev,Encoding.sequence]
theorem generateInput_executes {q : Nat} (system : RationalSystem q) :
    ∃ time ≤ 2000*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+1)^3+
        1+(5*q+3+pivotsCost 0 q ⟨system,[],true⟩),
      Executes generateInput
        (inputFile (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)) [] [] [] []) time
        (outerStore (StoredGaussian.runGaussian system) q []) := by
  obtain ⟨prepareTime,prepareBound,prepared⟩ := prepareInput_executes (StoredGaussian.augmentedMatrix system)
  rw [StoredGaussian.augmentedMatrix_length,inputFile_initial] at prepared
  obtain ⟨generateTime,generateBound,generated⟩ := generate_executes system
  exact ⟨_,by omega,prepared.sequence generated⟩
end Counting.StackMachine.GaussianBank
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.GaussianBank
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem GaussianBits
set_option maxRecDepth 10000
def matrixBudget (q bits : Nat) : Nat := 40*(q+1)^2*(bits+1)
def factorBudget (bits : Nat) : Nat := 2*bits+3
def addBudget (q bits : Nat) : Nat :=
  (5*(q+1)+5*(q+1)+5)+1+
    (eliminationConstant*(6*(matrixBudget q bits+q+1))^16+1+
      (200*(q+q+factorBudget bits+10)^2+1+(factorBudget bits+1)))
def rowBudget (q bits : Nat) : Nat := 12*(q+1)+11+addBudget q bits+7
def swapBudget (q bits : Nat) : Nat :=
  (5*(q+1)+5*(q+1)+5)+1+(100*(matrixBudget q bits+1)+1+200*(q+q+15)^2)
def scaleBudget (q bits : Nat) : Nat :=
  (10*(q+1)+5)+1+(70000000000*(6*(matrixBudget q bits+q+1))^4+1+
    (200*(q+factorBudget bits+10)^2+1+(factorBudget bits+1)))
def allRowsBudget (q bits : Nat) : Nat := 5*q+4+1+(q*(rowBudget q bits+4)+1+1+(q+2))
def successBudget (q bits : Nat) : Nat :=
  2+1+(swapBudget q bits+1+(q+2+1+(scaleBudget q bits+1+allRowsBudget q bits)))
def pivotBudget (q bits : Nat) : Nat :=
  50000*(matrixBudget q bits+q+1)^2+1+(q+10+successBudget q bits+3)+3
theorem coefficient_length_bound {q : Nat} (system : RationalSystem q) (bits : Nat)
    (bounded : SystemBound bits system) (row column : Fin q) :
    (Encoding.rational.encode (system.coeff row column)).length ≤ factorBudget bits := by
  have coefficient := bounded row (some column)
  simp only [augmented,rationalBits] at coefficient
  rw [Encoding.rational_length]
  dsimp only [factorBudget]
  omega
theorem recordedAddCost_bound {q : Nat} (system : RationalSystem q) (target pivot : Fin q)
    (bits : Nat) (bounded : SystemBound bits system) : recordedAddCost system target pivot ≤ addBudget q bits := by
  have matrix := augmentedMatrix_encoded_bound system bits bounded
  have factor := coefficient_length_bound system bits bounded target pivot
  rw [←rational_neg_length (system.coeff target pivot)] at factor
  change _ ≤ matrixBudget q bits at matrix
  dsimp only [recordedAddCost,addBudget]
  gcongr <;> omega
theorem rowStepCost_bound {q : Nat} (system : RationalSystem q) (pivot row : Fin q)
    (bits : Nat) (bounded : SystemBound bits system) : rowStepCost system pivot row ≤ rowBudget q bits := by
  have comparison := Compare.preservingCost_le (List.replicate (pivot.val+1) true) (List.replicate (row.val+1) true)
  simp only [List.length_replicate] at comparison
  have arithmetic := recordedAddCost_bound system row pivot bits bounded
  dsimp only [rowStepCost,rowBudget]
  have pivotBound := pivot.isLt
  have rowBound := row.isLt
  omega
theorem recordedSwapCost_bound {q : Nat} (system : RationalSystem q) (pivot row : Fin q)
    (bits : Nat) (bounded : SystemBound bits system) : recordedSwapCost system pivot row ≤ swapBudget q bits := by
  have matrix := augmentedMatrix_encoded_bound system bits bounded
  change _ ≤ matrixBudget q bits at matrix
  dsimp only [recordedSwapCost,swapBudget]
  gcongr <;> omega
theorem recordedScaleCost_bound {q : Nat} (system : RationalSystem q) (pivot : Fin q)
    (bits : Nat) (bounded : SystemBound bits system) : recordedScaleCost system pivot ≤ scaleBudget q bits := by
  have matrix := augmentedMatrix_encoded_bound system bits bounded
  have factor := coefficient_length_bound system bits bounded pivot pivot
  rw [←rational_inv_length (system.coeff pivot pivot)] at factor
  change _ ≤ matrixBudget q bits at matrix
  dsimp only [recordedScaleCost,scaleBudget]
  gcongr <;> omega
theorem rowsCost_bound {q : Nat} (pivot : Fin q) (start count : Nat) (state : GaussianState q)
    (bits : Nat) (inside : start+count ≤ q)
    (bounded : ∀ k ≤ count,SystemBound bits (StoredGaussian.eliminateCount pivot start k state).system) :
    rowsCost pivot start count state ≤ count*(rowBudget q bits+4)+1 := by
  induction count generalizing start state with
  | zero => simp [rowsCost]
  | succ count ih =>
    let row : Fin q := ⟨start,by omega⟩
    let next := StoredGaussian.eliminateAt pivot state start
    have head := rowStepCost_bound state.system pivot row bits (bounded 0 (by omega))
    have atHead : rowCostAt pivot state start=rowStepCost state.system pivot row := by simp [rowCostAt,row.isLt,row]
    have remaining : ∀ k ≤ count,SystemBound bits (StoredGaussian.eliminateCount pivot (start+1) k next).system := by
      intro k less
      exact bounded (k+1) (by omega)
    have tail := ih (start+1) next (by omega) remaining
    dsimp only [next] at tail
    simp only [rowsCost,atHead,Nat.add_mul,Nat.one_mul]
    omega
end Counting.StackMachine.GaussianBank
end


