-- Prove2me | Definitions.hex_9d.hex_b2.Def_ADDN_A06_013
-- name    : ADDN_A06_013
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:38:58.906126+00:00
-- url     : https://prove2.me/theorems/9db2678c-5c51-5274-a886-830c6722196a
-- title:
--   ADDN library part A06_013
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRowAddBounds`, `Counting.StackRowAxpy`, `Counting.StackRowAxpyBounds`, `Counting.StackMatrixAxpy`, `Counting.StackRowAxpyInput`, `Counting.StackMatrixAxpyBounds`, `Counting.StackMatrixScaleBounds`, `Counting.StackGaussianBank`, `Counting.StackGaussianSearch`, `Counting.StackGaussianSearchPrepare`, `Counting.StackGaussianRead`, `Counting.StackGaussianScalar`, `Counting.MachineRowAxpy`, `Counting.MachineRowAxpyGaussian`, `Counting.StoredGaussianMatrixOperations` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A05_008`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_4c.hex_79.Def_ADDN_A05_008
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowAdd
open Routine
theorem sum_length_le (first second : Rat) :
    (Encoding.rational.encode (first+second)).length ≤
      (Encoding.rational.encode first).length+(Encoding.rational.encode second).length+
      14000000*((Encoding.rational.encode first).length+(Encoding.rational.encode second).length+1)^3 := by
  have bounded := computed_length_le RationalArithmetic.Addition.completeAddition
    RationalArithmetic.Addition.additionFunction (Complexity.polynomial 14000000 3)
    RationalArithmetic.Addition.addition_computes ((Encoding.product Encoding.rational Encoding.rational).encode (first,second))
  rw [RationalArithmetic.Addition.additionFunction_rationals] at bounded
  simpa only [Complexity.polynomial,Encoding.product,List.length_append] using bounded
theorem sum_fields_length_le (pairs : List (Rat×Rat)) (limit : Nat)
    (bounded : ∀ pair∈pairs,(Encoding.rational.encode pair.1).length+(Encoding.rational.encode pair.2).length≤ limit) :
    (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map (fun pair => pair.1+pair.2))).length ≤
      pairs.length*(2*(limit+14000000*(limit+1)^3)+1) := by
  induction pairs with
  | nil => simp [Encoding.sequence]
  | cons pair rest ih =>
    have tail := ih (by intro x member; exact bounded x (List.mem_cons_of_mem pair member))
    have current := sum_length_le pair.1 pair.2
    have size := bounded pair (List.mem_cons_self)
    have power := Nat.pow_le_pow_left (show (Encoding.rational.encode pair.1).length+(Encoding.rational.encode pair.2).length+1 ≤ limit+1 by omega) 3
    simp only [List.map_cons,Encoding.sequence,List.length_append,Encoding.framed_length,List.length_cons]
    nlinarith
theorem member_rows_length_le (pairs : List (Rat×Rat)) (pair : Rat×Rat) (member : pair∈pairs) :
    (Encoding.rational.encode pair.1).length+(Encoding.rational.encode pair.2).length ≤
      (Encoding.rationalRow.encode (pairs.map Prod.fst)).length+(Encoding.rationalRow.encode (pairs.map Prod.snd)).length := by
  have left := RowScale.member_row_length_le (pairs.map Prod.fst) pair.1 (List.mem_map_of_mem member)
  have right := RowScale.member_row_length_le (pairs.map Prod.snd) pair.2 (List.mem_map_of_mem member)
  omega
theorem add_executes_polynomial (pairs : List (Rat×Rat)) (leftSuffix rightSuffix : List Bool) :
    ∃ time ≤ 1000000000*((Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
      (Encoding.rationalRow.encode (pairs.map Prod.snd)).length+leftSuffix.length+rightSuffix.length+1)^4,
      Executes addRoutine (file (Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix)
        (Encoding.rationalRow.encode (pairs.map Prod.snd)++rightSuffix) [] [] [] [] [] [] [] [] []) time
        (file leftSuffix rightSuffix (Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+pair.2))) [] [] [] [] [] [] [] []) := by
  let leftSize := (Encoding.rationalRow.encode (pairs.map Prod.fst)).length
  let rightSize := (Encoding.rationalRow.encode (pairs.map Prod.snd)).length
  let total := leftSize+rightSize+leftSuffix.length+rightSuffix.length
  obtain ⟨time,bounded,ran⟩ := add_executes pairs leftSuffix rightSuffix (leftSize+rightSize) (member_rows_length_le pairs)
  refine ⟨time,?_,ran⟩
  have outputs := sum_fields_length_le pairs (leftSize+rightSize) (member_rows_length_le pairs)
  have count := RowScale.fields_count_le (pairs.map Prod.fst)
  simp only [List.length_map] at count
  have rowEq : leftSize = (Encoding.natural.encode pairs.length).length+
      (Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map Prod.fst)).length := by
    change (Encoding.natural.encode (pairs.map Prod.fst).length++_).length = _
    rw [List.length_map,List.length_append]
  have countBound : pairs.length ≤ total+1 := by omega
  have headerBound : (Encoding.natural.encode pairs.length).length ≤ total := by omega
  have bitsBound : pairs.length.bits.length ≤ total := by
    change (Encoding.frame pairs.length.bits).length ≤ total at headerBound
    rw [Encoding.frame_length] at headerBound
    omega
  have cube := Nat.pow_le_pow_left (show leftSize+rightSize+1 ≤ total+1 by omega) 3
  have inputCube := Nat.pow_le_pow_left (show (Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix).length+1 ≤ total+1 by
    simp only [List.length_append]; change leftSize+leftSuffix.length+1 ≤ _; omega) 3
  have loopBound := Nat.mul_le_mul countBound
    (show 700000000*(leftSize+rightSize+1)^3+2 ≤ 700000000*(total+1)^3+2 by omega)
  have outputBound := Nat.mul_le_mul countBound
    (show 2*(leftSize+rightSize+14000000*(leftSize+rightSize+1)^3)+1 ≤ 2*(total+14000000*(total+1)^3)+1 by omega)
  have positive := Nat.one_le_pow' 3 total
  have linear : total+1 ≤ (total+1)^3 := by
    have square := Nat.one_le_pow' 2 total
    have product := Nat.mul_le_mul_left (total+1) square
    nlinarith
  change time ≤ 1000000000*(total+1)^4
  change time ≤ 1800*((Encoding.rationalRow.encode (pairs.map Prod.fst)++leftSuffix).length+1)^3+
    6*pairs.length.bits.length+pairs.length*(700000000*(leftSize+rightSize+1)^3+2)+
    8*(Encoding.sequence (Encoding.framed Encoding.rational) (pairs.map (fun pair => pair.1+pair.2))).length+
    12*(Encoding.natural.encode pairs.length).length+22 at bounded
  rw [show (total+1)^4 = (total+1)^3*(total+1) by ring]
  nlinarith
end Counting.StackMachine.RowAdd
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowAxpy
open Routine
def file (factor target source result : List Bool) : Fin 37 → List Bool :=
  ![factor,target,source,result,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[]]
def scaleRoles : Fin 32 ↪ Fin 37 :=
  ⟨![0,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32],by decide⟩
def addRoles : Fin 36 ↪ Fin 37 := ⟨fun r => ⟨r.val+1,by omega⟩,
  by intro a b equal; apply Fin.ext; have := congrArg (fun r : Fin 37 => r.val) equal; dsimp at this; omega⟩
abbrev scaleSource : Routine 35 := relocate RowScale.scaleRoutine scaleRoles
abbrev addRows : Routine 35 := relocate RowAdd.addRoutine addRoles
abbrev axpyRoutine : Routine 35 := sequence scaleSource (sequence (move 34 3 2 4) addRows)
theorem scaleSource_executes (factor : Rat) (target : List Bool) (source : List Rat) :
    ∃ time ≤ 300000000*((Encoding.rational.encode factor).length+(Encoding.rationalRow.encode source).length+1)^4,
      Executes scaleSource (file (Encoding.rational.encode factor) target (Encoding.rationalRow.encode source) []) time
        (file (Encoding.rational.encode factor) target [] (Encoding.rationalRow.encode (source.map (factor*·)))) := by
  obtain ⟨time,bounded,ran⟩ := RowScale.scale_executes_polynomial factor source []
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at ran bounded
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RowScale.scaleRoutine scaleRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,RowScale.file,scaleRoles]
  · intro r; fin_cases r <;> simp [file,RowScale.file,scaleRoles]
  · intro r outside
    fin_cases r
    · simp [file]
    · simp [file]
    · exact False.elim (outside 1 rfl)
    · exact False.elim (outside 2 rfl)
    all_goals simp [file]
theorem addRows_executes (factor : List Bool) (pairs : List (Rat×Rat)) :
    ∃ time ≤ 1000000000*((Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
      (Encoding.rationalRow.encode (pairs.map Prod.snd)).length+1)^4,
      Executes addRows (file factor (Encoding.rationalRow.encode (pairs.map Prod.fst))
        (Encoding.rationalRow.encode (pairs.map Prod.snd)) []) time
        (file factor [] [] (Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+pair.2)))) := by
  obtain ⟨time,bounded,ran⟩ := RowAdd.add_executes_polynomial pairs [] []
  simp only [List.append_nil,List.length_nil,Nat.add_zero] at ran bounded
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RowAdd.addRoutine addRoles _ _ _ _ time _ _ _ ran
  · funext r; fin_cases r <;> simp [file,RowAdd.file,addRoles]
  · intro r; fin_cases r <;> simp [file,RowAdd.file,addRoles]
  · intro r outside
    fin_cases r
    · simp [file]
    · exact False.elim (outside 0 rfl)
    · exact False.elim (outside 1 rfl)
    · exact False.elim (outside 2 rfl)
    all_goals simp [file]
theorem axpy_executes (factor : Rat) (pairs : List (Rat×Rat)) :
    ∃ time ≤ 300000000*((Encoding.rational.encode factor).length+
      (Encoding.rationalRow.encode (pairs.map Prod.snd)).length+1)^4+
      6*(Encoding.rationalRow.encode (pairs.map (fun pair => factor*pair.2))).length+6+
      1000000000*((Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
        (Encoding.rationalRow.encode (pairs.map (fun pair => factor*pair.2))).length+1)^4,
      Executes axpyRoutine (file (Encoding.rational.encode factor)
        (Encoding.rationalRow.encode (pairs.map Prod.fst)) (Encoding.rationalRow.encode (pairs.map Prod.snd)) []) time
        (file (Encoding.rational.encode factor) [] []
          (Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+factor*pair.2)))) := by
  let scaled := Encoding.rationalRow.encode (pairs.map (fun pair => factor*pair.2))
  have sameScale : (pairs.map Prod.snd).map (factor*·) = pairs.map (fun pair => factor*pair.2) := by
    simp [List.map_map,Function.comp_def]
  obtain ⟨scaleTime,scaleBound,scaledRun⟩ := scaleSource_executes factor
    (Encoding.rationalRow.encode (pairs.map Prod.fst)) (pairs.map Prod.snd)
  rw [sameScale] at scaledRun
  have moved := move_executes 34 3 2 4 (by decide) (by decide) (by decide)
    (file (Encoding.rational.encode factor) (Encoding.rationalRow.encode (pairs.map Prod.fst)) [] scaled) rfl
  have movedStore : Function.update (Function.update (file (Encoding.rational.encode factor)
      (Encoding.rationalRow.encode (pairs.map Prod.fst)) [] scaled) 2 (scaled++[])) 3 [] =
      file (Encoding.rational.encode factor) (Encoding.rationalRow.encode (pairs.map Prod.fst)) scaled [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*scaled.length+4)
    (Function.update (Function.update (file (Encoding.rational.encode factor)
      (Encoding.rationalRow.encode (pairs.map Prod.fst)) [] scaled) 2 (scaled++[])) 3 []) at moved
  rw [movedStore] at moved
  obtain ⟨addTime,addBound,added⟩ := addRows_executes (Encoding.rational.encode factor)
    (pairs.map (fun pair => (pair.1,factor*pair.2)))
  simp only [List.map_map,Function.comp_def] at added addBound
  refine ⟨_,?_,scaledRun.sequence (moved.sequence added)⟩
  change addTime ≤ 1000000000*((Encoding.rationalRow.encode (pairs.map Prod.fst)).length+scaled.length+1)^4 at addBound
  change scaleTime+1+(6*scaled.length+4+1+addTime) ≤
    300000000*((Encoding.rational.encode factor).length+(Encoding.rationalRow.encode (pairs.map Prod.snd)).length+1)^4+
      6*scaled.length+6+1000000000*((Encoding.rationalRow.encode (pairs.map Prod.fst)).length+scaled.length+1)^4
  omega
end Counting.StackMachine.RowAxpy
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowAxpy
open Routine
theorem scaled_row_length_le (factor : Rat) (row : List Rat) :
    (Encoding.rationalRow.encode (row.map (factor*·))).length ≤
      (RowScale.inputCodec.encode (factor,row)).length+
      3000000000*((RowScale.inputCodec.encode (factor,row)).length+1)^4 := by
  obtain ⟨time,finish,bounded,⟨ran,_⟩,stored⟩ := RowScale.complete_halts factor row
  have dataBound := run_dataLength (initial RowScale.complete.program (RowScale.inputCodec.encode (factor,row))) finish time ran
  rw [initial_dataLength] at dataBound
  have entry := Finset.single_le_sum (f := fun register => (finish.store register).length)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (1 : Register RowScale.complete.program))
  change (finish.store 1).length ≤ finish.dataLength at entry
  rw [stored] at entry
  omega
def costConstant : Nat := 2000000000*(300000000002)^4
theorem axpy_executes_polynomial (factor : Rat) (pairs : List (Rat×Rat)) :
    ∃ time ≤ costConstant*((Encoding.rational.encode factor).length+
      (Encoding.rationalRow.encode (pairs.map Prod.fst)).length+
      (Encoding.rationalRow.encode (pairs.map Prod.snd)).length+1)^16,
      Executes axpyRoutine (file (Encoding.rational.encode factor)
        (Encoding.rationalRow.encode (pairs.map Prod.fst)) (Encoding.rationalRow.encode (pairs.map Prod.snd)) []) time
        (file (Encoding.rational.encode factor) [] []
          (Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+factor*pair.2)))) := by
  let F := (Encoding.rational.encode factor).length
  let L := (Encoding.rationalRow.encode (pairs.map Prod.fst)).length
  let R := (Encoding.rationalRow.encode (pairs.map Prod.snd)).length
  let S := (Encoding.rationalRow.encode (pairs.map (fun pair => factor*pair.2))).length
  let total := F+L+R
  obtain ⟨time,bounded,ran⟩ := axpy_executes factor pairs
  refine ⟨time,?_,ran⟩
  have intermediate := scaled_row_length_le factor (pairs.map Prod.snd)
  simp only [List.map_map,Function.comp_def] at intermediate
  have inputSize : (RowScale.inputCodec.encode (factor,pairs.map Prod.snd)).length = 2*F+1+R := by
    change (Encoding.frame (Encoding.rational.encode factor)++Encoding.rationalRow.encode (pairs.map Prod.snd)).length = _
    rw [List.length_append,Encoding.frame_length]
  rw [inputSize] at intermediate
  change S ≤ 2*F+1+R+3000000000*(2*F+1+R+1)^4 at intermediate
  have inputPower := Nat.pow_le_pow_left (show 2*F+1+R+1 ≤ 3*(total+1) by omega) 4
  have linear4 : total+1 ≤ (total+1)^4 := Nat.le_self_pow (by decide) _
  rw [show (3*(total+1))^4 = 81*(total+1)^4 by rw [Nat.mul_pow]] at inputPower
  have scaledBound : S ≤ 300000000000*(total+1)^4 := by omega
  have addBase : L+S+1 ≤ 300000000002*(total+1)^4 := by omega
  have addPower := Nat.pow_le_pow_left addBase 4
  have scalePower := Nat.pow_le_pow_left (show F+R+1≤ total+1 by omega) 4
  have higher : (total+1)^4 ≤ (total+1)^16 := by
    exact Nat.pow_le_pow_right (by omega) (by decide : 4≤16)
  have addExpanded : (300000000002*(total+1)^4)^4 = (300000000002)^4*(total+1)^16 := by
    rw [Nat.mul_pow,← Nat.pow_mul]
  rw [addExpanded] at addPower
  change time ≤ 300000000*(F+R+1)^4+6*S+6+1000000000*(L+S+1)^4 at bounded
  change time ≤ costConstant*(total+1)^16
  unfold costConstant
  have positive := Nat.one_le_pow' 16 total
  omega
end Counting.StackMachine.RowAxpy
end
section
namespace Counting.StackMachine.MatrixAxpy
open Routine FieldAccess
set_option backward.isDefEq.respectTransparency false
def file (factor matrix targetIndex sourceIndex target source result targetFlag sourceFlag : List Bool) : Fin 42 → List Bool :=
  fun r => if small : r.val<37 then RowAxpy.file factor target source result ⟨r.val,small⟩
    else if r=37 then matrix else if r=38 then targetIndex else if r=39 then sourceIndex
    else if r=40 then targetFlag else sourceFlag
def rowRoles : Fin 37 ↪ Fin 42 := ⟨fun r=>r.castLE (by decide),by
  intro a b equal; exact Fin.ext (congrArg (fun r : Fin 42=>r.val) equal)⟩
def targetRoles : Fin 8 ↪ Fin 42 := ⟨![37,38,1,40,4,5,6,7],by decide⟩
def sourceRoles : Fin 8 ↪ Fin 42 := ⟨![37,39,2,41,4,5,6,7],by decide⟩
def writeRoles : Fin 6 ↪ Fin 42 := ⟨![37,38,3,4,5,6],by decide⟩
abbrev readTarget : Routine 40 := preservingRead 34 targetRoles
abbrev readSource : Routine 40 := preservingRead 34 sourceRoles
abbrev axpyRows : Routine 40 := relocate RowAxpy.axpyRoutine rowRoles
abbrev writeRow : Routine 40 := writePayload 36 writeRoles
abbrev cleanup : Routine 40 := sequence (clear 39) (sequence (clear 40) (clear 41))
abbrev axpyRoutine : Routine 40 := sequence readTarget (sequence readSource
  (sequence axpyRows (sequence writeRow cleanup)))
theorem readTarget_executes (factor sourceIndex : List Bool) (rows : List (List Rat)) (target : Fin rows.length) :
    ∃ time ≤ 10*(Encoding.rationalMatrix.encode rows).length+8*(target.val+1)+14,
      Executes readTarget (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (target.val+1) true)
        sourceIndex [] [] [] [] []) time
        (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (target.val+1) true)
          sourceIndex (Encoding.rationalRow.encode rows[target.val]) [] [] [true] []) := by
  obtain ⟨time,bounded,ran⟩ := preservingRead_framedList_executes Encoding.rationalRow 34 targetRoles
    (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (target.val+1) true) sourceIndex [] [] [] [] [])
    rows target.val rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r;fin_cases r <;> simp [file,targetRoles,RowAxpy.file,target.isLt]
theorem readSource_executes (factor targetIndex target : List Bool) (rows : List (List Rat)) (source : Fin rows.length) :
    ∃ time ≤ 10*(Encoding.rationalMatrix.encode rows).length+8*(source.val+1)+14,
      Executes readSource (file factor (Encoding.rationalMatrix.encode rows) targetIndex
        (List.replicate (source.val+1) true) target [] [] [true] []) time
        (file factor (Encoding.rationalMatrix.encode rows) targetIndex (List.replicate (source.val+1) true)
          target (Encoding.rationalRow.encode rows[source.val]) [] [true] [true]) := by
  obtain ⟨time,bounded,ran⟩ := preservingRead_framedList_executes Encoding.rationalRow 34 sourceRoles
    (file factor (Encoding.rationalMatrix.encode rows) targetIndex (List.replicate (source.val+1) true) target [] [] [true] [])
    rows source.val rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r;fin_cases r <;> simp [file,sourceRoles,RowAxpy.file,source.isLt]
theorem axpyRows_executes (factor : Rat) (target source : List Rat) (sameLength : target.length=source.length)
    (matrix targetIndex sourceIndex : List Bool) :
    ∃ time ≤ RowAxpy.costConstant*((Encoding.rational.encode factor).length+
      (Encoding.rationalRow.encode target).length+(Encoding.rationalRow.encode source).length+1)^16,
      Executes axpyRows (file (Encoding.rational.encode factor) matrix targetIndex sourceIndex
        (Encoding.rationalRow.encode target) (Encoding.rationalRow.encode source) [] [true] [true]) time
        (file (Encoding.rational.encode factor) matrix targetIndex sourceIndex [] []
          (Encoding.rationalRow.encode (List.zipWith (fun a b=>a+factor*b) target source)) [true] [true]) := by
  have mapped : (target.zip source).map (fun pair=>pair.1+factor*pair.2)=List.zipWith (fun a b=>a+factor*b) target source := by
    rw [List.map_zip_eq_zipWith];rfl
  obtain ⟨time,bounded,ran⟩ := RowAxpy.axpy_executes_polynomial factor (target.zip source)
  simp only [List.map_fst_zip sameLength.le,List.map_snd_zip sameLength.ge,mapped] at bounded ran
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame RowAxpy.axpyRoutine rowRoles _ _ _ _ time _ _ _ ran
  · funext r;simp [file,rowRoles,r.isLt]
  · intro r;simp [file,rowRoles,r.isLt]
  · intro r outside
    have large : ¬r.val<37 := by
      intro small;exact outside ⟨r.val,small⟩ (Fin.ext rfl)
    simp only [file,dif_neg large]
theorem writeRow_executes (factor sourceIndex : List Bool) (rows : List (List Rat))
    (target : Fin rows.length) (replacement : List Rat) :
    ∃ time ≤ 5*(Encoding.rationalMatrix.encode rows).length+3*(target.val+1)+
      17*(Encoding.rationalRow.encode replacement).length+21,
      Executes writeRow (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (target.val+1) true)
        sourceIndex [] [] (Encoding.rationalRow.encode replacement) [true] [true]) time
        (file factor (Encoding.rationalMatrix.encode (rows.set target.val replacement)) [] sourceIndex [] [] [] [true] [true]) := by
  obtain ⟨time,bounded,ran⟩ := writePayload_framedList_executes Encoding.rationalRow 36 writeRoles
    (file factor (Encoding.rationalMatrix.encode rows) (List.replicate (target.val+1) true)
      sourceIndex [] [] (Encoding.rationalRow.encode replacement) [true] [true])
    rows target.val replacement target.isLt rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r;fin_cases r <;> simp [file,writeRoles,RowAxpy.file,Encoding.rationalMatrix]
theorem cleanup_executes (factor matrix sourceIndex : List Bool) :
    Executes cleanup (file factor matrix [] sourceIndex [] [] [] [true] [true]) (sourceIndex.length+7)
      (file factor matrix [] [] [] [] [] [] []) := by
  let first := file factor matrix [] sourceIndex [] [] [] [true] [true]
  let second := file factor matrix [] [] [] [] [] [true] [true]
  let third := file factor matrix [] [] [] [] [] [] [true]
  have a := clear_executes (39 : Fin 42) first
  have ra : Function.update first 39 []=second := by funext r;fin_cases r <;> simp [first,second,file,RowAxpy.file]
  rw [ra] at a
  have b := clear_executes (40 : Fin 42) second
  have rb : Function.update second 40 []=third := by funext r;fin_cases r <;> simp [second,third,file,RowAxpy.file]
  rw [rb] at b
  have c := clear_executes (41 : Fin 42) third
  have rc : Function.update third 41 []=file factor matrix [] [] [] [] [] [] [] := by
    funext r;fin_cases r <;> simp [third,file,RowAxpy.file]
  rw [rc] at c
  change Executes _ first (sourceIndex.length+1) second at a
  change Executes _ second 2 third at b
  change Executes _ third 2 _ at c
  convert a.sequence (b.sequence c) using 1
theorem axpy_executes (factor : Rat) (rows : List (List Rat)) (target source : Fin rows.length)
    (sameLength : rows[target.val].length=rows[source.val].length) :
    ∃ time ≤ 25*(Encoding.rationalMatrix.encode rows).length+11*(target.val+1)+9*(source.val+1)+
      RowAxpy.costConstant*((Encoding.rational.encode factor).length+(Encoding.rationalRow.encode rows[target.val]).length+
        (Encoding.rationalRow.encode rows[source.val]).length+1)^16+
      17*(Encoding.rationalRow.encode (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val])).length+70,
      Executes axpyRoutine (file (Encoding.rational.encode factor) (Encoding.rationalMatrix.encode rows)
        (List.replicate (target.val+1) true) (List.replicate (source.val+1) true) [] [] [] [] []) time
        (file (Encoding.rational.encode factor) (Encoding.rationalMatrix.encode
          (rows.set target.val (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val]))) [] [] [] [] [] [] []) := by
  obtain ⟨a,ha,ra⟩ := readTarget_executes (Encoding.rational.encode factor) (List.replicate (source.val+1) true) rows target
  obtain ⟨b,hb,rb⟩ := readSource_executes (Encoding.rational.encode factor) (List.replicate (target.val+1) true)
    (Encoding.rationalRow.encode rows[target.val]) rows source
  obtain ⟨c,hc,rc⟩ := axpyRows_executes factor rows[target.val] rows[source.val] sameLength (Encoding.rationalMatrix.encode rows)
    (List.replicate (target.val+1) true) (List.replicate (source.val+1) true)
  obtain ⟨d,hd,rd⟩ := writeRow_executes (Encoding.rational.encode factor) (List.replicate (source.val+1) true) rows target
    (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val])
  have cleaned := cleanup_executes (Encoding.rational.encode factor) (Encoding.rationalMatrix.encode
    (rows.set target.val (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val]))) (List.replicate (source.val+1) true)
  refine ⟨_,?_,ra.sequence (rb.sequence (rc.sequence (rd.sequence cleaned)))⟩
  simp only [List.length_replicate]
  omega
end Counting.StackMachine.MatrixAxpy
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RowAxpy
open Routine EncodingPrograms
def inputCodec : Encoding.Codec (Rat×(List Rat×List Rat)) :=
  Encoding.product (Encoding.framed Encoding.rational)
    (Encoding.product (Encoding.framed Encoding.rationalRow) Encoding.rationalRow)
abbrev prepareInput : Routine 35 := sequence (move 34 0 4 7)
  (sequence (ofProgram (unframeProgram 34 4 0 7))
    (sequence (ofProgram (unframeProgram 34 4 1 7)) (move 34 4 2 7)))
abbrev complete : Routine 35 := sequence prepareInput (sequence axpyRoutine (move 34 3 1 4))
def completeCost : Nat := 10*costConstant+1000
theorem prepareInput_executes (factor : Rat) (target source : List Rat) :
    Executes prepareInput (file (inputCodec.encode (factor,(target,source))) [] [] [])
      (6*(inputCodec.encode (factor,(target,source))).length+5*(Encoding.rational.encode factor).length+
        5*(Encoding.rationalRow.encode target).length+6*(Encoding.rationalRow.encode source).length+15)
      (file (Encoding.rational.encode factor) (Encoding.rationalRow.encode target) (Encoding.rationalRow.encode source) []) := by
  let input := inputCodec.encode (factor,(target,source))
  let F := Encoding.rational.encode factor
  let T := Encoding.rationalRow.encode target
  let S := Encoding.rationalRow.encode source
  let rest := Encoding.frame T++S
  have moved := move_executes 34 0 4 7 (by decide) (by decide) (by decide) (file input [] [] []) rfl
  have movedStore : Function.update (Function.update (file input [] [] []) 4 (input++[])) 0 [] =
      Function.update (file [] [] [] []) 4 input := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*input.length+4)
    (Function.update (Function.update (file input [] [] []) 4 (input++[])) 0 []) at moved
  rw [movedStore] at moved
  let base := Function.update (file [] [] [] []) 4 input
  have start : unframeConfig 34 4 0 7 0 base (Encoding.frame F++rest) [] [] =
      (⟨0,base⟩ : Config (unframeProgram 34 4 0 7)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin 37 => _) = base
    funext r; fin_cases r <;> simp [base,input,F,T,S,rest,inputCodec,Encoding.product,Encoding.framed,file]
  have ran := unframe_frames 34 4 0 7 (by decide) (by decide) (by decide) base F rest []
  rw [start] at ran
  have parsedFactor : Executes (ofProgram (unframeProgram 34 4 0 7)) base (5*F.length+2)
      (Function.update (file F [] [] []) 4 rest) := by
    refine ⟨unframeConfig 34 4 0 7 7 base rest (F++[]) [],ran,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
    change (fun r : Fin 37 => _) = _
    funext r; fin_cases r <;> simp [unframeConfig,base,file,Function.update]
  let middle := Function.update (file F [] [] []) 4 rest
  have middleStart : unframeConfig 34 4 1 7 0 middle (Encoding.frame T++S) [] [] =
      (⟨0,middle⟩ : Config (unframeProgram 34 4 1 7)) := by
    apply congrArg (Config.mk _)
    change (fun r : Fin 37 => _) = middle
    funext r; fin_cases r <;> simp [middle,rest,file]
  have ranTarget := unframe_frames 34 4 1 7 (by decide) (by decide) (by decide) middle T S []
  rw [middleStart] at ranTarget
  have parsedTarget : Executes (ofProgram (unframeProgram 34 4 1 7)) middle (5*T.length+2)
      (Function.update (file F T [] []) 4 S) := by
    refine ⟨unframeConfig 34 4 1 7 7 middle S (T++[]) [],ranTarget,(unframe_halted _ _ _ _ _ _ _ _).1,?_⟩
    change (fun r : Fin 37 => _) = _
    funext r; fin_cases r <;> simp [unframeConfig,middle,file,Function.update]
  have delivered := move_executes 34 4 2 7 (by decide) (by decide) (by decide)
    (Function.update (file F T [] []) 4 S) (by simp [file])
  have deliveredStore : Function.update (Function.update (Function.update (file F T [] []) 4 S) 2 (S++[])) 4 [] =
      file F T S [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*S.length+4)
    (Function.update (Function.update (Function.update (file F T [] []) 4 S) 2 (S++[])) 4 []) at delivered
  rw [deliveredStore] at delivered
  have combined := moved.sequence (parsedFactor.sequence (parsedTarget.sequence delivered))
  change Executes prepareInput (file input [] [] [])
    (6*input.length+4+1+(5*F.length+2+1+(5*T.length+2+1+(6*S.length+4)))) (file F T S []) at combined
  convert combined using 1
  change 6*input.length+5*F.length+5*T.length+6*S.length+15 = _
  omega
theorem complete_halts (factor : Rat) (pairs : List (Rat×Rat)) :
    ∃ steps output,
      steps ≤ completeCost*((inputCodec.encode (factor,(pairs.map Prod.fst,pairs.map Prod.snd))).length+1)^16 ∧
      HaltsAt complete.program (inputCodec.encode (factor,(pairs.map Prod.fst,pairs.map Prod.snd))) steps output ∧
      output.store 1 = Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+factor*pair.2)) := by
  let input := inputCodec.encode (factor,(pairs.map Prod.fst,pairs.map Prod.snd))
  let F := Encoding.rational.encode factor
  let T := Encoding.rationalRow.encode (pairs.map Prod.fst)
  let S := Encoding.rationalRow.encode (pairs.map Prod.snd)
  let result := Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+factor*pair.2))
  have prepared := prepareInput_executes factor (pairs.map Prod.fst) (pairs.map Prod.snd)
  obtain ⟨coreTime,coreBound,coreRun⟩ := axpy_executes_polynomial factor pairs
  have moved := move_executes 34 3 1 4 (by decide) (by decide) (by decide) (file F [] [] result) rfl
  have movedStore : Function.update (Function.update (file F [] [] result) 1 (result++[])) 3 [] = file F result [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (6*result.length+4)
    (Function.update (Function.update (file F [] [] result) 1 (result++[])) 3 []) at moved
  rw [movedStore] at moved
  obtain ⟨middle,middleRun,_,middleStore⟩ := prepared.sequence coreRun
  have startMiddle : initial (sequence prepareInput axpyRoutine).program input = ⟨0,file input [] [] []⟩ := by
    apply congrArg (Config.mk _)
    funext r; fin_cases r <;> simp [file]
  have dataBound := run_dataLength (initial (sequence prepareInput axpyRoutine).program input) middle
    (6*input.length+5*F.length+5*T.length+6*S.length+15+1+coreTime) (by rw [startMiddle]; exact middleRun)
  rw [initial_dataLength] at dataBound
  have outputBound : result.length ≤ middle.dataLength := by
    have entry := Finset.single_le_sum (f := fun register => (middle.store register).length)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (3 : Register (sequence prepareInput axpyRoutine).program))
    have outputEntry : middle.store 3 = result := by rw [middleStore]; simp [file,result]
    rw [← outputEntry]
    exact entry
  obtain ⟨last,ran,halted,stored⟩ := prepared.sequence (coreRun.sequence moved)
  refine ⟨6*input.length+5*F.length+5*T.length+6*S.length+15+1+(coreTime+1+(6*result.length+4)),last,?_,⟨?_,halted⟩,?_⟩
  · have inputLength : input.length = 2*F.length+1+(2*T.length+1+S.length) := by
      change (Encoding.frame F++(Encoding.frame T++S)).length = _
      simp only [List.length_append,Encoding.frame_length]
    have power := Nat.pow_le_pow_left (show F.length+T.length+S.length+1 ≤ input.length+1 by omega) 16
    change coreTime ≤ costConstant*(F.length+T.length+S.length+1)^16 at coreBound
    have coreInputBound := coreBound.trans (Nat.mul_le_mul_left costConstant power)
    have linear : input.length+1 ≤ (input.length+1)^16 := by
      exact Nat.le_self_pow (by decide) _
    change _ ≤ completeCost*(input.length+1)^16
    unfold completeCost
    unfold costConstant at coreInputBound ⊢
    omega
  · have start : initial complete.program input = ⟨0,file input [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r; fin_cases r <;> simp [file]
    rw [start]
    exact ran
  · rw [stored]
    simp [file,result]
end Counting.StackMachine.RowAxpy
end
section
namespace Counting.StackMachine.MatrixAxpy
set_option backward.isDefEq.respectTransparency false
def sizeBound (factor : Rat) (rows : List (List Rat)) : Nat :=
  2*(Encoding.rational.encode factor).length+3*(Encoding.rationalMatrix.encode rows).length+3
def costConstant : Nat := RowAxpy.costConstant+17*(RowAxpy.completeCost+1)+200
theorem row_result_length_le (factor : Rat) (rows : List (List Rat)) (target source : Fin rows.length)
    (sameLength : rows[target.val].length=rows[source.val].length) :
    (Encoding.rationalRow.encode (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val])).length ≤
      (RowAxpy.completeCost+1)*(sizeBound factor rows)^16 := by
  let T := rows[target.val]
  let S := rows[source.val]
  let input := RowAxpy.inputCodec.encode (factor,(T,S))
  let result := Encoding.rationalRow.encode (List.zipWith (fun a b=>a+factor*b) T S)
  have mapped : (T.zip S).map (fun pair=>pair.1+factor*pair.2)=List.zipWith (fun a b=>a+factor*b) T S := by
    rw [List.map_zip_eq_zipWith];rfl
  obtain ⟨time,output,bounded,⟨ran,_⟩,stored⟩ := RowAxpy.complete_halts factor (T.zip S)
  have first : (T.zip S).map Prod.fst=T := List.map_fst_zip sameLength.le
  have second : (T.zip S).map Prod.snd=S := List.map_snd_zip sameLength.ge
  simp only [first,second,mapped] at bounded ran stored
  have dataBound := run_dataLength (initial RowAxpy.complete.program input) output time ran
  rw [initial_dataLength] at dataBound
  have resultBound := Finset.single_le_sum (f:=fun r=>(output.store r).length)
    (fun _ _=>Nat.zero_le _) (Finset.mem_univ (1 : Register RowAxpy.complete.program))
  change (output.store 1).length ≤ output.dataLength at resultBound
  rw [stored] at resultBound
  change result.length ≤ output.dataLength at resultBound
  have tBound := Encoding.framedList_member_length_le Encoding.rationalRow rows T (List.getElem_mem target.isLt)
  have sBound := Encoding.framedList_member_length_le Encoding.rationalRow rows S (List.getElem_mem source.isLt)
  change _ ≤ (Encoding.rationalMatrix.encode rows).length at tBound sBound
  have inputLength : input.length=2*(Encoding.rational.encode factor).length+1+
      (2*(Encoding.rationalRow.encode T).length+1)+(Encoding.rationalRow.encode S).length := by
    simp [input,RowAxpy.inputCodec,Encoding.product,Encoding.framed,Encoding.frame_length,Nat.add_assoc]
  have inputBound : input.length+1 ≤ sizeBound factor rows := by dsimp [sizeBound];omega
  have power := Nat.pow_le_pow_left inputBound 16
  have weighted := Nat.mul_le_mul_left RowAxpy.completeCost power
  have linear := Nat.le_self_pow (by decide : 16≠0) (sizeBound factor rows)
  change time ≤ RowAxpy.completeCost*(input.length+1)^16 at bounded
  change result.length ≤ (RowAxpy.completeCost+1)*(sizeBound factor rows)^16
  rw [Nat.add_mul,one_mul]
  omega
theorem result_length_le (factor : Rat) (rows : List (List Rat)) (target source : Fin rows.length)
    (sameLength : rows[target.val].length=rows[source.val].length) :
    (Encoding.rationalMatrix.encode
      (rows.set target.val (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val]))).length ≤
      (2*RowAxpy.completeCost+3)*(sizeBound factor rows)^16 := by
  have rowBound := row_result_length_le factor rows target source sameLength
  have replaced := Encoding.framedList_set_length_le Encoding.rationalRow rows target.val
    (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val]) target.isLt
  change (Encoding.rationalMatrix.encode
    (rows.set target.val (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val]))).length ≤
    (Encoding.rationalMatrix.encode rows).length+
      2*(Encoding.rationalRow.encode (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val])).length+1 at replaced
  have linear := Nat.le_self_pow (by decide : 16≠0) (sizeBound factor rows)
  have base : (Encoding.rationalMatrix.encode rows).length+1 ≤ sizeBound factor rows := by dsimp [sizeBound];omega
  simp only [Nat.add_mul,Nat.mul_assoc,one_mul] at rowBound ⊢
  omega
theorem axpy_executes_polynomial (factor : Rat) (rows : List (List Rat)) (target source : Fin rows.length)
    (sameLength : rows[target.val].length=rows[source.val].length) :
    ∃ time ≤ costConstant*(sizeBound factor rows)^16,
      Routine.Executes axpyRoutine
        (file (Encoding.rational.encode factor) (Encoding.rationalMatrix.encode rows)
          (List.replicate (target.val+1) true) (List.replicate (source.val+1) true) [] [] [] [] []) time
        (file (Encoding.rational.encode factor) (Encoding.rationalMatrix.encode
          (rows.set target.val (List.zipWith (fun a b=>a+factor*b) rows[target.val] rows[source.val]))) [] [] [] [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := axpy_executes factor rows target source sameLength
  have tBound := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[target.val] (List.getElem_mem target.isLt)
  have sBound := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[source.val] (List.getElem_mem source.isLt)
  have count := Encoding.framedList_count_le Encoding.rationalRow rows
  change _ ≤ (Encoding.rationalMatrix.encode rows).length at tBound sBound count
  have outputBound := row_result_length_le factor rows target source sameLength
  have inner : (Encoding.rational.encode factor).length+(Encoding.rationalRow.encode rows[target.val]).length+
      (Encoding.rationalRow.encode rows[source.val]).length+1 ≤ sizeBound factor rows := by dsimp [sizeBound];omega
  have power := Nat.pow_le_pow_left inner 16
  have weighted := Nat.mul_le_mul_left RowAxpy.costConstant power
  have linear := Nat.le_self_pow (by decide : 16≠0) (sizeBound factor rows)
  have base : (Encoding.rationalMatrix.encode rows).length+1 ≤ sizeBound factor rows := by dsimp [sizeBound];omega
  have targetBound := target.isLt
  have sourceBound := source.isLt
  have positive : 1 ≤ (sizeBound factor rows)^16 := by
    apply Nat.one_le_pow;dsimp [sizeBound];omega
  refine ⟨time,?_,ran⟩
  simp only [costConstant,Nat.add_mul,Nat.mul_assoc,one_mul] at outputBound ⊢
  omega
end Counting.StackMachine.MatrixAxpy
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.MatrixScale
theorem scaledRow_length_le (factor : Rat) (rows : List (List Rat)) (index : Fin rows.length) :
    (Encoding.rationalRow.encode (rows[index.val].map (factor*·))).length ≤
      3000000001*(2*(Encoding.rational.encode factor).length+(Encoding.rationalMatrix.encode rows).length+2)^4 := by
  have rowBound := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[index.val]
    (List.getElem_mem index.isLt)
  have outputBound := RowAxpy.scaled_row_length_le factor rows[index.val]
  have sourceLength : (RowScale.inputCodec.encode (factor,rows[index.val])).length=
      2*(Encoding.rational.encode factor).length+1+(Encoding.rationalRow.encode rows[index.val]).length := by
    simp [RowScale.inputCodec,Encoding.product,Encoding.framed,Encoding.frame_length]
  change _ ≤ (Encoding.rationalMatrix.encode rows).length at rowBound
  let total := 2*(Encoding.rational.encode factor).length+(Encoding.rationalMatrix.encode rows).length+2
  have sourceBound : (RowScale.inputCodec.encode (factor,rows[index.val])).length+1≤ total := by
    dsimp [total];omega
  have power := Nat.pow_le_pow_left sourceBound 4
  have linear : total≤ total^4 := Nat.le_self_pow (by decide : 4≠0) total
  change _≤3000000001*total^4
  omega
theorem result_length_le (factor : Rat) (rows : List (List Rat)) (index : Fin rows.length) :
    (Encoding.rationalMatrix.encode (rows.set index.val (rows[index.val].map (factor*·)))).length ≤
      6000000004*(2*(Encoding.rational.encode factor).length+(Encoding.rationalMatrix.encode rows).length+2)^4 := by
  have rowBound := scaledRow_length_le factor rows index
  have replaced := Encoding.framedList_set_length_le Encoding.rationalRow rows index.val
    (rows[index.val].map (factor*·)) index.isLt
  change (Encoding.rationalMatrix.encode (rows.set index.val (rows[index.val].map (factor*·)))).length≤
    (Encoding.rationalMatrix.encode rows).length+2*(Encoding.rationalRow.encode (rows[index.val].map (factor*·))).length+1 at replaced
  let total := 2*(Encoding.rational.encode factor).length+(Encoding.rationalMatrix.encode rows).length+2
  have linear : total≤ total^4 := Nat.le_self_pow (by decide : 4≠0) total
  have matrixBound : (Encoding.rationalMatrix.encode rows).length+1≤ total := by dsimp [total];omega
  change _≤3000000001*total^4 at rowBound
  change _≤6000000004*total^4
  omega
theorem scale_executes_polynomial (factor : Rat) (rows : List (List Rat)) (index : Fin rows.length) :
    ∃ time ≤ 60000000000*(2*(Encoding.rational.encode factor).length+(Encoding.rationalMatrix.encode rows).length+2)^4,
      Routine.Executes scaleRoutine
        (file (Encoding.rational.encode factor) (Encoding.rationalMatrix.encode rows)
          (List.replicate (index.val+1) true) [] [] []) time
        (file (Encoding.rational.encode factor)
          (Encoding.rationalMatrix.encode (rows.set index.val (rows[index.val].map (factor*·)))) [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := scale_executes factor rows index
  have rowBound := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[index.val]
    (List.getElem_mem index.isLt)
  have count := Encoding.framedList_count_le Encoding.rationalRow rows
  change _≤(Encoding.rationalMatrix.encode rows).length at rowBound count
  have outputBound := scaledRow_length_le factor rows index
  let total := 2*(Encoding.rational.encode factor).length+(Encoding.rationalMatrix.encode rows).length+2
  have power := Nat.pow_le_pow_left (show (Encoding.rational.encode factor).length+
    (Encoding.rationalRow.encode rows[index.val]).length+1≤ total by dsimp [total];omega) 4
  have linear : total≤ total^4 := Nat.le_self_pow (by decide : 4≠0) total
  have matrixBound : (Encoding.rationalMatrix.encode rows).length+2≤ total := by dsimp [total];omega
  have indexBound := index.isLt
  change _≤3000000001*total^4 at outputBound
  refine ⟨time,?_,ran⟩
  change time≤60000000000*total^4
  omega
end Counting.StackMachine.MatrixScale
end
section
namespace Counting.StackMachine.GaussianBank
open Routine
set_option backward.isDefEq.respectTransparency false
def bank (workspace : Fin 42 → List Bool) (saved : Fin 10 → List Bool) : Fin 52 → List Bool :=
  fun r => if small : r.val < 42 then workspace ⟨r.val,small⟩
    else saved ⟨r.val-42,by omega⟩
def ready (matrix factor first second : List Bool) (saved : Fin 10 → List Bool) : Fin 52 → List Bool :=
  bank (MatrixAxpy.file factor matrix first second [] [] [] [] []) saved
def workspaceRoles : Fin 42 ↪ Fin 52 := ⟨fun r => r.castLE (by decide),by
  intro a b equal
  exact Fin.ext (congrArg (fun r : Fin 52 => r.val) equal)⟩
def swapRoles : Fin 10 ↪ Fin 52 := ⟨![37,38,39,1,2,40,4,5,6,7],by decide⟩
def scaleRoles : Fin 35 ↪ Fin 52 := ⟨fun r =>
  if r.val < 32 then ⟨r.val,by omega⟩
  else if r=32 then 37 else if r=33 then 38 else 40,by
  intro a b equal
  fin_cases a <;> fin_cases b <;> simp_all⟩
abbrev swap : Routine 50 := relocate MatrixSwap.swapRoutine swapRoles
abbrev scale : Routine 50 := relocate MatrixScale.scaleRoutine scaleRoles
abbrev add : Routine 50 := relocate MatrixAxpy.axpyRoutine workspaceRoles
theorem swap_executes (rows : List (List Rat)) (first second : Fin rows.length)
    (factor : List Bool) (saved : Fin 10 → List Bool) :
    ∃ time ≤ 100*((Encoding.rationalMatrix.encode rows).length+1),
      Executes swap
        (ready (Encoding.rationalMatrix.encode rows) factor (List.replicate (first.val+1) true)
          (List.replicate (second.val+1) true) saved) time
        (ready (Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val]))
          factor [] [] saved) := by
  obtain ⟨time,bounded,ran⟩ := MatrixSwap.swap_executes_linear rows first second
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame MatrixSwap.swapRoutine swapRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [ready,bank,swapRoles,MatrixAxpy.file,RowAxpy.file,MatrixSwap.file]
  · intro r;fin_cases r <;> simp [ready,bank,swapRoles,MatrixAxpy.file,RowAxpy.file,MatrixSwap.file]
  · intro r outside
    have matrix := outside 0
    have firstIndex := outside 1
    have secondIndex := outside 2
    fin_cases r <;> simp_all [ready,bank,swapRoles,MatrixAxpy.file,RowAxpy.file]
theorem scale_executes (factor : Rat) (rows : List (List Rat)) (index : Fin rows.length)
    (saved : Fin 10 → List Bool) :
    ∃ time ≤ 60000000000*(2*(Encoding.rational.encode factor).length+(Encoding.rationalMatrix.encode rows).length+2)^4,
      Executes scale
        (ready (Encoding.rationalMatrix.encode rows) (Encoding.rational.encode factor)
          (List.replicate (index.val+1) true) [] saved) time
        (ready (Encoding.rationalMatrix.encode (rows.set index.val (rows[index.val].map (factor*·))))
          (Encoding.rational.encode factor) [] [] saved) := by
  obtain ⟨time,bounded,ran⟩ := MatrixScale.scale_executes_polynomial factor rows index
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame MatrixScale.scaleRoutine scaleRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [ready,bank,scaleRoles,MatrixAxpy.file,RowAxpy.file,MatrixScale.file,RowScale.file]
  · intro r;fin_cases r <;> simp [ready,bank,scaleRoles,MatrixAxpy.file,RowAxpy.file,MatrixScale.file,RowScale.file]
  · intro r outside
    have matrix := outside 32
    have firstIndex := outside 33
    fin_cases r <;> simp_all [ready,bank,scaleRoles,MatrixAxpy.file,RowAxpy.file]
theorem add_executes (factor : Rat) (rows : List (List Rat)) (target source : Fin rows.length)
    (sameLength : rows[target.val].length=rows[source.val].length) (saved : Fin 10 → List Bool) :
    ∃ time ≤ MatrixAxpy.costConstant*(MatrixAxpy.sizeBound factor rows)^16,
      Executes add
        (ready (Encoding.rationalMatrix.encode rows) (Encoding.rational.encode factor)
          (List.replicate (target.val+1) true) (List.replicate (source.val+1) true) saved) time
        (ready (Encoding.rationalMatrix.encode
          (rows.set target.val (List.zipWith (fun a b => a+factor*b) rows[target.val] rows[source.val])))
          (Encoding.rational.encode factor) [] [] saved) := by
  obtain ⟨time,bounded,ran⟩ := MatrixAxpy.axpy_executes_polynomial factor rows target source sameLength
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame MatrixAxpy.axpyRoutine workspaceRoles _ _ _ _ time _ _ _ ran
  · funext r;simp [ready,bank,workspaceRoles,r.isLt]
  · intro r;simp [ready,bank,workspaceRoles,r.isLt]
  · intro r outside
    have large : ¬r.val < 42 := by
      intro small
      exact outside ⟨r.val,small⟩ (Fin.ext rfl)
    simp only [ready,bank,dif_neg large]
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
set_option backward.isDefEq.respectTransparency false
def searchSaved (saved : Fin 10 → List Bool) (candidate counter active : List Bool) : Fin 10 → List Bool :=
  Function.update (Function.update (Function.update saved 2 candidate) 7 counter) 8 active
def searchStore (matrix candidate column counter active : List Bool) (saved : Fin 10 → List Bool) : Fin 52 → List Bool :=
  ready matrix [] [] column (searchSaved saved candidate counter active)
def searchRoles : Fin 31 ↪ Fin 52 :=
  ⟨![37,44,39,1,0,40,41,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,49,50],by decide⟩
abbrev searchLoop : Routine 50 := relocate GaussianPivot.loop searchRoles
theorem searchLoop_executes (rows : List (List Rat)) (column : Nat) (value : Nat → Rat)
    (entries : ∀ row : Fin rows.length, rows[row.val][column]?=some (value row.val))
    (count start : Nat) (inside : start+count ≤ rows.length) (saved : Fin 10 → List Bool) :
    ∃ time ≤ count*(5000*((Encoding.rationalMatrix.encode rows).length+rows.length+column+count+7)+2)+1,
      Executes searchLoop
        (searchStore (Encoding.rationalMatrix.encode rows) (List.replicate (start+1) true)
          (List.replicate (column+1) true) (List.replicate count true) [true] saved) time
        (searchStore (Encoding.rationalMatrix.encode rows)
          (List.replicate ((GaussianPivot.search value count start).1+1) true)
          (List.replicate (column+1) true) [] [(GaussianPivot.search value count start).2] saved) := by
  obtain ⟨time,bounded,ran⟩ := GaussianPivot.loop_executes rows column value entries count start inside
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame GaussianPivot.loop searchRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [searchStore,searchSaved,ready,bank,searchRoles,
      MatrixAxpy.file,RowAxpy.file,GaussianPivot.state,GaussianPivot.file]
  · intro r;fin_cases r <;> simp [searchStore,searchSaved,ready,bank,searchRoles,
      MatrixAxpy.file,RowAxpy.file,GaussianPivot.state,GaussianPivot.file]
  · intro r outside
    have candidate := outside 1
    have counter := outside 29
    have active := outside 30
    fin_cases r <;> simp_all [searchStore,searchSaved,ready,bank,searchRoles,MatrixAxpy.file,RowAxpy.file]
theorem searchLoop_augmented {q : Nat} (system : RationalSystem q) (pivot : Fin q)
    (saved : Fin 10 → List Bool) :
    ∃ time result exhausted,
      time ≤ (q-pivot.val)*(5000*((Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system)).length+
        q+pivot.val+(q-pivot.val)+7)+2)+1 ∧
      Executes searchLoop
        (searchStore (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system))
          (List.replicate (pivot.val+1) true) (List.replicate (pivot.val+1) true)
          (List.replicate (q-pivot.val) true) [true] saved) time
        (searchStore (Encoding.rationalMatrix.encode (StoredGaussian.augmentedMatrix system))
          (List.replicate (result+1) true) (List.replicate (pivot.val+1) true) [] [exhausted] saved) ∧
      (if exhausted then none else some result)=(findPivot? system pivot).map Fin.val := by
  obtain ⟨time,bounded,ran⟩ := searchLoop_executes (StoredGaussian.augmentedMatrix system) pivot.val
    (GaussianPivot.columnValue system pivot) (GaussianPivot.augmented_entries system pivot)
    (q-pivot.val) pivot.val (by simp) saved
  exact ⟨time,_,_,by simpa using bounded,ran,GaussianPivot.searchResult_findPivot system pivot⟩
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
abbrev popOne (target : Fin 52) : Routine 50 :=
  ⟨1,fun control => if control=0 then .pop target 1 1 1 else .halt⟩
theorem popOne_executes (target : Fin 52) (store : Fin 52 → List Bool) (bit : Bool) (rest : List Bool)
    (contents : store target=bit::rest) :
    Executes (popOne target) store 1 (Function.update store target rest) := by
  refine ⟨⟨1,_⟩,?_,?_,rfl⟩
  · simp [Machine.run,step,popOne,contents]
    funext r
    cases decision : instDecidableEqFin 52 r target with
    | isTrue same => simp [Function.update,same]
    | isFalse different => simp [Function.update,different]
  · simp [step,popOne]
abbrev copyCandidate : Routine 50 := ofProgram (ListPrograms.copyProgram 49 42 44 4)
abbrev copyColumn : Routine 50 := ofProgram (ListPrograms.copyProgram 49 42 39 4)
abbrev copyDimension : Routine 50 := ofProgram (ListPrograms.copyProgram 49 43 49 4)
abbrev copySkip : Routine 50 := ofProgram (ListPrograms.copyProgram 49 42 3 4)
abbrev subtractCandidates : Routine 50 := ofProgram (Lookup.dropProgram 50 49 3)
abbrev prepareSearch : Routine 50 := sequence copyCandidate (sequence copyColumn
  (sequence copyDimension (sequence copySkip (sequence (popOne 3)
    (sequence subtractCandidates (pushBit 50 true))))))
theorem prepareSearch_executes (matrix : List Bool) (pivot dimension : Nat)
    (saved : Fin 10 → List Bool) (hp : saved 0=List.replicate (pivot+1) true)
    (hd : saved 1=List.replicate dimension true) :
    Executes prepareSearch (searchStore matrix [] [] [] [] saved)
      (17*pivot+5*dimension+32)
      (searchStore matrix (List.replicate (pivot+1) true) (List.replicate (pivot+1) true)
        (List.replicate (dimension-pivot) true) [true] saved) := by
  let p := List.replicate (pivot+1) true
  let d := List.replicate dimension true
  let s0 := searchStore matrix [] [] [] [] saved
  let s1 := searchStore matrix p [] [] [] saved
  let s2 := searchStore matrix p p [] [] saved
  let s3 := searchStore matrix p p d [] saved
  let s4 := Function.update s3 3 p
  let s5 := Function.update s3 3 (List.replicate pivot true)
  let s6 := searchStore matrix p p (List.replicate (dimension-pivot) true) [] saved
  have a := copy_executes 49 (42 : Fin 52) 44 4 (by decide) (by decide) (by decide) s0 rfl
  have aStore : Function.update s0 44 (s0 42++s0 44)=s1 := by
    funext r;fin_cases r <;> simp [s0,s1,p,searchStore,searchSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,hp]
  rw [aStore] at a
  have b := copy_executes 49 (42 : Fin 52) 39 4 (by decide) (by decide) (by decide) s1 rfl
  have bStore : Function.update s1 39 (s1 42++s1 39)=s2 := by
    funext r;fin_cases r <;> simp [s1,s2,p,searchStore,searchSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,hp]
  rw [bStore] at b
  have c := copy_executes 49 (43 : Fin 52) 49 4 (by decide) (by decide) (by decide) s2 rfl
  have cStore : Function.update s2 49 (s2 43++s2 49)=s3 := by
    funext r;fin_cases r <;> simp [s2,s3,d,searchStore,searchSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,hd]
  rw [cStore] at c
  have e := copy_executes 49 (42 : Fin 52) 3 4 (by decide) (by decide) (by decide) s3 rfl
  have eStore : Function.update s3 3 (s3 42++s3 3)=s4 := by
    simp [s4,s3,p,searchStore,searchSaved,ready,bank,MatrixAxpy.file,RowAxpy.file,hp]
  rw [eStore] at e
  have f := popOne_executes 3 s4 true (List.replicate pivot true) (by simp [s4,p,List.replicate_succ])
  have fStore : Function.update s4 3 (List.replicate pivot true)=s5 := by simp [s4,s5]
  rw [fStore] at f
  have g := Lookup.drop_executes 50 (49 : Fin 52) 3 (by decide) s5
  have gStore : Function.update (Function.update s5 3 []) 49 ((s5 49).drop (s5 3).length)=s6 := by
    funext r;fin_cases r <;> simp [s5,s3,s6,p,d,searchStore,searchSaved,ready,bank,MatrixAxpy.file,RowAxpy.file]
  rw [gStore] at g
  have h := pushBit_executes (50 : Fin 52) true s6
  have hStore : Function.update s6 50 (true::s6 50)=
      searchStore matrix p p (List.replicate (dimension-pivot) true) [true] saved := by
    funext r;fin_cases r <;> simp [s6,searchStore,searchSaved,ready,bank,MatrixAxpy.file,RowAxpy.file]
  rw [hStore] at h
  have aTime : (s0 42).length=pivot+1 := by simp [s0,searchStore,searchSaved,ready,bank,hp]
  have bTime : (s1 42).length=pivot+1 := by simp [s1,searchStore,searchSaved,ready,bank,hp]
  have cTime : (s2 43).length=dimension := by simp [s2,searchStore,searchSaved,ready,bank,hd]
  have eTime : (s3 42).length=pivot+1 := by simp [s3,searchStore,searchSaved,ready,bank,hp]
  have gTime : (s5 3).length=pivot := by simp [s5]
  rw [aTime] at a
  rw [bTime] at b
  rw [cTime] at c
  rw [eTime] at e
  rw [gTime] at g
  simp +instances only [ListPrograms.copyProgram] at a b c e
  simp +instances only [Lookup.dropProgram] at g
  convert a.sequence (b.sequence (c.sequence (e.sequence (f.sequence (g.sequence h))))) using 1
  all_goals try rfl
  all_goals omega
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine
set_option backward.isDefEq.respectTransparency false
def entryRoles : Fin 29 ↪ Fin 52 := ⟨![37,38,39,1,0,40,41,2,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],by decide⟩
def inspected (matrix first second row coefficient rowFlag coefficientFlag zero : List Bool)
    (saved : Fin 10 → List Bool) : Fin 52 → List Bool :=
  bank (MatrixAxpy.file coefficient matrix first second row zero [] rowFlag coefficientFlag) saved
abbrev inspect : Routine 50 := relocate GaussianEntry.inspect entryRoles
abbrev cleanEntry : Routine 50 := sequence (clear 1) (sequence (clear 2) (sequence (clear 40) (clear 41)))
abbrev readCoefficient : Routine 50 := sequence inspect cleanEntry
theorem inspect_executes (rows : List (List Rat)) (row : Fin rows.length) (column : Nat) (value : Rat)
    (selected : rows[row.val][column]?=some value) (saved : Fin 10 → List Bool) :
    ∃ time ≤ 4000*((Encoding.rationalMatrix.encode rows).length+row.val+column+3),
      Executes inspect
        (ready (Encoding.rationalMatrix.encode rows) [] (List.replicate (row.val+1) true)
          (List.replicate (column+1) true) saved) time
        (inspected (Encoding.rationalMatrix.encode rows) (List.replicate (row.val+1) true)
          (List.replicate (column+1) true) (Encoding.rationalRow.encode rows[row.val])
          (Encoding.rational.encode value) [true] [true] [decide (value=0)] saved) := by
  obtain ⟨time,bounded,ran⟩ := GaussianEntry.inspect_executes rows row column value selected
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame GaussianEntry.inspect entryRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [ready,bank,entryRoles,MatrixAxpy.file,RowAxpy.file,GaussianEntry.file]
  · intro r;fin_cases r <;> simp [inspected,bank,entryRoles,MatrixAxpy.file,RowAxpy.file,GaussianEntry.file]
  · intro r outside
    have factor := outside 4
    have target := outside 3
    have zero := outside 7
    have rowFlag := outside 5
    have coefficientFlag := outside 6
    fin_cases r <;> simp_all [inspected,ready,bank,entryRoles,MatrixAxpy.file,RowAxpy.file]
theorem cleanEntry_executes (matrix first second row coefficient : List Bool) (zero : Bool)
    (saved : Fin 10 → List Bool) :
    Executes cleanEntry (inspected matrix first second row coefficient [true] [true] [zero] saved)
      (row.length+10) (ready matrix coefficient first second saved) := by
  let initial := inspected matrix first second row coefficient [true] [true] [zero] saved
  let a := inspected matrix first second [] coefficient [true] [true] [zero] saved
  let b := inspected matrix first second [] coefficient [true] [true] [] saved
  let c := inspected matrix first second [] coefficient [] [true] [] saved
  have firstRun := clear_executes (1 : Fin 52) initial
  have firstStore : Function.update initial 1 []=a := by
    funext r;fin_cases r <;> simp [initial,a,inspected,bank,MatrixAxpy.file,RowAxpy.file]
  rw [firstStore] at firstRun
  have secondRun := clear_executes (2 : Fin 52) a
  have secondStore : Function.update a 2 []=b := by
    funext r;fin_cases r <;> simp [a,b,inspected,bank,MatrixAxpy.file,RowAxpy.file]
  rw [secondStore] at secondRun
  have thirdRun := clear_executes (40 : Fin 52) b
  have thirdStore : Function.update b 40 []=c := by
    funext r;fin_cases r <;> simp [b,c,inspected,bank,MatrixAxpy.file,RowAxpy.file]
  rw [thirdStore] at thirdRun
  have fourthRun := clear_executes (41 : Fin 52) c
  have fourthStore : Function.update c 41 []=ready matrix coefficient first second saved := by
    funext r;fin_cases r <;> simp [c,inspected,ready,bank,MatrixAxpy.file,RowAxpy.file]
  rw [fourthStore] at fourthRun
  change Executes _ initial (row.length+1) a at firstRun
  change Executes _ a 2 b at secondRun
  change Executes _ b 2 c at thirdRun
  change Executes _ c 2 _ at fourthRun
  convert firstRun.sequence (secondRun.sequence (thirdRun.sequence fourthRun)) using 1
theorem readCoefficient_executes (rows : List (List Rat)) (row : Fin rows.length) (column : Nat) (value : Rat)
    (selected : rows[row.val][column]?=some value) (saved : Fin 10 → List Bool) :
    ∃ time ≤ 5000*((Encoding.rationalMatrix.encode rows).length+row.val+column+3),
      Executes readCoefficient
        (ready (Encoding.rationalMatrix.encode rows) [] (List.replicate (row.val+1) true)
          (List.replicate (column+1) true) saved) time
        (ready (Encoding.rationalMatrix.encode rows) (Encoding.rational.encode value)
          (List.replicate (row.val+1) true) (List.replicate (column+1) true) saved) := by
  obtain ⟨time,bounded,ran⟩ := inspect_executes rows row column value selected saved
  have cleaned := cleanEntry_executes (Encoding.rationalMatrix.encode rows) (List.replicate (row.val+1) true)
    (List.replicate (column+1) true) (Encoding.rationalRow.encode rows[row.val]) (Encoding.rational.encode value)
    (decide (value=0)) saved
  have rowBound := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[row.val] (List.getElem_mem row.isLt)
  change _ ≤ (Encoding.rationalMatrix.encode rows).length at rowBound
  exact ⟨_,by omega,ran.sequence cleaned⟩
end Counting.StackMachine.GaussianBank
end
section
namespace Counting.StackMachine.GaussianBank
open Routine
set_option backward.isDefEq.respectTransparency false
def scalarRoles : Fin 20 ↪ Fin 52 := ⟨fun r => r.castLE (by decide),by
  intro a b equal
  exact Fin.ext (congrArg (fun r : Fin 52 => r.val) equal)⟩
def scalarStage (matrix input output first second : List Bool) (saved : Fin 10 → List Bool) : Fin 52 → List Bool :=
  bank (MatrixAxpy.file input matrix first second output [] [] [] []) saved
abbrev scalarCall (routine : Routine 14) : Routine 50 :=
  relocate (PositiveNaturalsCall.invoke routine) scalarRoles
abbrev scalarApply (routine : Routine 14) : Routine 50 :=
  sequence (scalarCall routine) (sequence (clear 0) (move 49 1 0 2))
theorem scalarApply_executes (routine : Routine 14) (function : List Bool → List Bool)
    (bound : Nat → Nat) (computes : ComputesIn routine.program function bound)
    (matrix input first second : List Bool) (saved : Fin 10 → List Bool) :
    ∃ time ≤ 50*(bound input.length+input.length+3),
      Executes (scalarApply routine) (ready matrix input first second saved) time
        (ready matrix (function input) first second saved) := by
  obtain ⟨time,bounded,ran⟩ := PositiveNaturalsCall.invoke_executes routine function bound computes input
  have called : Executes (scalarCall routine) (ready matrix input first second saved) time
      (scalarStage matrix input (function input) first second saved) := by
    apply relocate_executes_frame (PositiveNaturalsCall.invoke routine) scalarRoles _ _ _ _ time _ _ _ ran
    · funext r;fin_cases r <;> simp [ready,bank,scalarRoles,MatrixAxpy.file,RowAxpy.file,PositiveNaturalsCall.file]
    · intro r;fin_cases r <;> simp [scalarStage,bank,scalarRoles,MatrixAxpy.file,RowAxpy.file,PositiveNaturalsCall.file]
    · intro r outside
      have result := outside 1
      fin_cases r <;> simp_all [scalarStage,ready,bank,scalarRoles,MatrixAxpy.file,RowAxpy.file]
  have erased := clear_executes (0 : Fin 52) (scalarStage matrix input (function input) first second saved)
  have erasedStore : Function.update (scalarStage matrix input (function input) first second saved) 0 []=
      scalarStage matrix [] (function input) first second saved := by
    funext r;fin_cases r <;> simp [scalarStage,bank,MatrixAxpy.file,RowAxpy.file]
  rw [erasedStore] at erased
  change Executes _ _ (input.length+1) _ at erased
  have moved := move_executes 49 (1 : Fin 52) 0 2 (by decide) (by decide) (by decide)
    (scalarStage matrix [] (function input) first second saved) rfl
  have movedStore : Function.update (Function.update (scalarStage matrix [] (function input) first second saved) 0
      (function input++[])) 1 []=ready matrix (function input) first second saved := by
    funext r;fin_cases r <;> simp [scalarStage,ready,bank,MatrixAxpy.file,RowAxpy.file]
  change Executes _ _ (6*(function input).length+4)
    (Function.update (Function.update (scalarStage matrix [] (function input) first second saved) 0 (function input++[])) 1 []) at moved
  rw [movedStore] at moved
  have outputBound := computed_length_le routine function bound computes input
  exact ⟨_,by omega,called.sequence (erased.sequence moved)⟩
abbrev inverse : Routine 50 := scalarApply RationalArithmetic.inverseRoutine
abbrev negate : Routine 50 := scalarApply RationalArithmetic.negationRoutine
theorem inverse_executes (value : Rat) (matrix first second : List Bool) (saved : Fin 10 → List Bool) :
    ∃ time ≤ 100000000*((Encoding.rational.encode value).length+1)^3,
      Executes inverse (ready matrix (Encoding.rational.encode value) first second saved) time
        (ready matrix (Encoding.rational.encode value⁻¹) first second saved) := by
  obtain ⟨time,bounded,ran⟩ := scalarApply_executes RationalArithmetic.inverseRoutine _ _
    RationalArithmetic.inverse_computes matrix (Encoding.rational.encode value) first second saved
  rw [RationalArithmetic.inverseFunction_rational] at ran
  have linear := Nat.le_self_pow (by decide : 3≠0) ((Encoding.rational.encode value).length+1)
  have positive := Nat.one_le_pow' 3 (Encoding.rational.encode value).length
  refine ⟨time,?_,ran⟩
  simp only [Complexity.polynomial] at bounded
  omega
theorem negate_executes (value : Rat) (matrix first second : List Bool) (saved : Fin 10 → List Bool) :
    ∃ time ≤ 100000000*((Encoding.rational.encode value).length+1)^3,
      Executes negate (ready matrix (Encoding.rational.encode value) first second saved) time
        (ready matrix (Encoding.rational.encode (-value)) first second saved) := by
  obtain ⟨time,bounded,ran⟩ := scalarApply_executes RationalArithmetic.negationRoutine _ _
    RationalArithmetic.negation_computes matrix (Encoding.rational.encode value) first second saved
  rw [RationalArithmetic.negationFunction_rational] at ran
  have linear := Nat.le_self_pow (by decide : 3≠0) ((Encoding.rational.encode value).length+1)
  have positive := Nat.one_le_pow' 3 (Encoding.rational.encode value).length
  refine ⟨time,?_,ran⟩
  simp only [Complexity.polynomial] at bounded
  omega
end Counting.StackMachine.GaussianBank
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine
open StackMachine.RowAxpy
def rowAxpyProgram : Program := StackMachine.Compiler.compile complete.program
theorem rowAxpy_pairs_clean (factor : Rat) (pairs : List (Rat×Rat)) :
    ∃ time output,
      time ≤ (20*(completeCost+40)^2)*
        ((inputCodec.encode (factor,(pairs.map Prod.fst,pairs.map Prod.snd))).length+1)^32 ∧
      HaltsAt rowAxpyProgram (inputCodec.encode (factor,(pairs.map Prod.fst,pairs.map Prod.snd))) time output ∧
      output.tape.denotes = Turing.Tape.mk₁
        ((Encoding.rationalRow.encode (pairs.map (fun pair => pair.1+factor*pair.2))).map bitSymbol) := by
  obtain ⟨steps,last,bounded,halted,stored⟩ := complete_halts factor pairs
  obtain ⟨time,output,timeBound,executed,tape⟩ := StackMachine.Compiler.compile_halts halted
  refine ⟨time,output,timeBound.trans ?_,executed,?_⟩
  · let size := (inputCodec.encode (factor,(pairs.map Prod.fst,pairs.map Prod.snd))).length
    change 20*(size+35+steps+4)^2 ≤ (20*(completeCost+40)^2)*(size+1)^32
    have linear : size+1 ≤ (size+1)^16 := Nat.le_self_pow (by decide) _
    have positive := Nat.one_le_pow' 16 size
    have base : size+35+steps+4 ≤ (completeCost+40)*(size+1)^16 := by
      change steps ≤ completeCost*(size+1)^16 at bounded
      rw [Nat.add_mul]
      omega
    calc
      _ ≤ 20*((completeCost+40)*(size+1)^16)^2 :=
        Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left base 2)
      _ = _ := by rw [Nat.mul_pow,← Nat.pow_mul,← Nat.mul_assoc]
  · rw [stored] at tape
    exact tape
theorem rowAxpy_clean (factor : Rat) (target source : List Rat) (sameLength : target.length=source.length) :
    ∃ time output,
      time ≤ (20*(completeCost+40)^2)*((inputCodec.encode (factor,(target,source))).length+1)^32 ∧
      HaltsAt rowAxpyProgram (inputCodec.encode (factor,(target,source))) time output ∧
      output.tape.denotes = Turing.Tape.mk₁
        ((Encoding.rationalRow.encode (List.zipWith (fun a b=>a+factor*b) target source)).map bitSymbol) := by
  have mapped : (target.zip source).map (fun pair => pair.1+factor*pair.2) =
      List.zipWith (fun a b=>a+factor*b) target source := by
    rw [List.map_zip_eq_zipWith]
    rfl
  simpa only [List.map_fst_zip sameLength.le,List.map_snd_zip sameLength.ge,mapped] using
    rowAxpy_pairs_clean factor (target.zip source)
end Counting.Machine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StoredGaussian
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem
def augmentedPairs {q : Nat} (system : RationalSystem q) (target source : Fin q) : List (Rat×Rat) :=
  List.ofFn (fun i => (system.coeff target i,system.coeff source i))++[(system.rhs target,system.rhs source)]
@[simp] theorem augmentedPairs_first {q : Nat} (system : RationalSystem q) (target source : Fin q) :
    (augmentedPairs system target source).map Prod.fst = augmentedRow system target := by
  simp [augmentedPairs,augmentedRow,List.map_ofFn,Function.comp_def]
@[simp] theorem augmentedPairs_second {q : Nat} (system : RationalSystem q) (target source : Fin q) :
    (augmentedPairs system target source).map Prod.snd = augmentedRow system source := by
  simp [augmentedPairs,augmentedRow,List.map_ofFn,Function.comp_def]
theorem add_augmentedRow {q : Nat} (system : RationalSystem q) (target source : Fin q) (factor : Rat) :
    augmentedRow (materialize (system.applyRowOp (.add target source factor))) target =
      (augmentedPairs system target source).map (fun pair => pair.1+factor*pair.2) := by
  simp [augmentedRow,augmentedPairs,applyRowOp,RowOp.transform,List.map_ofFn,Function.comp_def]
theorem add_other_augmentedRow {q : Nat} (system : RationalSystem q) (target source other : Fin q)
    (different : other≠target) (factor : Rat) :
    augmentedRow (materialize (system.applyRowOp (.add target source factor))) other = augmentedRow system other := by
  simp [augmentedRow,applyRowOp,RowOp.transform,different]
theorem add_augmentedRow_clean {q : Nat} (system : RationalSystem q) (target source : Fin q) (factor : Rat) :
    ∃ time output,
      time ≤ (20*(StackMachine.RowAxpy.completeCost+40)^2)*
        ((StackMachine.RowAxpy.inputCodec.encode (factor,(augmentedRow system target,augmentedRow system source))).length+1)^32 ∧
      Machine.HaltsAt Machine.rowAxpyProgram
        (StackMachine.RowAxpy.inputCodec.encode (factor,(augmentedRow system target,augmentedRow system source))) time output ∧
      output.tape.denotes = Turing.Tape.mk₁
        ((Encoding.rationalRow.encode (augmentedRow (materialize (system.applyRowOp (.add target source factor))) target)).map Machine.bitSymbol) := by
  simpa only [augmentedPairs_first,augmentedPairs_second,← add_augmentedRow] using
    Machine.rowAxpy_pairs_clean factor (augmentedPairs system target source)
end Counting.StoredGaussian
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StoredGaussian
open DirectedCounting.VerifiedGaussianAnchorSolver RationalSystem
theorem scale_augmentedMatrix {q : Nat} (system : RationalSystem q) (row : Fin q) (factor : Rat) :
    augmentedMatrix (materialize (system.applyRowOp (.scale row factor)))=
      (augmentedMatrix system).set row.val ((augmentedRow system row).map (factor*·)) := by
  apply List.ext_getElem (by simp)
  intro index _leftBound _rightBound
  by_cases selected : index=row.val
  · simp [augmentedMatrix,augmentedRow,applyRowOp,RowOp.transform,Fin.ext_iff,selected,
      List.map_ofFn,Function.comp_def]
  · simp [augmentedMatrix,augmentedRow,applyRowOp,RowOp.transform,Fin.ext_iff,selected,Ne.symm selected]
theorem add_augmentedMatrix {q : Nat} (system : RationalSystem q) (target source : Fin q) (factor : Rat) :
    augmentedMatrix (materialize (system.applyRowOp (.add target source factor)))=
      (augmentedMatrix system).set target.val
        (List.zipWith (fun a b => a+factor*b) (augmentedRow system target) (augmentedRow system source)) := by
  have result : List.zipWith (fun a b => a+factor*b) (augmentedRow system target) (augmentedRow system source)=
      augmentedRow (materialize (system.applyRowOp (.add target source factor))) target := by
    rw [add_augmentedRow,←augmentedPairs_first system target source,←augmentedPairs_second system target source,
      List.zipWith_map,List.zipWith_self]
  rw [result]
  apply List.ext_getElem (by simp)
  intro index _leftBound _rightBound
  by_cases selected : index=target.val
  · simp [augmentedMatrix,selected]
  · simp [augmentedMatrix,augmentedRow,applyRowOp,RowOp.transform,Fin.ext_iff,selected,Ne.symm selected]
end Counting.StoredGaussian
end


