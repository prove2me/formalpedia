-- Prove2me | Definitions.hex_d4.hex_78.Def_ADDN_A01_005
-- name    : ADDN_A01_005
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:23:49.36971+00:00
-- url     : https://prove2.me/theorems/d478fa09-f3ea-5093-bd22-79ec5f55cc25
-- title:
--   ADDN library part A01_005
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAnchorCoefficient`, `Counting.StackAnchorRowSelect`, `Counting.StackAnchorCoefficientSize`, `Counting.StackAnchorRowStep`, `Counting.StackMatrixSwap`, `Counting.StackMatrixSwapBounds`, `Counting.StackMatrixSwapInput`, `Counting.MachineMatrixSwap`, `Counting.StackRationalMachineOutput`, `Counting.CountingSize`, `Counting.CountingSizeSparse`, `Counting.LabelBounds`, `Counting.LabelBoundsArithmetic`, `Counting.LabelBoundsAnchor`, `Counting.GaussianMinorBounds`, `Counting.GaussianInputBounds`, `Counting.ExecutableRefinementAudit`, `Counting.StackAnchorLeaderCoefficient`, `Counting.StackAnchorLeaderStep`, `Counting.StackRationalBasic`, `Counting.GaussianOutputBounds`, `Counting.GaussianIntermediateAlgebra`, `Counting.GaussianIntermediateBasis`, `Counting.StackAuditPropagationPrepareDown` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.AnchorCoefficient
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev cleanup : Routine 32 := sequence (clear 24) (sequence (clear 25) (clear 28))
abbrev arithmetic : Routine 32 := sequence prepareQuery (sequence retainDegree (sequence subtract cleanup))
abbrev routine : Routine 32 := sequence readNode (sequence findCount arithmetic)
theorem cleanup_executes (input query result level parent leader successor : List Bool) :
    Executes cleanup (file input query result level parent leader [] [] successor [])
      (parent.length+leader.length+successor.length+5)
      (file input query result level [] [] [] [] [] []) := by
  have a := clear_executes (24:Fin 34) (file input query result level parent leader [] [] successor [])
  have ea : Function.update (file input query result level parent leader [] [] successor []) 24 []=
      file input query result level [] leader [] [] successor [] := by funext r;fin_cases r <;> simp [file]
  rw [ea] at a
  have b := clear_executes (25:Fin 34) (file input query result level [] leader [] [] successor [])
  have eb : Function.update (file input query result level [] leader [] [] successor []) 25 []=
      file input query result level [] [] [] [] successor [] := by funext r;fin_cases r <;> simp [file]
  rw [eb] at b
  have c := clear_executes (28:Fin 34) (file input query result level [] [] [] [] successor [])
  have ec : Function.update (file input query result level [] [] [] [] successor []) 28 []=
      file input query result level [] [] [] [] [] [] := by funext r;fin_cases r <;> simp [file]
  rw [ec] at c
  have combined := a.sequence (b.sequence c)
  convert combined using 1
  simp [file]
  omega
def arithmeticCost (node : Executable.Node) (query : Nat) : Nat :=
  9*query.size+10+1+(6*((DagValidation.parentCode node).size+(query+1).size)+node.degree.size+14+1+
    (10000*((Executable.countFrom node query).size+(chargedDegree node query).size+1)+1+
      ((DagValidation.parentCode node).size+(query+1).size+6)))
theorem arithmetic_executes (node : Executable.Node) (query : Nat) (input result : List Bool) :
    ∃ time  ≤  arithmeticCost node query,
      Executes arithmetic
        (file input query.bits result node.level.bits (DagValidation.parentCode node).bits [node.leader]
          node.degree.bits (Executable.countFrom node query).bits [] []) time
        (file input query.bits (Encoding.rational.encode (coefficient node query)++result)
          node.level.bits [] [] [] [] [] []) := by
  let start := file input query.bits result node.level.bits (DagValidation.parentCode node).bits [node.leader]
    node.degree.bits (Executable.countFrom node query).bits [] []
  obtain ⟨queryTime,queryBound,queryRun⟩ := prepareQuery_executes start query rfl rfl rfl rfl
  let prepared := file input query.bits result node.level.bits (DagValidation.parentCode node).bits [node.leader]
    node.degree.bits (Executable.countFrom node query).bits (query+1).bits []
  have queryStore : Function.update start 28 (query+1).bits=prepared := by
    funext r;fin_cases r <;> simp [start,prepared,file]
  rw [queryStore] at queryRun
  obtain ⟨retainTime,retainBound,retained⟩ := retainDegree_executes prepared rfl rfl rfl rfl
  let selected := file input query.bits result node.level.bits (DagValidation.parentCode node).bits [node.leader]
    (chargedDegree node query).bits (Executable.countFrom node query).bits (query+1).bits []
  have selectedStore : Function.update prepared 26 (if prepared 24=prepared 28 then prepared 26 else [])=selected := by
    change Function.update prepared 26
      (if (DagValidation.parentCode node).bits=(query+1).bits then node.degree.bits else [])=selected
    rw [degree_choice]
    funext r;fin_cases r <;> simp [prepared,selected,file]
  rw [selectedStore] at retained
  obtain ⟨subtractTime,subtractBound,subtracted⟩ := subtract_executes (Executable.countFrom node query)
    (chargedDegree node query) input query.bits result node.level.bits (DagValidation.parentCode node).bits
    [node.leader] (query+1).bits []
  have cleared := cleanup_executes input query.bits (Encoding.rational.encode (coefficient node query)++result)
    node.level.bits (DagValidation.parentCode node).bits [node.leader] (query+1).bits
  have composed := queryRun.sequence (retained.sequence (subtracted.sequence cleared))
  refine ⟨_,?_,composed⟩
  change retainTime ≤ 6*((DagValidation.parentCode node).bits.length+(query+1).bits.length)+node.degree.bits.length+14 at retainBound
  simp only [Encoding.bits_length,List.length_singleton] at retainBound ⊢
  dsimp only [arithmeticCost]
  omega
theorem arithmeticCost_bound (node : Executable.Node) (query : Nat) :
    arithmeticCost node query ≤ 50000*((Encoding.node.encode node).length+query.size+1) := by
  have degree := Encoding.degreeBits_le_node node
  have count := Encoding.redBits_le_node node query
  have parent : (DagValidation.parentCode node).size ≤ Encoding.nodeBits node := by
    unfold Encoding.nodeBits DagValidation.parentCode
    omega
  have selected : (chargedDegree node query).size ≤ node.degree.size := by
    unfold chargedDegree;split <;> simp
  have successor : (query+1).size ≤ query.size+1 :=
    (Nat.size_le_size (Nat.succ_le_of_lt (Nat.lt_size_self query))).trans_eq Nat.size_pow
  rw [Encoding.node_length]
  unfold arithmeticCost
  omega
theorem coefficient_executes (node : Executable.Node) (query : Nat) (suffix result : List Bool) :
    ∃ time  ≤ 100000*((Encoding.node.encode node++suffix).length+query.size+1)^3,
      Executes routine (file (Encoding.node.encode node++suffix) query.bits result [] [] [] [] [] [] []) time
        (file suffix query.bits (Encoding.rational.encode (coefficient node query)++result)
          node.level.bits [] [] [] [] [] []) := by
  obtain ⟨readTime,readBound,readRun⟩ := readNode_executes node query suffix result
  obtain ⟨findTime,findBound,findRun⟩ := findCount_executes node query suffix result
  obtain ⟨arithmeticTime,arithmeticBound,arithmeticRun⟩ := arithmetic_executes node query suffix result
  have composed := readRun.sequence (findRun.sequence arithmeticRun)
  refine ⟨readTime+1+(findTime+1+arithmeticTime),?_,composed⟩
  have code := arithmeticCost_bound node query
  have incoming : ((Encoding.list AnchorFind.edgeCodec).encode node.incoming++suffix).length ≤ 
      (Encoding.node.encode node++suffix).length := by
    change ((Encoding.list AnchorFind.edgeCodec).encode node.incoming++suffix).length ≤ 
      ((Encoding.natural.encode node.level++(Encoding.natural.encode (DagValidation.parentCode node)++
        ([node.leader]++(Encoding.natural.encode node.degree++
          (Encoding.list AnchorFind.edgeCodec).encode node.incoming))))++suffix).length
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  let size := (Encoding.node.encode node++suffix).length+query.size+1
  have findRaised : findTime ≤ 5000*size^3 := findBound.trans (by dsimp only [size];gcongr)
  have linear : size ≤ size^3 := Nat.le_self_pow (by decide) _
  have positive : 1 ≤ size^3 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
  change _ ≤ 100000*size^3
  dsimp only [size] at findRaised linear positive ⊢
  simp only [List.length_append] at *
  omega
end Counting.StackMachine.AnchorCoefficient
end
section
namespace Counting.StackMachine.AnchorRow
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def file (input query anchor result level reversed width counter flag : List Bool) : Store 38 :=
  ![input,[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],[],query,result,level,
    [],[],[],[],[],[],[],[],flag,[],anchor,reversed,width,counter,[],[]]
def coefficientRoles : Fin 34 ↪ Fin 40 :=
  ⟨fun r=>⟨r.val,by have:=r.isLt;omega⟩,by intro a b h;exact Fin.ext (congrArg (fun r:Fin 40=>r.val) h)⟩
def equalityRoles : Fin 6 ↪ Fin 40 := ⟨![23,34,32,1,2,3],by decide⟩
abbrev calculate : Routine 38 := relocate AnchorCoefficient.routine coefficientRoles
abbrev emit : Routine 38 := sequence (frameRoutine 37 22 38 39)
  (sequence (ofProgram (ListPrograms.reverseProgram 38 38 35)) (pushBit 36 true))
abbrev select : Routine 38 := sequence (Compare.preservingEquality 34 equalityRoles)
  (branchRoutine 32 emit (clear 22))
abbrev item : Routine 38 := sequence calculate (sequence select (clear 23))
theorem emit_executes (store : Store 38) (frameEmpty : store 38=[]) (scratchEmpty : store 39=[]) :
    Executes emit store (9*(store 22).length+10)
      (Function.update (Function.update (Function.update store 22 []) 35
        ((Encoding.frame (store 22)).reverse++store 35)) 36 (true::store 36)) := by
  have a := frame_executes_updates 37 (22:Fin 40) 38 39 (by decide) (by decide) (by decide) store scratchEmpty
  let framed := Function.update (Function.update store 22 []) 38 (Encoding.frame (store 22))
  have as' : Function.update (Function.update store 22 []) 38 (Encoding.frame (store 22)++store 38)=framed := by
    simp [framed,frameEmpty]
  rw [as'] at a
  have b := reverse_executes 38 (38:Fin 40) 35 (by decide) framed
  let reversed := Function.update (Function.update store 22 []) 35 ((Encoding.frame (store 22)).reverse++store 35)
  have bs : Function.update (Function.update framed 38 []) 35 ((framed 38).reverse++framed 35)=reversed := by
    funext r
    by_cases a : r=22
    · subst r;simp [framed,reversed]
    · by_cases b : r=35
      · subst r;simp [framed,reversed]
      · by_cases c : r=38
        · subst r;simp [framed,reversed,frameEmpty]
        · simp [framed,reversed,a,b,c]
  rw [bs] at b
  have c := pushBit_executes (36:Fin 40) true reversed
  change Executes _ _ 1 (Function.update reversed 36 (true::store 36)) at c
  have combined := a.sequence (b.sequence c)
  convert combined using 1
  simp only [framed,Function.update_self,Encoding.frame_length]
  omega
theorem select_executes (store : Store 38) (one : store 1=[]) (two : store 2=[])
    (three : store 3=[]) (flag : store 32=[]) (frameEmpty : store 38=[]) (scratchEmpty : store 39=[]) :
    ∃ time ≤ 6*((store 23).length+(store 34).length)+9*(store 22).length+30,
      Executes select store time
        (if store 23=store 34 then
          Function.update (Function.update (Function.update store 22 []) 35
            ((Encoding.frame (store 22)).reverse++store 35)) 36 (true::store 36)
        else Function.update store 22 []) := by
  have compared := Compare.preservingEquality_executes 34 equalityRoles store one two three
  have bounded := Compare.preservingCost_le (store 23) (store 34)
  change Executes _ _ (Compare.preservingCost (store 23) (store 34))
    (Function.update store 32 (decide (store 23=store 34)::store 32)) at compared
  rw [flag] at compared
  have reset (bit : Bool) : Function.update (Function.update store 32 [bit]) 32 []=store := by
    simp only [Function.update_idem,←flag,Function.update_eq_self]
  by_cases equal : store 23=store 34
  · have truth : decide (store 23=store 34)=true := by simp [equal]
    rw [truth] at compared
    have emitted := emit_executes store frameEmpty scratchEmpty
    have branch := branch_executes_true (32:Fin 40) emit (clear 22)
      (Function.update store 32 [true]) _ [] _ (by simp) (by rw [reset];exact emitted)
    have composed := compared.sequence branch
    refine ⟨Compare.preservingCost (store 23) (store 34)+1+(1+(9*(store 22).length+10)),by omega,?_⟩
    simpa only [select,if_pos equal] using composed
  · have falsity : decide (store 23=store 34)=false := by simp [equal]
    rw [falsity] at compared
    have cleared := clear_executes (22:Fin 40) store
    have branch := branch_executes_false (32:Fin 40) emit (clear 22)
      (Function.update store 32 [false]) _ [] _ (by simp) (by rw [reset];exact cleared)
    have composed := compared.sequence branch
    refine ⟨Compare.preservingCost (store 23) (store 34)+1+(1+((store 22).length+1)),by omega,?_⟩
    simpa only [select,if_neg equal] using composed
end Counting.StackMachine.AnchorRow
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AnchorCoefficient
open Routine EncodingPrograms
theorem difference_word_length (first second : Nat) :
    (Encoding.rational.encode ((first:Rat)-second)).length ≤ 1000*(first.size+second.size+1) := by
  let input := AnchorDifference.arguments first.bits second.bits
  have outputBound := computed_length_le Signed.signedAdditionRoutine _ _ Signed.signedAddition_computes input
  have inputLength : input.length=2*first.size+2*second.size+4 := by
    simp [input,AnchorDifference.arguments,Encoding.frame_length,Encoding.bits_length]
    omega
  have resultWord : Signed.signedAdditionFunction input++Encoding.natural.encode 1=
      Encoding.rational.encode ((first:Rat)-second) := by
    rw [AnchorDifference.signed_arguments,←AnchorDifference.rational_int_encode]
    simp
  simp only [Complexity.polynomial,pow_one] at outputBound
  rw [←resultWord,List.length_append]
  have one : (Encoding.natural.encode 1).length=3 := rfl
  rw [one]
  omega
theorem coefficient_word_length (node : Executable.Node) (query : Nat) :
    (Encoding.rational.encode (coefficient node query)).length ≤
      2000*((Encoding.node.encode node).length+1) := by
  have bounded := difference_word_length (Executable.countFrom node query) (chargedDegree node query)
  have red := Encoding.redBits_le_node node query
  have degree := Encoding.degreeBits_le_node node
  have selected : (chargedDegree node query).size ≤ node.degree.size := by
    unfold chargedDegree;split <;> simp
  change (Encoding.rational.encode (coefficient node query)).length ≤ _ at bounded
  rw [Encoding.node_length]
  omega
end Counting.StackMachine.AnchorCoefficient
end
section
namespace Counting.StackMachine.AnchorRow
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev word (node : Executable.Node) (query : Nat) :=
  Encoding.rational.encode (AnchorCoefficient.coefficient node query)
theorem calculate_executes (node : Executable.Node) (query : Nat)
    (suffix anchor reversed width counter : List Bool) :
    ∃ time ≤ 100000*((Encoding.node.encode node++suffix).length+query.size+1)^3,
      Executes calculate
        (file (Encoding.node.encode node++suffix) query.bits anchor [] [] reversed width counter []) time
        (file suffix query.bits anchor (word node query) node.level.bits reversed width counter []) := by
  obtain ⟨time,bounded,ran⟩ := AnchorCoefficient.coefficient_executes node query suffix []
  simp only [List.append_nil] at ran
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame AnchorCoefficient.routine coefficientRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [file,AnchorCoefficient.file,coefficientRoles]
  · intro r;fin_cases r <;> simp [file,AnchorCoefficient.file,coefficientRoles]
  · intro r outside
    have n0 : r≠0 := by intro h;subst r;exact outside 0 rfl
    have n22 : r≠22 := by intro h;subst r;exact outside 22 rfl
    have n23 : r≠23 := by intro h;subst r;exact outside 23 rfl
    fin_cases r <;> simp_all [file]
def nextReversed (node : Executable.Node) (query anchor : Nat) (reversed : List Bool) : List Bool :=
  if node.level=anchor then (Encoding.frame (word node query)).reverse++reversed else reversed
def nextWidth (node : Executable.Node) (anchor : Nat) (width : List Bool) : List Bool :=
  if node.level=anchor then true::width else width
theorem select_file (node : Executable.Node) (query anchor : Nat)
    (input reversed width counter : List Bool) :
    ∃ time ≤ 6*(node.level.size+anchor.size)+9*(word node query).length+30,
      Executes select (file input query.bits anchor.bits (word node query) node.level.bits reversed width counter [])
        time (file input query.bits anchor.bits [] node.level.bits
          (nextReversed node query anchor reversed) (nextWidth node anchor width) counter []) := by
  let store := file input query.bits anchor.bits (word node query) node.level.bits reversed width counter []
  obtain ⟨time,bounded,ran⟩ := select_executes store rfl rfl rfl rfl rfl rfl
  change time ≤ 6*(node.level.bits.length+anchor.bits.length)+9*(word node query).length+30 at bounded
  simp only [Encoding.bits_length] at bounded
  refine ⟨time,bounded,?_⟩
  have result : (if store 23=store 34 then
      Function.update (Function.update (Function.update store 22 []) 35
        ((Encoding.frame (store 22)).reverse++store 35)) 36 (true::store 36)
      else Function.update store 22 [])=
      file input query.bits anchor.bits [] node.level.bits
        (nextReversed node query anchor reversed) (nextWidth node anchor width) counter [] := by
    change (if node.level.bits=anchor.bits then _ else _)=_
    simp only [Encoding.bits_injective.eq_iff]
    by_cases eq : node.level=anchor <;>
      simp only [eq,if_pos,if_neg,not_false_eq_true] <;>
      funext r <;> fin_cases r <;> simp [store,file,nextReversed,nextWidth,eq]
  rw [result] at ran
  exact ran
theorem item_executes (node : Executable.Node) (query anchor : Nat)
    (suffix reversed width counter : List Bool) :
    ∃ time ≤ 200000*((Encoding.node.encode node++suffix).length+query.size+anchor.size+1)^3,
      Executes item (file (Encoding.node.encode node++suffix) query.bits anchor.bits [] [] reversed width counter [])
        time (file suffix query.bits anchor.bits [] []
          (nextReversed node query anchor reversed) (nextWidth node anchor width) counter []) := by
  obtain ⟨firstTime,firstBound,firstRun⟩ := calculate_executes node query suffix anchor.bits reversed width counter
  obtain ⟨secondTime,secondBound,secondRun⟩ := select_file node query anchor suffix reversed width counter
  have cleanup := clear_executes (23:Fin 40)
    (file suffix query.bits anchor.bits [] node.level.bits
      (nextReversed node query anchor reversed) (nextWidth node anchor width) counter [])
  have cleanupStore : Function.update
      (file suffix query.bits anchor.bits [] node.level.bits
        (nextReversed node query anchor reversed) (nextWidth node anchor width) counter []) 23 []=
      file suffix query.bits anchor.bits [] []
        (nextReversed node query anchor reversed) (nextWidth node anchor width) counter [] := by
    funext r;fin_cases r <;> simp [file]
  rw [cleanupStore] at cleanup
  change Executes _ _ (node.level.bits.length+1) _ at cleanup
  simp only [Encoding.bits_length] at cleanup
  have composed := firstRun.sequence (secondRun.sequence cleanup)
  refine ⟨firstTime+1+(secondTime+1+(node.level.size+1)),?_,?_⟩
  · have label : node.level.size ≤ (Encoding.node.encode node).length := by
      rw [Encoding.node_length];unfold Encoding.nodeBits;omega
    have length := AnchorCoefficient.coefficient_word_length node query
    change (word node query).length ≤ 2000*((Encoding.node.encode node).length+1) at length
    let size := (Encoding.node.encode node++suffix).length+query.size+anchor.size+1
    have first : firstTime ≤ 100000*size^3 := firstBound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [size];omega) 3))
    have linear : size ≤ size^3 := Nat.le_self_pow (by decide) _
    have positive : 1 ≤ size^3 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
    change _ ≤ 200000*size^3
    dsimp only [size] at first linear positive ⊢
    simp only [List.length_append] at *
    omega
  · exact composed
end Counting.StackMachine.AnchorRow
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.MatrixSwap
open Routine FieldAccess
def file (matrix first second left right flag : List Bool) : Fin 10 → List Bool :=
  ![matrix,first,second,left,right,flag,[],[],[],[]]
def firstReadRoles : Fin 8 ↪ Fin 10 := ⟨![0,1,3,5,6,7,8,9],by decide⟩
def secondReadRoles : Fin 8 ↪ Fin 10 := ⟨![0,2,4,5,6,7,8,9],by decide⟩
def firstWriteRoles : Fin 6 ↪ Fin 10 := ⟨![0,1,4,6,7,8],by decide⟩
def secondWriteRoles : Fin 6 ↪ Fin 10 := ⟨![0,2,3,6,7,8],by decide⟩
abbrev firstRead : Routine 8 := preservingRead 2 firstReadRoles
abbrev secondRead : Routine 8 := preservingRead 2 secondReadRoles
abbrev firstWrite : Routine 8 := writePayload 4 firstWriteRoles
abbrev secondWrite : Routine 8 := writePayload 4 secondWriteRoles
abbrev swapRoutine : Routine 8 := sequence firstRead (sequence secondRead
  (sequence firstWrite (sequence secondWrite (clear 5))))
theorem firstRead_executes (rows : List (List Rat)) (index : Fin rows.length) (other : List Bool) :
    ∃ time ≤ 10*(Encoding.rationalMatrix.encode rows).length+8*(index.val+1)+14,
      Executes firstRead
        (file (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true) other [] [] []) time
        (file (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true) other
          (Encoding.rationalRow.encode rows[index.val]) [] [true]) := by
  obtain ⟨time,bounded,ran⟩ := preservingRead_framedList_executes Encoding.rationalRow 2 firstReadRoles
    (file (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true) other [] [] [])
    rows index.val rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r; fin_cases r <;> simp [file,firstReadRoles,index.isLt]
theorem secondRead_executes (rows : List (List Rat)) (index : Fin rows.length)
    (other left : List Bool) :
    ∃ time ≤ 10*(Encoding.rationalMatrix.encode rows).length+8*(index.val+1)+14,
      Executes secondRead
        (file (Encoding.rationalMatrix.encode rows) other (List.replicate (index.val+1) true) left [] [true]) time
        (file (Encoding.rationalMatrix.encode rows) other (List.replicate (index.val+1) true) left
          (Encoding.rationalRow.encode rows[index.val]) [true,true]) := by
  obtain ⟨time,bounded,ran⟩ := preservingRead_framedList_executes Encoding.rationalRow 2 secondReadRoles
    (file (Encoding.rationalMatrix.encode rows) other (List.replicate (index.val+1) true) left [] [true])
    rows index.val rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r; fin_cases r <;> simp [file,secondReadRoles,index.isLt]
theorem firstWrite_executes (rows : List (List Rat)) (index : Fin rows.length)
    (replacement : List Rat) (other left : List Bool) :
    ∃ time ≤ 5*(Encoding.rationalMatrix.encode rows).length+3*(index.val+1)+
        17*(Encoding.rationalRow.encode replacement).length+21,
      Executes firstWrite
        (file (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true) other left
          (Encoding.rationalRow.encode replacement) [true,true]) time
        (file (Encoding.rationalMatrix.encode (rows.set index.val replacement)) [] other left [] [true,true]) := by
  obtain ⟨time,bounded,ran⟩ := writePayload_framedList_executes Encoding.rationalRow 4 firstWriteRoles
    (file (Encoding.rationalMatrix.encode rows) (List.replicate (index.val+1) true) other left
      (Encoding.rationalRow.encode replacement) [true,true])
    rows index.val replacement index.isLt rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r; fin_cases r <;> simp [file,firstWriteRoles,Encoding.rationalMatrix]
theorem secondWrite_executes (rows : List (List Rat)) (index : Fin rows.length)
    (replacement : List Rat) :
    ∃ time ≤ 5*(Encoding.rationalMatrix.encode rows).length+3*(index.val+1)+
        17*(Encoding.rationalRow.encode replacement).length+21,
      Executes secondWrite
        (file (Encoding.rationalMatrix.encode rows) [] (List.replicate (index.val+1) true)
          (Encoding.rationalRow.encode replacement) [] [true,true]) time
        (file (Encoding.rationalMatrix.encode (rows.set index.val replacement)) [] [] [] [] [true,true]) := by
  obtain ⟨time,bounded,ran⟩ := writePayload_framedList_executes Encoding.rationalRow 4 secondWriteRoles
    (file (Encoding.rationalMatrix.encode rows) [] (List.replicate (index.val+1) true)
      (Encoding.rationalRow.encode replacement) [] [true,true])
    rows index.val replacement index.isLt rfl rfl rfl rfl rfl rfl
  refine ⟨time,bounded,?_⟩
  convert ran using 1
  funext r; fin_cases r <;> simp [file,secondWriteRoles,Encoding.rationalMatrix]
theorem swap_executes (rows : List (List Rat)) (first second : Fin rows.length) :
    ∃ time ≤ 25*(Encoding.rationalMatrix.encode rows).length+
        5*(Encoding.rationalMatrix.encode (rows.set first.val rows[second.val])).length+
        11*(first.val+second.val+2)+17*((Encoding.rationalRow.encode rows[first.val]).length+
          (Encoding.rationalRow.encode rows[second.val]).length)+77,
      Executes swapRoutine
        (file (Encoding.rationalMatrix.encode rows) (List.replicate (first.val+1) true)
          (List.replicate (second.val+1) true) [] [] []) time
        (file (Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val]))
          [] [] [] [] []) := by
  obtain ⟨a,ha,ra⟩ := firstRead_executes rows first (List.replicate (second.val+1) true)
  obtain ⟨b,hb,rb⟩ := secondRead_executes rows second (List.replicate (first.val+1) true)
    (Encoding.rationalRow.encode rows[first.val])
  obtain ⟨c,hc,rc⟩ := firstWrite_executes rows first rows[second.val] (List.replicate (second.val+1) true)
    (Encoding.rationalRow.encode rows[first.val])
  obtain ⟨d,hd,rd⟩ := secondWrite_executes (rows.set first.val rows[second.val])
    ⟨second.val,by simp [second.isLt]⟩ rows[first.val]
  have cleaned : Executes (clear (registers := 8) 5)
      (file (Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val]))
        [] [] [] [] [true,true]) 3
      (file (Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val]))
        [] [] [] [] []) := by
    have run := clear_executes (registers := 8) 5
      (file (Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val]))
        [] [] [] [] [true,true])
    change Executes _ _ 3 _ at run
    convert run using 1
    funext r; fin_cases r <;> simp [file]
  refine ⟨_,?_,ra.sequence (rb.sequence (rc.sequence (rd.sequence cleaned)))⟩
  dsimp only at hd
  omega
end Counting.StackMachine.MatrixSwap
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
theorem framed_sequence_count_le {α : Type} (codec : Codec α) (values : List α) :
    values.length ≤ (sequence (framed codec) values).length := by
  induction values with
  | nil => simp [sequence]
  | cons value rest ih => simp only [sequence,List.length_cons,List.length_append,framed_length];omega
theorem framed_member_length_le {α : Type} (codec : Codec α) (values : List α)
    (value : α) (member : value∈values) :
    (codec.encode value).length ≤ (sequence (framed codec) values).length := by
  induction values with
  | nil => simp at member
  | cons first rest ih =>
      simp only [List.mem_cons] at member
      simp only [sequence,List.length_append,framed_length]
      rcases member with rfl | member
      · omega
      · have bound := ih member;omega
theorem framedList_count_le {α : Type} (codec : Codec α) (values : List α) :
    values.length ≤ ((list (framed codec)).encode values).length := by
  have bound := framed_sequence_count_le codec values
  change _ ≤ (natural.encode values.length++sequence (framed codec) values).length
  rw [List.length_append]
  omega
theorem framedList_member_length_le {α : Type} (codec : Codec α) (values : List α)
    (value : α) (member : value∈values) :
    (codec.encode value).length ≤ ((list (framed codec)).encode values).length := by
  have bound := framed_member_length_le codec values value member
  change _ ≤ (natural.encode values.length++sequence (framed codec) values).length
  rw [List.length_append]
  omega
theorem framedList_set_length_le {α : Type} (codec : Codec α) (values : List α)
    (index : Nat) (replacement : α) (valid : index<values.length) :
    ((list (framed codec)).encode (values.set index replacement)).length ≤
      ((list (framed codec)).encode values).length+2*(codec.encode replacement).length+1 := by
  rw [←StackMachine.FieldAccess.replaceFieldWord_framedList codec values index replacement valid]
  have bound := StackMachine.FieldAccess.replaceFieldWord_length
    ((list (framed codec)).encode values) (index+1) (frame (codec.encode replacement))
  rw [frame_length] at bound
  omega
end Counting.Encoding
namespace Counting.StackMachine.MatrixSwap
theorem swap_executes_linear (rows : List (List Rat)) (first second : Fin rows.length) :
    ∃ time ≤ 100*((Encoding.rationalMatrix.encode rows).length+1),
      Routine.Executes swapRoutine
        (file (Encoding.rationalMatrix.encode rows) (List.replicate (first.val+1) true)
          (List.replicate (second.val+1) true) [] [] []) time
        (file (Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val]))
          [] [] [] [] []) := by
  obtain ⟨time,bounded,ran⟩ := swap_executes rows first second
  have left := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[first.val]
    (List.getElem_mem first.isLt)
  have right := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[second.val]
    (List.getElem_mem second.isLt)
  have count := Encoding.framedList_count_le Encoding.rationalRow rows
  have replaced := Encoding.framedList_set_length_le Encoding.rationalRow rows first.val rows[second.val] first.isLt
  change _ ≤ (Encoding.rationalMatrix.encode rows).length at left right count
  change (Encoding.rationalMatrix.encode (rows.set first.val rows[second.val])).length ≤
    (Encoding.rationalMatrix.encode rows).length+2*(Encoding.rationalRow.encode rows[second.val]).length+1 at replaced
  refine ⟨time,?_,ran⟩
  have firstBound := first.isLt
  have secondBound := second.isLt
  omega
end Counting.StackMachine.MatrixSwap
end
section
namespace Counting.StackMachine.MatrixSwap
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def inputWord (rows : List (List Rat)) (first second : Nat) : List Bool :=
  Encoding.frame (List.replicate (first+1) true)++
    Encoding.frame (List.replicate (second+1) true)++Encoding.rationalMatrix.encode rows
abbrev prepareInput : Routine 8 := sequence (ofProgram (unframeProgram 7 0 1 6))
  (ofProgram (unframeProgram 7 0 2 6))
abbrev complete : Routine 8 := sequence prepareInput (sequence swapRoutine (move 7 0 1 6))
theorem prepareInput_executes (rows : List (List Rat)) (first second : Nat) :
    Executes prepareInput (file (inputWord rows first second) [] [] [] [] [])
      (5*(first+1)+5*(second+1)+5)
      (file (Encoding.rationalMatrix.encode rows) (List.replicate (first+1) true)
        (List.replicate (second+1) true) [] [] []) := by
  let firstCode := List.replicate (first+1) true
  let secondCode := List.replicate (second+1) true
  let suffix := Encoding.frame secondCode++Encoding.rationalMatrix.encode rows
  have parseFirst := unframe_canonical_executes 7 0 1 6 (by decide) (by decide) (by decide)
    (file (inputWord rows first second) [] [] [] [] []) firstCode suffix
    (by simp only [file,inputWord,firstCode,secondCode,suffix,List.append_assoc];rfl) rfl
  have afterFirst : Function.update (Function.update (file (inputWord rows first second) [] [] [] [] []) 0 suffix)
      1 (firstCode++[]) = file suffix firstCode [] [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (5*firstCode.length+2)
    (Function.update (Function.update (file (inputWord rows first second) [] [] [] [] []) 0 suffix)
      1 (firstCode++[])) at parseFirst
  rw [afterFirst] at parseFirst
  have parseSecond := unframe_canonical_executes 7 0 2 6 (by decide) (by decide) (by decide)
    (file suffix firstCode [] [] [] []) secondCode (Encoding.rationalMatrix.encode rows) rfl rfl
  have afterSecond : Function.update (Function.update (file suffix firstCode [] [] [] []) 0 (Encoding.rationalMatrix.encode rows))
      2 (secondCode++[]) = file (Encoding.rationalMatrix.encode rows) firstCode secondCode [] [] [] := by
    funext r; fin_cases r <;> simp [file]
  change Executes _ _ (5*secondCode.length+2)
    (Function.update (Function.update (file suffix firstCode [] [] [] []) 0 (Encoding.rationalMatrix.encode rows))
      2 (secondCode++[])) at parseSecond
  rw [afterSecond] at parseSecond
  convert parseFirst.sequence parseSecond using 1
  simp [firstCode,secondCode]
  omega
theorem result_length_le (rows : List (List Rat)) (first second : Fin rows.length) :
    (Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val])).length ≤
      5*(Encoding.rationalMatrix.encode rows).length+2 := by
  have left := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[first.val]
    (List.getElem_mem first.isLt)
  have right := Encoding.framedList_member_length_le Encoding.rationalRow rows rows[second.val]
    (List.getElem_mem second.isLt)
  have once := Encoding.framedList_set_length_le Encoding.rationalRow rows first.val rows[second.val] first.isLt
  have twice := Encoding.framedList_set_length_le Encoding.rationalRow (rows.set first.val rows[second.val])
    second.val rows[first.val] (by simp [second.isLt])
  change _ ≤ (Encoding.rationalMatrix.encode rows).length at left right
  change (Encoding.rationalMatrix.encode (rows.set first.val rows[second.val])).length ≤
    (Encoding.rationalMatrix.encode rows).length+2*(Encoding.rationalRow.encode rows[second.val]).length+1 at once
  change (Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val])).length ≤
    (Encoding.rationalMatrix.encode (rows.set first.val rows[second.val])).length+
    2*(Encoding.rationalRow.encode rows[first.val]).length+1 at twice
  omega
theorem complete_halts (rows : List (List Rat)) (first second : Fin rows.length) :
    ∃ steps output, steps ≤ 500*((inputWord rows first.val second.val).length+1) ∧
      HaltsAt complete.program (inputWord rows first.val second.val) steps output ∧
      output.store 1=Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val]) := by
  let resultCode := Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val])
  have prepared := prepareInput_executes rows first.val second.val
  obtain ⟨swapTime,swapBound,swapped⟩ := swap_executes_linear rows first second
  have moved := move_executes 7 0 1 6 (by decide) (by decide) (by decide) (file resultCode [] [] [] [] []) rfl
  have final : Function.update (Function.update (file resultCode [] [] [] [] []) 1 (resultCode++[])) 0 []=
      file [] resultCode [] [] [] [] := by
    funext r;fin_cases r <;> simp [file]
  change Executes _ _ (6*resultCode.length+4)
    (Function.update (Function.update (file resultCode [] [] [] [] []) 1 (resultCode++[])) 0 []) at moved
  rw [final] at moved
  obtain ⟨finish,ran,halted,stored⟩ := prepared.sequence (swapped.sequence moved)
  refine ⟨5*(first.val+1)+5*(second.val+1)+5+1+(swapTime+1+(6*resultCode.length+4)),
    finish,?_,⟨?_,halted⟩,?_⟩
  · have outputBound := result_length_le rows first second
    have inputLength : (inputWord rows first.val second.val).length=
        2*(first.val+1)+1+(2*(second.val+1)+1)+(Encoding.rationalMatrix.encode rows).length := by
      simp [inputWord,Encoding.frame_length,Nat.add_assoc]
    change resultCode.length ≤ _ at outputBound
    change 5*(first.val+1)+5*(second.val+1)+5+1+(swapTime+1+(6*resultCode.length+4)) ≤ _
    omega
  · have start : initial complete.program (inputWord rows first.val second.val)=
        ⟨0,file (inputWord rows first.val second.val) [] [] [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r;fin_cases r <;> simp [file]
    rw [start]
    exact ran
  · rw [stored]
    rfl
end Counting.StackMachine.MatrixSwap
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine
open StackMachine.MatrixSwap
def matrixSwapProgram : Program := StackMachine.Compiler.compile complete.program
theorem matrixSwap_clean (rows : List (List Rat)) (first second : Fin rows.length) :
    ∃ time output, time ≤ (20*513^2)*((inputWord rows first.val second.val).length+1)^2 ∧
      HaltsAt matrixSwapProgram (inputWord rows first.val second.val) time output ∧
      output.tape.denotes=Turing.Tape.mk₁
        ((Encoding.rationalMatrix.encode ((rows.set first.val rows[second.val]).set second.val rows[first.val])).map bitSymbol) := by
  obtain ⟨steps,last,bounded,halted,stored⟩ := complete_halts rows first second
  obtain ⟨time,output,timeBound,executed,tape⟩ := StackMachine.Compiler.compile_halts halted
  refine ⟨time,output,timeBound.trans ?_,executed,?_⟩
  · let size := (inputWord rows first.val second.val).length
    change 20*(size+8+steps+4)^2 ≤ (20*513^2)*(size+1)^2
    have base : size+8+steps+4 ≤ 513*(size+1) := by
      change steps ≤ 500*(size+1) at bounded
      omega
    calc
      _ ≤ 20*(513*(size+1))^2 := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left base 2)
      _ = _ := by ring
  · rw [stored] at tape
    exact tape
end Counting.Machine
end
section
namespace Counting.StackMachine.RationalArithmetic
open Routine
set_option backward.isDefEq.respectTransparency false
def fixMagnitudeSign : Routine 14 where
  states := 5
  code state := match state.val with
    | 0 => .pop 3 1 3 4
    | 1 => .pop 5 2 2 2
    | 2 => .push 5 false 5
    | 3 => .push 3 false 5
    | 4 => .push 3 true 5
    | _ => .halt
theorem fixMagnitudeSign_executes (numerator denominator common magnitude divisor : List Bool) (sign : Bool) :
    Executes fixMagnitudeSign (file numerator denominator common magnitude divisor [sign])
      (if magnitude=[] then 3 else 2)
      (file numerator denominator common magnitude divisor [if magnitude=[] then false else sign]) := by
  cases magnitude with
  | nil =>
      refine ⟨⟨5,file numerator denominator common [] divisor [false]⟩,?_,rfl,rfl⟩
      cases sign <;> apply congrArg some <;> apply congrArg (Config.mk _)
      all_goals funext r; fin_cases r <;> rfl
  | cons bit rest =>
      refine ⟨⟨5,file numerator denominator common (bit::rest) divisor [sign]⟩,?_,rfl,rfl⟩
      cases bit <;> apply congrArg some <;> apply congrArg (Config.mk _)
      all_goals funext r; fin_cases r <;> rfl
abbrev formatDenominator : Routine 14 := Normalize.formatRoutine 13 4 1 7
abbrev formatNumerator : Routine 14 := Normalize.formatRoutine 13 3 1 7
abbrev formatNormalized : Routine 14 := sequence (clear 1)
  (sequence fixMagnitudeSign
    (sequence formatDenominator (sequence formatNumerator (Signed.readSign 5 1))))
theorem formatNormalized_executes (numerator denominator common : List Bool)
    (magnitude divisor : Nat) (sign : Bool) :
    ∃ time ≤ denominator.length+5*magnitude.bits.length+5*divisor.bits.length+25,
      Executes formatNormalized (file numerator denominator common magnitude.bits divisor.bits [sign]) time
        (file numerator
          (Encoding.integer.encode (Encoding.signedValue sign magnitude)++Encoding.natural.encode divisor)
          common [] [] []) := by
  have cleared := clear_executes (registers := 14) 1
    (file numerator denominator common magnitude.bits divisor.bits [sign])
  have clearStore : Function.update (file numerator denominator common magnitude.bits divisor.bits [sign]) 1 [] =
      file numerator [] common magnitude.bits divisor.bits [sign] := by
    funext r; fin_cases r <;> rfl
  change Executes (clear 1) _ (denominator.length+1) _ at cleared
  rw [clearStore] at cleared
  have fixed := fixMagnitudeSign_executes numerator [] common magnitude.bits divisor.bits sign
  have zero : magnitude.bits=[] ↔ magnitude=0 := by
    constructor
    · intro equal
      have := congrArg Encoding.value equal
      simpa [Encoding.value] using this
    · rintro rfl; rfl
  simp only [zero] at fixed
  change Executes fixMagnitudeSign _ (if magnitude=0 then 3 else 2)
    (file numerator [] common magnitude.bits divisor.bits [Signed.canonicalSign sign magnitude]) at fixed
  let actualSign := Signed.canonicalSign sign magnitude
  have den := Normalize.format_executes 13 4 1 7 (by decide) (by decide) (by decide)
    (file numerator [] common magnitude.bits divisor.bits [actualSign]) rfl
  change Executes formatDenominator _ (Normalize.formatCost divisor.bits)
    (Function.update (Function.update (file numerator [] common magnitude.bits divisor.bits [actualSign]) 4 []) 1
      (Encoding.natural.encode (Encoding.value divisor.bits)++[])) at den
  have denStore : Function.update
      (Function.update (file numerator [] common magnitude.bits divisor.bits [actualSign]) 4 []) 1
      (Encoding.natural.encode (Encoding.value divisor.bits)++[]) =
      file numerator (Encoding.natural.encode divisor) common magnitude.bits [] [actualSign] := by
    funext r; fin_cases r <;> simp [file,Encoding.value_bits]
  rw [denStore] at den
  have num := Normalize.format_executes 13 3 1 7 (by decide) (by decide) (by decide)
    (file numerator (Encoding.natural.encode divisor) common magnitude.bits [] [actualSign]) rfl
  change Executes formatNumerator _ (Normalize.formatCost magnitude.bits)
    (Function.update (Function.update
      (file numerator (Encoding.natural.encode divisor) common magnitude.bits [] [actualSign]) 3 []) 1
      (Encoding.natural.encode (Encoding.value magnitude.bits)++Encoding.natural.encode divisor)) at num
  have numStore : Function.update (Function.update
      (file numerator (Encoding.natural.encode divisor) common magnitude.bits [] [actualSign]) 3 []) 1
      (Encoding.natural.encode (Encoding.value magnitude.bits)++Encoding.natural.encode divisor) =
      file numerator (Encoding.natural.encode magnitude++Encoding.natural.encode divisor) common [] [] [actualSign] := by
    funext r; fin_cases r <;> simp [file,Encoding.value_bits]
  rw [numStore] at num
  have signed := Signed.readSign_executes (registers := 14) 5 1 (by decide)
    (file numerator (Encoding.natural.encode magnitude++Encoding.natural.encode divisor) common [] [] [actualSign])
  change Executes (Signed.readSign 5 1) _ 2
    (Function.update (Function.update
      (file numerator (Encoding.natural.encode magnitude++Encoding.natural.encode divisor) common [] [] [actualSign]) 5 []) 1
      (actualSign::(Encoding.natural.encode magnitude++Encoding.natural.encode divisor))) at signed
  have signStore : Function.update (Function.update
      (file numerator (Encoding.natural.encode magnitude++Encoding.natural.encode divisor) common [] [] [actualSign]) 5 []) 1
      (actualSign::(Encoding.natural.encode magnitude++Encoding.natural.encode divisor)) =
      file numerator (Encoding.integer.encode (Encoding.signedValue sign magnitude)++Encoding.natural.encode divisor)
        common [] [] [] := by
    rw [Signed.signed_integer_encode,List.cons_append]
    funext r; fin_cases r <;> rfl
  rw [signStore] at signed
  refine ⟨_,?_,cleared.sequence (fixed.sequence (den.sequence (num.sequence signed)))⟩
  have denBound := Normalize.formatCost_le divisor.bits
  have numBound := Normalize.formatCost_le magnitude.bits
  split_ifs <;> omega
end Counting.StackMachine.RationalArithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
variable {V : Type} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool)
theorem levelNodes_length_le_card (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer) (r : Nat) :
    (levelNodes vista r).length ≤ Fintype.card V := by
  subst t
  rw [levelNodes_length_eq_visible_card vista valid]
  change (levels _ (decodeNode vista _ vista.bottom) r).card ≤ _
  rw [physical]
  by_cases within : r ≤ (vista.node vista.bottom).level
  · rw [levels_eq_image G leader _ r within observer]
    apply Finset.card_image_le.trans
    exact Finset.card_image_le.trans (Finset.card_le_univ _)
  · rw [levels_above _ r _ (by omega)]
    simp
theorem stored_level_le_bottom (vista : Vista) (valid : vista.valid = true)
    (i : Nat) (inside : i < vista.nodes.size) :
    (vista.node i).level ≤ (vista.node vista.bottom).level := by
  have visible := stored_history_visible vista valid i inside
  by_contra above
  rw [levels_above _ _ _ (by omega)] at visible
  exact Finset.notMem_empty _ visible
theorem stored_node_realized (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (i : Nat) (inside : i < vista.nodes.size) :
    ∃ v, decodeNode vista (vista.node i).level i = Counting.history G leader (vista.node i).level v := by
  classical
  subst t
  have visible := stored_history_visible vista valid i inside
  change decodeNode vista (vista.node i).level i ∈ levels _ (decodeNode vista _ vista.bottom) _ at visible
  rw [physical, levels_eq_image G leader _ _ (stored_level_le_bottom vista valid i inside) observer] at visible
  obtain ⟨node, _, equal⟩ := Finset.mem_image.mp visible
  exact ⟨node.out, equal.symm⟩
theorem nodes_size_le_depth_mul_card (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer) :
    vista.nodes.size ≤ (t+1) * Fintype.card V := by
  classical
  have represented : ∀ i : Fin vista.nodes.size,
      ∃ v, decodeNode vista (vista.node i.val).level i.val = Counting.history G leader (vista.node i.val).level v :=
    fun i => stored_node_realized G leader t observer vista valid depth physical i.val i.isLt
  choose agent histories using represented
  let position (i : Fin vista.nodes.size) : Fin (t+1) × V :=
    (⟨(vista.node i.val).level, by have := stored_level_le_bottom vista valid i.val i.isLt; omega⟩, agent i)
  have injective : Function.Injective position := by
    intro i j same
    have level : (vista.node i.val).level = (vista.node j.val).level :=
      congrArg (fun p : Fin (t+1) × V => p.1.val) same
    have agents : agent i = agent j := congrArg Prod.snd same
    apply Fin.ext
    apply decodeNode_injective vista valid (vista.node i.val).level i.val j.val i.isLt j.isLt rfl level.symm
    have equal := histories j
    rw [← level, ← agents] at equal
    exact (histories i).trans equal.symm
  have bound := Fintype.card_le_of_injective position injective
  simpa only [Fintype.card_fin, Fintype.card_prod] using bound
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem sparse_keys_nodup (bundles : List (Nat × Nat)) (sparse : Sparse bundles) :
    (bundles.map Prod.fst).Nodup := by
  rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
  exact sparse.1.imp (fun less => Nat.ne_of_lt less)
theorem incoming_length_le_previous (vista : Vista) (valid : vista.valid = true)
    (i : Nat) (inside : i < vista.nodes.size) :
    (vista.node i).incoming.length ≤ (levelNodes vista ((vista.node i).level-1)).length := by
  classical
  by_cases zero : (vista.node i).level = 0
  · rw [(nodeValid_zero vista i (nodeValid_of_valid vista valid i inside) zero).2.2]
    simp
  · obtain ⟨_, _, _, _, _, sorted, incoming⟩ :=
      nodeValid_positive vista i (nodeValid_of_valid vista valid i inside) zero
    have nodup := sparse_keys_nodup _ (sparse_of_countsSorted _ sorted)
    have subset : ((vista.node i).incoming.map Prod.fst).toFinset ⊆
        (levelNodes vista ((vista.node i).level-1)).toFinset := by
      intro old member
      obtain ⟨edge, present, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp member)
      obtain ⟨bound, level⟩ := incoming edge present
      apply List.mem_toFinset.mpr
      simp only [levelNodes, List.mem_filter, List.mem_range, beq_iff_eq]
      exact ⟨bound.trans inside, by omega⟩
    have count := Finset.card_le_card subset
    simpa only [List.toFinset_card_of_nodup nodup,
      List.toFinset_card_of_nodup (levelNodes_nodup vista _), List.length_map] using count
variable {V : Type} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool)
theorem incoming_length_le_card (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (i : Nat) (inside : i < vista.nodes.size) :
    (vista.node i).incoming.length ≤ Fintype.card V :=
  (incoming_length_le_previous vista valid i inside).trans
    (levelNodes_length_le_card G leader t observer vista valid depth physical _)
theorem incoming_entries_le (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer) :
    ((List.range vista.nodes.size).map (fun i => (vista.node i).incoming.length)).sum ≤
      (t+1) * Fintype.card V ^ 2 := by
  have entries := List.sum_le_sum (l := List.range vista.nodes.size)
    (f := fun i => (vista.node i).incoming.length) (g := fun _ => Fintype.card V)
    (fun i member => incoming_length_le_card G leader t observer vista valid depth physical i (List.mem_range.mp member))
  have nodes := nodes_size_le_depth_mul_card G leader t observer vista valid depth physical
  have multiplied := Nat.mul_le_mul_right (Fintype.card V) nodes
  simp only [List.map_const', List.length_range, List.sum_replicate, smul_eq_mul] at entries
  calc
    _ ≤ vista.nodes.size * Fintype.card V := entries
    _ ≤ ((t+1) * Fintype.card V) * Fintype.card V := multiplied
    _ = _ := by ring
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open scoped BigOperators
def incomingWeight (node : Node) : Nat := (node.incoming.map Prod.snd).sum
theorem bundleMessages_card {A : Type} (value : Nat → A) (bundles : List (Nat × Nat)) :
    (bundleMessages value bundles).card = (bundles.map Prod.snd).sum := by
  induction bundles with
  | nil => rfl
  | cons edge rest ih => simp only [bundleMessages_cons, Multiset.card_add,
      Multiset.card_replicate, List.map_cons, List.sum_cons, ih]
theorem countFrom_le_weight (node : Node) (old : Nat) : countFrom node old ≤ incomingWeight node := by
  unfold countFrom incomingWeight
  generalize node.incoming = bundles
  induction bundles with
  | nil => simp
  | cons edge rest ih =>
    by_cases equal : edge.1 = old
    · simp [equal]
    · simp only [List.find?_cons, beq_eq_false_iff_ne.mpr equal,
        List.map_cons, List.sum_cons]
      omega
theorem incoming_entry_le_weight (node : Node) (edge : Nat × Nat) (present : edge ∈ node.incoming) :
    edge.2 ≤ incomingWeight node :=
  List.single_le_sum (fun _ _ => Nat.zero_le _) edge.2 (List.mem_map.mpr ⟨edge, present, rfl⟩)
variable {V : Type} [Fintype V]
def arcMass (G : Nat → V → V → Nat) (r : Nat) : Nat := ∑ x, ∑ y, G r x y
theorem outgoing_le_arcMass (G : Nat → V → V → Nat) (r : Nat) (x : V) :
    (∑ y, G r x y) ≤ arcMass G r := by
  unfold arcMass
  exact Finset.single_le_sum (f := fun z : V => ∑ y, G r z y)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ x)
theorem incoming_card_le_arcMass {A : Type} (G : Nat → V → V → Nat)
    (state : V → A) (r : Nat) (receiver : V) :
    (Counting.incoming (G r) state receiver).card ≤ arcMass G r := by
  rw [Counting.incoming, Multiset.card_sum]
  simp only [Multiset.card_replicate]
  apply Finset.sum_le_sum
  intro sender _
  exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ receiver)
variable (G : Nat → V → V → Nat) (leader : V → Bool)
theorem stored_labels_le (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (M : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ M)
    (i : Nat) (inside : i < vista.nodes.size) :
    (vista.node i).degree ≤ M ∧ incomingWeight (vista.node i) ≤ M := by
  by_cases zero : (vista.node i).level = 0
  · obtain ⟨_, degree, incoming⟩ := nodeValid_zero vista i (nodeValid_of_valid vista valid i inside) zero
    simp [degree, incomingWeight, incoming]
  · obtain ⟨r, level⟩ := Nat.exists_eq_succ_of_ne_zero zero
    obtain ⟨agent, equal⟩ := stored_node_realized G leader t observer vista valid depth physical i inside
    rw [level] at equal
    have within : r+1 ≤ t := by have := stored_level_le_bottom vista valid i inside; omega
    have degree : (vista.node i).degree = ∑ y, G (r+1) agent y :=
      congrArg (fun H : Counting.FullHistory (r+1) => H.2.1) equal
    have incoming : incomingWeight (vista.node i) =
        (Counting.incoming (G (r+1)) (Counting.history G leader r) agent).card := by
      have count := congrArg (fun H : Counting.FullHistory (r+1) => H.2.2.card) equal
      simpa only [decodeNode, Counting.history, bundleMessages_card, incomingWeight] using count
    exact ⟨degree ▸ (outgoing_le_arcMass G (r+1) agent).trans (mass (r+1) (by omega) within),
      incoming ▸ (incoming_card_le_arcMass G _ (r+1) agent).trans (mass (r+1) (by omega) within)⟩
theorem countFrom_le_arc_bound (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (M : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ M)
    (i old : Nat) (inside : i < vista.nodes.size) :
    countFrom (vista.node i) old ≤ M :=
  (countFrom_le_weight _ _).trans (stored_labels_le G leader t observer vista valid depth physical M mass i inside).2
theorem incoming_entry_le_arc_bound (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (M : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ M)
    (i : Nat) (inside : i < vista.nodes.size) (edge : Nat × Nat) (present : edge ∈ (vista.node i).incoming) :
    edge.2 ≤ M :=
  (incoming_entry_le_weight _ _ present).trans
    (stored_labels_le G leader t observer vista valid depth physical M mass i inside).2
theorem arcMass_le_of_bundle_bound (r E : Nat) (bound : ∀ x y, G r x y ≤ E) :
    arcMass G r ≤ Fintype.card V ^ 2 * E := by
  have all := Finset.sum_le_sum (s := Finset.univ) (fun x _ =>
    Finset.sum_le_sum (s := Finset.univ) (fun y _ => bound x y))
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at all
  unfold arcMass
  calc
    _ ≤ Fintype.card V * (Fintype.card V * E) := all
    _ = _ := by ring
end Counting.Executable
end
section
namespace Counting.Executable
theorem rational_difference_labels (a b : Nat) :
    ((a : ℚ) - (b : ℚ)).den = 1 ∧
      ((a : ℚ) - (b : ℚ)).num.natAbs ≤ a+b := by
  have cast : (((a : ℤ) - (b : ℤ) : ℤ) : ℚ) = (a : ℚ) - (b : ℚ) := by norm_cast
  rw [← cast, Rat.den_intCast, Rat.num_intCast]
  exact ⟨rfl, by simpa only [Int.natAbs_natCast] using Int.natAbs_sub_le (a : ℤ) (b : ℤ)⟩
theorem rational_difference_bound (a b M : Nat) (left : a ≤ M) (right : b ≤ M) :
    ((a : ℚ) - (b : ℚ)).den = 1 ∧ ((a : ℚ) - (b : ℚ)).num.natAbs ≤ 2*M := by
  have labels := rational_difference_labels a b
  exact ⟨labels.1, labels.2.trans (by omega)⟩
theorem size_le_of_le_two_pow (a exponent : Nat) (bound : a ≤ 2^exponent) :
    Nat.size a ≤ exponent+1 := by
  simpa only [Nat.size_pow] using Nat.size_le_size bound
theorem twice_size_bound (M : Nat) : Nat.size (2*M) ≤ Nat.size M+1 := by
  apply Nat.size_le.mpr
  have bound := Nat.mul_lt_mul_of_pos_left (Nat.lt_size_self M) (by omega : 0 < 2)
  simpa only [pow_succ, Nat.mul_comm] using bound
theorem rational_difference_bits (a b M : Nat) (left : a ≤ M) (right : b ≤ M) :
    Nat.size (((a : ℚ) - (b : ℚ)).num.natAbs) +
      Nat.size (((a : ℚ) - (b : ℚ)).den) ≤ Nat.size M+2 := by
  obtain ⟨den, num⟩ := rational_difference_bound a b M left right
  have size := (Nat.size_le_size num).trans (twice_size_bound M)
  rw [den]
  norm_num only [Nat.size_one]
  omega
theorem square_times_power_size (n p : Nat) :
    Nat.size (n^2 * 2^p) ≤ 2 * Nat.size n + p + 1 := by
  have power : n^2 * 2^p ≤ 2^(2 * Nat.size n+p) := by
    have squared := Nat.pow_le_pow_left (Nat.lt_size_self n).le 2
    have scaled := Nat.mul_le_mul_right (2^p) squared
    calc
      _ ≤ (2^Nat.size n)^2 * 2^p := scaled
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  exact size_le_of_le_two_pow _ _ power
theorem square_times_power_size_polynomial (n p : Nat) :
    Nat.size (n^2 * 2^p) ≤ 2*n+p+1 := by
  have bits : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  exact (square_times_power_size n p).trans (by omega)
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem anchorRows_coefficients (vista : Vista) (anchor leaders M : Nat)
    (degreeBound : ∀ i, i < vista.nodes.size → (vista.node i).degree ≤ M)
    (redBound : ∀ i, i < vista.nodes.size → ∀ old, countFrom (vista.node i) old ≤ M)
    (row : Equation) (member : row ∈ anchorRows vista anchor leaders)
    (coefficient : ℚ) (present : coefficient ∈ row.1.toList) :
    coefficient.den = 1 ∧ coefficient.num.natAbs ≤ max (2*M) 1 ∧
      Nat.size coefficient.num.natAbs + Nat.size coefficient.den ≤ Nat.size M+2 := by
  unfold anchorRows at member
  rcases List.mem_append.mp member with flow | normalize
  · obtain ⟨old, _, rfl⟩ := List.mem_map.mp flow
    obtain ⟨i, inside, rfl⟩ := List.mem_map.mp present
    have index : i < vista.nodes.size := by
      exact List.mem_range.mp (List.mem_of_mem_filter inside)
    let b := if (vista.node i).parent == some old then (vista.node i).degree else 0
    have bound : b ≤ M := by dsimp [b]; split <;> simp_all
    obtain ⟨den, num⟩ := rational_difference_bound _ _ M (redBound i index old) bound
    exact ⟨den, num.trans (le_max_left _ _), rational_difference_bits _ _ M (redBound i index old) bound⟩
  · have equal : row = ((levelNodes vista anchor |>.map
        (fun i => if (vista.node i).leader then (1 : ℚ) else 0)).toArray, (leaders : ℚ)) := by
      simpa only [List.mem_singleton] using normalize
    rw [equal] at present
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp present
    cases (vista.node i).leader <;> simp
theorem anchorRows_rhs (vista : Vista) (anchor leaders : Nat)
    (row : Equation) (member : row ∈ anchorRows vista anchor leaders) :
    row.2.den = 1 ∧ row.2.num.natAbs ≤ leaders ∧
      Nat.size row.2.num.natAbs + Nat.size row.2.den ≤ Nat.size leaders+1 := by
  unfold anchorRows at member
  rcases List.mem_append.mp member with flow | normalize
  · obtain ⟨_, _, rfl⟩ := List.mem_map.mp flow
    simp
  · simp only [List.mem_singleton] at normalize
    rw [normalize]
    simp
variable {V : Type} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool)
theorem physical_anchor_coefficients (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (M : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ M)
    (anchor leaders : Nat) (row : Equation) (member : row ∈ anchorRows vista anchor leaders)
    (coefficient : ℚ) (present : coefficient ∈ row.1.toList) :
    coefficient.den = 1 ∧ coefficient.num.natAbs ≤ max (2*M) 1 ∧
      Nat.size coefficient.num.natAbs + Nat.size coefficient.den ≤ Nat.size M+2 :=
  anchorRows_coefficients vista anchor leaders M
    (fun i inside => (stored_labels_le G leader t observer vista valid depth physical M mass i inside).1)
    (fun i inside old => countFrom_le_arc_bound G leader t observer vista valid depth physical M mass i old inside)
    row member coefficient present
end Counting.Executable
end
section
namespace Counting.GaussianBits
open scoped BigOperators
theorem determinant_natAbs_le (n M : Nat) (A : Matrix (Fin n) (Fin n) ℤ)
    (entries : ∀ i j, (A i j).natAbs ≤ M) : A.det.natAbs ≤ n.factorial * M^n := by
  rw [Matrix.det_apply]
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _σ : Equiv.Perm (Fin n), M^n := by
      apply Finset.sum_le_sum
      intro σ _
      simp only [Units.smul_def, smul_eq_mul, Int.natAbs_mul, Int.units_natAbs, one_mul]
      change Int.natAbsHom (∏ i, A (σ i) i) ≤ _
      rw [map_prod]
      calc
        _ ≤ ∏ _i : Fin n, M := Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun i _ => entries (σ i) i)
        _ = _ := by simp
    _ = n.factorial * M^n := by simp [Fintype.card_perm]
theorem determinant_envelope_bits (n M : Nat) :
    (n.factorial * M^n).size ≤ n * (n.size + M.size) + 1 := by
  have envelope : n.factorial * M^n ≤ 2^(n * (n.size+M.size)) := by
    calc
      _ ≤ n^n * M^n := Nat.mul_le_mul_right _ (Nat.factorial_le_pow n)
      _ = (n*M)^n := (mul_pow n M n).symm
      _ ≤ (2^n.size * 2^M.size)^n :=
        Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.lt_size_self n).le (Nat.lt_size_self M).le) n
      _ = _ := by rw [← pow_add, ← pow_mul]; congr 1; ring
  simpa only [Nat.size_pow] using Nat.size_le_size envelope
theorem determinant_bits (n M : Nat) (A : Matrix (Fin n) (Fin n) ℤ)
    (entries : ∀ i j, (A i j).natAbs ≤ M) :
    A.det.natAbs.size ≤ n * (n.size + M.size) + 1 :=
  (Nat.size_le_size (determinant_natAbs_le n M A entries)).trans (determinant_envelope_bits n M)
theorem fraction_components (a b : ℤ) (nonzero : b ≠ 0) :
    ((a : ℚ) / b).num.natAbs ≤ a.natAbs ∧ ((a : ℚ) / b).den ≤ b.natAbs := by
  obtain ⟨c, numerator, denominator⟩ := Rat.exists_eq_mul_div_num_and_eq_mul_div_den a nonzero
  have cne : c ≠ 0 := by
    intro zero
    rw [zero, zero_mul] at denominator
    exact nonzero denominator
  have positive := Int.natAbs_pos.mpr cne
  have num := congrArg Int.natAbs numerator
  have den := congrArg Int.natAbs denominator
  simp only [Int.natAbs_mul, Int.natAbs_natCast] at num den
  constructor
  · rw [num]
    exact Nat.le_mul_of_pos_left _ positive
  · rw [den]
    exact Nat.le_mul_of_pos_left _ positive
theorem minor_quotient_bits (n M : Nat) (A B : Matrix (Fin n) (Fin n) ℤ)
    (left : ∀ i j, (A i j).natAbs ≤ M) (right : ∀ i j, (B i j).natAbs ≤ M)
    (denominator : B.det ≠ 0) :
    ((A.det : ℚ) / B.det).num.natAbs.size + ((A.det : ℚ) / B.det).den.size ≤
      2 * (n * (n.size + M.size) + 1) := by
  obtain ⟨num, den⟩ := fraction_components A.det B.det denominator
  have numeratorBits := (Nat.size_le_size num).trans (determinant_bits n M A left)
  have denominatorBits := (Nat.size_le_size den).trans (determinant_bits n M B right)
  omega
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open Counting.Executable
open scoped BigOperators Matrix
def integerNormalCoeff (width : Nat) (rows : List Equation) :
    Matrix (Fin width) (Fin width) ℤ :=
  fun i j => ∑ r : Fin rows.length,
    (rowMatrix width rows r i).num * (rowMatrix width rows r j).num
def integerNormalRhs (width : Nat) (rows : List Equation) : Fin width → ℤ :=
  fun i => ∑ r : Fin rows.length,
    (rowMatrix width rows r i).num * (rowRhs rows r).num
theorem normal_coeff_cast (width : Nat) (rows : List Equation)
    (integral : ∀ r i, (rowMatrix width rows r i).den = 1) :
    (normalSystem width rows).coeff = (integerNormalCoeff width rows).map (Int.cast : ℤ → ℚ) := by
  rw [normalSystem_coeff]
  funext i j
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
    integerNormalCoeff, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Rat.coe_int_num_of_den_eq_one (integral r i),
    Rat.coe_int_num_of_den_eq_one (integral r j)]
theorem normal_rhs_cast (width : Nat) (rows : List Equation)
    (coeffIntegral : ∀ r i, (rowMatrix width rows r i).den = 1)
    (rhsIntegral : ∀ r, (rowRhs rows r).den = 1) :
    (normalSystem width rows).rhs = fun i => (integerNormalRhs width rows i : ℚ) := by
  rw [normalSystem_rhs]
  funext i
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    integerNormalRhs, Int.cast_sum, Int.cast_mul]
  apply Finset.sum_congr rfl
  intro r _
  rw [Rat.coe_int_num_of_den_eq_one (coeffIntegral r i),
    Rat.coe_int_num_of_den_eq_one (rhsIntegral r)]
theorem sum_products_natAbs_le {ι : Type} [Fintype ι] (a b : ι → ℤ) (M : Nat)
    (left : ∀ i, (a i).natAbs ≤ M) (right : ∀ i, (b i).natAbs ≤ M) :
    (∑ i, a i * b i).natAbs ≤ Fintype.card ι * M^2 := by
  apply (Int.natAbs_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : ι, M*M := by
      apply Finset.sum_le_sum
      intro i _
      rw [Int.natAbs_mul]
      exact Nat.mul_le_mul (left i) (right i)
    _ = _ := by simp [pow_two]
theorem integer_normal_bounds (width : Nat) (rows : List Equation) (M : Nat)
    (coeffBound : ∀ r i, (rowMatrix width rows r i).num.natAbs ≤ M)
    (rhsBound : ∀ r, (rowRhs rows r).num.natAbs ≤ M) :
    (∀ i j, (integerNormalCoeff width rows i j).natAbs ≤ rows.length*M^2) ∧
    (∀ i, (integerNormalRhs width rows i).natAbs ≤ rows.length*M^2) := by
  constructor
  · intro i j
    simpa only [integerNormalCoeff, Fintype.card_fin] using
      sum_products_natAbs_le (fun r => (rowMatrix width rows r i).num)
        (fun r => (rowMatrix width rows r j).num) M (fun r => coeffBound r i)
        (fun r => coeffBound r j)
  · intro i
    simpa only [integerNormalRhs, Fintype.card_fin] using
      sum_products_natAbs_le (fun r => (rowMatrix width rows r i).num)
        (fun r => (rowRhs rows r).num) M (fun r => coeffBound r i) rhsBound
theorem normal_envelope_bits (count M : Nat) :
    (count*M^2).size ≤ count.size + 2*M.size + 1 := by
  have bound : count*M^2 ≤ 2^(count.size+2*M.size) := by
    calc
      _ ≤ 2^count.size * (2^M.size)^2 :=
        Nat.mul_le_mul (Nat.lt_size_self count).le
          (Nat.pow_le_pow_left (Nat.lt_size_self M).le 2)
      _ = _ := by rw [← pow_mul, ← pow_add]; congr 1; omega
  simpa only [Nat.size_pow] using Nat.size_le_size bound
theorem normal_system_bits (width : Nat) (rows : List Equation) (M : Nat)
    (coeff : ∀ r i, (rowMatrix width rows r i).den = 1 ∧
      (rowMatrix width rows r i).num.natAbs ≤ M)
    (rhs : ∀ r, (rowRhs rows r).den = 1 ∧ (rowRhs rows r).num.natAbs ≤ M) :
    (∀ i j, ((normalSystem width rows).coeff i j).den = 1 ∧
      ((normalSystem width rows).coeff i j).num.natAbs.size ≤
        rows.length.size + 2*M.size + 1) ∧
    (∀ i, ((normalSystem width rows).rhs i).den = 1 ∧
      ((normalSystem width rows).rhs i).num.natAbs.size ≤
        rows.length.size + 2*M.size + 1) := by
  obtain ⟨left, right⟩ := integer_normal_bounds width rows M
    (fun r i => (coeff r i).2) (fun r => (rhs r).2)
  rw [normal_coeff_cast width rows (fun r i => (coeff r i).1),
    normal_rhs_cast width rows (fun r i => (coeff r i).1) (fun r => (rhs r).1)]
  constructor
  · intro i j
    simp only [Matrix.map_apply, Rat.den_intCast, Rat.num_intCast, true_and]
    exact (Nat.size_le_size (left i j)).trans (normal_envelope_bits _ _)
  · intro i
    simp only [Rat.den_intCast, Rat.num_intCast, true_and]
    exact (Nat.size_le_size (right i)).trans (normal_envelope_bits _ _)
theorem lookup_integral_bounded (values : Array ℚ) (M index : Nat)
    (bounded : ∀ value ∈ values.toList, value.den = 1 ∧ value.num.natAbs ≤ M) :
    (values[index]?.getD 0).den = 1 ∧ (values[index]?.getD 0).num.natAbs ≤ M := by
  cases found : values[index]? with
  | none => simp
  | some value =>
      simp only [Option.getD_some]
      exact bounded value (Array.mem_toList_iff.mpr (Array.mem_of_getElem? found))
theorem anchor_rows_integral_bounded (vista : Vista) (anchor leaders M width : Nat)
    (degrees : ∀ i, i < vista.nodes.size → (vista.node i).degree ≤ M)
    (reds : ∀ i, i < vista.nodes.size → ∀ old, countFrom (vista.node i) old ≤ M) :
    (∀ r i, (rowMatrix width (anchorRows vista anchor leaders) r i).den = 1 ∧
      (rowMatrix width (anchorRows vista anchor leaders) r i).num.natAbs ≤
        max (max (2*M) 1) leaders) ∧
    (∀ r, (rowRhs (anchorRows vista anchor leaders) r).den = 1 ∧
      (rowRhs (anchorRows vista anchor leaders) r).num.natAbs ≤ max (max (2*M) 1) leaders) := by
  constructor
  · intro r i
    apply lookup_integral_bounded
    intro value present
    obtain ⟨integral, bounded, _⟩ := anchorRows_coefficients vista anchor leaders M degrees reds _
      (List.get_mem _ r) value present
    exact ⟨integral, bounded.trans (le_max_left _ _)⟩
  · intro r
    obtain ⟨integral, bounded, _⟩ := anchorRows_rhs vista anchor leaders _ (List.get_mem _ r)
    exact ⟨integral, bounded.trans (le_max_right _ _)⟩
theorem anchor_normal_system_bits (vista : Vista) (anchor leaders M width : Nat)
    (degrees : ∀ i, i < vista.nodes.size → (vista.node i).degree ≤ M)
    (reds : ∀ i, i < vista.nodes.size → ∀ old, countFrom (vista.node i) old ≤ M) :
    (∀ i j, ((normalSystem width (anchorRows vista anchor leaders)).coeff i j).den = 1 ∧
      ((normalSystem width (anchorRows vista anchor leaders)).coeff i j).num.natAbs.size ≤
        (anchorRows vista anchor leaders).length.size + 2*(max (max (2*M) 1) leaders).size + 1) ∧
    (∀ i, ((normalSystem width (anchorRows vista anchor leaders)).rhs i).den = 1 ∧
      ((normalSystem width (anchorRows vista anchor leaders)).rhs i).num.natAbs.size ≤
        (anchorRows vista anchor leaders).length.size + 2*(max (max (2*M) 1) leaders).size + 1) := by
  obtain ⟨coeff, rhs⟩ := anchor_rows_integral_bounded vista anchor leaders M width degrees reds
  exact normal_system_bits width _ _ coeff rhs
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
structure AuditExtracted (vista : Vista) (leaders candidate last : Nat)
    (witness : AuditWitness) (values : Array ℚ) (natural : Array Nat) : Prop where
  opening : (!vista.valid || leaders == 0 || candidate < leaders || last == 0 ||
    (vista.node vista.bottom).level < last) = false
  leaderSeen : (levelNodes vista 0).any (fun i => (vista.node i).leader) = true
  bounded : (List.range (last + 1)).all (fun r => (levelNodes vista r).length ≤ candidate) = true
  childrenPresent : (List.range last).all (fun r =>
    (levelNodes vista r).all (fun i => !(children vista i (r + 1)).isEmpty)) = true
  anchorFound : ((List.range (last + 1)).reverse).find? (flat vista) = some witness.anchor
  solved : solveLinear? (levelNodes vista witness.anchor).length
    (anchorRows vista witness.anchor leaders) = some values
  naturalExact : positiveNaturals? values = some natural
  total : natural.toList.sum = candidate
  weights : witness.weights = propagateWeights vista witness.anchor natural
  flowCheck : (List.range witness.anchor).all (fun r => r == 0 ||
    (levelNodes vista (r - 1)).all (fun parent =>
      ((levelNodes vista r).map (fun v =>
        countFrom (vista.node v) parent * (witness.weights[v]?.getD 0))).sum ==
      ((children vista parent r).map (fun v =>
        (vista.node v).degree * (witness.weights[v]?.getD 0))).sum)) = true
  suffixCheck : (levelNodes vista witness.anchor).all (fun v =>
    ((levelNodes vista last).filter (fun descendant =>
      ascend vista (last - witness.anchor) descendant == some v)).length ≤
        (witness.weights[v]?.getD 0)) = true
theorem audit_extract (vista : Vista) (leaders candidate last : Nat) (witness : AuditWitness)
    (accepted : audit? vista leaders candidate last = some witness) :
    ∃ values natural, AuditExtracted vista leaders candidate last witness values natural := by
  rw [audit_unfold] at accepted
  split at accepted
  next => contradiction
  next hopen =>
    split at accepted
    next => contradiction
    next hleader =>
      split at accepted
      next => contradiction
      next hbound =>
        split at accepted
        next => contradiction
        next hchildren =>
          cases hanchor : ((List.range (last + 1)).reverse).find? (flat vista) with
          | none => simp [hanchor] at accepted
          | some anchor =>
              simp only [hanchor] at accepted
              dsimp only [bind, pure] at accepted
              rw [Option.bind_some] at accepted
              cases hvalues : solveLinear? (levelNodes vista anchor).length (anchorRows vista anchor leaders) with
              | none => simp [hvalues] at accepted
              | some values =>
                  simp only [hvalues, Option.bind_some] at accepted
                  cases hnatural : positiveNaturals? values with
                  | none => simp [hnatural] at accepted
                  | some natural =>
                      simp only [hnatural, Option.bind_some] at accepted
                      split at accepted
                      next => contradiction
                      next htotal =>
                        split at accepted
                        next => contradiction
                        next hflow =>
                          split at accepted
                          next => contradiction
                          next hsuffix =>
                            have identify := Option.some.inj accepted
                            subst witness
                            exact ⟨values, natural, ⟨by simpa using hopen, by simpa using hleader,
                              by simpa using hbound, by simpa using hchildren, hanchor,
                              hvalues, hnatural, by simpa using htotal, rfl,
                              by simpa only [Bool.not_eq_true, Bool.not_eq_false'] using hflow,
                              by simpa using hsuffix⟩⟩
theorem find_reverse_range_maximum (predicate : Nat → Bool) (bound anchor : Nat)
    (found : (List.range bound).reverse.find? predicate = some anchor) :
    anchor < bound ∧ predicate anchor = true ∧
      ∀ k, anchor < k → k < bound → predicate k = false := by
  induction bound with
  | zero => simp at found
  | succ bound ih =>
      rw [List.range_succ, List.reverse_append] at found
      simp only [List.reverse_singleton, List.singleton_append] at found
      cases hb : predicate bound with
      | true =>
          simp only [List.find?_cons, hb] at found
          have equal := Option.some.inj found
          subst anchor
          exact ⟨Nat.lt_succ_self bound, hb, by intro k hk hkb; omega⟩
      | false =>
          simp only [List.find?_cons, hb] at found
          obtain ⟨inside, passes, maximal⟩ := ih found
          refine ⟨Nat.lt_succ_of_lt inside, passes, ?_⟩
          intro k hk hkb
          rcases lt_or_eq_of_le (Nat.le_of_lt_succ hkb) with less | rfl
          · exact maximal k hk less
          · exact hb
theorem AuditExtracted.basic {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural) :
    vista.valid = true ∧ 0 < leaders ∧ leaders ≤ candidate ∧ 0 < last ∧
    last ≤ (vista.node vista.bottom).level ∧ 0 < witness.anchor ∧ witness.anchor ≤ last ∧
    flat vista witness.anchor = true ∧
    (∀ r, witness.anchor < r → r ≤ last → flat vista r = false) ∧
    natural.size = (levelNodes vista witness.anchor).length := by
  have opening := evidence.opening
  simp only [Bool.or_eq_false_iff, Bool.not_eq_false', beq_eq_false_iff_ne, decide_eq_false_iff_not,
    not_lt] at opening
  have maximum := find_reverse_range_maximum (flat vista) (last + 1) witness.anchor evidence.anchorFound
  have positive : 0 < witness.anchor := by
    have hf := maximum.2.1
    simp only [flat, Bool.and_eq_true, decide_eq_true_eq] at hf
    exact hf.1.1
  have sizeValues := (solveLinear_sound _ _ _ evidence.solved).2.1
  have sizeNatural := (positiveNaturals_sound _ _ evidence.naturalExact).1
  exact ⟨opening.1.1.1.1, Nat.pos_of_ne_zero opening.1.1.1.2, opening.1.1.2,
    Nat.pos_of_ne_zero opening.1.2, opening.2, positive, Nat.le_of_lt_succ maximum.1,
    maximum.2.1, fun r hr hl => maximum.2.2 r hr (Nat.lt_succ_of_le hl),
    sizeNatural.trans sizeValues⟩
theorem AuditExtracted.accepted {vista : Vista} {leaders candidate last : Nat}
    {witness : AuditWitness} {values : Array ℚ} {natural : Array Nat}
    (evidence : AuditExtracted vista leaders candidate last witness values natural) :
    audit? vista leaders candidate last = some witness := by
  rcases witness with ⟨anchor, weights⟩
  have flow := evidence.flowCheck
  have suffix := evidence.suffixCheck
  simp only [audit_unfold, evidence.opening, Bool.false_eq_true, if_false, evidence.leaderSeen,
    evidence.bounded, evidence.childrenPresent, Bool.not_true, evidence.anchorFound]
  dsimp only [bind, pure]
  simp only [Option.bind_some, evidence.solved, evidence.naturalExact, evidence.total, bne_self_eq_false,
    ← evidence.weights, flow, suffix, Bool.not_true, Bool.false_eq_true, if_false]
end Counting.Executable
end
section
namespace Counting.StackMachine.AnchorLeader
open Routine EncodingPrograms AnchorCoefficient
set_option backward.isDefEq.respectTransparency false
abbrev choose : Routine 32 := branchRoutine 25
  (prepend 22 (Encoding.rational.encode 1)) (prepend 22 (Encoding.rational.encode 0))
abbrev cleanup : Routine 32 := sequence (clear 24) (sequence (clear 26) (clear 27))
abbrev arithmetic : Routine 32 := sequence choose cleanup
abbrev calculate : Routine 32 := sequence readNode (sequence findCount arithmetic)
def value (node : Executable.Node) : Rat := if node.leader then 1 else 0
theorem choose_executes (input query level parent degree count : List Bool) (leader : Bool) :
    ∃ time ≤ 15,
      Executes choose (file input query [] level parent [leader] degree count [] []) time
        (file input query (Encoding.rational.encode (if leader then 1 else 0)) level parent [] degree count [] []) := by
  let before := file input query [] level parent [leader] degree count [] []
  let ready := file input query [] level parent [] degree count [] []
  have reset : Function.update before 25 []=ready := by funext r;fin_cases r <;> simp [before,ready,file]
  have emit (number : Rat) := prepend_executes (22:Fin 34) (Encoding.rational.encode number) ready
  have output (number : Rat) : Function.update ready 22 (Encoding.rational.encode number++ready 22)=
      file input query (Encoding.rational.encode number) level parent [] degree count [] [] := by
    funext r;fin_cases r <;> simp [ready,file]
  cases leader with
  | true =>
    have emitted := emit 1
    rw [output] at emitted
    have run := branch_executes_true (25:Fin 34) (prepend 22 (Encoding.rational.encode 1))
      (prepend 22 (Encoding.rational.encode 0)) before _ [] _ rfl (by rw [reset];exact emitted)
    exact ⟨15,by rfl,run⟩
  | false =>
    have emitted := emit 0
    rw [output] at emitted
    have run := branch_executes_false (25:Fin 34) (prepend 22 (Encoding.rational.encode 1))
      (prepend 22 (Encoding.rational.encode 0)) before _ [] _ rfl (by rw [reset];exact emitted)
    exact ⟨11,by decide,run⟩
theorem cleanup_executes (input query result level parent degree count : List Bool) :
    Executes cleanup (file input query result level parent [] degree count [] [])
      (parent.length+degree.length+count.length+5)
      (file input query result level [] [] [] [] [] []) := by
  have a := clear_executes (24:Fin 34) (file input query result level parent [] degree count [] [])
  have as' : Function.update (file input query result level parent [] degree count [] []) 24 []=
      file input query result level [] [] degree count [] [] := by funext r;fin_cases r <;> simp [file]
  rw [as'] at a
  have b := clear_executes (26:Fin 34) (file input query result level [] [] degree count [] [])
  have bs : Function.update (file input query result level [] [] degree count [] []) 26 []=
      file input query result level [] [] [] count [] [] := by funext r;fin_cases r <;> simp [file]
  rw [bs] at b
  have c := clear_executes (27:Fin 34) (file input query result level [] [] [] count [] [])
  have cs : Function.update (file input query result level [] [] [] count [] []) 27 []=
      file input query result level [] [] [] [] [] [] := by funext r;fin_cases r <;> simp [file]
  rw [cs] at c
  change Executes _ _ (parent.length+1) _ at a
  change Executes _ _ (degree.length+1) _ at b
  change Executes _ _ (count.length+1) _ at c
  convert a.sequence (b.sequence c) using 1
  omega
theorem calculate_executes (node : Executable.Node) (query : Nat) (suffix : List Bool) :
    ∃ time ≤ 10000*((Encoding.node.encode node++suffix).length+query.size+1)^3,
      Executes calculate (file (Encoding.node.encode node++suffix) query.bits [] [] [] [] [] [] [] []) time
        (file suffix query.bits (Encoding.rational.encode (value node)) node.level.bits [] [] [] [] [] []) := by
  obtain ⟨readTime,readBound,a⟩ := readNode_executes node query suffix []
  obtain ⟨findTime,findBound,b⟩ := findCount_executes node query suffix []
  obtain ⟨chooseTime,chooseBound,c⟩ := choose_executes suffix query.bits node.level.bits
    (DagValidation.parentCode node).bits node.degree.bits (Executable.countFrom node query).bits node.leader
  have d := cleanup_executes suffix query.bits (Encoding.rational.encode (value node)) node.level.bits
    (DagValidation.parentCode node).bits node.degree.bits (Executable.countFrom node query).bits
  have composed := a.sequence (b.sequence (c.sequence d))
  refine ⟨_,?_,composed⟩
  have incoming : ((Encoding.list AnchorFind.edgeCodec).encode node.incoming++suffix).length ≤
      (Encoding.node.encode node++suffix).length := by
    change ((Encoding.list AnchorFind.edgeCodec).encode node.incoming++suffix).length ≤
      ((Encoding.natural.encode node.level++(Encoding.natural.encode (DagValidation.parentCode node)++
        ([node.leader]++(Encoding.natural.encode node.degree++
          (Encoding.list AnchorFind.edgeCodec).encode node.incoming))))++suffix).length
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  have parent : (DagValidation.parentCode node).size ≤ (Encoding.node.encode node).length := by
    rw [Encoding.node_length];unfold Encoding.nodeBits DagValidation.parentCode;omega
  have degree := Encoding.degreeBits_le_node node
  have count := Encoding.redBits_le_node node query
  rw [←Encoding.node_length] at degree count
  let size := (Encoding.node.encode node++suffix).length+query.size+1
  have findRaised : findTime ≤ 5000*size^3 := findBound.trans (by dsimp only [size];gcongr)
  have linear : size ≤ size^3 := Nat.le_self_pow (by decide) _
  have positive : 1 ≤ size^3 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
  change _ ≤ 10000*size^3
  dsimp only [size] at findRaised linear positive ⊢
  simp only [Encoding.bits_length,List.length_append] at *
  omega
end Counting.StackMachine.AnchorLeader
end
section
namespace Counting.StackMachine.AnchorLeaderRow
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev file := AnchorRow.file
abbrev select := AnchorRow.select
abbrev calculate : Routine 38 := relocate AnchorLeader.calculate AnchorRow.coefficientRoles
abbrev item : Routine 38 := sequence calculate (sequence select (clear 23))
abbrev word (node : Executable.Node) (_query : Nat) :=
  Encoding.rational.encode (AnchorLeader.value node)
theorem word_length (node : Executable.Node) (query : Nat) : (word node query).length ≤ 7 := by
  unfold word AnchorLeader.value
  split <;> decide
theorem calculate_executes (node : Executable.Node) (query : Nat)
    (suffix anchor reversed width counter : List Bool) :
    ∃ time ≤ 10000*((Encoding.node.encode node++suffix).length+query.size+1)^3,
      Executes calculate
        (file (Encoding.node.encode node++suffix) query.bits anchor [] [] reversed width counter []) time
        (file suffix query.bits anchor (word node query) node.level.bits reversed width counter []) := by
  obtain ⟨time,bounded,ran⟩ := AnchorLeader.calculate_executes node query suffix
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame AnchorLeader.calculate AnchorRow.coefficientRoles _ _ _ _ time _ _ _ ran
  · funext r;fin_cases r <;> simp [file,AnchorRow.file,AnchorCoefficient.file,AnchorRow.coefficientRoles]
  · intro r;fin_cases r <;> simp [file,AnchorRow.file,AnchorCoefficient.file,AnchorRow.coefficientRoles]
  · intro r outside
    have n0 : r≠0 := by intro h;subst r;exact outside 0 rfl
    have n22 : r≠22 := by intro h;subst r;exact outside 22 rfl
    have n23 : r≠23 := by intro h;subst r;exact outside 23 rfl
    fin_cases r <;> simp_all [file,AnchorRow.file]
def nextReversed (node : Executable.Node) (query anchor : Nat) (reversed : List Bool) : List Bool :=
  if node.level=anchor then (Encoding.frame (word node query)).reverse++reversed else reversed
def nextWidth (node : Executable.Node) (anchor : Nat) (width : List Bool) : List Bool :=
  if node.level=anchor then true::width else width
theorem select_file (node : Executable.Node) (query anchor : Nat)
    (input reversed width counter : List Bool) :
    ∃ time ≤ 6*(node.level.size+anchor.size)+9*(word node query).length+30,
      Executes select (file input query.bits anchor.bits (word node query) node.level.bits reversed width counter [])
        time (file input query.bits anchor.bits [] node.level.bits
          (nextReversed node query anchor reversed) (nextWidth node anchor width) counter []) := by
  let store := file input query.bits anchor.bits (word node query) node.level.bits reversed width counter []
  obtain ⟨time,bounded,ran⟩ := AnchorRow.select_executes store rfl rfl rfl rfl rfl rfl
  change time ≤ 6*(node.level.bits.length+anchor.bits.length)+9*(word node query).length+30 at bounded
  simp only [Encoding.bits_length] at bounded
  refine ⟨time,bounded,?_⟩
  have result : (if store 23=store 34 then
      Function.update (Function.update (Function.update store 22 []) 35
        ((Encoding.frame (store 22)).reverse++store 35)) 36 (true::store 36)
      else Function.update store 22 [])=
      file input query.bits anchor.bits [] node.level.bits
        (nextReversed node query anchor reversed) (nextWidth node anchor width) counter [] := by
    change (if node.level.bits=anchor.bits then _ else _)=_
    simp only [Encoding.bits_injective.eq_iff]
    by_cases eq : node.level=anchor <;>
      simp only [eq,if_pos,if_neg,not_false_eq_true] <;>
      funext r <;> fin_cases r <;> simp [store,file,AnchorRow.file,nextReversed,nextWidth,eq]
  rw [result] at ran
  exact ran
theorem item_executes (node : Executable.Node) (query anchor : Nat)
    (suffix reversed width counter : List Bool) :
    ∃ time ≤ 200000*((Encoding.node.encode node++suffix).length+query.size+anchor.size+1)^3,
      Executes item (file (Encoding.node.encode node++suffix) query.bits anchor.bits [] [] reversed width counter [])
        time (file suffix query.bits anchor.bits [] []
          (nextReversed node query anchor reversed) (nextWidth node anchor width) counter []) := by
  obtain ⟨firstTime,firstBound,firstRun⟩ := calculate_executes node query suffix anchor.bits reversed width counter
  obtain ⟨secondTime,secondBound,secondRun⟩ := select_file node query anchor suffix reversed width counter
  have cleanup := clear_executes (23:Fin 40)
    (file suffix query.bits anchor.bits [] node.level.bits
      (nextReversed node query anchor reversed) (nextWidth node anchor width) counter [])
  have cleanupStore : Function.update
      (file suffix query.bits anchor.bits [] node.level.bits
        (nextReversed node query anchor reversed) (nextWidth node anchor width) counter []) 23 []=
      file suffix query.bits anchor.bits [] []
        (nextReversed node query anchor reversed) (nextWidth node anchor width) counter [] := by
    funext r;fin_cases r <;> simp [file,AnchorRow.file]
  rw [cleanupStore] at cleanup
  change Executes _ _ (node.level.bits.length+1) _ at cleanup
  simp only [Encoding.bits_length] at cleanup
  have composed := firstRun.sequence (secondRun.sequence cleanup)
  refine ⟨firstTime+1+(secondTime+1+(node.level.size+1)),?_,?_⟩
  · have label : node.level.size ≤ (Encoding.node.encode node).length := by
      rw [Encoding.node_length];unfold Encoding.nodeBits;omega
    have length := word_length node query
    let size := (Encoding.node.encode node++suffix).length+query.size+anchor.size+1
    have first : firstTime ≤ 10000*size^3 := firstBound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [size];omega) 3))
    have linear : size ≤ size^3 := Nat.le_self_pow (by decide) _
    have positive : 1 ≤ size^3 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
    change _ ≤ 200000*size^3
    dsimp only [size] at first linear positive ⊢
    simp only [List.length_append] at *
    omega
  · exact composed
end Counting.StackMachine.AnchorLeaderRow
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RationalArithmetic
open Routine
theorem rationalEquality_executes (extra : Nat) (roles : Fin 6 ↪ Fin (extra+6))
    (store : Fin (extra+6) → List Bool) (left right : Rat)
    (leftValue : store (roles 0)=Encoding.rational.encode left)
    (rightValue : store (roles 1)=Encoding.rational.encode right)
    (leftEmpty : store (roles 3)=[]) (rightEmpty : store (roles 4)=[])
    (workEmpty : store (roles 5)=[]) :
    Executes (Compare.preservingEquality extra roles) store
      (Compare.preservingCost (Encoding.rational.encode left) (Encoding.rational.encode right))
      (Function.update store (roles 2) (decide (left=right)::store (roles 2))) := by
  have compared := Compare.preservingEquality_executes extra roles store leftEmpty rightEmpty workEmpty
  simpa only [leftValue,rightValue,Encoding.rational_injective.eq_iff] using compared
theorem rationalEquality_cost (left right : Rat) :
    Compare.preservingCost (Encoding.rational.encode left) (Encoding.rational.encode right) ≤
      12*(left.num.natAbs.size+left.den.size+right.num.natAbs.size+right.den.size)+47 := by
  have bounded := Compare.preservingCost_le (Encoding.rational.encode left) (Encoding.rational.encode right)
  rw [Encoding.rational_length,Encoding.rational_length] at bounded
  omega
theorem rational_nat_encode (value : Nat) :
    Encoding.rational.encode (value:Rat) =
      false::(Encoding.natural.encode value++Encoding.natural.encode 1) := by
  simp [Encoding.rational_encode,Encoding.integer_encode,Encoding.negative]
def castNatural (extra : Nat) (source target temporary : Fin (extra+3)) : Routine (extra+1) :=
  sequence (prepend target (Encoding.natural.encode 1))
    (sequence (Normalize.formatRoutine extra source target temporary) (pushBit target false))
theorem castNatural_executes (extra : Nat) (source target temporary : Fin (extra+3))
    (distinct : source ≠ target) (sourceTemp : source ≠ temporary) (targetTemp : target ≠ temporary)
    (store : Fin (extra+3) → List Bool) (empty : store temporary=[]) :
    Executes (castNatural extra source target temporary) store (Normalize.formatCost (store source)+9)
      (Function.update (Function.update store source []) target
        (Encoding.rational.encode (Encoding.value (store source):Rat)++store target)) := by
  let middle := Function.update store target (Encoding.natural.encode 1++store target)
  have header := prepend_executes target (Encoding.natural.encode 1) store
  change Executes (prepend target (Encoding.natural.encode 1)) store 6 middle at header
  have formatted := Normalize.format_executes extra source target temporary distinct sourceTemp targetTemp middle
    (by simp [middle,Function.update_of_ne targetTemp.symm,empty])
  have middleSource : middle source=store source := by simp [middle,Function.update_of_ne distinct]
  have middleTarget : middle target=Encoding.natural.encode 1++store target := by simp [middle]
  rw [middleSource,middleTarget] at formatted
  let payload := Encoding.natural.encode (Encoding.value (store source))++Encoding.natural.encode 1++store target
  let finish := Function.update (Function.update store source []) target payload
  have formattedStore : Function.update (Function.update middle source []) target
      (Encoding.natural.encode (Encoding.value (store source))++(Encoding.natural.encode 1++store target)) = finish := by
    funext r
    by_cases atSource : r=source
    · subst r; simp [finish,middle,distinct]
    · by_cases atTarget : r=target
      · subst r; simp [finish,payload,List.append_assoc]
      · simp [finish,middle,Function.update_of_ne,atSource,atTarget]
  rw [formattedStore] at formatted
  have sign := pushBit_executes target false finish
  have finalStore : Function.update finish target (false::finish target) =
      Function.update (Function.update store source []) target
        (Encoding.rational.encode (Encoding.value (store source):Rat)++store target) := by
    simp only [finish,Function.update_self,Function.update_idem,rational_nat_encode,List.cons_append]
    rfl
  rw [finalStore] at sign
  have combined := header.sequence (formatted.sequence sign)
  simpa only [castNatural,show 6+1+(Normalize.formatCost (store source)+1+1)=
    Normalize.formatCost (store source)+9 by omega] using combined
theorem castNatural_cost (payload : List Bool) : Normalize.formatCost payload+9 ≤ 5*payload.length+13 := by
  have := Normalize.formatCost_le payload
  omega
end Counting.StackMachine.RationalArithmetic
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open Counting.Executable
open DirectedCounting.GaussianGeneratorCompleteness
open scoped BigOperators Matrix
theorem integer_solution_quotient (n : Nat) (A : Matrix (Fin n) (Fin n) ℤ)
    (b : Fin n → ℤ) (x : Fin n → ℚ) (nonzero : A.det ≠ 0)
    (solves : A.map (Int.cast : ℤ → ℚ) *ᵥ x = fun i => (b i : ℚ)) (i : Fin n) :
    x i = ((A.updateCol i b).det : ℚ) / (A.det : ℚ) := by
  let AQ := A.map (Int.cast : ℤ → ℚ)
  have transformed := congrArg (fun v => AQ.adjugate *ᵥ v) solves
  change AQ.adjugate *ᵥ (AQ *ᵥ x) = AQ.adjugate *ᵥ (fun j => (b j : ℚ)) at transformed
  rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec,
    Matrix.one_mulVec, ← Matrix.cramer_eq_adjugate_mulVec] at transformed
  have component := congrFun transformed i
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cramer_apply] at component
  have updated : AQ.updateCol i (fun j => (b j : ℚ)) =
      (A.updateCol i b).map (Int.cast : ℤ → ℚ) := by
    ext r c
    simp [AQ, Matrix.updateCol_apply]
  rw [updated, ← Int.cast_det (A.updateCol i b)] at component
  change (A.map (Int.cast : ℤ → ℚ)).det * x i = _ at component
  rw [← Int.cast_det A] at component
  apply (eq_div_iff (by exact_mod_cast nonzero : (A.det : ℚ) ≠ 0)).mpr
  simpa only [mul_comm] using component
theorem integer_solution_bits (n M : Nat) (A : Matrix (Fin n) (Fin n) ℤ)
    (b : Fin n → ℤ) (x : Fin n → ℚ) (nonzero : A.det ≠ 0)
    (solves : A.map (Int.cast : ℤ → ℚ) *ᵥ x = fun i => (b i : ℚ))
    (coeffBound : ∀ i j, (A i j).natAbs ≤ M)
    (rhsBound : ∀ i, (b i).natAbs ≤ M) (i : Fin n) :
    (x i).num.natAbs.size + (x i).den.size ≤ 2*(n*(n.size+M.size)+1) := by
  rw [integer_solution_quotient n A b x nonzero solves i]
  apply minor_quotient_bits n M (A.updateCol i b) A _ coeffBound nonzero
  intro r c
  by_cases same : c = i
  · subst c
    simpa only [Matrix.updateCol_self] using rhsBound r
  · simpa only [Matrix.updateCol_ne same] using coeffBound r c
theorem accepted_normal_det_ne_zero (width : Nat) (rows : List Equation)
    (result : Array ℚ) (accepted : solveLinear? width rows = some result) :
    (normalSystem width rows).coeff.det ≠ 0 := by
  obtain ⟨_, _, satisfies⟩ := solveLinear_sound width rows result accepted
  have injective := rowMatrix_injective_of_unique width rows (arrayVector width result) satisfies
    (fun y hy => solveLinear_unique width rows result accepted y hy)
  have gram : Function.Injective (normalSystem width rows).coeff.mulVec := by
    rw [normalSystem_coeff]
    exact (gram_injective_iff _).mpr injective
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp gram)).ne_zero
theorem solveLinear_output_bits (width : Nat) (rows : List Equation) (M : Nat)
    (result : Array ℚ) (accepted : solveLinear? width rows = some result)
    (coeff : ∀ r i, (rowMatrix width rows r i).den = 1 ∧
      (rowMatrix width rows r i).num.natAbs ≤ M)
    (rhs : ∀ r, (rowRhs rows r).den = 1 ∧ (rowRhs rows r).num.natAbs ≤ M)
    (i : Fin width) :
    (arrayVector width result i).num.natAbs.size + (arrayVector width result i).den.size ≤
      2 * (width * (width.size + rows.length.size + 2*M.size + 1) + 1) := by
  have coefficient := normal_coeff_cast width rows (fun r i => (coeff r i).1)
  have vector := normal_rhs_cast width rows (fun r i => (coeff r i).1) (fun r => (rhs r).1)
  have nonzero := accepted_normal_det_ne_zero width rows result accepted
  rw [coefficient, ← Int.cast_det] at nonzero
  have nonzeroInt : (integerNormalCoeff width rows).det ≠ 0 := by exact_mod_cast nonzero
  obtain ⟨_, _, original⟩ := solveLinear_sound width rows result accepted
  have solves := normal_satisfies width rows (arrayVector width result) original
  change (normalSystem width rows).coeff *ᵥ _ = (normalSystem width rows).rhs at solves
  rw [coefficient, vector] at solves
  obtain ⟨left, right⟩ := integer_normal_bounds width rows M
    (fun r i => (coeff r i).2) (fun r => (rhs r).2)
  have bounded := integer_solution_bits width (rows.length*M^2)
    (integerNormalCoeff width rows) (integerNormalRhs width rows) (arrayVector width result)
    nonzeroInt solves left right i
  have envelope := normal_envelope_bits rows.length M
  apply bounded.trans
  apply Nat.mul_le_mul_left 2
  apply Nat.add_le_add_right
  apply Nat.mul_le_mul_left width
  omega
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem
open scoped BigOperators Matrix
variable {q : Nat}
abbrev Augmented (q : Nat) (R : Type) := Matrix (Fin q) (Option (Fin q)) R
def augmented (system : RationalSystem q) : Augmented q ℚ :=
  fun row column => match column with | none => system.rhs row | some col => system.coeff row col
def integralSystem (original : Augmented q ℤ) : RationalSystem q :=
  ⟨fun i j => (original i (some j) : ℚ), fun i => (original i none : ℚ)⟩
theorem augmented_integral (original : Augmented q ℤ) :
    augmented (integralSystem original) = original.map (Int.cast : ℤ → ℚ) := by
  ext row column
  cases column <;> rfl
theorem augmented_applyRowOp (system : RationalSystem q) (op : RowOp q) (column : Option (Fin q)) :
    (fun row => augmented (system.applyRowOp op) row column) =
      op.transform (fun row => augmented system row column) := by cases column <;> rfl
def integerBasis (original : Augmented q ℤ) (permutation : Fin q → Fin q) (frontier : Nat) :
    Matrix (Fin q) (Fin q) ℤ :=
  fun row col => if col.val < frontier then original (permutation row) (some col)
    else if row = col then 1 else 0
structure BasisInvariant (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (frontier : Nat) (system : RationalSystem q) : Prop where
  nonsingular : (integerBasis original permutation frontier).det ≠ 0
  representation : (integerBasis original permutation frontier).map (Int.cast : ℤ → ℚ) * augmented system =
    (original.submatrix permutation id).map (Int.cast : ℤ → ℚ)
theorem integerBasis_zero (original : Augmented q ℤ) (permutation : Fin q → Fin q) :
    integerBasis original permutation 0 = 1 := by ext row col; simp [integerBasis, Matrix.one_apply]
theorem basis_initial (original : Augmented q ℤ) : BasisInvariant original id 0 (integralSystem original) := by
  constructor
  · rw [integerBasis_zero, Matrix.det_one]
    exact one_ne_zero
  · rw [integerBasis_zero, augmented_integral]
    simp
theorem integerBasis_bound (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (frontier M : Nat) (bounded : ∀ i c, (original i c).natAbs ≤ M) (i j : Fin q) :
    (integerBasis original permutation frontier i j).natAbs ≤ max M 1 := by
  by_cases earlier : j.val < frontier
  · simpa only [integerBasis, earlier, if_true] using
      (bounded (permutation i) (some j)).trans (le_max_left M 1)
  · by_cases diagonal : i = j
    · simp only [integerBasis, earlier, if_false, diagonal, if_true, Int.natAbs_one]
      exact le_max_right _ _
    · simp only [integerBasis, earlier, diagonal, if_false, Int.natAbs_zero, Nat.zero_le]
theorem BasisInvariant.column_equation (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (frontier : Nat) (system : RationalSystem q) (invariant : BasisInvariant original permutation frontier system)
    (column : Option (Fin q)) :
    (integerBasis original permutation frontier).map (Int.cast : ℤ → ℚ) *ᵥ
      (fun row => augmented system row column) = fun row => (original (permutation row) column : ℚ) := by
  funext row
  exact congrFun (congrFun invariant.representation row) column
theorem BasisInvariant.entry_bits (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (frontier : Nat) (system : RationalSystem q) (invariant : BasisInvariant original permutation frontier system)
    (M : Nat) (bounded : ∀ i c, (original i c).natAbs ≤ M)
    (row : Fin q) (column : Option (Fin q)) :
    (augmented system row column).num.natAbs.size + (augmented system row column).den.size ≤
      2 * (q * (q.size + (max M 1).size) + 1) := by
  exact integer_solution_bits q (max M 1) (integerBasis original permutation frontier)
    (fun i => original (permutation i) column) (fun i => augmented system i column)
    invariant.nonsingular (invariant.column_equation original permutation frontier system column)
    (integerBasis_bound original permutation frontier M bounded)
    (fun i => (bounded (permutation i) column).trans (le_max_left _ _)) row
def pivotColumnMatrix (pivot : Fin q) (column : Fin q → ℚ) : Matrix (Fin q) (Fin q) ℚ :=
  (1 : Matrix (Fin q) (Fin q) ℚ).updateCol pivot column
theorem pivotColumnMatrix_det (pivot : Fin q) (column : Fin q → ℚ) :
    (pivotColumnMatrix pivot column).det = column pivot := by
  change Matrix.cramer (1 : Matrix (Fin q) (Fin q) ℚ) column pivot = _
  rw [Matrix.cramer_eq_adjugate_mulVec, Matrix.adjugate_one, Matrix.one_mulVec]
theorem pivotColumnMatrix_mulVec (pivot : Fin q) (column vector : Fin q → ℚ) (row : Fin q) :
    (pivotColumnMatrix pivot column *ᵥ vector) row =
      if row = pivot then column row * vector pivot else vector row + column row * vector pivot := by
  classical
  change (∑ j, pivotColumnMatrix pivot column row j * vector j) = _
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ pivot)]
  have term : pivotColumnMatrix pivot column row pivot = column row := by simp [pivotColumnMatrix]
  rw [term]
  have remainder : (∑ j ∈ Finset.univ.erase pivot, pivotColumnMatrix pivot column row j * vector j) =
      if row = pivot then 0 else vector row := by
    by_cases equal : row = pivot
    · subst row
      rw [if_pos rfl]
      apply Finset.sum_eq_zero
      intro j member
      have ne := (Finset.mem_erase.mp member).1
      simp [pivotColumnMatrix, ne, Ne.symm ne]
    · rw [if_neg equal]
      simp only [pivotColumnMatrix, Matrix.updateCol_apply, Matrix.one_apply]
      have reduce : ∀ j ∈ Finset.univ.erase pivot,
          (if j = pivot then column row else if row = j then 1 else 0) * vector j =
            if j = row then vector row else 0 := by
        intro j member
        have ne := (Finset.mem_erase.mp member).1
        by_cases same : j = row
        · subst j; simp [equal]
        · simp [ne, same, Ne.symm same]
      rw [Finset.sum_congr rfl reduce]
      simp [equal]
  rw [remainder]
  split_ifs <;> ring
def pivotResult (system : RationalSystem q) (pivot : Fin q) : RationalSystem q where
  coeff row col := if row = pivot then system.coeff pivot col / system.coeff pivot pivot
    else system.coeff row col - system.coeff row pivot * (system.coeff pivot col / system.coeff pivot pivot)
  rhs row := if row = pivot then system.rhs pivot / system.coeff pivot pivot
    else system.rhs row - system.coeff row pivot * (system.rhs pivot / system.coeff pivot pivot)
theorem augmented_pivotResult (system : RationalSystem q) (pivot row : Fin q) (column : Option (Fin q)) :
    augmented (pivotResult system pivot) row column =
      if row = pivot then augmented system pivot column / system.coeff pivot pivot
      else augmented system row column - system.coeff row pivot * (augmented system pivot column / system.coeff pivot pivot) := by
  cases column <;> rfl
theorem pivotResult_equation (system : RationalSystem q) (pivot : Fin q)
    (nonzero : system.coeff pivot pivot ≠ 0) :
    pivotColumnMatrix pivot (fun row => system.coeff row pivot) * augmented (pivotResult system pivot) =
      augmented system := by
  ext row column
  change (pivotColumnMatrix pivot (fun row => system.coeff row pivot) *ᵥ
    (fun row => augmented (pivotResult system pivot) row column)) row = _
  rw [pivotColumnMatrix_mulVec, augmented_pivotResult, augmented_pivotResult]
  by_cases equal : row = pivot
  · subst row
    simp only [if_true]
    field_simp
  · simp only [equal, if_false, if_true]
    ring
end Counting.GaussianBits
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.GaussianBits
open DirectedCounting.VerifiedGaussianAnchorSolver
open RationalSystem
open scoped BigOperators Matrix
variable {q : Nat}
theorem integerBasis_pivot (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (system : RationalSystem q) (pivot : Fin q)
    (invariant : BasisInvariant original permutation pivot.val system) :
    (integerBasis original permutation (pivot.val+1)).map (Int.cast : ℤ → ℚ) =
      (integerBasis original permutation pivot.val).map (Int.cast : ℤ → ℚ) *
        pivotColumnMatrix pivot (fun row => system.coeff row pivot) := by
  have column := invariant.column_equation original permutation pivot.val system (some pivot)
  change (integerBasis original permutation pivot.val).map (Int.cast : ℤ → ℚ) *ᵥ
    (fun row => system.coeff row pivot) = (fun row => (original (permutation row) (some pivot) : ℚ)) at column
  rw [pivotColumnMatrix, Matrix.mul_updateCol, Matrix.mul_one, column]
  ext row col
  by_cases equal : col = pivot
  · subst col
    simp [integerBasis]
  · have earlier : col.val < pivot.val+1 ↔ col.val < pivot.val := by
      have unequal : col.val ≠ pivot.val := fun eq => equal (Fin.ext eq)
      omega
    simp only [Matrix.map_apply, integerBasis, earlier, Matrix.updateCol_ne equal]
theorem BasisInvariant.pivot (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (system : RationalSystem q) (pivot : Fin q)
    (invariant : BasisInvariant original permutation pivot.val system)
    (nonzero : system.coeff pivot pivot ≠ 0) :
    BasisInvariant original permutation (pivot.val+1) (pivotResult system pivot) := by
  constructor
  · have rational : ((integerBasis original permutation (pivot.val+1)).map (Int.cast : ℤ → ℚ)).det ≠ 0 := by
      rw [integerBasis_pivot original permutation system pivot invariant, Matrix.det_mul,
        ← Int.cast_det, pivotColumnMatrix_det]
      exact mul_ne_zero (by exact_mod_cast invariant.nonsingular) nonzero
    rw [← Int.cast_det] at rational
    exact_mod_cast rational
  · rw [integerBasis_pivot original permutation system pivot invariant, Matrix.mul_assoc,
      pivotResult_equation system pivot nonzero, invariant.representation]
theorem swap_preserves_frontier (pivot row : Fin q) (frontier : Nat)
    (pivotAfter : frontier ≤ pivot.val) (rowAfter : frontier ≤ row.val) (col : Fin q) :
    (Equiv.swap pivot row col).val < frontier ↔ col.val < frontier := by
  by_cases first : col = pivot
  · subst col
    simp only [Equiv.swap_apply_left]
    omega
  · by_cases second : col = row
    · subst col
      simp only [Equiv.swap_apply_right]
      omega
    · rw [Equiv.swap_apply_of_ne_of_ne first second]
theorem integerBasis_swap (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (frontier : Nat) (pivot row : Fin q)
    (pivotAfter : frontier ≤ pivot.val) (rowAfter : frontier ≤ row.val) :
    integerBasis original (permutation ∘ Equiv.swap pivot row) frontier =
      (integerBasis original permutation frontier).submatrix (Equiv.swap pivot row) (Equiv.swap pivot row) := by
  ext i j
  simp only [integerBasis, Function.comp_apply, Matrix.submatrix_apply,
    swap_preserves_frontier pivot row frontier pivotAfter rowAfter j]
  by_cases earlier : j.val < frontier
  · have first : j ≠ pivot := by intro eq; subst j; omega
    have second : j ≠ row := by intro eq; subst j; omega
    simp only [earlier, if_true, Equiv.swap_apply_of_ne_of_ne first second]
  · simp only [earlier, if_false, (Equiv.swap pivot row).injective.eq_iff]
theorem augmented_swap (system : RationalSystem q) (pivot row : Fin q) :
    augmented (system.applyRowOp (.swap pivot row)) =
      (augmented system).submatrix (Equiv.swap pivot row) id := by
  ext i column
  have columnEquation := congrFun (augmented_applyRowOp system (.swap pivot row) column) i
  rw [columnEquation]
  simp only [RowOp.transform, Matrix.submatrix_apply, id_eq, Equiv.swap_apply_def]
  split_ifs <;> rfl
theorem BasisInvariant.swap (original : Augmented q ℤ) (permutation : Fin q → Fin q)
    (frontier : Nat) (system : RationalSystem q) (pivot row : Fin q)
    (invariant : BasisInvariant original permutation frontier system)
    (pivotAfter : frontier ≤ pivot.val) (rowAfter : frontier ≤ row.val) :
    BasisInvariant original (permutation ∘ Equiv.swap pivot row) frontier
      (system.applyRowOp (.swap pivot row)) := by
  constructor
  · rw [integerBasis_swap original permutation frontier pivot row pivotAfter rowAfter,
      Matrix.det_submatrix_equiv_self]
    exact invariant.nonsingular
  · rw [integerBasis_swap original permutation frontier pivot row pivotAfter rowAfter, augmented_swap]
    change ((integerBasis original permutation frontier).map (Int.cast : ℤ → ℚ)).submatrix
        (Equiv.swap pivot row) (Equiv.swap pivot row) *
        (augmented system).submatrix (Equiv.swap pivot row) id = _
    rw [Matrix.submatrix_mul_equiv, invariant.representation]
    rfl
end Counting.GaussianBits
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
abbrev prepareDown : Routine 42 := sequence (clear 18)
  (sequence (clear 36) (sequence (ofProgram (ListPrograms.copyProgram 41 40 36 43))
    (sequence (ofProgram (ListPrograms.copyProgram 41 42 22 43))
      (sequence (clear 30) (move 41 41 39 43)))))
def downSetupStore (store : Store 42) (anchor nodes : Nat) : Store 42 :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update store 18 []) 36 (List.replicate nodes true)) 22 anchor.bits) 30 []) 41 []) 39
      (List.replicate anchor true)
theorem prepareDown_executes (store : Store 42) (anchor nodes : Nat)
    (oldIndex : (store 18).length=nodes) (count : store 40=List.replicate nodes true)
    (parameter : store 42=anchor.bits) (query : store 30=anchor.bits)
    (rounds : store 41=List.replicate anchor true)
    (e22 : store 22=[]) (e39 : store 39=[]) (e43 : store 43=[]) :
    Executes prepareDown store (6*nodes+(store 36).length+6*anchor.size+6*anchor+16)
      (downSetupStore store anchor nodes) := by
  have a := clear_executes (18:Fin 44) store
  rw [oldIndex] at a
  let first := Function.update store 18 []
  have b := clear_executes (36:Fin 44) first
  have inputAt : first 36=store 36 := by simp [first]
  rw [inputAt] at b
  let cleared := Function.update first 36 []
  have c := copy_executes 41 (40:Fin 44) 36 43 (by decide) (by decide) (by decide) cleared
    (by simp [cleared,first,e43])
  have countAt : cleared 40=List.replicate nodes true := by simp [cleared,first,count]
  have emptyAt : cleared 36=[] := by simp [cleared]
  rw [countAt,emptyAt,List.append_nil,List.length_replicate] at c
  let counted := Function.update first 36 (List.replicate nodes true)
  have cs : Function.update cleared 36 (List.replicate nodes true)=counted := by simp only [cleared,Function.update_idem,counted]
  rw [cs] at c
  have d := copy_executes 41 (42:Fin 44) 22 43 (by decide) (by decide) (by decide) counted
    (by simp [counted,first,e43])
  have anchorAt : counted 42=anchor.bits := by simp [counted,first,parameter]
  have targetAt : counted 22=[] := by simp [counted,first,e22]
  rw [anchorAt,targetAt,List.append_nil,Encoding.bits_length] at d
  let leveled := Function.update counted 22 anchor.bits
  have e := clear_executes (30:Fin 44) leveled
  have queryAt : leveled 30=anchor.bits := by simp [leveled,counted,first,query]
  rw [queryAt,Encoding.bits_length] at e
  let ready := Function.update leveled 30 []
  have f := move_executes 41 (41:Fin 44) 39 43 (by decide) (by decide) (by decide) ready
    (by simp [ready,leveled,counted,first,e43])
  have sourceAt : ready 41=List.replicate anchor true := by simp [ready,leveled,counted,first,rounds]
  have targetEmpty : ready 39=[] := by simp [ready,leveled,counted,first,e39]
  rw [sourceAt,targetEmpty,List.append_nil,List.length_replicate] at f
  have fs : Function.update (Function.update ready 39 (List.replicate anchor true)) 41 []=
      downSetupStore store anchor nodes := by
    funext i
    by_cases i39 : i=39 <;> by_cases i41 : i=41 <;>
      simp [downSetupStore,ready,leveled,counted,first,i39,i41]
  rw [fs] at f
  convert a.sequence (b.sequence (c.sequence (d.sequence (e.sequence f)))) using 1
  omega
end Counting.StackMachine.AuditPropagation
end


