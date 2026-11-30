-- Prove2me | Definitions.hex_1b.hex_2e.Def_ADDN_A02_049
-- name    : ADDN_A02_049
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:39:12.965199+00:00
-- url     : https://prove2.me/theorems/1b2ea6bf-9d68-57d7-8972-7baeebc7a300
-- title:
--   ADDN library part A02_049
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilityOutsideVector`, `Counting.RealizabilityCompactBitGraph`, `Counting.RealizabilityCompactFields`, `Counting.RealizabilityCompactIncidenceTable`, `Counting.StackRealizabilityIncidenceSpec`, `Counting.StackRealizabilityInitialGuards`, `Counting.StackRealizabilityInputBounds`, `Counting.StackRealizabilityInputSyntax`, `Counting.StackRealizabilityBootstrap`, `Counting.DagCanonicalBySize`, `Counting.LabelBoundsBits`, `Counting.CountingSizeEncoding`, `Counting.EncodingNetworkSemantics`, `Counting.NetworkRecognitionParser`, `Counting.NetworkRecognitionLeaderHeader`, `Counting.NetworkVistaInitialHeader`, `Counting.NetworkVistaInitial`, `Counting.EncodingNetworkBounds`, `Counting.EncodingNetworkViews`, `Counting.EncodingNetworkProperties`, `Counting.EncodingNetworkWitness`, `Counting.DagRawPhysical`, `Counting.EncodingTabulate`, `Counting.EncodingTabulateBounds`, `Counting.DagRawArray`, `Counting.NetworkVistaArrayRead`, `Counting.NetworkVistaDegreeSpec` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_005`, `Definitions.Def_ADDN_A01_010`, `Definitions.Def_ADDN_A01_020`, `Definitions.Def_ADDN_A01_032`, `Definitions.Def_ADDN_A01_042`, `Definitions.Def_ADDN_A01_051`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_d4.hex_78.Def_ADDN_A01_005
import Definitions.hex_66.hex_48.Def_ADDN_A01_010
import Definitions.hex_6e.hex_14.Def_ADDN_A01_020
import Definitions.hex_6e.hex_2c.Def_ADDN_A01_032
import Definitions.hex_a6.hex_c6.Def_ADDN_A01_042
import Definitions.hex_c2.hex_51.Def_ADDN_A01_051
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def outsideCompareRoles : Fin 6 ↪ Fin 9 := ⟨![0,1,5,6,7,8],by decide⟩
def outsideVector : Routine 7 := sequence (differencePositive 3 outsideCompareRoles)
  (sequence (branchRoutine 5 (pushBit 3 true) (pushBit 3 false))
    (sequence (ofProgram (ListPrograms.copyProgram 6 2 4 6))
      (sequence (discardBit 4) (forEach 4 (pushBit 3 false)))))
theorem outsideVector_executes (store : Store 7) (order visible : Nat)
    (hn : store 0=order.bits) (hv : store 1=visible.bits)
    (e4 : store 4=[]) (e6 : store 6=[]) (e7 : store 7=[]) (e8 : store 8=[]) :
    ∃ time ≤ 40*(order.size+visible.size+(store 2).length+1),
      Executes outsideVector store time
        (Function.update store 3 (List.replicate ((store 2).length-1) false++
          decide (0<order-visible)::store 3)) := by
  let hidden := decide (0<order-visible)
  have comparing := differencePositive_executes 3 outsideCompareRoles store order visible hn hv e6 e7 e8
  let checked := Function.update store 5 (hidden::store 5)
  have pushing : Executes (branchRoutine 5 (pushBit 3 true) (pushBit 3 false)) checked 2
      (Function.update store 3 (hidden::store 3)) := by
    cases value : hidden with
    | false =>
      have run := branch_executes_false (5:Fin 9) (pushBit 3 true) (pushBit 3 false)
        checked (Function.update store 3 (false::store 3)) (store 5) 1
        (by simp [checked,value]) (by simpa [checked,value] using pushBit_executes (3:Fin 9) false store)
      simpa [value] using run
    | true =>
      have run := branch_executes_true (5:Fin 9) (pushBit 3 true) (pushBit 3 false)
        checked (Function.update store 3 (true::store 3)) (store 5) 1
        (by simp [checked,value]) (by simpa [checked,value] using pushBit_executes (3:Fin 9) true store)
      simpa [value] using run
  let selected := Function.update store 3 (hidden::store 3)
  have copying := copy_executes 6 2 4 6 (by decide) (by decide) (by decide) selected
    (by simp [selected,e6])
  have sourceAt : selected 2=store 2 := by simp [selected]
  have counterAt : selected 4=[] := by simp [selected,e4]
  rw [sourceAt,counterAt,List.append_nil] at copying
  let copied := Function.update selected 4 (store 2)
  have discarding := discardBit_executes (4:Fin 9) copied
  have copiedAt : copied 4=store 2 := by simp [copied]
  rw [copiedAt] at discarding
  let ready := Function.update copied 4 (store 2).tail
  have repeating := repeatPushBit_executes (4:Fin 9) 3 (by decide) false ready (store 2).tail (by simp [ready])
  have readyOutput : ready 3=hidden::store 3 := by simp [ready,copied,selected]
  rw [readyOutput,List.length_tail] at repeating
  have final : Function.update (Function.update ready 4 []) 3
      (List.replicate ((store 2).length-1) false++hidden::store 3)=
      Function.update store 3 (List.replicate ((store 2).length-1) false++hidden::store 3) := by
    simp [ready,copied,selected,e4,Function.update_comm (by decide : (4:Fin 9)≠3)]
  rw [final] at repeating
  have compareBound := Binary.preservingCompareCost_le order.bits visible.bits
  simp only [Encoding.bits_length] at compareBound
  have execution := comparing.sequence (pushing.sequence (copying.sequence (discarding.sequence repeating)))
  exact ⟨_,by omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier.CompactGraph
theorem bitCheck_eq (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat)
    (arcs flags : List Bool)
    (arcsExact : ∀ x y : Slot vista,
      BitGraph.bitAt arcs (x.val*(vista.nodes.size+1)+y.val)=arc N vista weights r x y)
    (flagsExact : ∀ x : Slot vista,BitGraph.bitAt flags x.val=active N vista weights r x) :
    BitGraph.check (vista.nodes.size+1) arcs flags=connectedCheck (roundArc N vista weights r) := by
  rw [BitGraph.check_eq]
  have edges : BitGraph.edge (vista.nodes.size+1) arcs=arc N vista weights r := by
    funext x y
    exact arcsExact x y
  have vertices : (fun x : Slot vista=>BitGraph.bitAt flags x.val)=active N vista weights r := by
    funext x
    exact flagsExact x
  rw [edges,vertices]
  exact check_eq N vista weights r
end Counting.RealizabilityVerifier.CompactGraph
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier.CompactGraph
structure Fields (size : Nat) where
  isNew : Fin size → Bool
  isOld : Fin size → Bool
  isOutside : Fin size → Bool
  degreePositive : Fin size → Bool
  leavingPositive : Fin size → Bool
  deficitPositive : Fin size → Bool
  parentMatches : Fin size → Fin size → Bool
  incomingPositive : Fin size → Fin size → Bool
def fieldsActive {size : Nat} (fields : Fields size) (x : Fin size) : Bool :=
  fields.isNew x || fields.isOld x || fields.isOutside x
def fieldsArc {size : Nat} (fields : Fields size) (x y : Fin size) : Bool :=
  (fields.isNew x && fields.isOld y && (fields.parentMatches x y && fields.degreePositive x)) ||
  (fields.isOld x && fields.isNew y && fields.incomingPositive y x) ||
  (fields.isOutside x && fields.isOld y && fields.leavingPositive y) ||
  (fields.isOld x && fields.isOutside y && (fields.leavingPositive x || fields.deficitPositive x))
def actualFields (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat) :
    Fields (vista.nodes.size+1) where
  isNew:=isNew vista r
  isOld:=isOld vista r
  isOutside:=isOutside N vista weights r
  degreePositive x:=decide (0 < (vista.node x.val).degree)
  leavingPositive x:=decide (0 < leaving vista weights r x.val)
  deficitPositive x:=decide (demand vista weights r x.val < supply vista weights r x.val)
  parentMatches x y:=(vista.node x.val).parent==some y.val
  incomingPositive receiver sender:=decide (0 < Executable.countFrom (vista.node receiver.val) sender.val)
@[simp] theorem fieldsActive_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat)
    (x : Slot vista) : fieldsActive (actualFields N vista weights r) x=active N vista weights r x := rfl
@[simp] theorem fieldsArc_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat)
    (x y : Slot vista) : fieldsArc (actualFields N vista weights r) x y=arc N vista weights r x y := rfl
def vectorBits {size : Nat} (field : Fin size → Bool) : List Bool:=List.ofFn field
def matrixBits {size : Nat} (field : Fin size → Fin size → Bool) : List Bool:=
  List.ofFn (fun index : Fin (size*size)=>
    let pair : Fin size×Fin size:=finProdFinEquiv.symm index
    field pair.1 pair.2)
@[simp] theorem vectorBits_length {size : Nat} (field : Fin size → Bool) :
    (vectorBits field).length=size:=List.length_ofFn
@[simp] theorem matrixBits_length {size : Nat} (field : Fin size → Fin size → Bool) :
    (matrixBits field).length=size*size:=List.length_ofFn
@[simp] theorem bitAt_vectorBits {size : Nat} (field : Fin size → Bool) (x : Fin size) :
    BitGraph.bitAt (vectorBits field) x.val=field x := by
  simp [BitGraph.bitAt,vectorBits,x.isLt]
@[simp] theorem bitAt_matrixBits {size : Nat} (field : Fin size → Fin size → Bool) (x y : Fin size) :
    BitGraph.bitAt (matrixBits field) (x.val*size+y.val)=field x y := by
  have position : (finProdFinEquiv (x,y)).val=x.val*size+y.val:=by simp [finProdFinEquiv,Nat.add_comm,Nat.mul_comm]
  rw [←position]
  change BitGraph.bitAt (vectorBits (fun index : Fin (size*size)=>
    field (finProdFinEquiv.symm index).1 (finProdFinEquiv.symm index).2)) (finProdFinEquiv (x,y)).val=_
  rw [bitAt_vectorBits,Equiv.symm_apply_apply]
def fieldsFromBits (size : Nat) (newBits oldBits outsideBits degreeBits leavingBits deficitBits
    parentBits incomingBits : List Bool) : Fields size where
  isNew x:=BitGraph.bitAt newBits x.val
  isOld x:=BitGraph.bitAt oldBits x.val
  isOutside x:=BitGraph.bitAt outsideBits x.val
  degreePositive x:=BitGraph.bitAt degreeBits x.val
  leavingPositive x:=BitGraph.bitAt leavingBits x.val
  deficitPositive x:=BitGraph.bitAt deficitBits x.val
  parentMatches x y:=BitGraph.bitAt parentBits (x.val*size+y.val)
  incomingPositive receiver sender:=BitGraph.bitAt incomingBits (receiver.val*size+sender.val)
theorem fieldsFromBits_tabulated {size : Nat} (fields : Fields size) :
    fieldsFromBits size (vectorBits fields.isNew) (vectorBits fields.isOld)
      (vectorBits fields.isOutside) (vectorBits fields.degreePositive) (vectorBits fields.leavingPositive)
      (vectorBits fields.deficitPositive) (matrixBits fields.parentMatches) (matrixBits fields.incomingPositive)=fields := by
  cases fields
  simp only [fieldsFromBits,bitAt_vectorBits,bitAt_matrixBits]
theorem tabulated_check_eq (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat) :
    BitGraph.check (vista.nodes.size+1) (matrixBits (fieldsArc (actualFields N vista weights r)))
      (vectorBits (fieldsActive (actualFields N vista weights r)))=
        connectedCheck (roundArc N vista weights r) := by
  apply bitCheck_eq
  · intro x y;rw [bitAt_matrixBits,fieldsArc_actual]
  · intro x;rw [bitAt_vectorBits,fieldsActive_actual]
end Counting.RealizabilityVerifier.CompactGraph
end
section
namespace Counting.StackMachine.RealizabilityCheck
open RealizabilityVerifier.CompactGraph
set_option backward.isDefEq.respectTransparency false
theorem incomingRowValues_ofFn (node : Executable.Node) (query count : Nat) :
    incomingRowValues node query count=List.ofFn
      (fun i : Fin count=>decide (0 < Executable.countFrom node (query+i.val))) := by
  induction count generalizing query with
  | zero=>rfl
  | succ count ih=>
    rw [incomingRowValues,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [show query+1+i.val=query+(i.val+1) by omega]
theorem parentRowValues_ofFn (node : Executable.Node) (query count : Nat) :
    parentRowValues node query count=List.ofFn
      (fun i : Fin count=>decide (node.parent=some (query+i.val))) := by
  induction count generalizing query with
  | zero=>rfl
  | succ count ih=>
    rw [parentRowValues,List.ofFn_succ,ih]
    simp only [Fin.val_zero,Nat.add_zero,Fin.val_succ]
    congr 1
    apply congrArg List.ofFn
    funext i
    rw [show query+1+i.val=query+(i.val+1) by omega]
theorem matrixBits_rows {size : Nat} (field : Fin size→Fin size→Bool) :
    matrixBits field=(List.ofFn (fun i=>List.ofFn (field i))).flatten := by
  rw [matrixBits,List.ofFn_mul]
  apply congrArg List.flatten
  apply congrArg List.ofFn
  funext i
  apply congrArg List.ofFn
  funext j
  have encoded : (⟨i.val*size+j.val,by have := i.isLt;have := j.isLt;nlinarith⟩ : Fin (size*size))=
      finProdFinEquiv (i,j) := by
    apply Fin.ext
    simp [finProdFinEquiv,Nat.mul_comm,Nat.add_comm]
  simp only [encoded,Equiv.symm_apply_apply]
theorem incomingMatrixValues_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat) :
    incomingMatrixValues vista.nodes.toList=matrixBits (actualFields N vista weights r).incomingPositive := by
  rw [incomingMatrixValues,matrixBits_rows,List.ofFn_succ']
  simp only [List.concat_eq_append,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,Array.length_toList]
  congr 1
  · simp only [incomingRows,incomingRowValues_ofFn,Nat.zero_add,List.flatMap_def]
    apply congrArg List.flatten
    rw [←List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    simp [actualFields,Executable.Vista.node]
  · rw [←List.ofFn_const]
    apply congrArg List.ofFn
    funext j
    simp [actualFields,Executable.Vista.node,Executable.countFrom]
    rfl
theorem parentMatrixValues_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat) :
    parentMatrixValues vista.nodes.toList=matrixBits (actualFields N vista weights r).parentMatches := by
  rw [parentMatrixValues,matrixBits_rows,List.ofFn_succ']
  simp only [List.concat_eq_append,List.flatten_append,List.flatten_cons,List.flatten_nil,List.append_nil,Array.length_toList]
  congr 1
  · simp only [parentRows,parentRowValues_ofFn,Nat.zero_add,List.flatMap_def]
    apply congrArg List.flatten
    rw [←List.ofFn_getElem_eq_map]
    apply congrArg List.ofFn
    funext i
    apply congrArg List.ofFn
    funext j
    apply Bool.eq_iff_iff.mpr
    simp [actualFields,Executable.Vista.node]
  · rw [←List.ofFn_const]
    apply congrArg List.ofFn
    funext j
    simp [actualFields,Executable.Vista.node]
    change ¬(none : Option Nat)=some j.val
    simp
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open Routine
theorem incidenceMatrix_actual (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (round : Nat)
    (source width : List Bool) (accepted : Bool) (tail suffix : List Bool)
    (input : source=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (counted : width.length=vista.nodes.size) :
    ∃ time ≤ 40000*(source.length+width.length+2)^8,
      Executes incidenceMatrix
        (incidenceTableFile source [] [] [] [] (accepted::tail) width [] []) time
        (Function.update (Function.update
          (incidenceTableFile source [] [] [] [] (accepted::tail) (false::width) [] [])
          0 (RealizabilityVerifier.CompactGraph.matrixBits
            (RealizabilityVerifier.CompactGraph.actualFields N vista weights round).incomingPositive))
          1 (RealizabilityVerifier.CompactGraph.matrixBits
            (RealizabilityVerifier.CompactGraph.actualFields N vista weights round).parentMatches)) := by
  simpa only [incomingMatrixValues_actual N vista weights round,parentMatrixValues_actual N vista weights round]
    using incidenceMatrix_executes vista.nodes.toList source width accepted tail suffix input
      (by simpa only [Array.length_toList] using counted)
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def initialPositiveRoles : Fin 4 ↪ Fin 10:=⟨![2,4,5,6],by decide⟩
def initialOrderRoles : Fin 6 ↪ Fin 10:=⟨![2,3,4,5,6,7],by decide⟩
def initialLeaderRoles : Fin 6 ↪ Fin 10:=⟨![0,2,4,5,6,7],by decide⟩
def initialCapacityRoles : Fin 6 ↪ Fin 10:=⟨![5,3,4,6,7,8],by decide⟩
def initialAddRoles : Fin 4 ↪ Fin 10:=⟨![5,6,7,8],by decide⟩
def initialBoundsGuard : Routine 8:=sequence (DagValidation.positivePreserving 6 initialPositiveRoles)
  (sequence (DagValidation.leGuard 4 initialOrderRoles)
    (sequence (DagValidation.leGuard 4 initialLeaderRoles)
      (sequence (ofProgram (ListPrograms.copyProgram 7 1 5 9))
        (sequence (ofProgram (ListPrograms.copyProgram 7 2 6 9))
          (sequence (accumulateAt initialAddRoles)
            (sequence (DagValidation.leGuard 4 initialCapacityRoles) (clear 5)))))))
def initialBoundsCheck (leaders nonleaders ell order : Nat) : Bool:=
  decide (0<ell ∧ ell ≤ order ∧ leaders ≤ ell ∧ nonleaders ≤ order-ell)
theorem initialBoundsCheck_add (leaders nonleaders ell order : Nat) :
    initialBoundsCheck leaders nonleaders ell order=
      (((decide (0<ell) && decide (ell ≤ order)) && decide (leaders ≤ ell)) && decide (nonleaders+ell ≤ order)):=by
  apply Bool.eq_iff_iff.mpr
  simp only [initialBoundsCheck,decide_eq_true_eq,Bool.and_eq_true]
  omega
private theorem positive_bits (value : Nat) : lastPayloadBit false value.bits=decide (0<value):=by
  apply Bool.eq_iff_iff.mpr
  rw [positivePayload_iff]
  simp only [Encoding.value_bits,decide_eq_true_eq]
  have canonical : canonicalPayload value.bits=true:=
    (canonicalPayload_iff _).mpr (by rw [Encoding.value_bits])
  simp [canonical]
private theorem compare_bits (first second : Nat) :
    Binary.compareBits true first.bits second.bits=decide (first ≤ second):=by
  apply Bool.eq_iff_iff.mpr
  simp only [Binary.compareBits_le,Encoding.value_bits,decide_eq_true_eq]
theorem initialBoundsGuard_executes (store : Store 8) (leaders nonleaders ell order : Nat)
    (first : store 0=leaders.bits) (second : store 1=nonleaders.bits)
    (leaderInput : store 2=ell.bits) (orderInput : store 3=order.bits)
    (accepted : Bool) (tail : List Bool) (status : store 4=accepted::tail)
    (empty : ∀ r : Fin 10,5 ≤ r.val → store r=[]) :
    ∃ time  ≤  100*(leaders.size+nonleaders.size+ell.size+order.size+1),
      Executes initialBoundsGuard store time
        (Function.update store 4 ((accepted && initialBoundsCheck leaders nonleaders ell order)::tail)):=by
  let positive:=decide (0<ell)
  let inOrder:=decide (ell ≤ order)
  let leaderBound:=decide (leaders ≤ ell)
  let capacity:=decide (nonleaders+ell ≤ order)
  let afterPositive:=Function.update store 4 ((accepted&&positive)::tail)
  have positiveRun:=DagValidation.positivePreserving_executes 6 initialPositiveRoles store accepted tail
    status (empty 5 (by decide)) (empty 6 (by decide))
  simp only [initialPositiveRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero,
    Matrix.cons_val_one,leaderInput,Encoding.bits_length,positive_bits] at positiveRun
  have orderRun:=DagValidation.leGuard_executes 4 initialOrderRoles afterPositive (accepted&&positive) tail
    (by simp [initialOrderRoles,afterPositive]) (by simp [initialOrderRoles,afterPositive,empty])
    (by simp [initialOrderRoles,afterPositive,empty]) (by simp [initialOrderRoles,afterPositive,empty])
  have orderAt : afterPositive 2=ell.bits:=by simp [afterPositive,leaderInput]
  have nAt : afterPositive 3=order.bits:=by simp [afterPositive,orderInput]
  change Executes (DagValidation.leGuard 4 initialOrderRoles) afterPositive
    (Binary.preservingCompareCost (afterPositive 2) (afterPositive 3)+4)
      (Function.update afterPositive 4
        (((accepted&&positive)&&Binary.compareBits true (afterPositive 2) (afterPositive 3))::tail)) at orderRun
  rw [orderAt,nAt,compare_bits] at orderRun
  let afterOrder:=Function.update afterPositive 4 (((accepted&&positive)&&inOrder)::tail)
  have leaderRun:=DagValidation.leGuard_executes 4 initialLeaderRoles afterOrder
    ((accepted&&positive)&&inOrder) tail (by simp [initialLeaderRoles,afterOrder])
    (by simp [initialLeaderRoles,afterOrder,afterPositive,empty])
    (by simp [initialLeaderRoles,afterOrder,afterPositive,empty])
    (by simp [initialLeaderRoles,afterOrder,afterPositive,empty])
  change Executes (DagValidation.leGuard 4 initialLeaderRoles) afterOrder
    (Binary.preservingCompareCost (afterOrder 0) (afterOrder 2)+4)
      (Function.update afterOrder 4
        ((((accepted&&positive)&&inOrder)&&Binary.compareBits true (afterOrder 0) (afterOrder 2))::tail)) at leaderRun
  have leaderAt : afterOrder 0=leaders.bits:=by simp [afterOrder,afterPositive,first]
  have ellAt : afterOrder 2=ell.bits:=by simp [afterOrder,afterPositive,leaderInput]
  rw [leaderAt,ellAt,compare_bits] at leaderRun
  let checked:=Function.update afterOrder 4 ((((accepted&&positive)&&inOrder)&&leaderBound)::tail)
  have copiedFirst:=copy_executes 7 (1:Fin 10) 5 9 (by decide) (by decide) (by decide) checked
    (by simp [checked,afterOrder,afterPositive,empty])
  have firstAt : checked 1=nonleaders.bits:=by simp [checked,afterOrder,afterPositive,second]
  have scratchFirst : checked 5=[]:=by simp [checked,afterOrder,afterPositive,empty]
  rw [firstAt,scratchFirst,List.append_nil,Encoding.bits_length] at copiedFirst
  let copied:=Function.update checked 5 nonleaders.bits
  have copiedSecond:=copy_executes 7 (2:Fin 10) 6 9 (by decide) (by decide) (by decide) copied
    (by simp [copied,checked,afterOrder,afterPositive,empty])
  have secondAt : copied 2=ell.bits:=by simp [copied,checked,afterOrder,afterPositive,leaderInput]
  have scratchSecond : copied 6=[]:=by simp [copied,checked,afterOrder,afterPositive,empty]
  rw [secondAt,scratchSecond,List.append_nil,Encoding.bits_length] at copiedSecond
  let operands:=Function.update copied 6 ell.bits
  obtain ⟨addTime,addBound,addition⟩:=accumulateAt_executes initialAddRoles operands
    (by simp [initialAddRoles,operands,copied,checked,afterOrder,afterPositive,empty])
    (by simp [initialAddRoles,operands,copied,checked,afterOrder,afterPositive,empty])
  change addTime ≤ 11*((operands 5).length+(operands 6).length)+20 at addBound
  change Executes (accumulateAt initialAddRoles) operands addTime
    (Function.update (Function.update operands 5
      (Encoding.value (operands 5)+Encoding.value (operands 6)).bits) 6 []) at addition
  have leftAt : operands 5=nonleaders.bits:=by simp [operands,copied]
  have rightAt : operands 6=ell.bits:=by simp [operands]
  rw [leftAt,rightAt,Encoding.value_bits,Encoding.value_bits] at addition
  rw [leftAt,rightAt,Encoding.bits_length,Encoding.bits_length] at addBound
  let added:=Function.update (Function.update operands 5 (nonleaders+ell).bits) 6 []
  have capacityRun:=DagValidation.leGuard_executes 4 initialCapacityRoles added
    (((accepted&&positive)&&inOrder)&&leaderBound) tail
    (by simp [initialCapacityRoles,added,operands,copied,checked])
    (by simp [initialCapacityRoles,added])
    (by simp [initialCapacityRoles,added,operands,copied,checked,afterOrder,afterPositive,empty])
    (by simp [initialCapacityRoles,added,operands,copied,checked,afterOrder,afterPositive,empty])
  change Executes (DagValidation.leGuard 4 initialCapacityRoles) added
    (Binary.preservingCompareCost (added 5) (added 3)+4)
      (Function.update added 4
        (((((accepted&&positive)&&inOrder)&&leaderBound)&&Binary.compareBits true (added 5) (added 3))::tail)) at capacityRun
  have sumAt : added 5=(nonleaders+ell).bits:=by simp [added]
  have orderAt' : added 3=order.bits:=by simp [added,operands,copied,checked,afterOrder,afterPositive,orderInput]
  rw [sumAt,orderAt',compare_bits] at capacityRun
  let finalStatus:=Function.update added 4
    (((((accepted&&positive)&&inOrder)&&leaderBound)&&capacity)::tail)
  have clearing:=clear_executes (5:Fin 10) finalStatus
  have clearAt : finalStatus 5=(nonleaders+ell).bits:=by simp [finalStatus,added]
  rw [clearAt,Encoding.bits_length] at clearing
  have final : Function.update finalStatus 5 []=
      Function.update store 4 ((accepted&&initialBoundsCheck leaders nonleaders ell order)::tail):=by
    rw [initialBoundsCheck_add]
    funext r
    fin_cases r <;> simp [finalStatus,added,operands,copied,checked,afterOrder,afterPositive,
      positive,inOrder,leaderBound,capacity,empty,Bool.and_assoc]
  rw [final] at clearing
  have orderCost:=Binary.preservingCompareCost_le ell.bits order.bits
  have leaderCost:=Binary.preservingCompareCost_le leaders.bits ell.bits
  have capacityCost:=Binary.preservingCompareCost_le (nonleaders+ell).bits order.bits
  simp only [Encoding.bits_length] at orderCost leaderCost capacityCost
  have sumSize:=nat_add_size_le nonleaders ell
  exact ⟨_,by omega,positiveRun.sequence (orderRun.sequence (leaderRun.sequence
    (copiedFirst.sequence (copiedSecond.sequence (addition.sequence (capacityRun.sequence clearing))))))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
theorem verifierInput_parts (vista : Executable.Vista) (values : List Nat) (ell order : Nat) :
    (Encoding.verifierInput.encode (vista,values,ell,order)).length=
      ((Encoding.list Encoding.node).encode vista.nodes.toList).length+
      (Encoding.natural.encode vista.bottom).length+
      ((Encoding.list Encoding.natural).encode values).length+
      (Encoding.natural.encode ell).length+(Encoding.natural.encode order).length := by
  simp only [Encoding.verifierInput,Encoding.vista,Encoding.transport,Encoding.product,List.length_append]
  omega
theorem verifierInput_vista_length (vista : Executable.Vista) (values : List Nat) (ell order : Nat) :
    (Encoding.vista.encode vista).length ≤ (Encoding.verifierInput.encode (vista,values,ell,order)).length := by
  simp only [Encoding.verifierInput,Encoding.product,List.length_append];omega
theorem verifierInput_node_weights_length (vista : Executable.Vista) (values : List Nat) (ell order : Nat) :
    ((Encoding.list Encoding.node).encode vista.nodes.toList).length+
      ((Encoding.list Encoding.natural).encode values).length ≤
        (Encoding.verifierInput.encode (vista,values,ell,order)).length := by
  rw [verifierInput_parts];omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def inputSyntaxStore (input flags : List Bool) : Store 98 :=
  fun r=>if r=79 then input else if r=85 then flags else []
def inputSyntaxStart (input : List Bool) : Store 98 :=
  Function.update (inputSyntaxStore input []) 70 input
def inputSyntax : Routine 98 :=
  mapRegisters componentRoles (isolate DagParser.verifierInput.recognition)
theorem inputSyntax_executes (input : List Bool) :
    ∃ time ≤ 106000*(input.length+1)^4,
      Executes inputSyntax (inputSyntaxStart input) time
        (inputSyntaxStore input [(Encoding.verifierInput.decodeExact input).isSome]) := by
  have computes : ComputesIn DagParser.verifierInput.recognition.program
      (fun input=>[(Encoding.verifierInput.decodeExact input).isSome])
      (Complexity.polynomial 5853 4) := DagParser.verifierInput.recognition_computes
  obtain ⟨time,bound,run⟩ := isolate_executes DagParser.verifierInput.recognition _ _ computes input
  refine ⟨time,?_,?_⟩
  · change time ≤ 18*(5853*(input.length+1)^4+input.length+3) at bound
    have linear := Nat.le_self_pow (by decide : 4≠0) (input.length+1)
    have one := Nat.one_le_pow 4 (input.length+1) (by omega)
    omega
  · apply relocate_executes_frame (isolate DagParser.verifierInput.recognition) componentRoles
      (inputSyntaxStart input) (inputSyntaxStore input [(Encoding.verifierInput.decodeExact input).isSome])
      (inputStore 15 input) (outputStore 15 [(Encoding.verifierInput.decodeExact input).isSome]) time _ _ _ run
    · funext i
      fin_cases i <;> simp [inputSyntaxStart,inputSyntaxStore,inputStore,componentRoles]
    · intro i
      fin_cases i <;> simp [inputSyntaxStore,outputStore,componentRoles]
    · intro i outside
      have n70:i≠70 := by intro same;subst i;exact outside 0 rfl
      have n85:i≠85 := by intro same;subst i;exact outside 1 rfl
      simp [inputSyntaxStart,inputSyntaxStore,n70,n85]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000
def verifierBootstrap : Routine 98 := sequence (ofProgram (ListPrograms.copyProgram 97 0 79 2))
  (sequence (ofProgram (ListPrograms.reverseProgram 98 0 2))
    (ofProgram (ListPrograms.reverseProgram 98 2 70)))
theorem verifierBootstrap_executes (input : List Bool) :
    Executes verifierBootstrap (inputStore 98 input) (9*input.length+6) (inputSyntaxStart input) := by
  let start := inputStore 98 input
  have r0 := copy_executes 97 (0:Fin 100) 79 2 (by decide) (by decide) (by decide)
    start (by simp [start,inputStore])
  simp only [start,inputStore,ite_true,show (79:Fin 100)≠0 by decide,ite_false,List.append_nil] at r0
  let s1 := Function.update start 79 input
  have r1 := reverse_executes 98 (0:Fin 100) 2 (by decide) s1
  have a : s1 0=input := by simp [s1,start,inputStore]
  have b : s1 2=[] := by simp [s1,start,inputStore]
  rw [a,b,List.append_nil] at r1
  let s2 := Function.update (Function.update s1 0 []) 2 input.reverse
  have r2 := reverse_executes 98 (2:Fin 100) 70 (by decide) s2
  have c : s2 2=input.reverse := by simp [s2]
  have d : s2 70=[] := by simp [s2,s1,start,inputStore]
  rw [c,d,List.reverse_reverse,List.append_nil,List.length_reverse] at r2
  have final : Function.update (Function.update s2 2 []) 70 input=inputSyntaxStart input := by
    funext i
    by_cases a:i=0 <;> by_cases b:i=2 <;> by_cases c:i=70 <;> by_cases d:i=79 <;>
      simp_all [s2,s1,start,inputStore,inputSyntaxStart,inputSyntaxStore]
  rw [final] at r2
  have combined : Executes verifierBootstrap (inputStore 98 input)
      (5*input.length+2+1+(2*input.length+1+1+(2*input.length+1))) (inputSyntaxStart input) :=
    r0.sequence (r1.sequence r2)
  simpa only [show 5*input.length+2+1+(2*input.length+1+1+(2*input.length+1))=9*input.length+6 by omega] using combined
def inputRecover : Routine 98 := sequence (ofProgram (ListPrograms.reverseProgram 98 79 0))
  (ofProgram (ListPrograms.reverseProgram 98 0 70))
theorem inputRecover_executes (input : List Bool) :
    Executes inputRecover (inputSyntaxStore input [true]) (4*input.length+3)
      (inputSplitStore input [true]) := by
  let start := inputSyntaxStore input [true]
  have r0 := reverse_executes 98 (79:Fin 100) 0 (by decide) start
  have a : start 79=input := by simp [start,inputSyntaxStore]
  have b : start 0=[] := by simp [start,inputSyntaxStore]
  rw [a,b,List.append_nil] at r0
  let s1 := Function.update (Function.update start 79 []) 0 input.reverse
  have r1 := reverse_executes 98 (0:Fin 100) 70 (by decide) s1
  have c : s1 0=input.reverse := by simp [s1]
  have d : s1 70=[] := by simp [s1,start,inputSyntaxStore]
  rw [c,d,List.reverse_reverse,List.append_nil,List.length_reverse] at r1
  have final : Function.update (Function.update s1 0 []) 70 input=inputSplitStore input [true] := by
    funext i
    by_cases a:i=0 <;> by_cases b:i=79 <;> by_cases c:i=70 <;>
      simp_all [s1,start,inputSyntaxStore,inputSplitStore]
  rw [final] at r1
  have combined : Executes inputRecover (inputSyntaxStore input [true])
      (2*input.length+1+1+(2*input.length+1)) (inputSplitStore input [true]) := r0.sequence r1
  simpa only [show 2*input.length+1+1+(2*input.length+1)=4*input.length+3 by omega] using combined
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem levelNodes_above_max (source : Vista) (level : Nat)
    (above : source.nodes.foldl (fun n node=>max n node.level) 0 < level) :
    levelNodes source level=[] := by
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro index member
  simp only [levelNodes,List.mem_filter,List.mem_range,beq_iff_eq] at member
  have bound := node_level_le_max source index member.1
  omega
theorem canonicalLevel_above_max (source : Vista) (state : CanonicalState) (level : Nat)
    (above : source.nodes.foldl (fun n node=>max n node.level) 0 < level) :
    canonicalLevel source state level=state := by
  simp [canonicalLevel,levelNodes_above_max source level above]
theorem canonicalState_padded (source : Vista) (count : Nat)
    (enough : source.nodes.foldl (fun n node=>max n node.level) 0+1 ≤ count) :
    (List.range count).foldl (canonicalLevel source) (#[],Array.replicate source.nodes.size 0)=canonicalState source := by
  let base := source.nodes.foldl (fun n node=>max n node.level) 0+1
  obtain ⟨extra,same⟩ := Nat.exists_eq_add_of_le enough
  rw [same]
  clear same enough count
  induction extra with
  | zero => simp [canonicalState]
  | succ extra ih =>
    rw [show base+(extra+1)=(base+extra)+1 by omega,List.range_succ,List.foldl_append,
      List.foldl_cons,List.foldl_nil,canonicalLevel_above_max]
    · exact ih
    · dsimp [base];omega
theorem canonicalState_by_size (source : Vista) (valid : NodesValid source)
    (nonempty : 0 < source.nodes.size) :
    (List.range source.nodes.size).foldl (canonicalLevel source)
      (#[],Array.replicate source.nodes.size 0)=canonicalState source :=
  canonicalState_padded source source.nodes.size (canonicalLevelCount_le_size source valid nonempty)
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
variable {V : Type} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool)
theorem labels_size_of_arc_power (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (p : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ 2^p)
    (i : Nat) (inside : i < vista.nodes.size) :
    Nat.size (vista.node i).degree ≤ p+1 ∧
      (∀ old, Nat.size (countFrom (vista.node i) old) ≤ p+1) ∧
      (∀ edge ∈ (vista.node i).incoming, Nat.size edge.2 ≤ p+1) := by
  refine ⟨size_le_of_le_two_pow _ p (stored_labels_le G leader t observer vista valid depth physical _ mass i inside).1,
    fun old => size_le_of_le_two_pow _ p (countFrom_le_arc_bound G leader t observer vista valid depth physical _ mass i old inside),
    fun edge present => size_le_of_le_two_pow _ p (incoming_entry_le_arc_bound G leader t observer vista valid depth physical _ mass i inside edge present)⟩
theorem anchor_coefficient_size_of_arc_power (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (p : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ 2^p)
    (anchor leaders : Nat) (row : Equation) (member : row ∈ anchorRows vista anchor leaders)
    (coefficient : ℚ) (present : coefficient ∈ row.1.toList) :
    Nat.size coefficient.num.natAbs + Nat.size coefficient.den ≤ p+3 := by
  have bound := (physical_anchor_coefficients G leader t observer vista valid depth physical _ mass
    anchor leaders row member coefficient present).2.2
  simpa only [Nat.size_pow, Nat.add_assoc] using bound
theorem labels_size_of_bundle_power (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (p : Nat) (bundles : ∀ r, 0 < r → r ≤ t → ∀ x y, G r x y ≤ 2^p)
    (i : Nat) (inside : i < vista.nodes.size) :
    Nat.size (vista.node i).degree ≤ 2*Nat.size (Fintype.card V)+p+1 ∧
      ∀ old, Nat.size (countFrom (vista.node i) old) ≤ 2*Nat.size (Fintype.card V)+p+1 := by
  have mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ Fintype.card V^2 * 2^p :=
    fun r positive within => arcMass_le_of_bundle_bound G r (2^p) (bundles r positive within)
  have size := square_times_power_size (Fintype.card V) p
  exact ⟨(Nat.size_le_size (stored_labels_le G leader t observer vista valid depth physical _ mass i inside).1).trans size,
    fun old => (Nat.size_le_size (countFrom_le_arc_bound G leader t observer vista valid depth physical _ mass i old inside)).trans size⟩
theorem counting_horizon_size (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (horizon : t ≤ 2*Fintype.card V-1) :
    vista.nodes.size ≤ 2 * Fintype.card V^2 ∧
      ((List.range vista.nodes.size).map (fun i => (vista.node i).incoming.length)).sum ≤ 2*Fintype.card V^3 := by
  have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨observer⟩
  have time : t+1 ≤ 2*Fintype.card V := by omega
  have nodes := nodes_size_le_depth_mul_card G leader t observer vista valid depth physical
  have entries := incoming_entries_le G leader t observer vista valid depth physical
  constructor
  · apply nodes.trans
    calc
      _ ≤ (2*Fintype.card V)*Fintype.card V := Nat.mul_le_mul_right _ time
      _ = _ := by ring
  · apply entries.trans
    calc
      _ ≤ (2*Fintype.card V)*Fintype.card V^2 := Nat.mul_le_mul_right _ time
      _ = _ := by ring
theorem polynomial_arc_label_bound (t : Nat) (observer : V) (vista : Vista)
    (valid : vista.valid = true) (depth : (vista.node vista.bottom).level = t)
    (physical : decodeNode vista t vista.bottom = Counting.history G leader t observer)
    (c k : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ 2^(c*Fintype.card V^k))
    (i : Nat) (inside : i < vista.nodes.size) :
    Nat.size (vista.node i).degree ≤ c*Fintype.card V^k+1 ∧
      (∀ old, Nat.size (countFrom (vista.node i) old) ≤ c*Fintype.card V^k+1) ∧
      (∀ edge ∈ (vista.node i).incoming, Nat.size edge.2 ≤ c*Fintype.card V^k+1) :=
  labels_size_of_arc_power G leader t observer vista valid depth physical _ mass i inside
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open Executable
theorem nodeBits_le_uniform (node : Executable.Node) (L n : Nat)
    (level : node.level.size ≤ L)
    (parent : (node.parent.map (·+1) |>.getD 0).size ≤ L)
    (degree : node.degree.size ≤ L)
    (lengthBits : node.incoming.length.size ≤ L)
    (length : node.incoming.length ≤ n)
    (edges : ∀ edge ∈ node.incoming, edge.1.size ≤ L ∧ edge.2.size ≤ L) :
    nodeBits node ≤ 8*L+5+n*(4*L+2) := by
  have edgeSum := List.sum_le_sum (l := node.incoming)
    (f := fun edge => (2*edge.1.size+1)+(2*edge.2.size+1)) (g := fun _ => 4*L+2)
    (fun edge member => by obtain ⟨first, second⟩ := edges edge member; omega)
  simp only [List.map_const', List.sum_replicate, smul_eq_mul] at edgeSum
  have count := Nat.mul_le_mul_right (4*L+2) length
  unfold nodeBits
  omega
theorem vista_length_le_uniform (v : Vista) (K E : Nat)
    (nodes : v.nodes.size ≤ K) (bottom : v.bottom ≤ K)
    (nodeBound : ∀ i, i < v.nodes.size → nodeBits (v.node i) ≤ E) :
    (vista.encode v).length ≤ K*(E+4)+2 := by
  have sizeBits : v.nodes.size.size ≤ K :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans nodes
  have bottomBits : v.bottom.size ≤ K :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans bottom
  have all : ∀ node ∈ v.nodes.toList, nodeBits node ≤ E := by
    intro node member
    obtain ⟨i, within, equal⟩ := List.mem_iff_getElem.mp member
    have inside : i < v.nodes.size := by simpa only [Array.length_toList] using within
    have eq : v.node i = node := by
      simpa only [Array.getElem_toList inside, Vista.node, Array.getElem?_eq_getElem inside,
        Option.getD_some] using equal
    exact eq ▸ nodeBound i inside
  have sum := List.sum_le_sum (l := v.nodes.toList) (f := nodeBits) (g := fun _ => E) all
  simp only [List.map_const', List.sum_replicate, Array.length_toList, smul_eq_mul] at sum
  have count := Nat.mul_le_mul_right E nodes
  rw [vista_length]
  nlinarith
variable {V : Type} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool)
theorem physical_nodeBits_le (t : Nat) (observer : V) (v : Vista)
    (valid : v.valid = true) (depth : (v.node v.bottom).level = t)
    (physical : decodeNode v t v.bottom = Counting.history G leader t observer)
    (M : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ M)
    (i : Nat) (inside : i < v.nodes.size) :
    let L := t+(t+1)*Fintype.card V+Nat.size M+Fintype.card V+1
    nodeBits (v.node i) ≤ 8*L+5+Fintype.card V*(4*L+2) := by
  dsimp only
  let L := t+(t+1)*Fintype.card V+Nat.size M+Fintype.card V+1
  have nodeCount := nodes_size_le_depth_mul_card G leader t observer v valid depth physical
  have label := stored_labels_le G leader t observer v valid depth physical M mass i inside
  have incLength := incoming_length_le_card G leader t observer v valid depth physical i inside
  have storedLevel := stored_level_le_bottom v valid i inside
  have levelBits : (v.node i).level.size ≤ L :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp [L]; omega)
  have parentBound : ((v.node i).parent.map (·+1) |>.getD 0) ≤ v.nodes.size := by
    by_cases zero : (v.node i).level = 0
    · rw [(nodeValid_zero v i (nodeValid_of_valid v valid i inside) zero).1]
      simp
    · obtain ⟨p, hp, smaller, _, _, _, _⟩ := nodeValid_positive v i (nodeValid_of_valid v valid i inside) zero
      simp only [hp, Option.map_some, Option.getD_some]
      omega
  have parentBits : ((v.node i).parent.map (·+1) |>.getD 0).size ≤ L :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp [L]; omega)
  have degreeBits : (v.node i).degree.size ≤ L :=
    (Nat.size_le_size label.1).trans (by dsimp [L]; omega)
  have lengthBits : (v.node i).incoming.length.size ≤ L :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp [L]; omega)
  apply nodeBits_le_uniform _ L (Fintype.card V) levelBits parentBits degreeBits lengthBits incLength
  intro edge present
  have reference : edge.1 < v.nodes.size := by
    by_cases zero : (v.node i).level = 0
    · rw [(nodeValid_zero v i (nodeValid_of_valid v valid i inside) zero).2.2] at present
      cases present
    · obtain ⟨_, _, _, _, _, _, incoming⟩ := nodeValid_positive v i (nodeValid_of_valid v valid i inside) zero
      exact (incoming edge present).1.trans inside
  exact ⟨(Nat.size_le.mpr Nat.lt_two_pow_self).trans (by dsimp [L]; omega),
    (Nat.size_le_size (incoming_entry_le_arc_bound G leader t observer v valid depth physical M mass i inside edge present)).trans
      (by dsimp [L]; omega)⟩
theorem physical_vista_encoding_length (t : Nat) (observer : V) (v : Vista)
    (valid : v.valid = true) (depth : (v.node v.bottom).level = t)
    (physical : decodeNode v t v.bottom = Counting.history G leader t observer)
    (M : Nat) (mass : ∀ r, 0 < r → r ≤ t → arcMass G r ≤ M) :
    let n := Fintype.card V
    let K := (t+1)*n
    let L := t+K+Nat.size M+n+1
    (vista.encode v).length ≤ K*(8*L+9+n*(4*L+2))+2 := by
  dsimp only
  have nodes := nodes_size_le_depth_mul_card G leader t observer v valid depth physical
  have bottom : v.bottom < v.nodes.size := by
    simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
    exact valid.1.1.1
  have bound := vista_length_le_uniform v ((t+1)*Fintype.card V)
    (8*(t+(t+1)*Fintype.card V+Nat.size M+Fintype.card V+1)+5+
      Fintype.card V*(4*(t+(t+1)*Fintype.card V+Nat.size M+Fintype.card V+1)+2))
    nodes (bottom.le.trans nodes) (physical_nodeBits_le G leader t observer v valid depth physical M mass)
  convert bound using 1; ring
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open DirectedCounting
abbrev InputAgent (input : Simulation.Input) := Fin input.leaders.size
def inputLeader (input : Simulation.Input) (agent : InputAgent input) : Bool := input.leaders[agent.val]
def inputLeaderCount (input : Simulation.Input) : Nat :=
  (Finset.univ.filter (fun agent : InputAgent input => inputLeader input agent = true)).card
def matrixEdge (graph : Simulation.RoundGraph) (n : Nat) (a b : Fin n) : Nat :=
  ((graph[a.val]?.getD #[])[b.val]?.getD 0)
def inputGraph (input : Simulation.Input) (round : Nat) : InputAgent input → InputAgent input → Nat :=
  if 0 < round ∧ round ≤ input.rounds.size then
    matrixEdge (input.rounds[round-1]?.getD #[]) input.leaders.size
  else fun _ _ => 1
def matrixShape (n : Nat) (graph : Simulation.RoundGraph) : Bool :=
  graph.size == n && graph.all (fun row => row.size == n)
def networkValid (input : Simulation.Input) : Bool :=
  input.leaders.size > 0 && inputLeaderCount input > 0 &&
    (List.finRange input.rounds.size).all (fun r =>
      matrixShape input.leaders.size input.rounds[r.val] &&
      strongConnectivityCheck (fun a b : InputAgent input =>
        decide (0 < matrixEdge input.rounds[r.val] input.leaders.size a b)))
theorem input_leaderCount_eq (input : Simulation.Input) :
    Counting.leaderCount (inputLeader input) = inputLeaderCount input := rfl
theorem networkValid_iff (input : Simulation.Input) :
    networkValid input = true ↔
      0 < input.leaders.size ∧ 0 < inputLeaderCount input ∧
      ∀ r : Fin input.rounds.size,
        matrixShape input.leaders.size input.rounds[r.val] = true ∧
        StronglyConnected (fun a b : InputAgent input =>
          0 < matrixEdge input.rounds[r.val] input.leaders.size a b) := by
  simp only [networkValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left, strongConnectivityCheck_eq_true_iff]
  tauto
theorem inputGraph_listed (input : Simulation.Input) (r : Fin input.rounds.size) :
    inputGraph input (r.val+1) = matrixEdge input.rounds[r.val] input.leaders.size := by
  have within : 0 < r.val+1 ∧ r.val+1 ≤ input.rounds.size := by have := r.isLt; omega
  simp only [inputGraph, if_pos within, Nat.add_sub_cancel, Array.getElem?_eq_getElem r.isLt,
    Option.getD_some]
theorem networkValid_admissible (input : Simulation.Input) (valid : networkValid input = true) :
    Counting.Admissible (inputLeaderCount input) (inputGraph input) (inputLeader input) := by
  obtain ⟨_, positive, rounds⟩ := (networkValid_iff input).mp valid
  refine ⟨positive, input_leaderCount_eq input, ?_⟩
  intro round afterZero
  by_cases within : round ≤ input.rounds.size
  · let r : Fin input.rounds.size := ⟨round-1, by omega⟩
    have equal : r.val+1 = round := by dsimp [r]; omega
    rw [← equal, inputGraph_listed input r]
    exact (rounds r).2
  · simp only [inputGraph, within, and_false, if_false]
    intro a b
    exact Relation.ReflTransGen.single (by norm_num)
noncomputable def inputHistory (input : Simulation.Input) (observer : InputAgent input) :
    Counting.FullHistory input.rounds.size :=
  Counting.history (inputGraph input) (inputLeader input) input.rounds.size observer
theorem input_vista_correct (input : Simulation.Input) (observer : InputAgent input) :
    let v := Executable.physicalVistaRun (inputGraph input) (inputLeader input) input.rounds.size observer
    v.valid = true ∧ (v.node v.bottom).level = input.rounds.size ∧
      Executable.decodeNode v input.rounds.size v.bottom = inputHistory input observer :=
  Executable.physical_vista_run_correct (inputGraph input) (inputLeader input) input.rounds.size observer
def decodeNetwork? (bits : List Bool) : Option Simulation.Input :=
  match networkInput.decodeExact bits with
  | none => none
  | some input => if networkValid input then some input else none
theorem decodeNetwork_iff (bits : List Bool) (input : Simulation.Input) :
    decodeNetwork? bits = some input ↔ networkInput.encode input = bits ∧ networkValid input = true := by
  change (match networkInput.decodeExact bits with
    | none => none
    | some found => if networkValid found then some found else none) = some input ↔ _
  cases parsed : networkInput.decodeExact bits with
  | none =>
      simp only [reduceCtorEq, false_iff, not_and]
      intro encoding
      have exact := (networkInput.decodeExact_iff bits input).mpr encoding
      rw [parsed] at exact
      cases exact
  | some found =>
      by_cases valid : networkValid found = true
      · simp only [valid, if_true, Option.some.injEq]
        constructor
        · intro equal
          subst input
          exact ⟨(networkInput.decodeExact_iff bits found).mp parsed, valid⟩
        · rintro ⟨encoded, _⟩
          have equal := (networkInput.decodeExact_iff bits input).mpr encoded
          rw [parsed] at equal
          exact Option.some.inj equal
      · simp only [valid, if_false, reduceCtorEq, false_iff, not_and]
        intro encoded inputValid
        have equal := (networkInput.decodeExact_iff bits input).mpr encoded
        rw [parsed] at equal
        exact valid (Option.some.inj equal ▸ inputValid)
end Counting.Encoding
end
section
namespace Counting.StackMachine.NetworkRecognition
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def arrayParser {α : Type} {codec : Encoding.Codec α} (w : FullListWorkspace 0)
    (parser : VerifiedParser 15 (w 0) (w 1) (w 6) α codec) (unused : w 4∉parser.work)
    (positive : ∀value,0<(codec.encode value).length) :
    VerifiedParser 15 (w 0) (w 1) (w 6) (Array α) (Encoding.array codec) :=
  (listParser 0 w parser unused positive).transport Array.toList List.toArray
    (by intro values;simp) (by intro values;simp)
def booleans : VerifiedParser 15 0 1 2 (Array Bool) (Encoding.array Encoding.boolean) :=
  arrayParser DagParser.innerRoles DagParser.boolean (by decide) (by intro value;simp [Encoding.boolean])
def row : VerifiedParser 15 0 1 2 (Array Nat) (Encoding.array Encoding.natural) :=
  arrayParser DagParser.innerRoles DagParser.natural (by decide) (by intro value;rw [Encoding.natural_length];omega)
def matrix : VerifiedParser 15 0 1 2 (Array (Array Nat)) (Encoding.array (Encoding.array Encoding.natural)) :=
  arrayParser DagParser.outerRoles row (by decide) (Encoding.array_length_positive Encoding.natural)
def roundRoles : FullListWorkspace 0 := ⟨![0,1,3,4,10,5,2,7,6,9,8,11,12,13,14,15,16],by decide⟩
def rounds : VerifiedParser 15 0 1 2 (Array (Array (Array Nat)))
    (Encoding.array (Encoding.array (Encoding.array Encoding.natural))) :=
  arrayParser roundRoles matrix (by decide) (Encoding.array_length_positive (Encoding.array Encoding.natural))
def fields := booleans.product (by decide) (by decide) (by decide) rounds
def parser : VerifiedParser 15 0 1 2 Simulation.Input Encoding.networkInput :=
  fields.transport (β:=Simulation.Input) (fun input => (input.leaders,input.rounds)) (fun fields => ⟨fields.1,fields.2⟩)
    (by intro input;rfl) (by intro fields;cases fields;rfl)
theorem parser_accepts_iff (input : List Bool) :
    (parser.effect input).accepted=true ↔ ∃network suffix,Encoding.networkInput.encode network++suffix=input :=
  parser.accepts_iff input
def syntaxMachine : Machine.Program := Compiler.compile parser.recognition.program
theorem syntaxMachine_computes : Complexity.ComputesCleanIn syntaxMachine
    (fun input=>[(Encoding.networkInput.decodeExact input).isSome])
    (Complexity.polynomial (20*(parser.coefficient+40)^2) (2*(max 1 parser.exponent+1))) :=
  Compiler.computesCleanIn_polynomial _ _ parser.recognition_computes
end Counting.StackMachine.NetworkRecognition
end
section
namespace Counting.StackMachine.NetworkRecognition
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def leaderHeaderRoles : FullListWorkspace 4 := ⟨![17,1,0,4,18,5,8,9,6,10,11,7,12,13,14,15,16],by decide⟩
def leaderScanRoles : Fin 4 ↪ Fin 21 := ⟨![17,18,19,20],by decide⟩
def leaderPrefix : Routine 19 := sequence (readListHeader 4 leaderHeaderRoles)
  (sequence (ofProgram (ListPrograms.copyProgram 18 18 0 4))
    (sequence (relocate leaderScan leaderScanRoles) (ofProgram (ListPrograms.reverseProgram 19 19 2))))
def leaderPrefixStore (store : Store 19) (values suffix : List Bool) : Store 19 :=
  Function.update (Function.update (Function.update (Function.update store 17 suffix)
    0 (List.replicate values.length true)) 2 values) 20 (List.replicate (values.count true) true)
theorem boolean_sequence (values : List Bool) : Encoding.sequence Encoding.boolean values=values := by
  induction values with
  | nil => rfl
  | cons bit values ih =>
    change [bit]++Encoding.sequence Encoding.boolean values=bit::values
    rw [ih]
    rfl
theorem leaderPrefix_executes (store : Store 19) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀r:Fin 21,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[])
    (values suffix : List Bool)
    (input : store 17=(Encoding.list Encoding.boolean).encode values++suffix) :
    ∃time ≤ 1900*((store 17).length+1)^3,
      Executes leaderPrefix store time (leaderPrefixStore store values suffix) := by
  have headerWork (i:Fin 17) (member:i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (leaderHeaderRoles i)=[] := by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [leaderHeaderRoles,work,e18]
  obtain ⟨headerTime,headerBound,headerRun⟩ := readListHeader_canonical 4 leaderHeaderRoles store
    accepted tail status headerWork Encoding.boolean (by intro bit;simp [Encoding.boolean]) values suffix input
  rw [boolean_sequence] at headerRun
  let ready := Function.update (Function.update store 17 (values++suffix)) 18 (List.replicate values.length true)
  have copying := copy_executes 18 (18:Fin 21) 0 4 (by decide) (by decide) (by decide)
    ready (by simp [ready,work])
  rw [show ready 18=List.replicate values.length true by simp [ready],
    show ready 0=[] by simp [ready,work],List.append_nil,List.length_replicate] at copying
  let copied := Function.update ready 0 (List.replicate values.length true)
  let scanned := Function.update (Function.update (Function.update (Function.update copied 17 suffix) 18 [])
    19 values.reverse) 20 (List.replicate (values.count true) true)
  have localRun := leaderScan_executes values suffix (copied ∘ leaderScanRoles)
    (by simp [copied,ready,leaderScanRoles]) (by simp [copied,ready,leaderScanRoles])
  have scanning : Executes (relocate leaderScan leaderScanRoles) copied
      (4*values.length+2*values.count true+1) scanned := by
    apply relocate_executes_frame leaderScan leaderScanRoles copied scanned
      (copied ∘ leaderScanRoles) (leaderScanStore (copied ∘ leaderScanRoles) values suffix) _ rfl
    · intro i
      fin_cases i <;> simp [scanned,copied,ready,leaderScanRoles,leaderScanStore,e19,e20]
    · intro r outside
      have n17 := (outside 0).symm
      have n18 := (outside 1).symm
      have n19 := (outside 2).symm
      have n20 := (outside 3).symm
      change r≠17 at n17
      change r≠18 at n18
      change r≠19 at n19
      change r≠20 at n20
      simp [scanned,n17,n18,n19,n20]
    · exact localRun
  have reversing := reverse_executes 19 (19:Fin 21) 2 (by decide) scanned
  have oldReverse : scanned 19=values.reverse := by simp [scanned]
  have oldOutput : scanned 2=[] := by simp [scanned,copied,ready,work]
  rw [oldReverse,oldOutput,List.append_nil,List.reverse_reverse,List.length_reverse] at reversing
  have final : Function.update (Function.update scanned 19 []) 2 values=leaderPrefixStore store values suffix := by
    funext r
    fin_cases r <;> simp [scanned,copied,ready,leaderPrefixStore,work,e18,e19]
  rw [final] at reversing
  have countBound : values.length ≤ (store 17).length := by
    rw [input]
    change values.length ≤ ((Encoding.natural.encode values.length++Encoding.sequence Encoding.boolean values)++suffix).length
    rw [boolean_sequence]
    simp only [List.length_append]
    omega
  have leaders := List.count_le_length (a:=true) (l:=values)
  have linear : (store 17).length+1 ≤ ((store 17).length+1)^3 := Nat.le_self_pow (by decide) _
  change headerTime ≤ 1820*((store 17).length+1)^3 at headerBound
  exact ⟨headerTime+1+(5*values.length+2+1+(4*values.length+2*values.count true+1+1+(2*values.length+1))),
    by omega,headerRun.sequence (copying.sequence (scanning.sequence reversing))⟩
end Counting.StackMachine.NetworkRecognition
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
def initialHeaderRoles : FullListWorkspace 4 := NetworkRecognition.leaderHeaderRoles
def initialLoopRoles : Fin 3 ↪ Fin 21 := ⟨![17,19,18],by decide⟩
def initialHeader : Routine 19 := sequence (listHeaderRoutine 4 initialHeaderRoles)
  (ofProgram (combineFlagsProgram 19 1))
def initialHeaderStore (store:Store 19) (leaders suffix:List Bool) : Store 19 :=
  Function.update (Function.update (Function.update store 17 (leaders++suffix))
    4 (Encoding.natural.encode leaders.length)) 18 (List.replicate leaders.length true)
theorem initialHeader_executes (store:Store 19) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (work:∀r:Fin 21,r.val<17 → r≠1 → store r=[])
    (e18:store 18=[]) (leaders suffix:List Bool)
    (input:store 17=(Encoding.list Encoding.boolean).encode leaders++suffix) :
    ∃time ≤ 1810*((store 17).length+1)^3,
      Executes initialHeader store time (initialHeaderStore store leaders suffix) := by
  have empty (i:Fin 17) (member:i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))):
      store (initialHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [initialHeaderRoles,NetworkRecognition.leaderHeaderRoles,work,e18]
  obtain ⟨time,bound,reading⟩:=listHeader_executes 4 initialHeaderRoles store empty
  let header:=listHeaderStore 4 initialHeaderRoles store
  have good:=listHeader_natural Encoding.boolean (by intro value;simp [Encoding.boolean]) leaders suffix
  have decoded:Encoding.unframe (store 17)=some (leaders.length.bits,leaders++suffix):=by
    rw [input]
    change Encoding.unframe ((Encoding.frame leaders.length.bits++Encoding.sequence Encoding.boolean leaders)++suffix)=_
    rw [List.append_assoc,Encoding.unframe_frame,NetworkRecognition.boolean_sequence]
  have nextStatus:header 1=true::accepted::tail:=by
    simp [header,listHeaderStore,initialHeaderRoles,NetworkRecognition.leaderHeaderRoles,input,good.2.2,status]
  have combining:=combineFlags_executes 19 1 header accepted true tail nextStatus
  have count:listCount (store 17)=leaders.length:=by rw [input];exact good.2.1
  have final:Function.update header 1 ((accepted && true)::tail)=initialHeaderStore store leaders suffix:=by
    funext r
    by_cases n1:r=1 <;> by_cases n4:r=4 <;> by_cases n17:r=17 <;> by_cases n18:r=18 <;>
      simp [header,listHeaderStore,initialHeaderRoles,NetworkRecognition.leaderHeaderRoles,initialHeaderStore,
        n1,n4,n17,n18,status,unframePayload,unframeSuffix,decoded,count,Encoding.natural]
  rw [final] at combining
  have one:1≤((store 17).length+1)^3:=Nat.one_le_pow _ _ (by omega)
  change time≤1800*((store 17).length+1)^3 at bound
  exact ⟨time+1+3,by omega,reading.sequence combining⟩
end Counting.StackMachine.NetworkVista
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def initialPrefix : Routine 19 := sequence initialHeader
  (sequence (ofProgram (ListPrograms.reverseProgram 19 4 19))
    (sequence (ofProgram (ListPrograms.copyProgram 18 18 0 4))
      (sequence (relocate (forEach 2 initialItem) initialLoopRoles)
        (ofProgram (ListPrograms.reverseProgram 19 19 20)))))
def initialPrefixStore (store:Store 19) (leaders suffix:List Bool) : Store 19 :=
  Function.update (Function.update (Function.update store 17 suffix) 0 (List.replicate leaders.length true))
    20 ((Encoding.list Encoding.vista).encode (leaders.map Executable.initialVista))
theorem initialSequence_length (leaders:List Bool) :
    (Encoding.sequence Encoding.vista (leaders.map Executable.initialVista)).length=9*leaders.length := by
  induction leaders with
  | nil=>rfl
  | cons leader leaders ih=>
    simp only [List.map_cons,Encoding.sequence,List.length_append,List.length_cons,ih]
    change (initialCode leader).length+9*leaders.length=_
    rw [initialCode_length]
    omega
theorem initialPrefix_executes (store:Store 19) (accepted:Bool) (tail:List Bool)
    (status:store 1=accepted::tail) (work:∀r:Fin 21,r.val<17 → r≠1 → store r=[])
    (e18:store 18=[]) (e19:store 19=[]) (e20:store 20=[])
    (leaders suffix:List Bool) (input:store 17=(Encoding.list Encoding.boolean).encode leaders++suffix) :
    ∃time ≤ 2000*((store 17).length+1)^3,
      Executes initialPrefix store time (initialPrefixStore store leaders suffix) := by
  obtain ⟨headerTime,headerBound,headerRun⟩:=initialHeader_executes store accepted tail status work e18 leaders suffix input
  let parsed:=initialHeaderStore store leaders suffix
  have headerReverse:=reverse_executes 19 (4:Fin 21) 19 (by decide) parsed
  rw [show parsed 4=Encoding.natural.encode leaders.length by simp [parsed,initialHeaderStore],
    show parsed 19=[] by simp [parsed,initialHeaderStore,e19],List.append_nil] at headerReverse
  let reversed:=Function.update (Function.update parsed 4 []) 19 (Encoding.natural.encode leaders.length).reverse
  have copying:=copy_executes 18 (18:Fin 21) 0 4 (by decide) (by decide) (by decide) reversed (by simp [reversed])
  rw [show reversed 18=List.replicate leaders.length true by simp [reversed,parsed,initialHeaderStore],
    show reversed 0=[] by simp [reversed,parsed,initialHeaderStore,work],List.append_nil,List.length_replicate] at copying
  let copied:=Function.update reversed 0 (List.replicate leaders.length true)
  let scanned:=Function.update (Function.update (Function.update copied 17 suffix) 18 [])
    19 ((Encoding.sequence Encoding.vista (leaders.map Executable.initialVista)).reverse++
      (Encoding.natural.encode leaders.length).reverse)
  have localRun:=initialValues_executes leaders suffix (copied ∘ initialLoopRoles)
    (by simp [copied,reversed,parsed,initialHeaderStore,initialLoopRoles])
    (by simp [copied,reversed,parsed,initialHeaderStore,initialLoopRoles])
  have scanning:Executes (relocate (forEach 2 initialItem) initialLoopRoles) copied (21*leaders.length+1) scanned:=by
    apply relocate_executes_frame (forEach 2 initialItem) initialLoopRoles copied scanned
      (copied ∘ initialLoopRoles) (initialValuesStore (copied ∘ initialLoopRoles) leaders suffix) _ rfl
    · intro i
      fin_cases i <;> simp [scanned,copied,reversed,parsed,initialHeaderStore,initialLoopRoles,initialValuesStore]
    · intro r outside
      have n17:r≠17:=by simpa [initialLoopRoles] using (outside 0).symm
      have n19:r≠19:=by simpa [initialLoopRoles] using (outside 1).symm
      have n18:r≠18:=by simpa [initialLoopRoles] using (outside 2).symm
      simp [scanned,n17,n19,n18]
    · exact localRun
  have finishing:=reverse_executes 19 (19:Fin 21) 20 (by decide) scanned
  have output:scanned 19=((Encoding.list Encoding.vista).encode (leaders.map Executable.initialVista)).reverse:=by
    simp only [scanned,Function.update_self,Encoding.list,List.length_map,List.reverse_append]
  have vacant:scanned 20=[]:=by simp [scanned,copied,reversed,parsed,initialHeaderStore,e20]
  rw [output,vacant,List.append_nil,List.reverse_reverse,List.length_reverse] at finishing
  have final:Function.update (Function.update scanned 19 []) 20
      ((Encoding.list Encoding.vista).encode (leaders.map Executable.initialVista))=initialPrefixStore store leaders suffix:=by
    funext r
    fin_cases r <;> simp [scanned,copied,reversed,parsed,initialHeaderStore,initialPrefixStore,work,e18,e19]
  rw [final] at finishing
  have countBound:leaders.length ≤ (store 17).length:=by
    rw [input]
    change leaders.length ≤ ((Encoding.natural.encode leaders.length++Encoding.sequence Encoding.boolean leaders)++suffix).length
    rw [NetworkRecognition.boolean_sequence]
    simp only [List.length_append];omega
  have sizeBound:leaders.length.size ≤ leaders.length:=Nat.size_le.mpr Nat.lt_two_pow_self
  have totalLength:((Encoding.list Encoding.vista).encode (leaders.map Executable.initialVista)).length=
      (Encoding.natural.encode leaders.length).length+9*leaders.length:=by
    change (Encoding.natural.encode (leaders.map Executable.initialVista).length++Encoding.sequence Encoding.vista _).length=_
    rw [List.length_map,List.length_append,initialSequence_length]
  have linear:(store 17).length+1 ≤ ((store 17).length+1)^3:=Nat.le_self_pow (by decide) _
  refine ⟨_,?_,headerRun.sequence (headerReverse.sequence (copying.sequence (scanning.sequence finishing)))⟩
  rw [totalLength,Encoding.natural_length]
  omega
end Counting.StackMachine.NetworkVista
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open Executable
private theorem array_get_mem {A : Type} (values : Array A) (i : Nat) (inside : i < values.size) :
    values[i] ∈ values.toList := by
  exact List.mem_iff_getElem.mpr ⟨i, by simpa only [Array.length_toList] using inside,
    Array.getElem_toList inside⟩
theorem matrixEdge_bits_le_input (input : Simulation.Input) (graph : Simulation.RoundGraph)
    (present : graph ∈ input.rounds.toList) (a b : InputAgent input) :
    (matrixEdge graph input.leaders.size a b).size ≤ (networkInput.encode input).length := by
  by_cases row : a.val < graph.size
  · rw [matrixEdge, Array.getElem?_eq_getElem row, Option.getD_some]
    by_cases column : b.val < graph[a.val].size
    · rw [Array.getElem?_eq_getElem column, Option.getD_some]
      exact network_arc_bits_le_length input graph present graph[a.val] (array_get_mem graph a.val row)
        graph[a.val][b.val] (array_get_mem graph[a.val] b.val column)
    · rw [Array.getElem?_eq_none (by omega), Option.getD_none]
      simp
  · simp only [matrixEdge, Array.getElem?_eq_none (by omega : graph.size ≤ a.val), Option.getD_none]
    simp
theorem inputGraph_bits_le_input (input : Simulation.Input) (r : Nat)
    (positive : 0 < r) (within : r ≤ input.rounds.size) (a b : InputAgent input) :
    (inputGraph input r a b).size ≤ (networkInput.encode input).length := by
  let index : Fin input.rounds.size := ⟨r-1, by omega⟩
  have equal : index.val+1 = r := by dsimp [index]; omega
  rw [← equal, inputGraph_listed input index]
  exact matrixEdge_bits_le_input input input.rounds[index.val]
    (array_get_mem input.rounds index.val index.isLt) a b
theorem inputGraph_bundle_bound (input : Simulation.Input) (r : Nat)
    (positive : 0 < r) (within : r ≤ input.rounds.size) (a b : InputAgent input) :
    inputGraph input r a b ≤ 2^(networkInput.encode input).length :=
  (Nat.size_le.mp (inputGraph_bits_le_input input r positive within a b)).le
theorem inputGraph_mass_bound (input : Simulation.Input) (r : Nat)
    (positive : 0 < r) (within : r ≤ input.rounds.size) :
    arcMass (inputGraph input) r ≤ input.leaders.size^2 * 2^(networkInput.encode input).length := by
  simpa only [InputAgent, Fintype.card_fin] using arcMass_le_of_bundle_bound (inputGraph input) r
    (2^(networkInput.encode input).length) (inputGraph_bundle_bound input r positive within)
theorem input_mass_bits_le (input : Simulation.Input) :
    Nat.size (input.leaders.size^2 * 2^(networkInput.encode input).length) ≤
      3*(networkInput.encode input).length+1 := by
  have bits := square_times_power_size_polynomial input.leaders.size (networkInput.encode input).length
  have agents := network_agents_le_length input
  omega
theorem network_vista_polynomial_arithmetic (n t B L : Nat)
    (agents : n ≤ L) (rounds : t ≤ L) (labels : B ≤ 3*L+1) :
    (t+1)*n * (8*(t+(t+1)*n+B+n+1)+9+n*(4*(t+(t+1)*n+B+n+1)+2))+2 ≤
      200*(L+1)^5 := by
  calc
    _ ≤ (L+1)*L * (8*(L+(L+1)*L+(3*L+1)+L+1)+9+L*(4*(L+(L+1)*L+(3*L+1)+L+1)+2))+2 := by
      gcongr
    _ ≤ _ := by ring_nf; omega
theorem input_vista_encoding_length (input : Simulation.Input) (observer : InputAgent input) :
    let v := physicalVistaRun (inputGraph input) (inputLeader input) input.rounds.size observer
    (vista.encode v).length ≤ 200*((networkInput.encode input).length+1)^5 := by
  let v := physicalVistaRun (inputGraph input) (inputLeader input) input.rounds.size observer
  obtain ⟨valid, depth, physical⟩ := input_vista_correct input observer
  have bound := physical_vista_encoding_length (inputGraph input) (inputLeader input)
    input.rounds.size observer v valid depth physical
    (input.leaders.size^2 * 2^(networkInput.encode input).length) (inputGraph_mass_bound input)
  dsimp only at bound ⊢
  have polynomial := network_vista_polynomial_arithmetic input.leaders.size input.rounds.size
    (Nat.size (input.leaders.size^2 * 2^(networkInput.encode input).length))
    (networkInput.encode input).length (network_agents_le_length input) (network_rounds_le_length input)
    (input_mass_bits_le input)
  exact bound.trans (by simpa only [InputAgent, Fintype.card_fin] using polynomial)
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open Executable
open scoped BigOperators
theorem finRange_sum {A : Type} [AddCommMonoid A] (n : Nat) (f : Fin n → A) :
    ((List.finRange n).map f).sum = ∑ x, f x := by
  rw [← List.sum_toFinset _ (List.nodup_finRange n)]
  congr 1
  ext x
  simp
theorem inputBundles_histories (input : Simulation.Input)
    (edge : InputAgent input → InputAgent input → Nat)
    (states : InputAgent input → Vista) (receiver : InputAgent input) (depth : Nat) :
    receivedHistories depth (senderBundles (List.finRange input.leaders.size) edge states receiver) =
      Counting.incoming edge (fun sender => decodeNode (states sender) depth (states sender).bottom) receiver := by
  rw [senderBundles_histories, finRange_sum]
  rfl
def inputVistaRun (input : Simulation.Input) : Nat → InputAgent input → Vista
  | 0, receiver => initialVista (inputLeader input receiver)
  | depth+1, receiver =>
      let previous := inputVistaRun input depth
      let bundles := senderBundles (List.finRange input.leaders.size)
        (inputGraph input (depth+1)) previous receiver
      let degree := ((List.finRange input.leaders.size).map
        (fun target => inputGraph input (depth+1) receiver target)).sum
      (updateVista? (previous receiver) bundles degree).getD (previous receiver)
theorem input_vista_update (input : Simulation.Input) (depth : Nat)
    (states : InputAgent input → Vista)
    (valid : ∀ sender, (states sender).valid = true)
    (levels : ∀ sender, ((states sender).node (states sender).bottom).level = depth)
    (histories : ∀ sender, decodeNode (states sender) depth (states sender).bottom =
      Counting.history (inputGraph input) (inputLeader input) depth sender)
    (receiver : InputAgent input) :
    ∃ next, updateVista? (states receiver)
      (senderBundles (List.finRange input.leaders.size) (inputGraph input (depth+1)) states receiver)
      (((List.finRange input.leaders.size).map
        (fun target => inputGraph input (depth+1) receiver target)).sum) = some next ∧
      next.valid = true ∧ (next.node next.bottom).level = depth+1 ∧
      decodeNode next (depth+1) next.bottom =
        Counting.history (inputGraph input) (inputLeader input) (depth+1) receiver := by
  have messages : ∀ message ∈ senderBundles (List.finRange input.leaders.size)
      (inputGraph input (depth+1)) states receiver,
      message.1.valid = true ∧ 0 < message.2 ∧
        (message.1.node message.1.bottom).level = ((states receiver).node (states receiver).bottom).level := by
    intro message present
    obtain ⟨sender, _, positive, rfl⟩ := mem_senderBundles _ _ _ _ _ present
    exact ⟨valid sender, positive, (levels sender).trans (levels receiver).symm⟩
  obtain ⟨next, updated, nextValid, nextLevel⟩ := updateVista_total (states receiver)
    (senderBundles (List.finRange input.leaders.size) (inputGraph input (depth+1)) states receiver)
    (((List.finRange input.leaders.size).map
      (fun target => inputGraph input (depth+1) receiver target)).sum) (valid receiver) messages
  refine ⟨next, updated, nextValid, nextLevel.trans (congrArg (·+1) (levels receiver)), ?_⟩
  have sound := (updateVista_sound _ _ _ _ updated).2
  have oldLevel := levels receiver
  subst depth
  rw [inputBundles_histories, finRange_sum] at sound
  have messageHistories : (fun sender => decodeNode (states sender)
      ((states receiver).node (states receiver).bottom).level (states sender).bottom) =
      Counting.history (inputGraph input) (inputLeader input)
        ((states receiver).node (states receiver).bottom).level := funext histories
  rw [messageHistories] at sound
  exact sound.trans (Prod.ext (histories receiver) (Prod.ext rfl rfl))
theorem inputVistaRun_correct (input : Simulation.Input) (depth : Nat) (receiver : InputAgent input) :
    (inputVistaRun input depth receiver).valid = true ∧
    ((inputVistaRun input depth receiver).node (inputVistaRun input depth receiver).bottom).level = depth ∧
    decodeNode (inputVistaRun input depth receiver) depth (inputVistaRun input depth receiver).bottom =
      Counting.history (inputGraph input) (inputLeader input) depth receiver := by
  induction depth generalizing receiver with
  | zero => exact ⟨initialVista_valid _, by simp [inputVistaRun, initialVista, Vista.node], rfl⟩
  | succ depth ih =>
      obtain ⟨next, updated, valid, level, history⟩ := input_vista_update input depth
        (inputVistaRun input depth) (fun sender => (ih sender).1)
        (fun sender => (ih sender).2.1) (fun sender => (ih sender).2.2) receiver
      simpa only [inputVistaRun, updated, Option.getD_some] using And.intro valid ⟨level, history⟩
def inputVistaArrayRun (input : Simulation.Input) : Nat → Array Vista
  | 0 => Array.ofFn (fun receiver : InputAgent input => initialVista (inputLeader input receiver))
  | depth+1 =>
      let previous := inputVistaArrayRun input depth
      let states := fun sender : InputAgent input =>
        (previous[sender.val]?).getD (initialVista (inputLeader input sender))
      Array.ofFn (fun receiver : InputAgent input =>
        let bundles := senderBundles (List.finRange input.leaders.size)
          (inputGraph input (depth+1)) states receiver
        let degree := ((List.finRange input.leaders.size).map
          (fun target => inputGraph input (depth+1) receiver target)).sum
        (updateVista? (states receiver) bundles degree).getD (states receiver))
theorem inputVistaArrayRun_eq (input : Simulation.Input) (depth : Nat) :
    inputVistaArrayRun input depth = Array.ofFn (inputVistaRun input depth) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [inputVistaArrayRun, ih, Array.getElem?_ofFn, Fin.isLt, dite_true,
        Fin.eta, Option.getD_some]
      rfl
def inputVistas (input : Simulation.Input) : Array Vista :=
  inputVistaArrayRun input input.rounds.size
@[simp] theorem inputVistas_size (input : Simulation.Input) :
    (inputVistas input).size = input.leaders.size := by simp [inputVistas, inputVistaArrayRun_eq]
@[simp] theorem inputVistas_get (input : Simulation.Input) (receiver : InputAgent input) :
    (inputVistas input)[receiver.val]'(by rw [inputVistas_size]; exact receiver.isLt) =
      inputVistaRun input input.rounds.size receiver := by simp [inputVistas, inputVistaArrayRun_eq]
theorem inputVistas_correct (input : Simulation.Input) (receiver : InputAgent input) :
    let v := (inputVistas input)[receiver.val]'(by rw [inputVistas_size]; exact receiver.isLt)
    v.valid = true ∧ (v.node v.bottom).level = input.rounds.size ∧
      decodeNode v input.rounds.size v.bottom = inputHistory input receiver := by
  simp only [inputVistas_get]
  exact inputVistaRun_correct input input.rounds.size receiver
theorem inputVistas_encoding_length (input : Simulation.Input) (receiver : InputAgent input) :
    let v := (inputVistas input)[receiver.val]'(by rw [inputVistas_size]; exact receiver.isLt)
    (vista.encode v).length ≤ 200*((networkInput.encode input).length+1)^5 := by
  dsimp only
  let v := (inputVistas input)[receiver.val]'(by rw [inputVistas_size]; exact receiver.isLt)
  obtain ⟨valid, depth, physical⟩ := inputVistas_correct input receiver
  have bound := physical_vista_encoding_length (inputGraph input) (inputLeader input)
    input.rounds.size receiver v valid depth physical
    (input.leaders.size^2 * 2^(networkInput.encode input).length) (inputGraph_mass_bound input)
  dsimp only at bound
  have polynomial := network_vista_polynomial_arithmetic input.leaders.size input.rounds.size
    (Nat.size (input.leaders.size^2 * 2^(networkInput.encode input).length))
    (networkInput.encode input).length (network_agents_le_length input) (network_rounds_le_length input)
    (input_mass_bits_le input)
  exact bound.trans (by simpa only [InputAgent, Fintype.card_fin] using polynomial)
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
theorem inputLeaderCount_le_agents (input : Simulation.Input) :
    inputLeaderCount input ≤ input.leaders.size := by
  simpa only [inputLeaderCount, Finset.card_univ, InputAgent, Fintype.card_fin] using
    Finset.card_filter_le (Finset.univ : Finset (InputAgent input))
      (fun agent => inputLeader input agent = true)
theorem inputLeaderCount_le_length (input : Simulation.Input) :
    inputLeaderCount input ≤ (networkInput.encode input).length :=
  (inputLeaderCount_le_agents input).trans (network_agents_le_length input)
theorem inputLeaderCount_bits_le_length (input : Simulation.Input) :
    (inputLeaderCount input).size ≤ (networkInput.encode input).length :=
  (Nat.size_le.mpr Nat.lt_two_pow_self).trans (inputLeaderCount_le_length input)
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open Executable
abbrev TwoOrderData := (Nat × List Nat) × (Nat × List Nat)
def networkWitness : Codec (List TwoOrderData) := list twoOrderWitness
def agentVista (input : Simulation.Input) (agent : InputAgent input) : Vista :=
  (inputVistas input)[agent.val]'(by rw [inputVistas_size]; exact agent.isLt)
theorem atMostOne_decode_iff (v : Vista) (ell t : Nat) (H : FullHistory t)
    (depth : (v.node v.bottom).level = t) (history : decodeNode v t v.bottom = H) :
    Realizability.AtMostOneVista ell v.denotes ↔ Realizability.AtMostOneVista ell H := by
  subst t
  rw [← history]
  rfl
theorem agentVista_atMostOne_iff (input : Simulation.Input) (agent : InputAgent input) :
    Realizability.AtMostOneVista (inputLeaderCount input) (agentVista input agent).denotes ↔
      Realizability.AtMostOneVista (inputLeaderCount input) (inputHistory input agent) := by
  obtain ⟨_, depth, history⟩ := inputVistas_correct input agent
  exact atMostOne_decode_iff _ _ _ _ depth history
theorem agentVista_input_length (input : Simulation.Input) (agent : InputAgent input) :
    (vistaInput.encode (agentVista input agent, inputLeaderCount input)).length ≤
      203 * ((networkInput.encode input).length + 1) ^ 5 := by
  have dag := inputVistas_encoding_length input agent
  have leaders := inputLeaderCount_bits_le_length input
  have power : (networkInput.encode input).length + 1 ≤
      ((networkInput.encode input).length + 1) ^ 5 := Nat.le_pow (by norm_num)
  rw [vistaInput_length]
  dsimp only [agentVista]
  nlinarith
def verifyNetworkWitness (input : Simulation.Input) (witness : List TwoOrderData) : Bool :=
  let vistas := inputVistas input
  witness.length == input.leaders.size &&
    (List.finRange input.leaders.size).all (fun agent =>
      match witness[agent.val]? with
      | none => false
      | some certificate => verifyTwoOrders
          (vistas[agent.val]'(by rw [inputVistas_size]; exact agent.isLt))
          (inputLeaderCount input) certificate)
theorem verifyNetworkWitness_iff (input : Simulation.Input) (witness : List TwoOrderData) :
    verifyNetworkWitness input witness = true ↔
      witness.length = input.leaders.size ∧ ∀ agent : InputAgent input,
        ∃ certificate, witness[agent.val]? = some certificate ∧
          verifyTwoOrders (agentVista input agent) (inputLeaderCount input) certificate = true := by
  simp only [verifyNetworkWitness, Bool.and_eq_true, beq_iff_eq, List.all_eq_true,
    List.mem_finRange, forall_true_left]
  apply and_congr_right'
  apply forall_congr'
  intro agent
  cases lookup : witness[agent.val]? with
  | none => simp only [Bool.false_eq_true, reduceCtorEq, false_and, exists_false]
  | some certificate =>
      simp only [Option.some.injEq, agentVista]
      exact ⟨fun checked => ⟨certificate, rfl, checked⟩, fun ⟨_, same, checked⟩ => same ▸ checked⟩
def InputSomeAgentKnows (input : Simulation.Input) : Prop :=
  networkValid input = true ∧ Realizability.SomeAgentKnows (inputLeaderCount input)
    (inputGraph input) (inputLeader input) input.rounds.size
theorem verifyNetworkWitness_sound (input : Simulation.Input) (witness : List TwoOrderData)
    (accepted : verifyNetworkWitness input witness = true) : ¬ InputSomeAgentKnows input := by
  rintro ⟨_, _, agent, unique⟩
  obtain ⟨certificate, _, checked⟩ := ((verifyNetworkWitness_iff input witness).mp accepted).2 agent
  have negative := (verifyTwoOrders_sound _ _ _ checked).2
  exact negative ((agentVista_atMostOne_iff input agent).mpr unique)
theorem networkWitness_length_bound (witness : List TwoOrderData) (bound : Nat)
    (bounded : ∀ value ∈ witness, (twoOrderWitness.encode value).length ≤ bound) :
    (networkWitness.encode witness).length ≤
      2 * witness.length.size + 1 + witness.length * bound := by
  rw [networkWitness, list_length]
  apply Nat.add_le_add_left
  induction witness with
  | nil => simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.zero_mul, le_refl]
  | cons head tail ih =>
      have first := bounded head List.mem_cons_self
      have rest := ih (fun value present => bounded value (List.mem_cons_of_mem head present))
      simp only [List.map_cons, List.sum_cons, List.length_cons]
      nlinarith
theorem verifyNetworkWitness_complete (input : Simulation.Input) (valid : networkValid input = true)
    (negative : ¬ InputSomeAgentKnows input) :
    ∃ witness : List TwoOrderData, verifyNetworkWitness input witness = true ∧
      (networkWitness.encode witness).length ≤
        (20 * 204 ^ 3 + 3) * ((networkInput.encode input).length + 1) ^ 16 := by
  classical
  let L := (networkInput.encode input).length
  have every : ∀ agent : InputAgent input,
      ¬ Realizability.AtMostOneVista (inputLeaderCount input) (agentVista input agent).denotes := by
    intro agent unique
    exact negative ⟨valid, networkValid_admissible input valid, agent,
      (agentVista_atMostOne_iff input agent).mp unique⟩
  have localWitness : ∀ agent : InputAgent input, ∃ witness : TwoOrderData,
      verifyTwoOrders (agentVista input agent) (inputLeaderCount input) witness = true ∧
      (twoOrderWitness.encode witness).length ≤ 20 * 204 ^ 3 * (L + 1) ^ 15 := by
    intro agent
    obtain ⟨first, second, counts₁, counts₂, different, accepted₁, accepted₂, _, _, bound⟩ :=
      vista_complement_encoded_witnesses (agentVista input agent)
        (inputVistas_correct input agent).1 (inputLeaderCount input) (every agent)
    refine ⟨((first, counts₁.toList), (second, counts₂.toList)), ?_, ?_⟩
    · apply (verifyTwoOrders_iff _ _ _).mpr
      exact ⟨different, by simpa only [Array.toArray_toList] using accepted₁,
        by simpa only [Array.toArray_toList] using accepted₂⟩
    · have inputBound := agentVista_input_length input agent
      have positive : 1 ≤ (L + 1) ^ 5 := Nat.one_le_pow _ _ (by omega)
      have lifted : (vistaInput.encode (agentVista input agent, inputLeaderCount input)).length + 1 ≤
          204 * (L + 1) ^ 5 := by dsimp only [L] at *; omega
      have cubed := Nat.pow_le_pow_left lifted 3
      rw [mul_pow, ← pow_mul] at cubed
      exact bound.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left 20 cubed)
  choose certificates checked bounds using localWitness
  let witness := List.ofFn certificates
  have length : witness.length = input.leaders.size := List.length_ofFn
  refine ⟨witness, (verifyNetworkWitness_iff input witness).mpr ⟨length, ?_⟩, ?_⟩
  · intro agent
    refine ⟨certificates agent, ?_, checked agent⟩
    simp only [witness, List.getElem?_ofFn, Fin.isLt, dite_true, Fin.eta]
  · have sized := networkWitness_length_bound witness (20 * 204 ^ 3 * (L + 1) ^ 15) (by
      intro value present
      obtain ⟨agent, rfl⟩ := (List.mem_ofFn.mp present)
      exact bounds agent)
    rw [length] at sized
    have agents := network_agents_le_length input
    have header : input.leaders.size.size ≤ input.leaders.size := Nat.size_le.mpr Nat.lt_two_pow_self
    have product := Nat.mul_le_mul_right (20 * 204 ^ 3 * (L + 1) ^ 15) agents
    have power : L + 1 ≤ (L + 1) ^ 16 := Nat.le_pow (by norm_num)
    have larger : L * (20 * 204 ^ 3 * (L + 1) ^ 15) ≤
        20 * 204 ^ 3 * (L + 1) ^ 16 := by
      calc
        _ ≤ (L + 1) * (20 * 204 ^ 3 * (L + 1) ^ 15) := Nat.mul_le_mul_right _ (Nat.le_succ _)
        _ = _ := by ring
    dsimp only [L] at *
    omega
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open Executable
open scoped BigOperators
theorem raw_input_vista_update (input : Simulation.Input) (depth : Nat)
    (states : InputAgent input → Vista)
    (valid : ∀ sender, (states sender).valid = true)
    (levels : ∀ sender, ((states sender).node (states sender).bottom).level = depth)
    (histories : ∀ sender, decodeNode (states sender) depth (states sender).bottom =
      Counting.history (inputGraph input) (inputLeader input) depth sender)
    (receiver : InputAgent input) :
    let next := rawUpdate (states receiver)
      (senderBundles (List.finRange input.leaders.size) (inputGraph input (depth+1)) states receiver)
      (((List.finRange input.leaders.size).map
        (fun target => inputGraph input (depth+1) receiver target)).sum)
    next.valid = true ∧ (next.node next.bottom).level = depth+1 ∧
      decodeNode next (depth+1) next.bottom =
        Counting.history (inputGraph input) (inputLeader input) (depth+1) receiver := by
  have messages : ∀ message ∈ senderBundles (List.finRange input.leaders.size)
      (inputGraph input (depth+1)) states receiver,
      message.1.valid = true ∧ 0 < message.2 ∧
        (message.1.node message.1.bottom).level = ((states receiver).node (states receiver).bottom).level := by
    intro message present
    obtain ⟨sender, _, positive, rfl⟩ := mem_senderBundles _ _ _ _ _ present
    exact ⟨valid sender, positive, (levels sender).trans (levels receiver).symm⟩
  have nextValid := rawUpdate_valid (states receiver) _
    (((List.finRange input.leaders.size).map
      (fun target => inputGraph input (depth+1) receiver target)).sum) (valid receiver) messages
  have correct := rawUpdate_correct (states receiver)
    (senderBundles (List.finRange input.leaders.size) (inputGraph input (depth+1)) states receiver)
    (((List.finRange input.leaders.size).map
      (fun target => inputGraph input (depth+1) receiver target)).sum) (valid receiver)
    (fun m hm => ⟨(messages m hm).1, (messages m hm).2.2⟩)
  refine ⟨nextValid, correct.2.2.1.trans (congrArg (·+1) (levels receiver)), ?_⟩
  have sound := correct.2.2.2
  have oldLevel := levels receiver
  subst depth
  rw [inputBundles_histories, finRange_sum] at sound
  have messageHistories : (fun sender => decodeNode (states sender)
      ((states receiver).node (states receiver).bottom).level (states sender).bottom) =
      Counting.history (inputGraph input) (inputLeader input)
        ((states receiver).node (states receiver).bottom).level := funext histories
  rw [messageHistories] at sound
  exact sound.trans (Prod.ext (histories receiver) (Prod.ext rfl rfl))
def rawInputVistaRun (input : Simulation.Input) : Nat → InputAgent input → Vista
  | 0, receiver => initialVista (inputLeader input receiver)
  | depth+1, receiver =>
      let previous := rawInputVistaRun input depth
      rawUpdate (previous receiver)
        (senderBundles (List.finRange input.leaders.size) (inputGraph input (depth+1)) previous receiver)
        (((List.finRange input.leaders.size).map
          (fun target => inputGraph input (depth+1) receiver target)).sum)
theorem rawInputVistaRun_correct (input : Simulation.Input) (depth : Nat) (receiver : InputAgent input) :
    (rawInputVistaRun input depth receiver).valid = true ∧
    ((rawInputVistaRun input depth receiver).node (rawInputVistaRun input depth receiver).bottom).level = depth ∧
    decodeNode (rawInputVistaRun input depth receiver) depth (rawInputVistaRun input depth receiver).bottom =
      Counting.history (inputGraph input) (inputLeader input) depth receiver := by
  induction depth generalizing receiver with
  | zero => exact ⟨initialVista_valid _, by simp [rawInputVistaRun, initialVista, Vista.node], rfl⟩
  | succ depth ih =>
      exact raw_input_vista_update input depth (rawInputVistaRun input depth)
        (fun sender => (ih sender).1) (fun sender => (ih sender).2.1)
        (fun sender => (ih sender).2.2) receiver
def rawInputVistaArrayRun (input : Simulation.Input) : Nat → Array Vista
  | 0 => Array.ofFn (fun receiver : InputAgent input => initialVista (inputLeader input receiver))
  | depth+1 =>
      let previous := rawInputVistaArrayRun input depth
      let states := fun sender : InputAgent input =>
        (previous[sender.val]?).getD (initialVista (inputLeader input sender))
      Array.ofFn (fun receiver : InputAgent input =>
        rawUpdate (states receiver)
          (senderBundles (List.finRange input.leaders.size) (inputGraph input (depth+1)) states receiver)
          (((List.finRange input.leaders.size).map
            (fun target => inputGraph input (depth+1) receiver target)).sum))
theorem rawInputVistaArrayRun_eq (input : Simulation.Input) (depth : Nat) :
    rawInputVistaArrayRun input depth = Array.ofFn (rawInputVistaRun input depth) := by
  induction depth with
  | zero => rfl
  | succ depth ih =>
      simp only [rawInputVistaArrayRun, ih, Array.getElem?_ofFn, Fin.isLt, dite_true,
        Fin.eta, Option.getD_some]
      rfl
def rawInputVistas (input : Simulation.Input) : Array Vista :=
  rawInputVistaArrayRun input input.rounds.size
@[simp] theorem rawInputVistas_size (input : Simulation.Input) :
    (rawInputVistas input).size = input.leaders.size := by simp [rawInputVistas, rawInputVistaArrayRun_eq]
@[simp] theorem rawInputVistas_get (input : Simulation.Input) (receiver : InputAgent input) :
    (rawInputVistas input)[receiver.val]'(by rw [rawInputVistas_size]; exact receiver.isLt) =
      rawInputVistaRun input input.rounds.size receiver := by simp [rawInputVistas, rawInputVistaArrayRun_eq]
theorem rawInputVistas_correct (input : Simulation.Input) (receiver : InputAgent input) :
    let v := (rawInputVistas input)[receiver.val]'(by rw [rawInputVistas_size]; exact receiver.isLt)
    v.valid = true ∧ (v.node v.bottom).level = input.rounds.size ∧
      decodeNode v input.rounds.size v.bottom = inputHistory input receiver := by
  simp only [rawInputVistas_get]
  exact rawInputVistaRun_correct input input.rounds.size receiver
theorem rawInputVistaRun_encoding_length (input : Simulation.Input) (depth : Nat)
    (within : depth ≤ input.rounds.size) (receiver : InputAgent input) :
    (vista.encode (rawInputVistaRun input depth receiver)).length ≤
      200*((networkInput.encode input).length+1)^5 := by
  obtain ⟨valid, level, physical⟩ := rawInputVistaRun_correct input depth receiver
  have bound := physical_vista_encoding_length (inputGraph input) (inputLeader input)
    depth receiver (rawInputVistaRun input depth receiver) valid level physical
    (input.leaders.size^2 * 2^(networkInput.encode input).length)
    (fun r positive before => inputGraph_mass_bound input r positive (before.trans within))
  have polynomial := network_vista_polynomial_arithmetic input.leaders.size depth
    (Nat.size (input.leaders.size^2 * 2^(networkInput.encode input).length))
    (networkInput.encode input).length (network_agents_le_length input)
    (within.trans (network_rounds_le_length input)) (input_mass_bits_le input)
  exact bound.trans (by simpa only [InputAgent, Fintype.card_fin] using polynomial)
theorem rawInputVistas_encoding_length (input : Simulation.Input) (receiver : InputAgent input) :
    let v := (rawInputVistas input)[receiver.val]'(by rw [rawInputVistas_size]; exact receiver.isLt)
    (vista.encode v).length ≤ 200*((networkInput.encode input).length+1)^5 := by
  simp only [rawInputVistas_get]
  exact rawInputVistaRun_encoding_length input _ le_rfl receiver
def rawAgentVista (input : Simulation.Input) (agent : InputAgent input) : Vista :=
  (rawInputVistas input)[agent.val]'(by rw [rawInputVistas_size]; exact agent.isLt)
theorem rawAgentVista_atMostOne_iff (input : Simulation.Input) (agent : InputAgent input) :
    Realizability.AtMostOneVista (inputLeaderCount input) (rawAgentVista input agent).denotes ↔
      Realizability.AtMostOneVista (inputLeaderCount input) (inputHistory input agent) := by
  obtain ⟨_, depth, history⟩ := rawInputVistas_correct input agent
  exact atMostOne_decode_iff _ _ _ _ depth history
theorem rawAgentVista_input_length (input : Simulation.Input) (agent : InputAgent input) :
    (vistaInput.encode (rawAgentVista input agent, inputLeaderCount input)).length ≤
      203*((networkInput.encode input).length+1)^5 := by
  have dag := rawInputVistas_encoding_length input agent
  have leaders := inputLeaderCount_bits_le_length input
  have power : (networkInput.encode input).length+1 ≤
      ((networkInput.encode input).length+1)^5 := Nat.le_pow (by norm_num)
  rw [vistaInput_length]
  dsimp only [rawAgentVista]
  nlinarith
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
def tabulate (n t : Nat) (leader : Fin n → Bool) (G : Nat → Fin n → Fin n → Nat) : Simulation.Input :=
  { leaders := Array.ofFn leader
    rounds := Array.ofFn (fun r : Fin t =>
      Array.ofFn (fun a : Fin n => Array.ofFn (G (r.val+1) a))) }
@[simp] theorem tabulate_agents (n t : Nat) (leader : Fin n → Bool)
    (G : Nat → Fin n → Fin n → Nat) : (tabulate n t leader G).leaders.size = n := by
  simp [tabulate]
@[simp] theorem tabulate_rounds (n t : Nat) (leader : Fin n → Bool)
    (G : Nat → Fin n → Fin n → Nat) : (tabulate n t leader G).rounds.size = t := by
  simp [tabulate]
def tabulateEquiv (n t : Nat) (leader : Fin n → Bool) (G : Nat → Fin n → Fin n → Nat) :
    InputAgent (tabulate n t leader G) ≃ Fin n := finCongr (tabulate_agents n t leader G)
theorem tabulate_leader (n t : Nat) (leader : Fin n → Bool) (G : Nat → Fin n → Fin n → Nat)
    (a : InputAgent (tabulate n t leader G)) :
    inputLeader (tabulate n t leader G) a = leader (tabulateEquiv n t leader G a) := by
  simp [inputLeader, tabulate, tabulateEquiv, finCongr]
  rfl
theorem tabulate_matrix (n t : Nat) (leader : Fin n → Bool) (G : Nat → Fin n → Fin n → Nat)
    (r : Fin t) (a b : InputAgent (tabulate n t leader G)) :
    matrixEdge ((tabulate n t leader G).rounds[r.val]'(by rw [tabulate_rounds]; exact r.isLt))
      (tabulate n t leader G).leaders.size a b =
      G (r.val+1) (tabulateEquiv n t leader G a) (tabulateEquiv n t leader G b) := by
  have ha : a.val < n := by simpa using a.isLt
  have hb : b.val < n := by simpa using b.isLt
  simp [tabulate, matrixEdge, tabulateEquiv, finCongr, ha, hb]
  rfl
theorem tabulate_graph (n t : Nat) (leader : Fin n → Bool) (G : Nat → Fin n → Fin n → Nat)
    (r : Nat) (positive : 0 < r) (within : r ≤ t)
    (a b : InputAgent (tabulate n t leader G)) :
    inputGraph (tabulate n t leader G) r a b =
      G r (tabulateEquiv n t leader G a) (tabulateEquiv n t leader G b) := by
  let index : Fin t := ⟨r-1, by omega⟩
  let listed : Fin (tabulate n t leader G).rounds.size := ⟨r-1, by rw [tabulate_rounds]; omega⟩
  have round : listed.val+1 = r := by dsimp [listed]; omega
  rw [← round, inputGraph_listed]
  simpa only [index, listed] using tabulate_matrix n t leader G index a b
theorem tabulate_history (n t : Nat) (leader : Fin n → Bool) (G : Nat → Fin n → Fin n → Nat)
    (r : Nat) (within : r ≤ t) (a : InputAgent (tabulate n t leader G)) :
    history (inputGraph (tabulate n t leader G)) (inputLeader (tabulate n t leader G)) r a =
      history G leader r (tabulateEquiv n t leader G a) :=
  history_equiv (tabulateEquiv n t leader G) _ _ _ _ r
    (tabulate_leader n t leader G)
    (fun round positive bounded => tabulate_graph n t leader G round positive (bounded.trans within)) a
theorem tabulate_leaderCount (n t : Nat) (leader : Fin n → Bool) (G : Nat → Fin n → Fin n → Nat) :
    inputLeaderCount (tabulate n t leader G) = Counting.leaderCount leader :=
  leaderCount_equiv (tabulateEquiv n t leader G) _ _ (tabulate_leader n t leader G)
theorem tabulate_valid (n t : Nat) (leader : Fin n → Bool) (G : Nat → Fin n → Fin n → Nat)
    (population : 0 < n) (leaders : 0 < Counting.leaderCount leader)
    (connected : ∀ r, 0 < r → r ≤ t → DirectedCounting.StronglyConnected (fun a b => 0 < G r a b)) :
    networkValid (tabulate n t leader G) = true := by
  apply (networkValid_iff _).mpr
  refine ⟨by simpa only [tabulate_agents] using population,
    by simpa only [tabulate_leaderCount] using leaders, ?_⟩
  intro round
  let r : Fin t := ⟨round.val, by have := round.isLt; simpa only [tabulate_rounds] using this⟩
  constructor
  · simp only [matrixShape, tabulate, Array.size_ofFn, Array.getElem_ofFn,
      beq_self_eq_true, Bool.true_and]
    simp [Array.all_iff_forall]
  · apply connected_equiv (tabulateEquiv n t leader G) _ (G (r.val+1))
      (tabulate_matrix n t leader G r)
    exact connected (r.val+1) (by omega) (by have := r.isLt; omega)
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
theorem array_length_le {A : Type} (codec : Codec A) (values : Array A) (B : Nat)
    (bounded : ∀ value ∈ values.toList, (codec.encode value).length ≤ B) :
    ((array codec).encode values).length ≤ 2*values.size.size+1+values.size*B := by
  have sum := List.sum_le_sum (l := values.toList)
    (f := fun value => (codec.encode value).length) (g := fun _ => B) bounded
  simp only [List.map_const', List.sum_replicate, Array.length_toList, smul_eq_mul] at sum
  rw [array_length]
  omega
theorem array_ofFn_length_le {A : Type} (codec : Codec A) {n : Nat} (f : Fin n → A)
    (B : Nat) (bounded : ∀ i, (codec.encode (f i)).length ≤ B) :
    ((array codec).encode (Array.ofFn f)).length ≤ 2*n.size+1+n*B := by
  have bound := array_length_le codec (Array.ofFn f) B (by
    intro value present
    have member : value ∈ Array.ofFn f := by simpa only [Array.mem_def] using present
    obtain ⟨i, rfl⟩ := Array.mem_ofFn.mp member
    exact bounded i)
  simpa only [Array.size_ofFn] using bound
def tabulateLengthBound (n t B : Nat) : Nat :=
  (2*n.size+1+n) + (2*t.size+1+t*(2*n.size+1+n*(2*n.size+1+n*(2*B+1))))
theorem tabulate_encoding_length (n t : Nat) (leader : Fin n → Bool)
    (G : Nat → Fin n → Fin n → Nat) (B : Nat)
    (labels : ∀ r, 0 < r → r ≤ t → ∀ a b, (G r a b).size ≤ B) :
    (networkInput.encode (tabulate n t leader G)).length ≤ tabulateLengthBound n t B := by
  have leaders := array_ofFn_length_le boolean leader 1 (by intro a; simp [boolean])
  have rounds := array_ofFn_length_le (array (array natural))
    (fun r : Fin t => Array.ofFn (fun a : Fin n => Array.ofFn (G (r.val+1) a)))
    (2*n.size+1+n*(2*n.size+1+n*(2*B+1))) (by
      intro r
      apply array_ofFn_length_le
      intro a
      apply array_ofFn_length_le
      intro b
      rw [natural_length]
      have bounded := labels (r.val+1) (by omega) (by have := r.isLt; omega) a b
      omega)
  rw [networkInput_length]
  simpa only [tabulate, tabulateLengthBound, Nat.mul_one] using Nat.add_le_add leaders rounds
theorem tabulateLengthBound_polynomial (n t B L : Nat)
    (agents : n ≤ L) (rounds : t ≤ L) (labels : B ≤ L) :
    tabulateLengthBound n t B ≤ 12*(L+1)^4 := by
  have nb : n.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans agents
  have tb : t.size ≤ L := (Nat.size_le.mpr Nat.lt_two_pow_self).trans rounds
  have row : 2*n.size+1+n*(2*B+1) ≤ 2*L+1+L*(2*L+1) := by
    have := Nat.mul_le_mul agents (show 2*B+1 ≤ 2*L+1 by omega)
    omega
  have matrix : 2*n.size+1+n*(2*n.size+1+n*(2*B+1)) ≤
      2*L+1+L*(2*L+1+L*(2*L+1)) := by
    have := Nat.mul_le_mul agents row
    omega
  have total := Nat.mul_le_mul rounds matrix
  unfold tabulateLengthBound
  nlinarith [Nat.zero_le (L^2), Nat.zero_le (L^3)]
end Counting.Encoding
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
open Executable
def rawRound (leaders : Array Bool) (graph : Simulation.RoundGraph) (previous : Array Vista) : Array Vista :=
  let states := fun sender : Fin leaders.size =>
    (previous[sender.val]?).getD (initialVista leaders[sender.val])
  Array.ofFn (fun receiver : Fin leaders.size =>
    rawUpdate (states receiver)
      (senderBundles (List.finRange leaders.size) (matrixEdge graph leaders.size) states receiver)
      (((List.finRange leaders.size).map
        (fun target => matrixEdge graph leaders.size receiver target)).sum))
theorem rawInputVistaArrayRun_succ_listed (input : Simulation.Input) (depth : Nat)
    (within : depth < input.rounds.size) :
    rawInputVistaArrayRun input (depth+1) =
      rawRound input.leaders input.rounds[depth] (rawInputVistaArrayRun input depth) := by
  have graph := inputGraph_listed input ⟨depth, within⟩
  simp only [rawInputVistaArrayRun, graph, rawRound, inputLeader]
theorem rawInputVistaArrayRun_initial (input : Simulation.Input) :
    rawInputVistaArrayRun input 0 = input.leaders.map initialVista := by
  change Array.ofFn (fun i : Fin input.leaders.size => initialVista input.leaders[i.val]) = _
  have mapped := Array.map_ofFn (f := fun i : Fin input.leaders.size => input.leaders[i.val])
    (g := initialVista)
  simpa only [Array.ofFn_getElem, Function.comp_def] using mapped.symm
theorem rawInputVistaArrayRun_fold (input : Simulation.Input) (depth : Nat)
    (within : depth ≤ input.rounds.size) :
    rawInputVistaArrayRun input depth =
      (input.rounds.toList.take depth).foldl (fun states graph => rawRound input.leaders graph states)
        (input.leaders.map initialVista) := by
  induction depth with
  | zero => simp only [List.take_zero, List.foldl_nil, rawInputVistaArrayRun_initial]
  | succ depth ih =>
      have inside : depth < input.rounds.size := by omega
      rw [rawInputVistaArrayRun_succ_listed input depth inside, ih (by omega)]
      rw [List.take_succ_eq_append_getElem (by simpa using inside)]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Array.getElem_toList]
theorem rawInputVistas_fold (input : Simulation.Input) :
    rawInputVistas input =
      input.rounds.foldl (fun states graph => rawRound input.leaders graph states)
        (input.leaders.map initialVista) := by
  rw [rawInputVistas, rawInputVistaArrayRun_fold input _ le_rfl]
  simp only [← Array.length_toList, List.take_length, Array.foldl_toList]
theorem rawInputVistaArrayRun_encoding_length (input : Simulation.Input) (depth : Nat)
    (within : depth ≤ input.rounds.size) :
    ((array vista).encode (rawInputVistaArrayRun input depth)).length ≤
      203*((networkInput.encode input).length+1)^6 := by
  rw [rawInputVistaArrayRun_eq]
  have bound := array_ofFn_length_le vista (rawInputVistaRun input depth)
    (200*((networkInput.encode input).length+1)^5)
    (rawInputVistaRun_encoding_length input depth within)
  let L := (networkInput.encode input).length
  have size : input.leaders.size.size ≤ L :=
    (Nat.size_le.mpr Nat.lt_two_pow_self).trans (network_agents_le_length input)
  have count : input.leaders.size ≤ L := network_agents_le_length input
  have powerBound : L+1 ≤ (L+1)^6 := Nat.le_self_pow (by decide) _
  have payload : input.leaders.size*(200*(L+1)^5) ≤ 200*(L+1)^6 := by
    calc
      _ ≤ (L+1)*(200*(L+1)^5) := Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  change _ ≤ 203*(L+1)^6
  change _ ≤ 2*input.leaders.size.size+1+input.leaders.size*(200*(L+1)^5) at bound
  omega
theorem rawInputVistas_array_encoding_length (input : Simulation.Input) :
    ((array vista).encode (rawInputVistas input)).length ≤
      203*((networkInput.encode input).length+1)^6 :=
  rawInputVistaArrayRun_encoding_length input _ le_rfl
end Counting.Encoding
end
section
namespace Counting.StackMachine.NetworkVista.Reader
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {α : Type} {codec : Encoding.Codec α}
  (parser : VerifiedParser 15 0 1 2 α codec)
def arrayRead : Routine 19 :=
  sequence (ofProgram (ListPrograms.copyProgram 18 17 0 3))
    (sequence (wideParser DagParser.natural).routine
      (sequence (clear 2)
        (sequence (ofProgram (ListPrograms.copyProgram 18 18 20 3))
          (sequence ((wideParser parser).read 20)
            (sequence (clear 0) (ofProgram (ListPrograms.reverseProgram 19 2 19)))))))
theorem arrayRead_get (store : Store 19) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 17,r≠1 → store (parserRoles r)=[])
    (e19 : store 19=[]) (e20 : store 20=[])
    (values : List α) (index : Fin values.length) (suffix : List Bool)
    (source : store 17=(Encoding.list codec).encode values++suffix)
    (position : (store 18).length=index.val) :
    ∃ time ≤ (2*(store 18).length+3)*Complexity.polynomial parser.coefficient parser.exponent (store 17).length+
        200*((store 17).length+1)^2+8*(store 18).length+30,
      Executes (arrayRead parser) store time (Function.update store 19 (codec.encode values[index])) := by
  have empty (r:Fin 17) (different:r≠1) : store (parserRoles r)=[] := work r different
  have e0 : store 0=[] := empty 0 (by decide)
  have e2 : store 2=[] := empty 2 (by decide)
  have e3 : store 3=[] := empty 3 (by decide)
  have copy := copy_executes 18 (17:Fin 21) 0 3 (by decide) (by decide) (by decide) store e3
  rw [e0,List.append_nil] at copy
  let copied := Function.update store 0 (store 17)
  have parserWork : ∀r∈(wideParser DagParser.natural).work,copied r=[] := by
    intro r member
    obtain ⟨i,present,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨n0,n1,_⟩ := DagParser.natural.separate i present
    have mapped : parserRoles i≠0 := by intro eq;exact n0 (parserRoles.injective eq)
    simpa [copied,mapped] using empty i n1
  obtain ⟨t0,b0,r0⟩ := (wideParser DagParser.natural).executes copied accepted tail
    (by simp [copied,status]) parserWork
  have parsed : (wideParser DagParser.natural).effect (copied 0)=
      ⟨Encoding.sequence codec values++suffix,Encoding.natural.encode values.length,true⟩ := by
    rw [show copied 0=store 17 by simp [copied],source]
    change DagParser.natural.effect ((Encoding.natural.encode values.length++Encoding.sequence codec values)++suffix)=_
    rw [List.append_assoc,DagParser.natural.roundtrip]
  rw [parsed] at r0
  let header := parseStore 0 1 2 copied accepted tail
    ⟨Encoding.sequence codec values++suffix,Encoding.natural.encode values.length,true⟩
  have clearHeader := clear_executes (2:Fin 21) header
  have headerAt : header 2=(Encoding.natural.encode values.length).reverse := by simp [header,parseStore,copied,e2]
  rw [headerAt,List.length_reverse] at clearHeader
  let ready := Function.update header 2 []
  have copyIndex := copy_executes 18 (18:Fin 21) 20 3 (by decide) (by decide) (by decide) ready
    (by simp [ready,header,parseStore,copied,e3])
  have sameIndex : ready 18=store 18 := by simp [ready,header,parseStore,copied]
  rw [sameIndex,show ready 20=[] by simp [ready,header,parseStore,copied,e20],List.append_nil] at copyIndex
  let indexed := Function.update ready 20 (store 18)
  have indexedSource : indexed 0=Encoding.sequence codec values++suffix := by simp [indexed,ready,header,parseStore]
  have indexedWork : ∀r∈(wideParser parser).work,indexed r=[] := by
    intro r member
    obtain ⟨i,present,rfl⟩ := Finset.mem_map.mp member
    obtain ⟨n0,n1,n2⟩ := parser.separate i present
    have no0:parserRoles i≠0 := by intro eq;exact n0 (parserRoles.injective eq)
    have no1:parserRoles i≠1 := by intro eq;exact n1 (parserRoles.injective eq)
    have no2:parserRoles i≠2 := by intro eq;exact n2 (parserRoles.injective eq)
    have no20:parserRoles i≠20 := by
      intro eq
      have value := congrArg (fun r:Fin 21=>r.val) eq
      change i.val=20 at value
      have := i.isLt
      omega
    simpa [indexed,ready,header,parseStore,copied,no0,no1,no2,no20] using empty i n1
  obtain ⟨t1,b1,r1⟩ := (wideParser parser).read_executes (by decide) (by decide) (by decide)
    20 (by decide) (by decide) (by decide) (by
      intro member
      obtain ⟨i,_,same⟩ := Finset.mem_map.mp member
      have value := congrArg (fun r:Fin 21=>r.val) same
      change i.val=20 at value
      have := i.isLt
      omega) (store 18) indexed accepted tail
    (by simp [indexed,ready,header,parseStore,Bool.and_true]) indexedWork
    (by simp [indexed,ready]) (by simp [indexed]) (store 17).length
    (by rw [indexedSource,source];simp only [Encoding.list,List.length_append];omega)
  rw [indexedSource,position,(wideParser parser).read_get] at r1
  let selected := parseStore 0 1 2 (Function.update indexed 20 []) accepted tail
    ⟨Encoding.sequence codec (values.drop (index.val+1))++suffix,codec.encode values[index],true⟩
  have clearSource := clear_executes (0:Fin 21) selected
  rw [show selected 0=Encoding.sequence codec (values.drop (index.val+1))++suffix by simp [selected,parseStore]] at clearSource
  have reverse := reverse_executes 19 (2:Fin 21) 19 (by decide) (Function.update selected 0 [])
  rw [show Function.update selected 0 [] 2=(codec.encode values[index]).reverse by simp [selected,parseStore,indexed,ready],
    show Function.update selected 0 [] 19=[] by simp [selected,parseStore,indexed,ready,header,copied,e19],
    List.length_reverse,List.reverse_reverse,List.append_nil] at reverse
  have final : Function.update (Function.update (Function.update selected 0 []) 2 []) 19 (codec.encode values[index])=
      Function.update store 19 (codec.encode values[index]) := by
    funext r
    fin_cases r <;> simp [selected,parseStore,indexed,ready,header,copied,status,e0,e2,e20]
  rw [final] at reverse
  have inputLength : (copied 0).length=(store 17).length := by simp [copied]
  rw [inputLength] at b0
  have headerSize : (Encoding.natural.encode values.length).length≤(store 17).length := by
    rw [source];simp only [Encoding.list,List.length_append];omega
  have remainingSize : (Encoding.sequence codec (values.drop (index.val+1))++suffix).length≤(store 17).length := by
    have remaining := parser.read_suffix_le index.val (Encoding.sequence codec values++suffix)
    rw [parser.read_get] at remaining
    change (Encoding.sequence codec (values.drop (index.val+1))++suffix).length≤ _ at remaining
    rw [source];simp only [Encoding.list,List.length_append] at *;omega
  have outputSize := parser.read_code_le index.val (Encoding.sequence codec values++suffix)
  rw [parser.read_get] at outputSize
  change (codec.encode values[index]).length≤ Complexity.polynomial parser.coefficient parser.exponent
    (Encoding.sequence codec values++suffix).length at outputSize
  have sourceSize : (Encoding.sequence codec values++suffix).length≤(store 17).length := by
    rw [source];simp only [Encoding.list,List.length_append];omega
  have codeBound : (codec.encode values[index]).length≤ Complexity.polynomial parser.coefficient parser.exponent (store 17).length := by
    apply outputSize.trans
    unfold Complexity.polynomial
    gcongr
  change t0≤ Complexity.polynomial 40 1 (store 17).length at b0
  change t1 ≤ (store 18).length*(2*Complexity.polynomial parser.coefficient parser.exponent (store 17).length+2)+
    Complexity.polynomial parser.coefficient parser.exponent (store 17).length+4 at b1
  have linear : (store 17).length+1≤((store 17).length+1)^2 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,copy.sequence (r0.sequence (clearHeader.sequence (copyIndex.sequence (r1.sequence (clearSource.sequence reverse)))))⟩
  unfold Complexity.polynomial at b0 b1 codeBound ⊢
  simp only [pow_one] at b0
  nlinarith only [b0,b1,codeBound,remainingSize,headerSize,linear]
end Counting.StackMachine.NetworkVista.Reader
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
theorem row_sum_fin (row : Array Nat) (n : Nat) (shape : row.size=n) :
    row.toList.sum=∑ b : Fin n,row[b.val]?.getD 0 := by
  subst n
  have result:=Fin.sum_univ_getElem row.toList
  simpa using result.symm
theorem matrix_row_sum (n : Nat) (graph : Simulation.RoundGraph)
    (shape : matrixShape n graph=true) (a : Fin n) :
    (graph[a.val]?.getD #[]).toList.sum=∑ b : Fin n,matrixEdge graph n a b := by
  simp only [matrixShape,Bool.and_eq_true,beq_iff_eq,Array.all_eq_true] at shape
  obtain ⟨dimension,rows⟩:=shape
  have inside : a.val<graph.size := by have:=a.isLt;omega
  have rowShape : (graph[a.val]?.getD #[]).size=n := by
    simpa only [Array.getElem?_eq_getElem inside,Option.getD_some] using rows a.val inside
  exact row_sum_fin (graph[a.val]?.getD #[]) n rowShape
end Counting.Encoding
end


