-- Prove2me | Definitions.hex_39.hex_59.Def_ADDN_A02_045
-- name    : ADDN_A02_045
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:38:58.071756+00:00
-- url     : https://prove2.me/theorems/3959eabd-87d3-520c-9098-19b0dad9ddeb
-- title:
--   ADDN library part A02_045
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagSortEmit`, `Counting.StackDagSortPending`, `Counting.StackDagSortFinish`, `Counting.DagSortInsertionBounds`, `Counting.StackDagSortQuery`, `Counting.StackRealizabilityCountsShape`, `Counting.StackRealizabilityCountsSpec`, `Counting.StackRealizabilityBottom`, `Counting.StackRealizabilityDepthRead`, `Counting.StackRealizabilityDepthFrame`, `Counting.StackRealizabilityMaskPrefix`, `Counting.StackRealizabilityMaskSlots`, `Counting.StackRealizabilityInitialAccumulate` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_010`, `Definitions.Def_ADDN_A01_020`, `Definitions.Def_ADDN_A01_032`, `Definitions.Def_ADDN_A01_042`, `Definitions.Def_ADDN_Q01_01`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_66.hex_48.Def_ADDN_A01_010
import Definitions.hex_6e.hex_14.Def_ADDN_A01_020
import Definitions.hex_6e.hex_2c.Def_ADDN_A01_032
import Definitions.hex_a6.hex_c6.Def_ADDN_A01_042
import Definitions.hex_79.hex_e7.Def_ADDN_Q01_01

section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def emitCurrent : Routine 94 := sequence (frameRoutine 93 88 65 89)
  (ofProgram (ListPrograms.reverseProgram 94 65 83))
def emitCurrentCost (record : Record) : Nat :=
  5*record.1.bits.length+2*(recordCodec.encode record).length+6
theorem emitCurrent_executes (store : Store 94) (record : Record)
    (nodeAt : store 65=Encoding.node.encode record.2) (indexAt : store 88=record.1.bits)
    (scratchEmpty : store 89=[]) :
    Executes emitCurrent store (emitCurrentCost record)
      (Function.update (Function.update (Function.update store 65 []) 88 [])
        83 ((recordCodec.encode record).reverse++store 83)) := by
  have framed := frame_executes_updates 93 (88:Fin 96) 65 89 (by decide) (by decide) (by decide)
    store scratchEmpty
  rw [indexAt,nodeAt] at framed
  let assembled := Function.update (Function.update store 88 []) 65 (recordCodec.encode record)
  change Executes (frameRoutine 93 88 65 89) store (5*record.1.bits.length+4) assembled at framed
  have emitted := reverse_executes 94 (65:Fin 96) 83 (by decide) assembled
  have source : assembled 65=recordCodec.encode record := by simp [assembled]
  have target : assembled 83=store 83 := by simp [assembled]
  rw [source,target] at emitted
  have final : Function.update (Function.update assembled 65 []) 83
      ((recordCodec.encode record).reverse++store 83)=
      Function.update (Function.update (Function.update store 65 []) 88 [])
        83 ((recordCodec.encode record).reverse++store 83) := by
    funext r
    by_cases r65 : r=65 <;> by_cases r83 : r=83 <;> by_cases r88 : r=88 <;>
      simp [assembled,r65,r83,r88]
  rw [final] at emitted
  convert framed.sequence emitted using 1 <;> first | rfl | (unfold emitCurrentCost;omega)
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine
set_option backward.isDefEq.respectTransparency false
def finishPending : Routine 94 := sequence (pushBit 66 true) selectInsertion
def pendingCost (store : Store 94) (inserted : Bool) : Nat :=
  if inserted then 7 else 7*(store 82).length+15
def pendingResult (store : Store 94) (inserted : Bool) : Store 94 :=
  Function.update (Function.update store 84 [true])
    83 (if inserted then store 83 else (store 82).reverse++store 83)
theorem finishPending_executes (store : Store 94) (inserted : Bool)
    (flagAt : store 84=[inserted]) (flagEmpty : store 66=[])
    (empty86 : store 86=[]) (empty89 : store 89=[]) :
    Executes finishPending store (pendingCost store inserted) (pendingResult store inserted) := by
  have push := pushBit_executes (66:Fin 96) true store
  rw [flagEmpty] at push
  let marked := Function.update store 66 [true]
  have select := selectInsertion_executes marked inserted true (by simp [marked,flagAt])
    (by simp [marked]) (by simp [marked,empty86]) (by simp [marked,empty89])
  have final : selectedStore marked inserted true=pendingResult store inserted := by
    funext r
    by_cases r66 : r=66 <;> by_cases r83 : r=83 <;> by_cases r84 : r=84 <;> cases inserted <;>
      simp [marked,selectedStore,pendingResult,r66,r83,r84,flagEmpty]
  rw [final] at select
  convert push.sequence select using 1 <;> first | rfl | (cases inserted <;> simp [pendingCost,selectionCost,marked];omega)
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine
set_option backward.isDefEq.respectTransparency false
def finishInsertion : Routine 94 := sequence finishPending
  (sequence (ofProgram (ListPrograms.reverseProgram 94 83 91)) (clear 84))
def finishInsertionWord (store : Store 94) (inserted : Bool) : List Bool :=
  (if inserted then store 83 else (store 82).reverse++store 83).reverse
def finishInsertionCost (store : Store 94) (inserted : Bool) : Nat :=
  pendingCost store inserted+2*(finishInsertionWord store inserted).length+5
theorem finishInsertion_executes (store : Store 94) (inserted : Bool)
    (flagAt : store 84=[inserted]) (flagEmpty : store 66=[])
    (empty86 : store 86=[]) (empty89 : store 89=[]) (outputEmpty : store 91=[]) :
    Executes finishInsertion store (finishInsertionCost store inserted)
      (Function.update (Function.update (Function.update store 83 []) 84 [])
        91 (finishInsertionWord store inserted)) := by
  have pending := finishPending_executes store inserted flagAt flagEmpty empty86 empty89
  let completed := pendingResult store inserted
  have reverseRun := reverse_executes 94 (83:Fin 96) 91 (by decide) completed
  have source : completed 83=(if inserted then store 83 else (store 82).reverse++store 83) := by
    simp [completed,pendingResult]
  have target : completed 91=[] := by simp [completed,pendingResult,outputEmpty]
  rw [source,target,List.append_nil] at reverseRun
  let emitted := Function.update (Function.update completed 83 []) 91 (finishInsertionWord store inserted)
  have erase := clear_executes (84:Fin 96) emitted
  have flag : emitted 84=[true] := by simp [emitted,completed,pendingResult]
  rw [flag,List.length_singleton] at erase
  have final : Function.update emitted 84 []=
      Function.update (Function.update (Function.update store 83 []) 84 []) 91 (finishInsertionWord store inserted) := by
    funext r
    by_cases r83 : r=83 <;> by_cases r84 : r=84 <;> by_cases r91 : r=91 <;>
      simp [emitted,completed,pendingResult,r83,r84,r91]
  rw [final] at erase
  convert pending.sequence (reverseRun.sequence erase) using 1 <;>
    first | rfl | (simp [finishInsertionCost,finishInsertionWord];omega)
theorem finishInsertionCost_le (store : Store 94) (inserted : Bool) :
    finishInsertionCost store inserted≤9*(store 82).length+2*(store 83).length+20 := by
  cases inserted <;> simp [finishInsertionCost,pendingCost,finishInsertionWord,List.length_reverse,List.length_append] <;> omega
end Counting.StackMachine.DagUpdate.Sort
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Sort
theorem sequence_append {α : Type} (codec : Encoding.Codec α) (first second : List α) :
    Encoding.sequence codec (first++second)=Encoding.sequence codec first++Encoding.sequence codec second := by
  induction first with
  | nil => rfl
  | cons head tail ih => simp [Encoding.sequence,ih,List.append_assoc]
theorem orderedInsert_encoded_length (query : Record) (records : List Record) :
    (Encoding.sequence recordCodec (List.orderedInsert (fun a b=>recordLE a b=true) query records)).length=
      (recordCodec.encode query).length+(Encoding.sequence recordCodec records).length := by
  induction records with
  | nil => simp [List.orderedInsert,Encoding.sequence]
  | cons head tail ih =>
    rw [List.orderedInsert_cons]
    split_ifs with h
    · simp [Encoding.sequence]
    · simp only [Encoding.sequence,List.length_append,ih]
      omega
theorem scanRecords_encoded_length_le (query : Record) (inserted : Bool) (records : List Record) :
    (Encoding.sequence recordCodec (scanRecords query inserted records).1).length≤
      (recordCodec.encode query).length+(Encoding.sequence recordCodec records).length := by
  cases inserted with
  | true => simp [scanRecords_inserted]
  | false =>
    have full := orderedInsert_encoded_length query records
    rw [←completedRecords_orderedInsert,completedRecords,sequence_append,List.length_append] at full
    omega
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def prepareQuery : Routine 94 := sequence (ofProgram (ListPrograms.copyProgram 93 82 64 89))
  (sequence (ofProgram (unframeProgram 93 64 87 89)) (clear 87))
theorem prepareQuery_executes (store : Store 94) (query : Record)
    (source : store 82=recordCodec.encode query) (targetEmpty : store 64=[])
    (indexEmpty : store 87=[]) (scratchEmpty : store 89=[]) :
    Executes prepareQuery store (5*(recordCodec.encode query).length+6*query.1.bits.length+7)
      (Function.update store 64 (Encoding.node.encode query.2)) := by
  have copy := copy_executes 93 (82:Fin 96) 64 89 (by decide) (by decide) (by decide) store scratchEmpty
  rw [source,targetEmpty,List.append_nil] at copy
  let copied := Function.update store 64 (recordCodec.encode query)
  have split := unframe_canonical_executes 93 (64:Fin 96) 87 89 (by decide) (by decide) (by decide)
    copied query.1.bits (Encoding.node.encode query.2)
    (by simp [copied,recordCodec,Encoding.product,Encoding.natural]) (by simp [copied,scratchEmpty])
  have empty : copied 87=[] := by simp [copied,indexEmpty]
  rw [empty,List.append_nil] at split
  let separated := Function.update (Function.update copied 64 (Encoding.node.encode query.2)) 87 query.1.bits
  have erase := clear_executes (87:Fin 96) separated
  have bitsAt : separated 87=query.1.bits := by simp [separated]
  rw [bitsAt] at erase
  have final : Function.update separated 87 []=Function.update store 64 (Encoding.node.encode query.2) := by
    funext r
    by_cases r64 : r=64 <;> by_cases r87 : r=87 <;> simp [separated,copied,r64,r87,indexEmpty]
  rw [final] at erase
  convert copy.sequence (split.sequence erase) using 1 <;> first | rfl | omega
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def countsRoles : Fin 21 ↪ Fin 22 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 22=>r.val) same
def countsLengthRoles : Fin 6 ↪ Fin 22:=⟨![0,21,1,2,3,4],by decide⟩
def countsShape : Routine 20:=sequence (mapRegisters countsRoles countsPrefix)
  (DagValidation.equalityGuard 16 countsLengthRoles)
def countsShapeStore (store : Store 20) (accepted : Bool) (tail suffix : List Bool)
    (total expected : Nat) (values : List Nat) : Store 20:=
  Function.update (Function.update (Function.update (Function.update store 17 suffix)
    0 (List.replicate values.length true)) 19 (total+values.sum).bits)
      1 (((accepted && positiveCounts values) && decide (values.length=expected))::tail)
theorem countsShape_executes (store : Store 20) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 22,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e20 : store 20=[])
    (total expected : Nat) (accumulator : store 19=total.bits)
    (expectedCode : store 21=List.replicate expected true) (values : List Nat) (suffix : List Bool)
    (input : store 17=(Encoding.list Encoding.natural).encode values++suffix) :
    ∃ time ≤ 2030*((store 17).length+total.size+expected+1)^3,
      Executes countsShape store time (countsShapeStore store accepted tail suffix total expected values):=by
  let original : Store 19:=store ∘ countsRoles
  have originalWork (r : Fin 21) (small : r.val<17) (different : r≠1) : original r=[]:=by
    apply work (countsRoles r) small
    intro same
    exact different (countsRoles.injective (same.trans (show 1=countsRoles 1 from rfl)))
  obtain ⟨prefixTime,prefixBound,prefixRun⟩:=countsPrefix_executes original accepted tail status originalWork
    e18 e20 total accumulator values suffix input
  let parsed:=Function.update (Function.update (Function.update (Function.update store 17 suffix)
    0 (List.replicate values.length true)) 19 (total+values.sum).bits) 1
      ((accepted && positiveCounts values)::tail)
  have parsing : Executes (mapRegisters countsRoles countsPrefix) store prefixTime parsed:=by
    apply relocate_executes_frame countsPrefix countsRoles store parsed original
      (countsPrefixStore original accepted tail suffix total values) prefixTime rfl _ _ prefixRun
    · intro r
      fin_cases r <;> simp [parsed,countsPrefixStore,original,countsRoles]
    · intro r outside
      have n0 : r≠0:=by intro same;subst r;exact outside 0 rfl
      have n1 : r≠1:=by intro same;subst r;exact outside 1 rfl
      have n17 : r≠17:=by intro same;subst r;exact outside 17 rfl
      have n19 : r≠19:=by intro same;subst r;exact outside 19 rfl
      simp [parsed,n0,n1,n17,n19]
  have comparing:=DagValidation.equalityGuard_executes 16 countsLengthRoles parsed
    (accepted && positiveCounts values) tail (by simp [parsed,countsLengthRoles])
    (by simp [parsed,countsLengthRoles,work]) (by simp [parsed,countsLengthRoles,work])
    (by simp [parsed,countsLengthRoles,work])
  have first : parsed (countsLengthRoles 0)=List.replicate values.length true:=by simp [parsed,countsLengthRoles]
  have second : parsed (countsLengthRoles 1)=List.replicate expected true:=by simp [parsed,countsLengthRoles,expectedCode]
  have sameLength : (List.replicate values.length true=List.replicate expected true) ↔ values.length=expected:=by
    constructor
    · intro same;simpa only [List.length_replicate] using congrArg List.length same
    · intro same;rw [same]
  rw [first,second] at comparing
  simp only [sameLength] at comparing
  have final : Function.update parsed (countsLengthRoles 2)
      (((accepted && positiveCounts values) && decide (values.length=expected))::tail)=
      countsShapeStore store accepted tail suffix total expected values:=by
    change Function.update parsed 1 _=_
    simp only [parsed,Function.update_idem,countsShapeStore]
  rw [final] at comparing
  have comparisonBound:=Compare.preservingCost_le (List.replicate values.length true) (List.replicate expected true)
  simp only [List.length_replicate] at comparisonBound
  have countBound : values.length≤(store 17).length:=by
    have count:=VerifiedParser.sequence_count_le (codec:=Encoding.natural)
      (fun value=>by simp only [Encoding.natural_length];omega) values
    rw [input]
    change values.length≤((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++suffix).length
    simp only [List.length_append]
    omega
  let S:=(store 17).length+total.size+expected+1
  have prefixLimit : prefixTime≤2000*S^3:=by
    apply prefixBound.trans;gcongr;change (store 17).length+total.size+1≤ S;dsimp only [S];omega
  have linear : S≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^3:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  have compareLimit : Compare.preservingCost (List.replicate values.length true)
      (List.replicate expected true)≤6*S+11:=by dsimp only [S];omega
  exact ⟨_,by change _≤2030*S^3;omega,parsing.sequence comparing⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
theorem positiveCounts_array (weights : Array Nat) : positiveCounts weights.toList=true ↔
    ∀ i : Fin weights.size,0<RealizabilityVerifier.weight weights i.val:=by
  simp only [positiveCounts,List.all_eq_true,decide_eq_true_eq,List.forall_mem_iff_getElem,
    Array.length_toList,Array.getElem_toList]
  constructor
  · intro positive i
    simpa only [RealizabilityVerifier.weight,Array.getElem?_eq_getElem i.isLt,Option.getD_some] using
      positive i.val i.isLt
  · intro positive i inside
    simpa only [RealizabilityVerifier.weight,Array.getElem?_eq_getElem inside,Option.getD_some] using
      positive ⟨i,inside⟩
def countsShapeCheck (weights : Array Nat) (expected : Nat) : Bool:=
  positiveCounts weights.toList && decide (weights.size=expected)
theorem countsShapeCheck_iff (weights : Array Nat) (expected : Nat) :
    countsShapeCheck weights expected=true ↔
      weights.size=expected ∧ ∀ i : Fin expected,0<RealizabilityVerifier.weight weights i.val:=by
  simp only [countsShapeCheck,Bool.and_eq_true,decide_eq_true_eq,positiveCounts_array]
  constructor
  · rintro ⟨positive,same⟩
    refine ⟨same,?_⟩
    intro i
    exact positive ⟨i.val,by simpa only [same] using i.isLt⟩
  · rintro ⟨same,positive⟩
    refine ⟨?_,same⟩
    intro i
    exact positive ⟨i.val,by simpa only [←same] using i.isLt⟩
theorem countsShapeCheck_verifier_component (vista : Executable.Vista) (weights : Array Nat) :
    countsShapeCheck weights vista.nodes.size=
      ((weights.size==vista.nodes.size) && decide
        (∀ i : Fin vista.nodes.size,0<RealizabilityVerifier.weight weights i.val)):=by
  apply Bool.eq_iff_iff.mpr
  rw [countsShapeCheck_iff]
  simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq]
theorem countsShapeCheck_of_verify (vista : Executable.Vista) (weights : Array Nat) (ell order : Nat)
    (accepted : RealizabilityVerifier.verify vista weights ell order=true) :
    countsShapeCheck weights vista.nodes.size=true:=by
  have checked:=(RealizabilityVerifier.verify_iff_checks vista weights ell order).mp accepted
  exact (countsShapeCheck_iff weights vista.nodes.size).mpr ⟨checked.length,checked.positive⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open Routine
theorem valid_bottom_last (vista : Executable.Vista) (valid : vista.valid=true) :
    vista.bottom+1=vista.nodes.size:=by
  have inside : vista.bottom<vista.nodes.size:=by
    simp only [Executable.Vista.valid,Bool.and_eq_true,decide_eq_true_eq] at valid
    exact valid.1.1.1
  exact (Executable.backwardCover_of_allReachable vista (Executable.topological_of_valid vista valid)
    inside (Executable.allReachable_of_valid vista valid)).1
theorem countOneGuard_bottom_spec (vista : Executable.Vista) (valid : vista.valid=true)
    (weights : Array Nat) (length : weights.size=vista.nodes.size) :
    FieldAccess.selectPayload ((Encoding.list Encoding.natural).encode weights.toList) weights.size=some [true] ↔
      RealizabilityVerifier.weight weights vista.bottom=1:=by
  have last : vista.bottom+1=weights.size:=(valid_bottom_last vista valid).trans length.symm
  have inside : vista.bottom<weights.size:=by omega
  rw [←last,countOneGuard_naturalList]
  have listInside : vista.bottom<weights.toList.length:=by simpa only [Array.length_toList] using inside
  simp only [List.getElem?_eq_getElem listInside,Option.some.injEq,Array.getElem_toList,
    RealizabilityVerifier.weight,Array.getElem?_eq_getElem inside,Option.getD_some]
theorem countOneGuard_bottom_executes (store : Store 7) (accepted : Bool) (tail : List Bool)
    (status : store 2=accepted::tail) (empty : ∀ r : Fin 9,3≤ r.val → store r=[])
    (vista : Executable.Vista) (valid : vista.valid=true) (weights : Array Nat)
    (length : weights.size=vista.nodes.size)
    (input : store 0=(Encoding.list Encoding.natural).encode weights.toList)
    (index : (store 1).length=weights.size) :
    ∃ time ≤ 60*((store 0).length+weights.size+1),
      Executes countOneGuard store time (Function.update store 2
        ((accepted && decide (RealizabilityVerifier.weight weights vista.bottom=1))::tail)):=by
  obtain ⟨time,bound,ran⟩:=countOneGuard_executes store accepted tail status empty
  rw [index] at bound ran
  simp only [input,countOneGuard_bottom_spec vista valid weights length] at ran
  exact ⟨time,bound,ran⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def depthReadRoles : Fin 26 ↪ Fin 100 :=
  ⟨![74,85,75,76,4,5,6,7,8,9,10,11,12,13,14,15,16,70,73,77,20,21,22,23,24,25],by decide⟩
def depthRead : Routine 98 := mapRegisters depthReadRoles initialHeader
def depthMetadataStore (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) : Store 98 :=
  let node := vista.node vista.bottom
  Function.update (Function.update (Function.update (Function.update
    (depthPreparedStore vista values ell order status) 74 node.level.bits)
    75 (DagValidation.parentCode node).bits) 76 [node.leader]) 77 (DagValidation.nodeSuffix node)
theorem depthRead_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 7000*((Encoding.sequence Encoding.node vista.nodes.toList).length+1)^4,
      Executes depthRead (depthPreparedStore vista values ell order (accepted::tail)) time
        (depthMetadataStore vista values ell order (accepted::tail)) := by
  have last := valid_bottom_last vista valid
  have inside : vista.bottom<vista.nodes.size := by omega
  let position : Fin vista.nodes.toList.length := ⟨vista.bottom,by simpa only [Array.length_toList] using inside⟩
  have selected : vista.nodes.toList[position]=vista.node vista.bottom := by
    simp [position,Executable.Vista.node,inside]
  let start := depthPreparedStore vista values ell order (accepted::tail)
  let localStore : Store 24 := start ∘ depthReadRoles
  obtain ⟨time,bound,run⟩ := initialHeader_executes localStore accepted tail
    (by simp [localStore,start,depthReadRoles,depthPreparedStore,inputCountStore,inputNodesStore,inputFieldsStore])
    (by intro i small different;fin_cases i <;>
      simp_all [localStore,start,depthReadRoles,depthPreparedStore,inputCountStore,inputNodesStore,inputFieldsStore])
    (by simp [localStore,start,depthReadRoles,depthPreparedStore,inputCountStore,inputNodesStore,inputFieldsStore])
    vista.nodes.toList position [] (by simp [localStore,start,depthReadRoles,depthPreparedStore])
    (by simp [localStore,start,depthReadRoles,depthPreparedStore,position];omega)
  rw [selected] at run
  refine ⟨time,?_,?_⟩
  · simpa [localStore,start,depthReadRoles,depthPreparedStore] using bound
  · apply relocate_executes_frame initialHeader depthReadRoles start _ localStore
      (initialHeaderStore localStore (vista.node vista.bottom)) time rfl _ _ run
    · intro i
      fin_cases i <;> simp [localStore,start,depthReadRoles,depthMetadataStore,initialHeaderStore,
        depthPreparedStore,inputCountStore,inputNodesStore,inputFieldsStore]
    · intro i outside
      have n74:i≠74 := by intro same;subst i;exact outside 0 rfl
      have n75:i≠75 := by intro same;subst i;exact outside 2 rfl
      have n76:i≠76 := by intro same;subst i;exact outside 3 rfl
      have n77:i≠77 := by intro same;subst i;exact outside 19 rfl
      simp [depthMetadataStore,start,n74,n75,n76,n77]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def depthMetadataWork : List (Fin 100) := [70,73,75,76,77]
def depthFrame : Routine 98 := sequence (clearRegisters depthMetadataWork) (frameRoutine 97 74 72 0)
def depthFramedStore (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (status : List Bool) : Store 98 :=
  Function.update (inputCountStore vista values ell order status) 72
    (Encoding.natural.encode (vista.node vista.bottom).level)
theorem depthFrame_executes (vista : Executable.Vista) (values : List Nat) (ell order : Nat)
    (valid : vista.valid=true) (status : List Bool) :
    ∃ time ≤ 30*(((Encoding.list Encoding.node).encode vista.nodes.toList).length+vista.nodes.size+1),
      Executes depthFrame (depthMetadataStore vista values ell order status) time
        (depthFramedStore vista values ell order status) := by
  let node := vista.node vista.bottom
  let word := (Encoding.list Encoding.node).encode vista.nodes.toList
  let S := word.length+vista.nodes.size+1
  have last := valid_bottom_last vista valid
  have inside : vista.bottom<vista.nodes.size := by omega
  have member : node∈vista.nodes.toList := by
    apply Array.mem_toList_iff.mpr
    simp only [node,Executable.Vista.node,Array.getElem?_eq_getElem inside,Option.getD_some]
    exact Array.getElem_mem inside
  have small := DagValidation.node_sequence_member_le vista.nodes.toList node member
  have sequenceSmall : (Encoding.sequence Encoding.node vista.nodes.toList).length ≤ word.length := by
    change _ ≤ (Encoding.natural.encode vista.nodes.toList.length++Encoding.sequence Encoding.node vista.nodes.toList).length
    rw [List.length_append];omega
  have metadata := DagValidation.node_metadata_size_le node
  have suffix := DagValidation.nodeSuffix_length_le node
  dsimp only [node] at small metadata suffix
  have bounded (i : Fin 100) (member : i∈depthMetadataWork) :
      (depthMetadataStore vista values ell order status i).length ≤ S := by
    simp [depthMetadataWork] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    all_goals simp [depthMetadataStore,depthPreparedStore,Encoding.bits_length]
    all_goals dsimp only [S]
    all_goals omega
  obtain ⟨time,bound,clearing⟩ := DagValidation.clear_selected_executes depthMetadataWork
    (depthMetadataStore vista values ell order status) S bounded
  let cleared := Function.update (inputCountStore vista values ell order status) 74 node.level.bits
  have clearedEq : clearedStore depthMetadataWork (depthMetadataStore vista values ell order status)=cleared := by
    funext i
    simp only [clearedStore,depthMetadataWork,List.mem_cons,List.not_mem_nil,or_false]
    by_cases h : i=70 ∨ i=73 ∨ i=75 ∨ i=76 ∨ i=77
    · rw [if_pos h]
      rcases h with rfl|rfl|rfl|rfl|rfl <;> simp [cleared,inputCountStore,inputNodesStore,inputFieldsStore]
    · rw [if_neg h]
      simp only [not_or] at h
      obtain ⟨h1,h2,h3,h4,h5⟩ := h
      by_cases h74 : i=74
      · subst h74; simp [depthMetadataStore,cleared,node]
      · simp only [depthMetadataStore,depthPreparedStore,cleared,Function.update_apply,h1,h2,h3,h4,h5,h74,if_false]
  rw [clearedEq] at clearing
  have framing := frame_executes_updates 97 (74:Fin 100) 72 0 (by decide) (by decide) (by decide)
    cleared (by simp [cleared,inputCountStore,inputNodesStore,inputFieldsStore])
  have payloadAt : cleared 74=node.level.bits := by simp [cleared]
  have targetAt : cleared 72=[] := by simp [cleared,inputCountStore,inputNodesStore,inputFieldsStore]
  rw [payloadAt,targetAt,List.append_nil,Encoding.bits_length] at framing
  have final : Function.update (Function.update cleared 74 []) 72 (Encoding.frame node.level.bits)=
      depthFramedStore vista values ell order status := by
    funext i
    by_cases a:i=74 <;> by_cases b:i=72 <;>
      simp_all [cleared,depthFramedStore,inputCountStore,inputNodesStore,inputFieldsStore,Encoding.natural,node]
  rw [final] at framing
  have levelSmall : node.level.size ≤ S := by dsimp only [S,node];omega
  change time ≤ 5*(S+2) at bound
  have positive : 1 ≤ S := by dsimp only [S];omega
  exact ⟨_,by change time+1+(5*node.level.size+4) ≤ 30*S;omega,clearing.sequence framing⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def maskNodeHeaderRoles : FullListWorkspace 13:=⟨![17,1,0,2,20,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def maskPrefix : Routine 28:=sequence (readListHeader 13 maskNodeHeaderRoles) maskTable
def maskPrefixStore (store : Store 28) (nodes : List Executable.Node) (suffix : List Bool)
    (old next : Nat) : Store 28:=maskTableStore
      (Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes++suffix))
        20 (List.replicate nodes.length true)) nodes old next
theorem maskPrefix_executes (store : Store 28) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 30,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[]) (e21 : store 21=[])
    (e24 : store 24=[]) (e25 : store 25=[]) (e26 : store 26=[])
    (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (nodes : List Executable.Node) (suffix : List Bool)
    (input : store 17=(Encoding.list Encoding.node).encode nodes++suffix)
    (old next : Nat) (oldAt : store 22=old.bits) (nextAt : store 23=next.bits) :
    ∃ time ≤ 11000*((store 17).length+old.size+next.size+1)^5,
      Executes maskPrefix store time (maskPrefixStore store nodes suffix old next):=by
  have nodePositive (node : Executable.Node) : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
  have nodeWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (maskNodeHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [maskNodeHeaderRoles,work,e20]
  obtain ⟨readTime,readBound,reading⟩:=readListHeader_canonical 13 maskNodeHeaderRoles store accepted tail
    status nodeWork Encoding.node nodePositive nodes suffix input
  let ready:=Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes++suffix))
    20 (List.replicate nodes.length true)
  have readyWork (r : Fin 30) (small : r.val<17) (different : r≠1) : ready r=[]:=by
    have n17 : r≠17:=by intro same;subst r;norm_num at small
    have n20 : r≠20:=by intro same;subst r;norm_num at small
    simp [ready,n17,n20,work r small different]
  obtain ⟨tableTime,tableBound,tableRun⟩:=maskTable_executes ready accepted tail
    (by simp [ready,status]) readyWork (by simp [ready,e18]) (by simp [ready,e19]) (by simp [ready,e21])
    (by simp [ready,e24]) (by simp [ready,e25]) (by simp [ready,e26])
    (by simp [ready,e27]) (by simp [ready,e28]) (by simp [ready,e29])
    nodes suffix (by simp [ready]) (by simp [ready]) old next (by simp [ready,oldAt]) (by simp [ready,nextAt])
  have shorter : (ready 17).length ≤ (store 17).length:=by
    rw [input]
    change (Encoding.sequence Encoding.node nodes++suffix).length ≤
      ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++suffix).length
    simp only [List.length_append]
    omega
  let S:=(store 17).length+old.size+next.size+1
  have positive : 1 ≤ S:=by dsimp only [S];omega
  have readLimit : readTime ≤ 1820*S^3:=by
    apply readBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by change (store 17).length+1 ≤ S;dsimp only [S];omega) 3)
  have tableLimit : tableTime ≤ 9000*S^5:=by
    apply tableBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 5)
  have cube : S^3 ≤ S^5:=Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ S^5:=Nat.one_le_pow _ _ positive
  exact ⟨_,by change _ ≤ 11000*S^5;omega,reading.sequence tableRun⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {registers : Nat}
def appendSlotBit (source scratch : Fin (registers+2)) (bit : Bool) : Routine registers:=
  sequence (ofProgram (ListPrograms.reverseProgram registers source scratch))
    (sequence (pushBit source bit) (ofProgram (ListPrograms.reverseProgram registers scratch source)))
theorem appendSlotBit_executes (source scratch : Fin (registers+2)) (different : source≠scratch)
    (store : Store registers) (bit : Bool) (empty : store scratch=[]) :
    Executes (appendSlotBit source scratch bit) store (4*(store source).length+5)
      (Function.update store source (store source++[bit])):=by
  have first:=reverse_executes registers source scratch different store
  rw [empty,List.append_nil] at first
  let reversed:=Function.update (Function.update store source []) scratch (store source).reverse
  have pushing:=pushBit_executes source bit reversed
  have sourceAt : reversed source=[]:=by simp [reversed,different]
  rw [sourceAt] at pushing
  let pushed:=Function.update reversed source [bit]
  have second:=reverse_executes registers scratch source different.symm pushed
  have scratchAt : pushed scratch=(store source).reverse:=by simp [pushed,reversed,different.symm]
  have targetAt : pushed source=[bit]:=by simp [pushed]
  rw [scratchAt,targetAt,List.length_reverse,List.reverse_reverse] at second
  have final : Function.update (Function.update pushed scratch []) source (store source++[bit])=
      Function.update store source (store source++[bit]):=by
    funext r
    by_cases rs : r=source
    · subst r;simp
    · by_cases rt : r=scratch
      · subst r;simp [different.symm,empty]
      · simp [pushed,reversed,rs,rt]
  rw [final] at second
  convert first.sequence (pushing.sequence second) using 1 <;> first | rfl | omega
def maskSlots : Routine 28:=sequence maskPrefix
  (sequence (appendSlotBit 27 24 false)
    (sequence (appendSlotBit 28 24 false)
      (sequence (appendSlotBit 29 24 false) (pushBit 20 true))))
def maskSlotsStore (store : Store 28) (nodes : List Executable.Node) (suffix : List Bool)
    (old next : Nat) : Store 28:=
  Function.update (Function.update (Function.update (Function.update (Function.update store
    17 (Encoding.sequence Encoding.node nodes++suffix)) 20 (List.replicate (nodes.length+1) true))
    27 (nodes.map (fun node=>decide (node.level=old))++[false]))
    28 (nodes.map (fun node=>decide (node.level=next))++[false]))
    29 (nodes.map (fun node=>decide (0<node.degree))++[false])
theorem maskSlots_executes (store : Store 28) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 30,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[]) (e21 : store 21=[])
    (e24 : store 24=[]) (e25 : store 25=[]) (e26 : store 26=[])
    (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (nodes : List Executable.Node) (suffix : List Bool)
    (input : store 17=(Encoding.list Encoding.node).encode nodes++suffix)
    (old next : Nat) (oldAt : store 22=old.bits) (nextAt : store 23=next.bits) :
    ∃ time ≤ 12000*((store 17).length+old.size+next.size+1)^5,
      Executes maskSlots store time (maskSlotsStore store nodes suffix old next):=by
  obtain ⟨prefixTime,prefixBound,prefixRun⟩:=maskPrefix_executes store accepted tail status work
    e18 e19 e20 e21 e24 e25 e26 e27 e28 e29 nodes suffix input old next oldAt nextAt
  let prepared:=maskPrefixStore store nodes suffix old next
  have first:=appendSlotBit_executes (27:Fin 30) 24 (by decide) prepared false
    (by simp [prepared,maskPrefixStore,maskTableStore,e24])
  have firstAt : prepared 27=nodes.map (fun node=>decide (node.level=old)):=by
    simp [prepared,maskPrefixStore,maskTableStore]
  rw [firstAt,List.length_map] at first
  let oldDone:=Function.update prepared 27 (nodes.map (fun node=>decide (node.level=old))++[false])
  have second:=appendSlotBit_executes (28:Fin 30) 24 (by decide) oldDone false
    (by simp [oldDone,prepared,maskPrefixStore,maskTableStore,e24])
  have secondAt : oldDone 28=nodes.map (fun node=>decide (node.level=next)):=by
    simp [oldDone,prepared,maskPrefixStore,maskTableStore]
  rw [secondAt,List.length_map] at second
  let newDone:=Function.update oldDone 28 (nodes.map (fun node=>decide (node.level=next))++[false])
  have third:=appendSlotBit_executes (29:Fin 30) 24 (by decide) newDone false
    (by simp [newDone,oldDone,prepared,maskPrefixStore,maskTableStore,e24])
  have thirdAt : newDone 29=nodes.map (fun node=>decide (0<node.degree)):=by
    simp [newDone,oldDone,prepared,maskPrefixStore,maskTableStore]
  rw [thirdAt,List.length_map] at third
  let degreeDone:=Function.update newDone 29 (nodes.map (fun node=>decide (0<node.degree))++[false])
  have increment:=pushBit_executes (20:Fin 30) true degreeDone
  have widthAt : degreeDone 20=List.replicate nodes.length true:=by
    simp [degreeDone,newDone,oldDone,prepared,maskPrefixStore,maskTableStore]
  rw [widthAt] at increment
  have final : Function.update degreeDone 20 (true::List.replicate nodes.length true)=
      maskSlotsStore store nodes suffix old next:=by
    funext r
    fin_cases r <;> simp [degreeDone,newDone,oldDone,prepared,maskPrefixStore,maskTableStore,
      maskSlotsStore,List.replicate_succ]
  rw [final] at increment
  have count:=DagValidation.node_sequence_count_le nodes
  have width : nodes.length ≤ (store 17).length:=by
    rw [input]
    change nodes.length ≤ ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++suffix).length
    simp only [List.length_append]
    omega
  let S:=(store 17).length+old.size+next.size+1
  have linear : S ≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 12000*S^5;dsimp only [S] at linear one ⊢;omega,
    prefixRun.sequence (first.sequence (second.sequence (third.sequence increment)))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def initialSumRoles (leader : Bool) : Fin 4 ↪ Fin 26:=
  ⟨![if leader then 21 else 22,24,4,5],by cases leader <;> decide⟩
def sumByLeader : Routine 24:=branchRoutine 3
  (accumulateAt (initialSumRoles true)) (accumulateAt (initialSumRoles false))
def selectedSumStore (store : Store 24) (leader : Bool) (leaders nonleaders value : Nat) : Store 24:=
  Function.update (Function.update (Function.update (Function.update store 3 [])
    21 (leaders+(if leader then value else 0)).bits)
      22 (nonleaders+(if leader then 0 else value)).bits) 24 []
theorem sumByLeader_executes (store : Store 24) (leader : Bool) (leaders nonleaders value : Nat)
    (label : store 3=[leader]) (first : store 21=leaders.bits) (second : store 22=nonleaders.bits)
    (weight : store 24=value.bits) (e4 : store 4=[]) (e5 : store 5=[]) :
    ∃ time ≤ 11*(leaders.size+nonleaders.size+value.size)+21,
      Executes sumByLeader store time (selectedSumStore store leader leaders nonleaders value):=by
  let consumed:=Function.update store 3 []
  obtain ⟨time,bound,ran⟩:=accumulateAt_executes (initialSumRoles leader) consumed
    (by simp [initialSumRoles,consumed,e4]) (by simp [initialSumRoles,consumed,e5])
  have atFirst : consumed (initialSumRoles leader 0)=(if leader then leaders else nonleaders).bits:=by
    cases leader <;> simp [consumed,initialSumRoles,first,second]
  have atSecond : consumed (initialSumRoles leader 1)=value.bits:=by simp [consumed,initialSumRoles,weight]
  rw [atFirst,atSecond,Encoding.bits_length,Encoding.bits_length] at bound
  rw [atFirst,atSecond,Encoding.value_bits,Encoding.value_bits] at ran
  have final : Function.update (Function.update consumed (initialSumRoles leader 0)
      ((if leader then leaders else nonleaders)+value).bits) (initialSumRoles leader 1) []=
      selectedSumStore store leader leaders nonleaders value:=by
    funext r
    by_cases r3 : r=3 <;> by_cases r21 : r=21 <;> by_cases r22 : r=22 <;> by_cases r24 : r=24 <;>
      cases leader <;> simp [consumed,initialSumRoles,selectedSumStore,r3,r21,r22,r24,first,second]
  rw [final] at ran
  refine ⟨1+time,?_,?_⟩
  · cases leader <;> simp only [Bool.false_eq_true,ite_false,ite_true] at bound <;> omega
  · cases leader with
    | false=>exact branch_executes_false (3:Fin 26) _ _ store _ [] time label ran
    | true=>exact branch_executes_true (3:Fin 26) _ _ store _ [] time label ran
def initialSum : Routine 24:=sequence (DagValidation.emptyFlag 0 25)
  (branchRoutine 25 sumByLeader (clear 24))
def initialSumStore (store : Store 24) (level : Nat) (leader : Bool) (leaders nonleaders value : Nat) : Store 24:=
  Function.update (Function.update (Function.update (Function.update store
    3 (if level=0 then [] else [leader]))
    21 (leaders+(if level=0 ∧ leader=true then value else 0)).bits)
    22 (nonleaders+(if level=0 ∧ leader=false then value else 0)).bits) 24 []
theorem initialSum_executes (store : Store 24) (level : Nat) (leader : Bool) (leaders nonleaders value : Nat)
    (levelCode : store 0=level.bits) (label : store 3=[leader])
    (first : store 21=leaders.bits) (second : store 22=nonleaders.bits) (weight : store 24=value.bits)
    (e4 : store 4=[]) (e5 : store 5=[]) (e25 : store 25=[]) :
    ∃ time ≤ 30*(leaders.size+nonleaders.size+value.size+1),
      Executes initialSum store time (initialSumStore store level leader leaders nonleaders value):=by
  have checking:=DagValidation.emptyFlag_executes (0:Fin 26) 25 store
  rw [levelCode,e25] at checking
  by_cases zero : level=0
  · subst level
    simp only [Nat.zero_bits,decide_true,DagValidation.emptyFlagCost,ite_true] at checking
    obtain ⟨time,bound,ran⟩:=sumByLeader_executes store leader leaders nonleaders value label first second weight e4 e5
    let checked:=Function.update store 25 [true]
    have restored : Function.update checked 25 []=store:=by
      simp only [checked,Function.update_idem,←e25,Function.update_eq_self]
    have branch:=branch_executes_true (25:Fin 26) sumByLeader (clear 24) checked _ [] time
      (by simp [checked]) (by rw [restored];exact ran)
    have final : selectedSumStore store leader leaders nonleaders value=
        initialSumStore store 0 leader leaders nonleaders value:=by
      cases leader <;> simp [selectedSumStore,initialSumStore]
    rw [final] at branch
    exact ⟨2+1+(1+time),by omega,checking.sequence branch⟩
  · have nonempty : level.bits≠[]:=by
      intro empty
      have equal:=congrArg Encoding.value empty
      simp only [Encoding.value_bits,Encoding.value] at equal
      exact zero equal
    simp only [nonempty,decide_false,DagValidation.emptyFlagCost,if_false] at checking
    let checked:=Function.update store 25 [false]
    have restored : Function.update checked 25 []=store:=by
      simp only [checked,Function.update_idem,←e25,Function.update_eq_self]
    have clearing:=clear_executes (24:Fin 26) store
    rw [weight,Encoding.bits_length] at clearing
    have branch:=branch_executes_false (25:Fin 26) sumByLeader (clear 24) checked _ [] (value.size+1)
      (by simp [checked]) (by rw [restored];exact clearing)
    have final : Function.update store 24 []=initialSumStore store level leader leaders nonleaders value:=by
      funext r
      by_cases r3 : r=3 <;> by_cases r21 : r=21 <;> by_cases r22 : r=22 <;> by_cases r24 : r=24 <;>
        simp [initialSumStore,zero,label,first,second,r3,r21,r22,r24]
    rw [final] at branch
    exact ⟨3+1+(1+(value.size+1)),by omega,checking.sequence branch⟩
end Counting.StackMachine.RealizabilityCheck
end


