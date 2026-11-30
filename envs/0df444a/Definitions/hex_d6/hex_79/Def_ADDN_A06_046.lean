-- Prove2me | Definitions.hex_d6.hex_79.Def_ADDN_A06_046
-- name    : ADDN_A06_046
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:07:37.029766+00:00
-- url     : https://prove2.me/theorems/d67967cf-155c-599f-823f-1201d9552282
-- title:
--   ADDN library part A06_046
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagSortStep`, `Counting.StackDagSortLoop`, `Counting.StackDagSortInsertion`, `Counting.StackDagSortInsertionBounds`, `Counting.StackRealizabilityPointFile`, `Counting.StackRealizabilityPointFinish`, `Counting.StackRealizabilityPointBody`, `Counting.StackRealizabilityPointItem`, `Counting.StackRealizabilityPointValues`, `Counting.StackRealizabilityPointLoopFile`, `Counting.StackRealizabilityPointLoop`, `Counting.StackRealizabilityPointTablesFinish`, `Counting.StackRealizabilityPointTables` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A05_016`, `Definitions.Def_ADDN_A05_044`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_af.hex_0f.Def_ADDN_A05_016
import Definitions.hex_f9.hex_7c.Def_ADDN_A05_044

section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
def insertionStep : Routine 94 := sequence readCompare (sequence selectInsertion emitCurrent)
def insertionStepResult (store : Store 94) (query current : Record) (suffix : List Bool) (inserted : Bool) : Store 94 :=
  let before := Executable.lexLE query.2.key current.2.key
  Function.update (Function.update (Function.update store 80 suffix) 84 [inserted || before])
    83 ((recordCodec.encode current).reverse++
      (if !inserted && before then (recordCodec.encode query).reverse++store 83 else store 83))
theorem insertionStep_executes (store : Store 94) (query current : Record) (suffix : List Bool) (inserted : Bool)
    (source : store 80=recordCodec.encode current++suffix)
    (queryAt : store 64=Encoding.node.encode query.2) (recordAt : store 82=recordCodec.encode query)
    (status : store 81=[true]) (flagAt : store 84=[inserted])
    (empty : ∀ r : Fin 96,r.val≤14 ∨ (40≤ r.val ∧ r.val≤44) ∨ (49≤ r.val ∧ r.val≤51) ∨
      r=65 ∨ r=66 ∨ r=67 ∨ r=86 ∨ r=88 ∨ r=89 → store r=[]) :
    ∃ time≤15000*((store 80).length+(store 82).length+1)^3,
      Executes insertionStep store time (insertionStepResult store query current suffix inserted) := by
  obtain ⟨readTime,readBound,readRun⟩ := readCompare_executes store query.2 current suffix source queryAt status (by
    intro r allowed
    apply empty r
    tauto)
  let read := comparedRecord store query.2 current suffix
  let before := Executable.lexLE query.2.key current.2.key
  have selectRun := selectInsertion_executes read inserted before
    (by simp [read,comparedRecord,flagAt]) (by simp [read,comparedRecord,before])
    (by simp [read,comparedRecord,empty]) (by simp [read,comparedRecord,empty])
  let selected := selectedStore read inserted before
  have emitRun := emitCurrent_executes selected current
    (by simp [selected,selectedStore,read,comparedRecord])
    (by simp [selected,selectedStore,read,comparedRecord])
    (by simp [selected,selectedStore,read,comparedRecord,empty])
  have final : Function.update (Function.update (Function.update selected 65 []) 88 [])
      83 ((recordCodec.encode current).reverse++selected 83)=
      insertionStepResult store query current suffix inserted := by
    funext r
    fin_cases r <;> simp [selected,selectedStore,read,comparedRecord,insertionStepResult,before,recordAt,empty]
  rw [final] at emitRun
  refine ⟨readTime+1+(selectionCost read inserted before+1+emitCurrentCost current),?_,
    readRun.sequence (selectRun.sequence emitRun)⟩
  have nodeQuery : (store 64).length≤(store 82).length := by
    rw [queryAt,recordAt]
    simp only [recordCodec,Encoding.product,List.length_append]
    omega
  have currentSize : (recordCodec.encode current).length≤(store 80).length := by
    rw [source,List.length_append]
    omega
  have indexSize : current.1.bits.length≤(store 80).length := by
    rw [source]
    simp only [recordCodec,Encoding.product,List.length_append,Encoding.natural_length,Encoding.bits_length]
    omega
  have selectBound : selectionCost read inserted before≤7*(store 82).length+13 := by
    cases inserted <;> cases before <;> simp [selectionCost,read,comparedRecord]
  have emitBound : emitCurrentCost current≤7*(store 80).length+6 := by
    unfold emitCurrentCost
    omega
  let K := (store 80).length+(store 82).length+1
  have sizePower : ((store 80).length+(store 64).length+1)^3≤ K^3 := by gcongr;omega
  have linear : K≤ K^3 := Nat.le_self_pow (by decide) _
  have positive : 1≤ K := by omega
  change _≤15000*K^3
  have readFinal := readBound.trans (Nat.mul_le_mul_left 14000 sizePower)
  have extraBound : selectionCost read inserted before+emitCurrentCost current+2≤7*K+14 := by omega
  have onePower : 1≤ K^3 := one_le_pow₀ positive
  omega
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
def insertionLoop : Routine 94 := forEach 90 insertionStep
def insertionLoopResult (store : Store 94) (query : Record) (records : List Record)
    (suffix : List Bool) (inserted : Bool) : Store 94 :=
  let result := scanRecords query inserted records
  Function.update (Function.update (Function.update (Function.update store 90 []) 80 suffix)
    84 [result.2]) 83 ((Encoding.sequence recordCodec result.1).reverse++store 83)
theorem insertionLoop_executes (store : Store 94) (query : Record) (records : List Record)
    (suffix : List Bool) (inserted : Bool) (sourceLength : Nat)
    (source : store 80=Encoding.sequence recordCodec records++suffix)
    (queryAt : store 64=Encoding.node.encode query.2) (recordAt : store 82=recordCodec.encode query)
    (status : store 81=[true]) (flagAt : store 84=[inserted])
    (counter : store 90=List.replicate records.length true) (size : (store 80).length ≤ sourceLength)
    (empty : ∀ r : Fin 96,r.val≤14 ∨ (40≤ r.val ∧ r.val≤44) ∨ (49≤ r.val ∧ r.val≤51) ∨
      r=65 ∨ r=66 ∨ r=67 ∨ r=86 ∨ r=88 ∨ r=89 → store r=[]) :
    ∃ time≤ records.length*(15000*(sourceLength+(store 82).length+1)^3+2)+1,
      Executes insertionLoop store time (insertionLoopResult store query records suffix inserted) := by
  induction records generalizing store inserted with
  | nil =>
    have emptyCounter : store 90=[] := by simpa using counter
    obtain ⟨ran,halted⟩ := repeat_empty (90:Fin 96) insertionStep store emptyCounter
    have final : store=insertionLoopResult store query [] suffix inserted := by
      have sourceAt : store 80=suffix := by simpa [Encoding.sequence] using source
      funext r
      by_cases r90 : r=90 <;> by_cases r80 : r=80 <;> by_cases r84 : r=84 <;> by_cases r83 : r=83 <;>
        simp [insertionLoopResult,scanRecords,Encoding.sequence,r90,r80,r84,r83,emptyCounter,sourceAt,flagAt]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final⟩
  | cons current rest ih =>
    let tailStore := Function.update store 90 (List.replicate rest.length true)
    let remaining := Encoding.sequence recordCodec rest++suffix
    let before := Executable.lexLE query.2.key current.2.key
    obtain ⟨bodyTime,bodyBound,bodyExec⟩ := insertionStep_executes tailStore query current remaining inserted
      (by simpa [tailStore,remaining,Encoding.sequence,List.append_assoc] using source)
      (by simp [tailStore,queryAt]) (by simp [tailStore,recordAt])
      (by simp [tailStore,status]) (by simp [tailStore,flagAt]) (by
        intro r allowed
        have ne90 : r ≠ 90 := by intro equal; subst r; norm_num [Fin.ext_iff] at allowed
        simpa [tailStore,ne90] using empty r allowed)
    let middle := insertionStepResult tailStore query current remaining inserted
    have middleSource : middle 80=Encoding.sequence recordCodec rest++suffix := by
      simp [middle,insertionStepResult,remaining]
    have middleQuery : middle 64=Encoding.node.encode query.2 := by simp [middle,insertionStepResult,tailStore,queryAt]
    have middleRecord : middle 82=recordCodec.encode query := by simp [middle,insertionStepResult,tailStore,recordAt]
    have middleStatus : middle 81=[true] := by simp [middle,insertionStepResult,tailStore,status]
    have middleFlag : middle 84=[inserted || before] := by simp [middle,insertionStepResult,before]
    have middleCounter : middle 90=List.replicate rest.length true := by simp [middle,insertionStepResult,tailStore]
    have middleSize : (middle 80).length ≤ sourceLength := by
      rw [middleSource]
      rw [source] at size
      simp only [Encoding.sequence,List.length_append] at size ⊢
      omega
    have middleEmpty : ∀ r : Fin 96,r.val≤14 ∨ (40≤ r.val ∧ r.val≤44) ∨ (49≤ r.val ∧ r.val≤51) ∨
        r=65 ∨ r=66 ∨ r=67 ∨ r=86 ∨ r=88 ∨ r=89 → middle r=[] := by
      intro r allowed
      have ne80 : r ≠ 80 := by intro equal; subst r; norm_num [Fin.ext_iff] at allowed
      have ne83 : r ≠ 83 := by intro equal; subst r; norm_num [Fin.ext_iff] at allowed
      have ne84 : r ≠ 84 := by intro equal; subst r; norm_num [Fin.ext_iff] at allowed
      have ne90 : r ≠ 90 := by intro equal; subst r; norm_num [Fin.ext_iff] at allowed
      simpa [middle,insertionStepResult,tailStore,ne80,ne83,ne84,ne90] using empty r allowed
    obtain ⟨tailTime,tailBound,tailExec⟩ := ih middle (inserted || before) middleSource middleQuery middleRecord
      middleStatus middleFlag middleCounter middleSize middleEmpty
    obtain ⟨bodyFinal,bodyRun,bodyHalt,bodyStore⟩ := bodyExec
    obtain ⟨finish,tailRun,tailHalt,tailStoreResult⟩ := tailExec
    have first := repeat_iteration (90:Fin 96) insertionStep store true (List.replicate rest.length true)
      (by simpa [List.length_cons,List.replicate_succ] using counter) bodyTime bodyFinal bodyRun bodyHalt
    change Machine.run (step insertionLoop.program) (bodyTime+2) ⟨0,store⟩=some ⟨0,bodyFinal.store⟩ at first
    have final : insertionLoopResult middle query rest suffix (inserted || before)=
        insertionLoopResult store query (current::rest) suffix inserted := by
      funext r
      by_cases r90 : r=90 <;> by_cases r80 : r=80 <;> by_cases r84 : r=84 <;> by_cases r83 : r=83 <;>
        cases inserted <;> cases comparison : Executable.lexLE query.2.key current.2.key <;>
        simp [insertionLoopResult,scanRecords,middle,insertionStepResult,tailStore,before,
          recordLE,←recordAt,remaining,Encoding.sequence,List.reverse_append,List.append_assoc,
          r90,r80,r84,r83,comparison]
    refine ⟨bodyTime+2+tailTime,?_,finish,?_,tailHalt,tailStoreResult.trans final⟩
    · have bodyLimit : bodyTime≤15000*(sourceLength+(store 82).length+1)^3 := by
        have enlarge : ((tailStore 80).length+(tailStore 82).length+1)^3≤
            (sourceLength+(store 82).length+1)^3 := by simp only [tailStore,Function.update_of_ne (by decide : (80:Fin 96)≠90),Function.update_of_ne (by decide : (82:Fin 96)≠90)];gcongr
        exact bodyBound.trans (Nat.mul_le_mul_left 15000 enlarge)
      have fixed : middle 82=store 82 := by simp [middle,insertionStepResult,tailStore]
      rw [fixed] at tailBound
      simp only [List.length_cons]
      nlinarith
    · rw [Machine.run_add,first,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.DagUpdate.Sort
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
def insertCore : Routine 94 := sequence insertionLoop finishInsertion
def insertionBudget (query : Record) (records : List Record) (sourceLength : Nat) : Nat :=
  records.length*(15000*(sourceLength+(recordCodec.encode query).length+1)^3+2)+
    11*(recordCodec.encode query).length+2*sourceLength+22
def insertCoreResult (store : Store 94) (query : Record) (records : List Record) (suffix : List Bool) : Store 94 :=
  Function.update (Function.update (Function.update (Function.update store 90 []) 80 suffix) 84 [])
    91 (Encoding.sequence recordCodec (List.orderedInsert (fun a b=>recordLE a b=true) query records))
theorem insertCore_executes (store : Store 94) (query : Record) (records : List Record) (suffix : List Bool)
    (source : store 80=Encoding.sequence recordCodec records++suffix)
    (queryAt : store 64=Encoding.node.encode query.2) (recordAt : store 82=recordCodec.encode query)
    (status : store 81=[true]) (flagAt : store 84=[false])
    (counter : store 90=List.replicate records.length true) (outputEmpty : store 83=[] ∧ store 91=[])
    (empty : ∀ r : Fin 96,r.val≤14 ∨ (40≤ r.val ∧ r.val≤44) ∨ (49≤ r.val ∧ r.val≤51) ∨
      r=65 ∨ r=66 ∨ r=67 ∨ r=86 ∨ r=88 ∨ r=89 → store r=[]) :
    ∃ time ≤ insertionBudget query records (store 80).length,
      Executes insertCore store time (insertCoreResult store query records suffix) := by
  obtain ⟨loopTime,loopBound,loopRun⟩ := insertionLoop_executes store query records suffix false (store 80).length
    source queryAt recordAt status flagAt counter le_rfl empty
  let scanned := scanRecords query false records
  let middle := insertionLoopResult store query records suffix false
  have finish := finishInsertion_executes middle scanned.2
    (by simp [middle,insertionLoopResult,scanned])
    (by simp [middle,insertionLoopResult,empty])
    (by simp [middle,insertionLoopResult,empty])
    (by simp [middle,insertionLoopResult,empty])
    (by simp [middle,insertionLoopResult,outputEmpty])
  have word : finishInsertionWord middle scanned.2=
      Encoding.sequence recordCodec (List.orderedInsert (fun a b=>recordLE a b=true) query records) := by
    rw [←completedRecords_orderedInsert]
    change finishInsertionWord middle scanned.2=
      Encoding.sequence recordCodec (scanned.1++(if scanned.2 then [] else [query]))
    have outputAt : middle 83=(Encoding.sequence recordCodec scanned.1).reverse := by
      simp [middle,insertionLoopResult,outputEmpty,scanned]
    have queryAt' : middle 82=recordCodec.encode query := by
      simp [middle,insertionLoopResult,recordAt]
    cases flag : scanned.2 <;>
      simp [finishInsertionWord,outputAt,queryAt',sequence_append,Encoding.sequence,List.reverse_append]
  have final : Function.update (Function.update (Function.update middle 83 []) 84 [])
      91 (finishInsertionWord middle scanned.2)=insertCoreResult store query records suffix := by
    rw [word]
    funext r
    by_cases r90 : r=90 <;> by_cases r80 : r=80 <;> by_cases r83 : r=83 <;>
      by_cases r84 : r=84 <;> by_cases r91 : r=91 <;>
      simp [middle,insertionLoopResult,insertCoreResult,r90,r80,r83,r84,r91,outputEmpty]
  rw [final] at finish
  refine ⟨loopTime+1+finishInsertionCost middle scanned.2,?_,loopRun.sequence finish⟩
  have finishBound := finishInsertionCost_le middle scanned.2
  have codeBound := scanRecords_encoded_length_le query false records
  have outputSize : (middle 83).length=(Encoding.sequence recordCodec scanned.1).length := by
    simp [middle,insertionLoopResult,outputEmpty,scanned]
  have querySize : middle 82=recordCodec.encode query := by simp [middle,insertionLoopResult,recordAt]
  rw [outputSize,querySize] at finishBound
  rw [recordAt] at loopBound
  have sourceBound : (Encoding.sequence recordCodec records).length≤(store 80).length := by
    rw [source,List.length_append]
    omega
  change (Encoding.sequence recordCodec scanned.1).length≤ _ at codeBound
  unfold insertionBudget
  omega
end Counting.StackMachine.DagUpdate.Sort
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagUpdate.Sort
open Routine
theorem records_length_le_sequence (records : List Record) :
    records.length≤(Encoding.sequence recordCodec records).length := by
  induction records with
  | nil => simp [Encoding.sequence]
  | cons head tail ih =>
    simp only [Encoding.sequence,List.length_cons,List.length_append]
    have positive : 1≤(recordCodec.encode head).length := by
      simp only [recordCodec,Encoding.product,List.length_append,Encoding.natural_length]
      omega
    omega
theorem insertionBudget_polynomial (query : Record) (records : List Record) (sourceLength : Nat)
    (sourceBound : (Encoding.sequence recordCodec records).length ≤ sourceLength) :
    insertionBudget query records sourceLength≤
      20000*(sourceLength+(recordCodec.encode query).length+1)^4 := by
  let K := sourceLength+(recordCodec.encode query).length+1
  have positive : 1≤ K := by omega
  have countBound : records.length≤ K := (records_length_le_sequence records).trans (by omega)
  have product : records.length*(15000*K^3+2)≤15000*K^4+2*K := by
    calc
      _≤ K*(15000*K^3+2) := Nat.mul_le_mul_right _ countBound
      _=15000*K^4+2*K := by ring
  have linear : K≤ K^4 := Nat.le_self_pow (by decide) _
  have onePower : 1≤ K^4 := one_le_pow₀ positive
  unfold insertionBudget
  change records.length*(15000*K^3+2)+11*(recordCodec.encode query).length+2*sourceLength+22≤20000*K^4
  have extraBound : 11*(recordCodec.encode query).length+2*sourceLength+22≤13*K+22 := by omega
  omega
theorem insertCore_executes_polynomial (store : Store 94) (query : Record) (records : List Record) (suffix : List Bool)
    (source : store 80=Encoding.sequence recordCodec records++suffix)
    (queryAt : store 64=Encoding.node.encode query.2) (recordAt : store 82=recordCodec.encode query)
    (status : store 81=[true]) (flagAt : store 84=[false])
    (counter : store 90=List.replicate records.length true) (outputEmpty : store 83=[] ∧ store 91=[])
    (empty : ∀ r : Fin 96,r.val≤14 ∨ (40≤ r.val ∧ r.val≤44) ∨ (49≤ r.val ∧ r.val≤51) ∨
      r=65 ∨ r=66 ∨ r=67 ∨ r=86 ∨ r=88 ∨ r=89 → store r=[]) :
    ∃ time≤20000*((store 80).length+(store 82).length+1)^4,
      Executes insertCore store time (insertCoreResult store query records suffix) := by
  obtain ⟨time,bounded,run⟩ := insertCore_executes store query records suffix source queryAt recordAt status flagAt counter outputEmpty empty
  refine ⟨time,bounded.trans ?_,run⟩
  rw [recordAt]
  exact insertionBudget_polynomial query records (store 80).length (by rw [source,List.length_append];omega)
end Counting.StackMachine.DagUpdate.Sort
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def pointFile (base : Store 40) (data : Fin 18→List Bool) : Store 58 :=
  fun r => if small : r.val<42 then base ⟨r.val,small⟩ else data ⟨r.val-42,by omega⟩
def pointCoreRoles : Fin 42 ↪ Fin 60 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b same;apply Fin.ext;exact congrArg (fun r : Fin 60 => r.val) same
def pointExtraRoles : Fin 18 ↪ Fin 60 where
  toFun r := ⟨r.val+42,by omega⟩
  inj' := by
    intro a b same
    apply Fin.ext
    have equal := congrArg (fun r : Fin 60 => r.val) same
    change a.val+42=b.val+42 at equal
    omega
@[simp] theorem pointFile_core (base : Store 40) (data : Fin 18→List Bool) (r : Fin 42) :
    pointFile base data (pointCoreRoles r)=base r := by simp [pointFile,pointCoreRoles]
@[simp] theorem pointFile_extra (base : Store 40) (data : Fin 18→List Bool) (r : Fin 18) :
    pointFile base data (pointExtraRoles r)=data r := by simp [pointFile,pointExtraRoles]
theorem pointFile_update_data (base : Store 40) (data : Fin 18→List Bool) (r : Fin 18) (value : List Bool) :
    Function.update (pointFile base data) (pointExtraRoles r) value=
      pointFile base (Function.update data r value) := by
  funext i
  by_cases small : i.val<42
  · have different : i≠pointExtraRoles r := by
      intro same
      have equal := congrArg (fun i : Fin 60 => i.val) same
      change i.val=r.val+42 at equal
      omega
    simp [pointFile,small,different]
  · by_cases same : i=pointExtraRoles r
    · subst i
      simp
    · have different : (⟨i.val-42,by omega⟩:Fin 18)≠r := by
        intro equal
        apply same
        apply Fin.ext
        have values := congrArg (fun i : Fin 18 => i.val) equal
        change i.val-42=r.val at values
        change i.val=r.val+42
        omega
      simp [pointFile,small,same,different]
def pointCalculate : Routine 58 := mapRegisters pointCoreRoles massCalculate
theorem pointCalculate_executes (source weights : List Bool) (accepted : Bool) (tail : List Bool)
    (nodes : List Executable.Node) (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (values : List Nat) (length : values.length=nodes.length) (nodeSuffix weightSuffix : List Bool)
    (nodeInput : source=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : weights=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old : Nat) (data : Fin 18→List Bool) :
    ∃ time ≤ 100000000*(source.length+weights.length+target.size+old.size+2)^15,
      Executes pointCalculate
        (pointFile (massFile source weights target.bits [] old.bits (accepted::tail) [] [] []) data) time
        (pointFile (massFile source weights target.bits [] old.bits (accepted::tail)
          (childRangeSum nodes target old 0 values).bits
          (demandRangeSum nodes target old 0 values).bits
          (supplyRangeSum nodes target old 0 values).bits) data) := by
  obtain ⟨time,bound,run⟩ := massCalculate_executes source weights accepted tail nodes sorted values length
    nodeSuffix weightSuffix nodeInput weightInput target old
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame massCalculate pointCoreRoles _ _ _ _ time _ _ _ run
  · funext r;simp
  · intro r;simp
  · intro r outside
    have large : ¬r.val<42 := by
      intro small
      exact outside ⟨r.val,small⟩ (Fin.ext rfl)
    simp [pointFile,large]
def pointWeightRoles : Fin 8 ↪ Fin 60 := ⟨![35,42,43,40,0,2,3,4],by decide⟩
def pointWeight : Routine 58 := weightLookup 52 pointWeightRoles
theorem pointWeight_executes (source level parent query status child accumulator saved : List Bool)
    (values : List Nat) (data : Fin 18→List Bool) (empty : data 1=[]) :
    ∃ time ≤ 10*((Encoding.list Encoding.natural).encode values).length+8*(data 0).length+28,
      Executes pointWeight
        (pointFile (massFile source ((Encoding.list Encoding.natural).encode values) level parent query
          status child accumulator saved) data) time
        (pointFile (massFile source ((Encoding.list Encoding.natural).encode values) level parent query
          status child accumulator saved) (Function.update data 1 (values[(data 0).length]?.getD 0).bits)) := by
  let base := massFile source ((Encoding.list Encoding.natural).encode values) level parent query status child accumulator saved
  let store := pointFile base data
  obtain ⟨time,bound,run⟩ := weightLookup_executes 52 pointWeightRoles store values
    (by simp [store,base,pointFile,massFile,pointWeightRoles])
    (by simp [store,base,pointFile,massFile,pointWeightRoles])
    (by simp [store,base,pointFile,massFile,pointWeightRoles])
    (by simp [store,base,pointFile,massFile,pointWeightRoles])
    (by simp [store,base,pointFile,massFile,pointWeightRoles])
  have sourceAt : store (pointWeightRoles 0)=((Encoding.list Encoding.natural).encode values) := by
    simp [store,base,pointFile,massFile,pointWeightRoles]
  have indexAt : store (pointWeightRoles 1)=data 0 := by simp [store,pointFile,pointWeightRoles]
  have outputAt : store (pointWeightRoles 2)=[] := by simp [store,pointFile,pointWeightRoles,empty]
  rw [sourceAt,indexAt] at bound
  rw [indexAt,outputAt,List.append_nil] at run
  change Executes pointWeight store time
    (Function.update (pointFile base data) (pointExtraRoles 1) (values[(data 0).length]?.getD 0).bits) at run
  rw [pointFile_update_data] at run
  exact ⟨time,bound,run⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def pointOldRoles : Fin 7 ↪ Fin 60 := ⟨![52,42,50,49,0,2,3],by decide⟩
def pointOld : Routine 58 := bitLookup 53 pointOldRoles
def pointCleanup : Routine 58 := sequence (clear 21)
  (sequence (clear 26) (sequence (clear 37) (sequence (clear 43) (clear 50))))
theorem pointCleanup_executes (store : Store 58) :
    Executes pointCleanup store
      ((store 21).length+(store 26).length+(store 37).length+(store 43).length+(store 50).length+9)
      (Function.update (Function.update (Function.update (Function.update (Function.update store
        21 []) 26 []) 37 []) 43 []) 50 []) := by
  have a := clear_executes (21:Fin 60) store
  have b := clear_executes (26:Fin 60) (Function.update store 21 [])
  have c := clear_executes (37:Fin 60) (Function.update (Function.update store 21 []) 26 [])
  have d := clear_executes (43:Fin 60) (Function.update (Function.update (Function.update store 21 []) 26 []) 37 [])
  have e := clear_executes (50:Fin 60) (Function.update (Function.update (Function.update (Function.update store 21 []) 26 []) 37 []) 43 [])
  have run := a.sequence (b.sequence (c.sequence (d.sequence e)))
  convert run using 1 <;> simp [pointCleanup]
  omega
def pointFinish : Routine 58 := sequence pointOld (sequence pointNumeric pointCleanup)
def pointResultData (data : Fin 18→List Bool) (child weight supply demand : Nat) : Fin 18→List Bool :=
  Function.update (Function.update (Function.update data 1 []) 4
    (decide (0<weight-child)::data 4)) 5 (decide (demand<supply)::data 5)
theorem pointFinish_executes (source weights level query : List Bool)
    (child weight supply demand visible order : Nat) (accepted : Bool) (tail : List Bool)
    (data : Fin 18→List Bool)
    (hw : data 1=weight.bits) (hn : data 2=order.bits) (hv : data 3=visible.bits)
    (empty : data 8=[]) :
    let active := RealizabilityVerifier.BitGraph.bitAt (data 10) (data 0).length
    ∃ time ≤ 6*(data 10).length+7*(data 0).length+
      240*(child.size+weight.size+supply.size+demand.size+visible.size+order.size+1),
      Executes pointFinish
        (pointFile (massFile source weights level [] query (accepted::tail)
          child.bits demand.bits supply.bits) data) time
        (pointFile (massFile source weights level [] query
          ((accepted && (if active then roundBoundsCheck child weight supply demand visible order else true))::tail)
          [] [] []) (pointResultData data child weight supply demand)) := by
  dsimp only
  let active := RealizabilityVerifier.BitGraph.bitAt (data 10) (data 0).length
  let start := pointFile (massFile source weights level [] query (accepted::tail)
    child.bits demand.bits supply.bits) data
  obtain ⟨readTime,readBound,reading⟩ := bitLookup_executes 53 pointOldRoles start
    (by simp [start,pointFile,massFile,pointOldRoles])
    (by simp [start,pointFile,massFile,pointOldRoles])
    (by simp [start,pointFile,massFile,pointOldRoles])
  let ready := Function.update start 50 [active]
  have reading' : Executes pointOld start readTime ready := by
    simpa [pointOld,pointOldRoles,start,pointFile,empty,active] using reading
  have readBound' : readTime ≤ 6*(data 10).length+7*(data 0).length+16 := by
    simpa [start,pointFile,pointOldRoles] using readBound
  obtain ⟨numericTime,numericBound,numericRun⟩ := pointNumeric_executes ready
    child weight supply demand visible order
    (by simp [ready,start,pointFile,massFile]) (by simp [ready,start,pointFile,hw])
    (by simp [ready,start,pointFile,massFile]) (by simp [ready,start,pointFile,massFile])
    (by simp [ready,start,pointFile,hv]) (by simp [ready,start,pointFile,hn])
    accepted active tail [] (by simp [ready,start,pointFile,massFile]) (by simp [ready])
    (by simp [ready,start,pointFile,massFile]) (by simp [ready,start,pointFile,massFile])
    (by simp [ready,start,pointFile,massFile])
  let checked := pointNumericStore ready child weight supply demand visible order accepted active tail
  have cleaning := pointCleanup_executes checked
  have final : Function.update (Function.update (Function.update (Function.update (Function.update checked
      21 []) 26 []) 37 []) 43 []) 50 [] =
      pointFile (massFile source weights level [] query
        ((accepted && (if active then roundBoundsCheck child weight supply demand visible order else true))::tail)
        [] [] []) (pointResultData data child weight supply demand) := by
    funext r
    fin_cases r <;> simp [checked,pointNumericStore,ready,start,pointFile,massFile,pointResultData,empty]
  rw [final] at cleaning
  have cleanupTime : (checked 21).length+(checked 26).length+(checked 37).length+
      (checked 43).length+(checked 50).length+9 = child.size+demand.size+supply.size+weight.size+10 := by
    simp [checked,pointNumericStore,ready,start,pointFile,massFile,hw,Encoding.bits_length]
  rw [cleanupTime] at cleaning
  have execution := reading'.sequence (numericRun.sequence cleaning)
  exact ⟨readTime+1+(numericTime+1+(child.size+demand.size+supply.size+weight.size+10)),by omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def pointBody : Routine 58 := sequence pointCalculate (sequence pointWeight pointFinish)
def pointBodySize (nodes : List Executable.Node) (values : List Nat)
    (target old order visible : Nat) (data : Fin 18→List Bool) : Nat :=
  massInputSize nodes values+target.size+old.size+order.size+visible.size+
    (data 10).length+(data 0).length+1
theorem pointBody_executes (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length)
    (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (target old order visible : Nat) (accepted : Bool) (tail : List Bool)
    (data : Fin 18→List Bool) (indexAt : (data 0).length=old)
    (e1 : data 1=[]) (hn : data 2=order.bits) (hv : data 3=visible.bits) (e8 : data 8=[]) :
    let source := (Encoding.list Encoding.node).encode nodes
    let weights := (Encoding.list Encoding.natural).encode values
    let child := childRangeSum nodes target old 0 values
    let supply := supplyRangeSum nodes target old 0 values
    let demand := demandRangeSum nodes target old 0 values
    let weight := values[old]?.getD 0
    let active := RealizabilityVerifier.BitGraph.bitAt (data 10) old
    ∃ time ≤ 200000000*(pointBodySize nodes values target old order visible data)^15,
      Executes pointBody
        (pointFile (massFile source weights target.bits [] old.bits (accepted::tail) [] [] []) data) time
        (pointFile (massFile source weights target.bits [] old.bits
          ((accepted && (if active then roundBoundsCheck child weight supply demand visible order else true))::tail)
          [] [] []) (pointResultData data child weight supply demand)) := by
  dsimp only
  let source := (Encoding.list Encoding.node).encode nodes
  let weights := (Encoding.list Encoding.natural).encode values
  let child := childRangeSum nodes target old 0 values
  let supply := supplyRangeSum nodes target old 0 values
  let demand := demandRangeSum nodes target old 0 values
  let weight := values[old]?.getD 0
  let active := RealizabilityVerifier.BitGraph.bitAt (data 10) old
  let updated := Function.update data 1 weight.bits
  obtain ⟨massTime,massBound,massRun⟩ := pointCalculate_executes source weights accepted tail
    nodes sorted values length [] [] (by simp [source]) (by simp [weights]) target old data
  obtain ⟨weightTime,weightBound,weightRun⟩ := pointWeight_executes source target.bits [] old.bits
    (accepted::tail) child.bits demand.bits supply.bits values data e1
  rw [indexAt] at weightRun
  obtain ⟨finishTime,finishBound,finishRun⟩ := pointFinish_executes source weights target.bits old.bits
    child weight supply demand visible order accepted tail updated
    (by simp [updated]) (by simp [updated,hn]) (by simp [updated,hv]) (by simp [updated,e8])
  have resultData : pointResultData updated child weight supply demand=
      pointResultData data child weight supply demand := by
    funext r
    fin_cases r <;> simp [pointResultData,updated]
  simp only [updated,Function.update_of_ne (by decide : (10:Fin 18)≠1),
    Function.update_of_ne (by decide : (0:Fin 18)≠1)] at finishRun finishBound
  rw [indexAt,resultData] at finishRun
  let S := pointBodySize nodes values target old order visible data
  have positive : 1 ≤ S := by dsimp only [S,pointBodySize];omega
  have linear : S ≤ S^15 := Nat.le_self_pow (by decide) _
  have square : S^2 ≤ S^15 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ S^15 := Nat.one_le_pow _ _ positive
  have inputSmall : massInputSize nodes values ≤ S := by dsimp only [S,pointBodySize];omega
  have massSmall : source.length+weights.length+target.size+old.size+2 ≤ S := by
    dsimp only [source,weights,S,pointBodySize,massInputSize]
    omega
  have mainBound := (Nat.mul_le_mul_left 100000000 (Nat.pow_le_pow_left massSmall 15))
  have sizes := massRangeSums_size nodes values length sorted target old
  have inputSquare : (massInputSize nodes values)^2 ≤ S^2 := Nat.pow_le_pow_left inputSmall 2
  have weightSize := naturalPayload_size_le_sequence values old
  have weightSequence : (Encoding.sequence Encoding.natural values).length ≤ S := by
    have small : (Encoding.sequence Encoding.natural values).length ≤ massInputSize nodes values := by
      change _ ≤ ((Encoding.list Encoding.node).encode nodes).length+
        (Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values).length+1
      simp only [List.length_append]
      omega
    exact small.trans inputSmall
  have context : weights.length+order.size+visible.size+(data 10).length+(data 0).length ≤ S := by
    dsimp only [weights,S,pointBodySize,massInputSize]
    omega
  change massTime ≤ 100000000*(source.length+weights.length+target.size+old.size+2)^15 at massBound
  change weightTime ≤ 10*weights.length+8*(data 0).length+28 at weightBound
  change finishTime ≤ 6*(data 10).length+7*(data 0).length+
    240*(child.size+weight.size+supply.size+demand.size+visible.size+order.size+1) at finishBound
  change child.size ≤ 2*(massInputSize nodes values)^2 ∧
    supply.size ≤ 2*(massInputSize nodes values)^2 ∧ demand.size ≤ 2*(massInputSize nodes values)^2 at sizes
  change weight.size ≤ _ at weightSize
  have execution := massRun.sequence (weightRun.sequence finishRun)
  refine ⟨_,?_,execution⟩
  change _ ≤ 200000000*S^15
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def pointAdvance : Routine 58 := sequence (DagValidation.incrementRoutine 57 0 36 2) (pushBit 42 true)
def pointNextData (data : Fin 18→List Bool) (child weight supply demand : Nat) : Fin 18→List Bool :=
  Function.update (pointResultData data child weight supply demand) 0 (true::data 0)
def pointItem : Routine 58 := sequence pointBody pointAdvance
theorem pointAdvance_executes (source weights level status : List Bool) (old : Nat)
    (data : Fin 18→List Bool) :
    ∃ time ≤ 4*(old.size+1)+5,
      Executes pointAdvance (pointFile (massFile source weights level [] old.bits status [] [] []) data) time
        (pointFile (massFile source weights level [] (old+1).bits status [] [] [])
          (Function.update data 0 (true::data 0))) := by
  let start := pointFile (massFile source weights level [] old.bits status [] [] []) data
  obtain ⟨time,bound,run⟩ := DagValidation.increment_natural 57 0 36 2 (by decide) (by decide) (by decide)
    start (by simp [start,pointFile,massFile]) (by simp [start,pointFile,massFile])
    old (by simp [start,pointFile,massFile])
  have push := pushBit_executes (42:Fin 60) true (Function.update start 36 (old+1).bits)
  have final : Function.update (Function.update start 36 (old+1).bits) 42
      (true::Function.update start 36 (old+1).bits 42)=
      pointFile (massFile source weights level [] (old+1).bits status [] [] [])
        (Function.update data 0 (true::data 0)) := by
    funext r
    fin_cases r <;> simp [start,pointFile,massFile]
  rw [final] at push
  exact ⟨_,by omega,run.sequence push⟩
theorem pointItem_executes (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length)
    (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (target old order visible : Nat) (accepted : Bool) (tail : List Bool)
    (data : Fin 18→List Bool) (indexAt : (data 0).length=old)
    (e1 : data 1=[]) (hn : data 2=order.bits) (hv : data 3=visible.bits) (e8 : data 8=[]) :
    let source := (Encoding.list Encoding.node).encode nodes
    let weights := (Encoding.list Encoding.natural).encode values
    let child := childRangeSum nodes target old 0 values
    let supply := supplyRangeSum nodes target old 0 values
    let demand := demandRangeSum nodes target old 0 values
    let weight := values[old]?.getD 0
    let active := RealizabilityVerifier.BitGraph.bitAt (data 10) old
    ∃ time ≤ 200000100*(pointBodySize nodes values target old order visible data)^15,
      Executes pointItem
        (pointFile (massFile source weights target.bits [] old.bits (accepted::tail) [] [] []) data) time
        (pointFile (massFile source weights target.bits [] (old+1).bits
          ((accepted && (if active then roundBoundsCheck child weight supply demand visible order else true))::tail)
          [] [] []) (pointNextData data child weight supply demand)) := by
  dsimp only
  obtain ⟨bodyTime,bodyBound,bodyRun⟩ := pointBody_executes nodes values length sorted target old order visible
    accepted tail data indexAt e1 hn hv e8
  obtain ⟨advanceTime,advanceBound,advanceRun⟩ := pointAdvance_executes
    ((Encoding.list Encoding.node).encode nodes) ((Encoding.list Encoding.natural).encode values)
    target.bits _ old (pointResultData data (childRangeSum nodes target old 0 values)
      (values[old]?.getD 0) (supplyRangeSum nodes target old 0 values) (demandRangeSum nodes target old 0 values))
  have result : Function.update (pointResultData data (childRangeSum nodes target old 0 values)
      (values[old]?.getD 0) (supplyRangeSum nodes target old 0 values) (demandRangeSum nodes target old 0 values))
      0 (true::pointResultData data (childRangeSum nodes target old 0 values)
      (values[old]?.getD 0) (supplyRangeSum nodes target old 0 values) (demandRangeSum nodes target old 0 values) 0)=
      pointNextData data (childRangeSum nodes target old 0 values) (values[old]?.getD 0)
        (supplyRangeSum nodes target old 0 values) (demandRangeSum nodes target old 0 values) := by
    simp [pointNextData,pointResultData]
  rw [result] at advanceRun
  let S := pointBodySize nodes values target old order visible data
  have positive : 1 ≤ S := by dsimp only [S,pointBodySize];omega
  have linear : S ≤ S^15 := Nat.le_self_pow (by decide) _
  have oldSmall : old.size+1 ≤ S := by dsimp only [S,pointBodySize];omega
  have one : 1 ≤ S^15 := Nat.one_le_pow _ _ positive
  have execution := bodyRun.sequence advanceRun
  exact ⟨_,by change _ ≤ 200000100*S^15;change bodyTime ≤ 200000000*S^15 at bodyBound;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def leavingRangeValues (nodes : List Executable.Node) (values : List Nat) (target start : Nat) : Nat→List Bool
  | 0 => []
  | count+1 => decide (0<values[start]?.getD 0-childRangeSum nodes target start 0 values)::
      leavingRangeValues nodes values target (start+1) count
def deficitRangeValues (nodes : List Executable.Node) (values : List Nat) (target start : Nat) : Nat→List Bool
  | 0 => []
  | count+1 => decide (demandRangeSum nodes target start 0 values<supplyRangeSum nodes target start 0 values)::
      deficitRangeValues nodes values target (start+1) count
def pointRangeCheck (nodes : List Executable.Node) (values : List Nat) (masks : List Bool)
    (target order visible start : Nat) : Nat→Bool
  | 0 => true
  | count+1 =>
    (if RealizabilityVerifier.BitGraph.bitAt masks start then
      roundBoundsCheck (childRangeSum nodes target start 0 values) (values[start]?.getD 0)
        (supplyRangeSum nodes target start 0 values) (demandRangeSum nodes target start 0 values) visible order
      else true) && pointRangeCheck nodes values masks target order visible (start+1) count
@[simp] theorem leavingRangeValues_length (nodes : List Executable.Node) (values : List Nat)
    (target start count : Nat) : (leavingRangeValues nodes values target start count).length=count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp [leavingRangeValues,ih]
@[simp] theorem deficitRangeValues_length (nodes : List Executable.Node) (values : List Nat)
    (target start count : Nat) : (deficitRangeValues nodes values target start count).length=count := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih => simp [deficitRangeValues,ih]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def pointLoopData (data : Fin 18→List Bool) (index leaving deficit counter : List Bool) : Fin 18→List Bool :=
  Function.update (Function.update (Function.update (Function.update data 0 index) 4 leaving) 5 deficit) 12 counter
def pointLoopStore (nodes : List Executable.Node) (values : List Nat) (target old : Nat)
    (status : List Bool) (data : Fin 18→List Bool) (index leaving deficit counter : List Bool) : Store 58 :=
  pointFile (massFile ((Encoding.list Encoding.node).encode nodes) ((Encoding.list Encoding.natural).encode values)
    target.bits [] old.bits status [] [] []) (pointLoopData data index leaving deficit counter)
theorem pointLoopStore_counter (nodes : List Executable.Node) (values : List Nat) (target old : Nat)
    (status : List Bool) (data : Fin 18→List Bool) (index leaving deficit counter next : List Bool) :
    Function.update (pointLoopStore nodes values target old status data index leaving deficit counter) 54 next=
      pointLoopStore nodes values target old status data index leaving deficit next := by
  change Function.update (pointFile _ _) (pointExtraRoles 12) next=_
  rw [pointFile_update_data]
  simp only [pointLoopStore,pointLoopData,Function.update_idem]
theorem pointLoopItem_executes (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length)
    (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (target old order visible : Nat) (accepted : Bool) (tail : List Bool)
    (data : Fin 18→List Bool) (index leaving deficit counter : List Bool) (indexAt : index.length=old)
    (e1 : data 1=[]) (hn : data 2=order.bits) (hv : data 3=visible.bits) (e8 : data 8=[]) :
    ∃ time ≤ 200000100*(massInputSize nodes values+target.size+old.size+order.size+visible.size+
      (data 10).length+index.length+1)^15,
      Executes pointItem (pointLoopStore nodes values target old (accepted::tail) data index leaving deficit counter) time
        (pointLoopStore nodes values target (old+1)
          ((accepted && (if RealizabilityVerifier.BitGraph.bitAt (data 10) old then
            roundBoundsCheck (childRangeSum nodes target old 0 values) (values[old]?.getD 0)
              (supplyRangeSum nodes target old 0 values) (demandRangeSum nodes target old 0 values) visible order
            else true))::tail) data (true::index)
          (decide (0<values[old]?.getD 0-childRangeSum nodes target old 0 values)::leaving)
          (decide (demandRangeSum nodes target old 0 values<supplyRangeSum nodes target old 0 values)::deficit) counter) := by
  let localData := pointLoopData data index leaving deficit counter
  obtain ⟨time,bound,run⟩ := pointItem_executes nodes values length sorted target old order visible accepted tail
    localData (by simp [localData,pointLoopData,indexAt]) (by simp [localData,pointLoopData,e1])
    (by simp [localData,pointLoopData,hn]) (by simp [localData,pointLoopData,hv])
    (by simp [localData,pointLoopData,e8])
  have final : pointNextData localData (childRangeSum nodes target old 0 values)
      (values[old]?.getD 0) (supplyRangeSum nodes target old 0 values) (demandRangeSum nodes target old 0 values)=
      pointLoopData data (true::index)
        (decide (0<values[old]?.getD 0-childRangeSum nodes target old 0 values)::leaving)
        (decide (demandRangeSum nodes target old 0 values<supplyRangeSum nodes target old 0 values)::deficit) counter := by
    funext r
    fin_cases r <;> simp [pointNextData,pointResultData,localData,pointLoopData,e1]
  rw [final] at run
  refine ⟨time,?_,?_⟩
  · simpa [pointBodySize,localData,pointLoopData] using bound
  · simpa only [pointLoopStore,localData,pointLoopData,Function.update_of_ne (by decide : (10:Fin 18)≠12),
      Function.update_of_ne (by decide : (10:Fin 18)≠5),Function.update_of_ne (by decide : (10:Fin 18)≠4),
      Function.update_of_ne (by decide : (10:Fin 18)≠0)] using run
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
def pointLoop : Routine 58 := forEach 54 pointItem
theorem pointLoop_executes (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length)
    (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (target order visible : Nat) (tail : List Bool) (data : Fin 18→List Bool)
    (e1 : data 1=[]) (hn : data 2=order.bits) (hv : data 3=visible.bits) (e8 : data 8=[])
    (bits : List Bool) (old : Nat) (accepted : Bool) (index leaving deficit : List Bool)
    (indexAt : index.length=old) :
    let S := massInputSize nodes values+target.size+order.size+visible.size+(data 10).length+
      2*(old+bits.length)+2
    ∃ time ≤ bits.length*(200000100*S^15+2)+1,
      Executes pointLoop (pointLoopStore nodes values target old (accepted::tail) data index leaving deficit bits) time
        (pointLoopStore nodes values target (old+bits.length)
          ((accepted && pointRangeCheck nodes values (data 10) target order visible old bits.length)::tail)
          data ((List.replicate bits.length true)++index)
          ((leavingRangeValues nodes values target old bits.length).reverse++leaving)
          ((deficitRangeValues nodes values target old bits.length).reverse++deficit) []) := by
  dsimp only
  induction bits generalizing old accepted index leaving deficit with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (54:Fin 60) pointItem
      (pointLoopStore nodes values target old (accepted::tail) data index leaving deficit [])
      (by simp [pointLoopStore,pointFile,pointLoopData])
    exact ⟨1,by simp,⟨1,_⟩,ran,halted,by simp [pointRangeCheck,leavingRangeValues,deficitRangeValues]⟩
  | cons bit bits ih =>
    let nextAccepted := accepted && (if RealizabilityVerifier.BitGraph.bitAt (data 10) old then
      roundBoundsCheck (childRangeSum nodes target old 0 values) (values[old]?.getD 0)
        (supplyRangeSum nodes target old 0 values) (demandRangeSum nodes target old 0 values) visible order else true)
    let nextLeaving := decide (0<values[old]?.getD 0-childRangeSum nodes target old 0 values)::leaving
    let nextDeficit := decide (demandRangeSum nodes target old 0 values<supplyRangeSum nodes target old 0 values)::deficit
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalted,bodyStore⟩ := pointLoopItem_executes
      nodes values length sorted target old order visible accepted tail data index leaving deficit bits
      indexAt e1 hn hv e8
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalted,tailStore⟩ := ih (old+1) nextAccepted
      (true::index) nextLeaving nextDeficit (by simp [indexAt])
    let original := pointLoopStore nodes values target old (accepted::tail) data index leaving deficit (bit::bits)
    have iteration := repeat_iteration (54:Fin 60) pointItem original bit bits
      (by simp [original,pointLoopStore,pointFile,pointLoopData]) bodyTime bodyFinish
      (by simpa only [original,pointLoopStore_counter] using bodyRun) bodyHalted
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalted,?_⟩
    · let S := massInputSize nodes values+target.size+order.size+visible.size+(data 10).length+
        2*(old+(bit::bits).length)+2
      have oldSize : old.size ≤ old := Nat.size_le.mpr Nat.lt_two_pow_self
      have bodyLimit : bodyTime ≤ 200000100*S^15 := bodyBound.trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];simp only [List.length_cons];omega) 15))
      have tailSize : massInputSize nodes values+target.size+order.size+visible.size+(data 10).length+
          2*(old+1+bits.length)+2=S := by dsimp only [S];simp only [List.length_cons];omega
      rw [tailSize] at tailBound
      change bodyTime+2+tailTime ≤ (bit::bits).length*(200000100*S^15+2)+1
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · change Machine.run (step pointLoop.program) (bodyTime+2)
        ⟨0,pointLoopStore nodes values target old (accepted::tail) data index leaving deficit (bit::bits)⟩=
          some ⟨0,bodyFinish.store⟩ at iteration
      rw [Machine.run_add,iteration,Option.bind_some,bodyStore]
      exact tailRun
    · apply tailStore.trans
      have query : old+1+bits.length=old+(bit::bits).length := by simp only [List.length_cons];omega
      simp only [query]
      congr 1
      · simp [nextAccepted,pointRangeCheck,Bool.and_assoc]
      · simp only [List.length_cons,List.replicate_succ',List.append_assoc,List.singleton_append]
      · simp [leavingRangeValues,nextLeaving,List.append_assoc]
      · simp [deficitRangeValues,nextDeficit,List.append_assoc]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def pointTablesFinish : Routine 58 := sequence (ofProgram (ListPrograms.reverseProgram 58 46 48))
  (sequence (ofProgram (ListPrograms.reverseProgram 58 47 49)) (sequence (clear 36) (clear 42)))
theorem pointTablesFinish_executes (nodes : List Executable.Node) (values : List Nat) (target count : Nat)
    (status : List Bool) (data : Fin 18→List Bool) (index leaving deficit : List Bool)
    (e6 : data 6=[]) (e7 : data 7=[]) :
    ∃ time ≤ 2*leaving.length+2*deficit.length+count.size+index.length+7,
      Executes pointTablesFinish
        (pointLoopStore nodes values target count status data index leaving.reverse deficit.reverse []) time
        (pointLoopStore nodes values target 0 status
          (Function.update (Function.update data 6 leaving) 7 deficit) [] [] [] []) := by
  let start := pointLoopStore nodes values target count status data index leaving.reverse deficit.reverse []
  have first := reverse_executes 58 46 48 (by decide) start
  have at46 : start 46=leaving.reverse := by simp [start,pointLoopStore,pointFile,pointLoopData]
  have at48 : start 48=[] := by simp [start,pointLoopStore,pointFile,pointLoopData,e6]
  rw [at46,at48,List.reverse_reverse,List.append_nil,List.length_reverse] at first
  let left := Function.update (Function.update start 46 []) 48 leaving
  have second := reverse_executes 58 47 49 (by decide) left
  have at47 : left 47=deficit.reverse := by simp [left,start,pointLoopStore,pointFile,pointLoopData]
  have at49 : left 49=[] := by simp [left,start,pointLoopStore,pointFile,pointLoopData,e7]
  rw [at47,at49,List.reverse_reverse,List.append_nil,List.length_reverse] at second
  let both := Function.update (Function.update left 47 []) 49 deficit
  have query := clear_executes (36:Fin 60) both
  have at36 : both 36=count.bits := by simp [both,left,start,pointLoopStore,pointFile,massFile]
  rw [at36,Encoding.bits_length] at query
  let noQuery := Function.update both 36 []
  have clearing := clear_executes (42:Fin 60) noQuery
  have at42 : noQuery 42=index := by simp [noQuery,both,left,start,pointLoopStore,pointFile,pointLoopData]
  rw [at42] at clearing
  have final : Function.update noQuery 42 []=
      pointLoopStore nodes values target 0 status
        (Function.update (Function.update data 6 leaving) 7 deficit) [] [] [] [] := by
    funext r
    fin_cases r <;> simp [noQuery,both,left,start,pointLoopStore,pointFile,pointLoopData,massFile]
  rw [final] at clearing
  exact ⟨_,by omega,first.sequence (second.sequence (query.sequence clearing))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000
def pointTables : Routine 58 := sequence (ofProgram (ListPrograms.copyProgram 57 53 54 0))
  (sequence pointLoop pointTablesFinish)
def pointTablesSize (nodes : List Executable.Node) (values : List Nat)
    (target order visible : Nat) (data : Fin 18→List Bool) : Nat :=
  massInputSize nodes values+target.size+order.size+visible.size+(data 10).length+2*(data 11).length+2
theorem pointTables_executes (nodes : List Executable.Node) (values : List Nat)
    (length : values.length=nodes.length)
    (sorted : ∀node∈nodes,Executable.countsSorted node.incoming=true)
    (target order visible : Nat) (accepted : Bool) (tail : List Bool)
    (data : Fin 18→List Bool)
    (e1 : data 1=[]) (hn : data 2=order.bits) (hv : data 3=visible.bits)
    (e6 : data 6=[]) (e7 : data 7=[]) (e8 : data 8=[]) :
    ∃ time ≤ 300000000*(pointTablesSize nodes values target order visible data)^16,
      Executes pointTables
        (pointLoopStore nodes values target 0 (accepted::tail) data [] [] [] []) time
        (pointLoopStore nodes values target 0
          ((accepted && pointRangeCheck nodes values (data 10) target order visible 0 (data 11).length)::tail)
          (Function.update (Function.update data 6 (leavingRangeValues nodes values target 0 (data 11).length))
            7 (deficitRangeValues nodes values target 0 (data 11).length)) [] [] [] []) := by
  let start := pointLoopStore nodes values target 0 (accepted::tail) data [] [] [] []
  have copying := copy_executes 57 53 54 0 (by decide) (by decide) (by decide) start
    (by simp [start,pointLoopStore,pointFile,massFile])
  have at53 : start 53=data 11 := by simp [start,pointLoopStore,pointFile,pointLoopData]
  have at54 : start 54=[] := by simp [start,pointLoopStore,pointFile,pointLoopData]
  rw [at53,at54,List.append_nil] at copying
  have prepared : Function.update start 54 (data 11)=
      pointLoopStore nodes values target 0 (accepted::tail) data [] [] [] (data 11) :=
    pointLoopStore_counter _ _ _ _ _ _ _ _ _ _ _
  rw [prepared] at copying
  obtain ⟨loopTime,loopBound,loopRun⟩ := pointLoop_executes nodes values length sorted target order visible
    tail data e1 hn hv e8 (data 11) 0 accepted [] [] [] rfl
  simp only [Nat.zero_add,List.append_nil] at loopRun loopBound
  obtain ⟨finishTime,finishBound,finishRun⟩ := pointTablesFinish_executes nodes values target (data 11).length
    ((accepted && pointRangeCheck nodes values (data 10) target order visible 0 (data 11).length)::tail)
    data (List.replicate (data 11).length true)
    (leavingRangeValues nodes values target 0 (data 11).length)
    (deficitRangeValues nodes values target 0 (data 11).length) e6 e7
  simp only [leavingRangeValues_length,deficitRangeValues_length,List.length_replicate] at finishBound
  let S := pointTablesSize nodes values target order visible data
  have positive : 1 ≤ S := by dsimp only [S,pointTablesSize];omega
  have widthSmall : (data 11).length ≤ S := by dsimp only [S,pointTablesSize];omega
  have widthBits : ((data 11).length).size ≤ (data 11).length := Nat.size_le.mpr Nat.lt_two_pow_self
  have linear : S ≤ S^16 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^16 := Nat.one_le_pow _ _ positive
  change loopTime ≤ (data 11).length*(200000100*S^15+2)+1 at loopBound
  have product : (data 11).length*(200000100*S^15+2) ≤ 200000100*S^16+2*S := by
    calc _ ≤ S*(200000100*S^15+2) := Nat.mul_le_mul_right _ widthSmall
         _ = _ := by ring
  have execution := copying.sequence (loopRun.sequence finishRun)
  exact ⟨_,by change _ ≤ 300000000*S^16;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end


