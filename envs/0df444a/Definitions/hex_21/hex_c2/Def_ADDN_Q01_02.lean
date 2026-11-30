-- Prove2me | Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
-- name    : ADDN_Q01_02
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:43:46.623383+00:00
-- url     : https://prove2.me/theorems/21c27d9e-6604-573d-96f0-cbf68a361720
-- title:
--   ADDN library part Q01_02
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagNodeStep`, `Counting.StackDagNodesLoop`, `Counting.StackDagNodesSpec`, `Counting.StackDagNodesAll`, `Counting.StackDagNodesPrefix`, `Counting.StackDagDistinctPrefix`, `Counting.DagSemanticsValidityCanonical`, `Counting.DagDistinctCriterion`, `Counting.StackDagDistinctSpec`, `Counting.StackDagSemanticSpec`, `Counting.StackDagPass`, `Counting.StackDagPasses`, `Counting.StackEncodingParserRecognition`, `Counting.StackEncodingDagMachine`, `Counting.RealizabilityComplete`, `Counting.RealizabilityVerifierComplete`, `Counting.RealizabilityVerifierBounds`, `Counting.EncodingVerifier`, `Counting.StackAuditPrefixTable`, `Counting.StackRealizabilitySupplyHeader`, `Counting.StackAuditPropagationSelect` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_Q01_01`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_79.hex_e7.Def_ADDN_Q01_01

section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def nodeStepRoutine : Routine 33:=
  sequence nodeAtRoutine (sequence (incrementRoutine 32 2 24 3) (pushBit 29 true))
def nodeStepStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (index : Fin values.length) : Store 33:=
  Function.update (Function.update (Function.update store 1
    ((accepted && nodeCondition values index.val values[index])::tail)) 24 (index.val+1).bits) 29 (true::store 29)
theorem nodeStep_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (index : Fin values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (currentBits : store 24=index.val.bits) (budget : (store 29).length=index.val) :
    ∃ time ≤ 220000100*((store 17).length+1)^5,
      Executes nodeStepRoutine store time (nodeStepStore store accepted tail values index) := by
  obtain ⟨checkTime,checkBound,checkRun⟩:=nodeAt_executes store accepted tail status work extraWork values index
    sourceSuffix source currentBits budget
  let checked:=Function.update store 1 ((accepted && nodeCondition values index.val values[index])::tail)
  obtain ⟨incrementTime,incrementBound,incrementRun⟩:=increment_natural 32 2 24 3
    (by decide) (by decide) (by decide) checked (by simp [checked,work]) (by simp [checked,work]) index.val
    (by simp [checked,currentBits])
  let middle:=Function.update checked 24 (index.val+1).bits
  have pushing:=pushBit_executes (29:Fin 35) true middle
  have unary : middle 29=store 29:=by simp [middle,checked]
  rw [unary] at pushing
  have count:=node_sequence_count_le values
  have indexBound : index.val≤(store 17).length:=by rw [source,List.length_append];have:=index.isLt;omega
  have indexSize : index.val.size≤ index.val:=Nat.size_le.mpr Nat.lt_two_pow_self
  have growth:=Nat.le_self_pow (by decide : 5≠0) ((store 17).length+1)
  exact ⟨checkTime+1+(incrementTime+1+1),by omega,checkRun.sequence (incrementRun.sequence pushing)⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def nodeRangeCheck (values : List Executable.Node) : Nat → Nat → Bool
  | _,0=>true
  | start,count+1=>nodeCondition values start (values[start]?.getD default) && nodeRangeCheck values (start+1) count
def nodesLoopStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (start count : Nat) : Store 33:=
  Function.update (Function.update (Function.update (Function.update store 27 []) 24 (start+count).bits)
    29 (List.replicate count true++store 29)) 1 ((accepted && nodeRangeCheck values start count)::tail)
theorem nodesLoop_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (start count : Nat) (inside : start+count≤values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (currentBits : store 24=start.bits) (budget : (store 29).length=start)
    (bits : List Bool) (counter : store 27=bits) (countEq : bits.length=count) :
    ∃ time ≤ count*(220000100*((store 17).length+1)^5+2)+1,
      Executes (forEach 27 nodeStepRoutine) store time (nodesLoopStore store accepted tail values start count) := by
  induction count generalizing store accepted start bits with
  | zero=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 27=[]:=counter.trans emptyBits
    obtain ⟨ran,halted⟩:=repeat_empty (27:Fin 35) nodeStepRoutine store empty
    have same : nodesLoopStore store accepted tail values start 0=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r24 : r=24 <;> by_cases r27 : r=27 <;> by_cases r29 : r=29 <;>
        simp [nodesLoopStore,nodeRangeCheck,r1,r24,r27,r29,currentBits,status,empty]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,same.symm⟩
  | succ count ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      have indexBound : start<values.length:=by omega
      let index:Fin values.length:=⟨start,indexBound⟩
      let consumed:=Function.update store 27 bits
      have consumedWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : consumed r=[]:=by
        have n27 : r≠27:=by intro eq;subst r;norm_num at small
        simp [consumed,n27,work r small ne]
      have consumedExtra (r : Fin 35) (member : r∈({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35))) : consumed r=[]:=by
        have n27 : r≠27:=by
          intro eq;subst r
          exact (by decide : (27:Fin 35)∉({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35))) member
        simp [consumed,n27,extraWork r member]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=nodeStep_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork consumedExtra values index sourceSuffix
        (by simp [consumed,source]) (by simp [consumed,index,currentBits]) (by simp [consumed,index,budget])
      let middle:=nodeStepStore consumed accepted tail values index
      let nextAccepted:=accepted && nodeCondition values start values[index]
      have middleWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : middle r=[]:=by
        have n24 : r≠24:=by intro eq;subst r;norm_num at small
        have n29 : r≠29:=by intro eq;subst r;norm_num at small
        simp [middle,nodeStepStore,ne,n24,n29,consumedWork r small ne]
      have middleExtra (r : Fin 35) (member : r∈({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35))) : middle r=[]:=by
        have n1 : r≠1:=by intro eq;subst r;exact (by decide : (1:Fin 35)∉({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35))) member
        have n24 : r≠24:=by intro eq;subst r;exact (by decide : (24:Fin 35)∉({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35))) member
        have n29 : r≠29:=by intro eq;subst r;exact (by decide : (29:Fin 35)∉({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35))) member
        simp [middle,nodeStepStore,n1,n24,n29,consumedExtra r member]
      have sourceSame : middle 17=store 17:=by simp [middle,nodeStepStore,consumed]
      have nextStatus : middle 1=nextAccepted::tail:=by simp [middle,nodeStepStore,nextAccepted,index]
      have nextIndex : middle 24=(start+1).bits:=by simp [middle,nodeStepStore,index]
      have nextBudget : (middle 29).length=start+1:=by simp [middle,nodeStepStore,consumed,budget]
      have nextCounter : middle 27=bits:=by simp [middle,nodeStepStore,consumed]
      have nextCount : bits.length=count:=by simpa using countEq
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted nextStatus
        middleWork middleExtra (start+1) (by omega) (sourceSame.trans source) nextIndex nextBudget bits nextCounter nextCount
      have firstRun:=repeat_iteration (27:Fin 35) nodeStepRoutine store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have selected : values[index]=values[start]?.getD default:=by simp [index,indexBound]
      have final : nodesLoopStore middle nextAccepted tail values (start+1) count=
          nodesLoopStore store accepted tail values start (count+1):=by
        funext r
        by_cases r1 : r=1
        · subst r;simp [nodesLoopStore,nodeRangeCheck,nextAccepted,selected,Bool.and_assoc]
        · by_cases r24 : r=24
          · subst r
            change (start+1+count).bits=(start+(count+1)).bits
            congr 1; omega
          · by_cases r27 : r=27
            · subst r;simp [nodesLoopStore]
            · by_cases r29 : r=29
              · subst r;simp [nodesLoopStore,middle,nodeStepStore,consumed,List.replicate_succ',List.append_assoc]
              · simp [nodesLoopStore,middle,nodeStepStore,consumed,r1,r24,r27,r29]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have inputSame : consumed 17=store 17:=by simp [consumed]
        rw [inputSame] at bodyBound
        rw [sourceSame] at tailBound
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagValidation
theorem nodeRangeCheck_iff (values : List Executable.Node) (start count : Nat) :
    nodeRangeCheck values start count=true ↔
      ∀ i,start≤ i → i<start+count → nodeCondition values i (values[i]?.getD default)=true := by
  induction count generalizing start with
  | zero=>
    simp only [nodeRangeCheck,Nat.add_zero,true_iff]
    intro i lower upper
    omega
  | succ count ih=>
    rw [nodeRangeCheck,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨first,rest⟩ i lower upper
      by_cases equal : i=start
      · simpa only [equal] using first
      · exact rest i (by omega) (by omega)
    · intro all
      exact ⟨all start le_rfl (by omega),fun i lower upper=>all i (by omega) (by omega)⟩
theorem nodeRangeCheck_vista (vista : Executable.Vista) :
    nodeRangeCheck vista.nodes.toList 0 vista.nodes.size=(List.range vista.nodes.size).all (Executable.nodeValid vista):=by
  apply Bool.eq_iff_iff.mpr
  rw [nodeRangeCheck_iff,List.all_eq_true]
  simp only [List.mem_range,Nat.zero_add,Nat.zero_le,forall_true_left]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  have same : vista.nodes.toList[i]?.getD default=vista.node i:=by simp [Executable.Vista.node]
  rw [same,nodeCondition_vista]
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def allNodesFromCount : Routine 33:=sequence (forEach 27 nodeStepRoutine) (sequence (clear 24) (clear 29))
theorem allNodesFromCount_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,21,22,23,24,25,26,28,29,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (sourceSuffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (counter : (store 27).length=values.length) :
    ∃ time ≤ 221000000*((store 17).length+1)^6,
      Executes allNodesFromCount store time
        (Function.update (Function.update store 27 []) 1 ((accepted && nodeRangeCheck values 0 values.length)::tail)) := by
  have loopExtra (r : Fin 35) (member : r∈({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35))) : store r=[]:=by
    apply extraWork r
    simp only [Finset.mem_insert,Finset.mem_singleton] at member ⊢
    tauto
  obtain ⟨loopTime,loopBound,loopRun⟩:=nodesLoop_executes store accepted tail status work loopExtra values 0 values.length
    (by omega) sourceSuffix source (extraWork 24 (by decide))
    (by rw [extraWork 29 (by decide)];rfl) (store 27) rfl counter
  let checked:=nodesLoopStore store accepted tail values 0 values.length
  have binary : checked 24=values.length.bits:=by simp [checked,nodesLoopStore]
  have unary : checked 29=List.replicate values.length true:=by simp [checked,nodesLoopStore,extraWork]
  have binaryClear:=clear_executes (24:Fin 35) checked
  rw [binary,Encoding.bits_length] at binaryClear
  let middle:=Function.update checked 24 []
  have middleUnary : middle 29=List.replicate values.length true:=by simp [middle,unary]
  have unaryClear:=clear_executes (29:Fin 35) middle
  rw [middleUnary,List.length_replicate] at unaryClear
  have final : Function.update middle 29 []=
      Function.update (Function.update store 27 []) 1 ((accepted && nodeRangeCheck values 0 values.length)::tail):=by
    funext r
    by_cases r1 : r=1 <;> by_cases r24 : r=24 <;> by_cases r27 : r=27 <;> by_cases r29 : r=29 <;>
      simp [middle,checked,nodesLoopStore,r1,r24,r27,r29,extraWork]
  rw [final] at unaryClear
  have count:=node_sequence_count_le values
  have nodesBound : values.length≤(store 17).length:=by rw [source,List.length_append];omega
  have size : values.length.size≤values.length:=Nat.size_le.mpr Nat.lt_two_pow_self
  let S:=(store 17).length+1
  have positiveS : 1≤S:=by dsimp only [S];omega
  have nodesS : values.length≤S:=by dsimp only [S];omega
  have loopLimit : loopTime≤220000100*S^6+2*S+1:=by
    have upper : loopTime≤S*(220000100*S^5+2)+1:=loopBound.trans (by gcongr)
    nlinarith [show S*S^5=S^6 by ring]
  have linear : S≤S^6:=Nat.le_self_pow (by decide) _
  exact ⟨loopTime+1+(values.length.size+1+1+(values.length+1)),by change _≤221000000*S^6;omega,
    loopRun.sequence (binaryClear.sequence unaryClear)⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def nodesPrefixHeaderRoles : FullListWorkspace 18:=
  ⟨![17,1,0,2,27,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def nodesPrefixRoutine : Routine 33:=sequence (readListHeader 18 nodesPrefixHeaderRoles) allNodesFromCount
def nodesPrefixStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (suffix : List Bool) : Store 33:=
  Function.update (Function.update store 17 (Encoding.sequence Encoding.node values++suffix)) 1
    ((accepted && nodeRangeCheck values 0 values.length)::tail)
theorem nodesPrefix_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (suffix : List Bool)
    (source : store 17=(Encoding.list Encoding.node).encode values++suffix) :
    ∃ time ≤ 222000000*((store 17).length+1)^6,
      Executes nodesPrefixRoutine store time (nodesPrefixStore store accepted tail values suffix) := by
  have positive (node : Executable.Node) : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
  have headerWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (nodesPrefixHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [nodesPrefixHeaderRoles,work,extraWork]
  obtain ⟨headerTime,headerBound,headerRun⟩:=readListHeader_canonical 18 nodesPrefixHeaderRoles store accepted tail
    status headerWork Encoding.node positive values suffix source
  let ready:=Function.update (Function.update store 17 (Encoding.sequence Encoding.node values++suffix))
    27 (List.replicate values.length true)
  have readyWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : ready r=[]:=by
    have n17 : r≠17:=by intro eq;subst r;norm_num at small
    have n27 : r≠27:=by intro eq;subst r;norm_num at small
    simp [ready,n17,n27,work r small ne]
  have readyExtra (r : Fin 35) (member : r∈({18,19,20,21,22,23,24,25,26,28,29,30,31,32,33,34}:Finset (Fin 35))) : ready r=[]:=by
    have n17 : r≠17:=by intro eq;subst r;exact (by decide : (17:Fin 35)∉({18,19,20,21,22,23,24,25,26,28,29,30,31,32,33,34}:Finset (Fin 35))) member
    have n27 : r≠27:=by intro eq;subst r;exact (by decide : (27:Fin 35)∉({18,19,20,21,22,23,24,25,26,28,29,30,31,32,33,34}:Finset (Fin 35))) member
    have original : r∈({18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34}:Finset (Fin 35)):=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at member ⊢
      tauto
    simp [ready,n17,n27,extraWork r original]
  obtain ⟨checkTime,checkBound,checkRun⟩:=allNodesFromCount_executes ready accepted tail
    (by simp [ready,status]) readyWork readyExtra values suffix (by simp [ready]) (by simp [ready])
  have final : Function.update (Function.update ready 27 []) 1
      ((accepted && nodeRangeCheck values 0 values.length)::tail)=nodesPrefixStore store accepted tail values suffix:=by
    funext r
    by_cases r1 : r=1
    · subst r;simp [nodesPrefixStore]
    · by_cases r27 : r=27
      · subst r;simp [nodesPrefixStore,extraWork]
      · simp [ready,nodesPrefixStore,r1,r27]
  rw [final] at checkRun
  have readyLength : (ready 17).length≤(store 17).length:=by
    rw [source]
    change (Encoding.sequence Encoding.node values++suffix).length≤
      ((Encoding.natural.encode values.length++Encoding.sequence Encoding.node values)++suffix).length
    simp only [List.length_append]
    omega
  have checkLimit : checkTime≤221000000*((store 17).length+1)^6:=by apply checkBound.trans;gcongr
  change headerTime≤1820*((store 17).length+1)^3 at headerBound
  have cube : ((store 17).length+1)^3≤((store 17).length+1)^6:=Nat.pow_le_pow_right (by omega) (by decide)
  have one : 1≤((store 17).length+1)^6:=Nat.one_le_pow _ _ (by omega)
  exact ⟨headerTime+1+checkTime,by omega,headerRun.sequence checkRun⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def distinctPrefixRoutine : Routine 33:=sequence (readListHeader 18 nodesPrefixHeaderRoles) distinctAllFromCount
def distinctPrefixStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (suffix : List Bool) : Store 33:=
  Function.update (Function.update store 17 (Encoding.sequence Encoding.node values++suffix)) 1
    ((accepted && distinctAllRange values 0 values.length)::tail)
theorem distinctPrefix_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,27,28,29}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (suffix : List Bool)
    (source : store 17=(Encoding.list Encoding.node).encode values++suffix) :
    ∃ time ≤ 220000*((store 17).length+1)^6,
      Executes distinctPrefixRoutine store time (distinctPrefixStore store accepted tail values suffix) := by
  have positive (node : Executable.Node) : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
  have headerWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (nodesPrefixHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [nodesPrefixHeaderRoles,work,extraWork]
  obtain ⟨headerTime,headerBound,headerRun⟩:=readListHeader_canonical 18 nodesPrefixHeaderRoles store accepted tail
    status headerWork Encoding.node positive values suffix source
  let ready:=Function.update (Function.update store 17 (Encoding.sequence Encoding.node values++suffix))
    27 (List.replicate values.length true)
  have readyWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : ready r=[]:=by
    have n17 : r≠17:=by intro eq;subst r;norm_num at small
    have n27 : r≠27:=by intro eq;subst r;norm_num at small
    simp [ready,n17,n27,work r small ne]
  obtain ⟨checkTime,checkBound,checkRun⟩:=distinctAllFromCount_executes ready accepted tail
    (by simp [ready,status]) readyWork (by simp [ready,extraWork]) (by simp [ready,extraWork])
    (by simp [ready,extraWork]) (by simp [ready,extraWork]) (by simp [ready,extraWork])
    values suffix (by simp [ready]) (by simp [ready])
  have final : Function.update (Function.update ready 27 []) 1
      ((accepted && distinctAllRange values 0 values.length)::tail)=distinctPrefixStore store accepted tail values suffix:=by
    funext r
    by_cases r1 : r=1
    · subst r;simp [distinctPrefixStore]
    · by_cases r27 : r=27
      · subst r;simp [distinctPrefixStore,extraWork]
      · simp [ready,distinctPrefixStore,r1,r27]
  rw [final] at checkRun
  have readyLength : (ready 17).length≤(store 17).length:=by
    rw [source]
    change (Encoding.sequence Encoding.node values++suffix).length≤
      ((Encoding.natural.encode values.length++Encoding.sequence Encoding.node values)++suffix).length
    simp only [List.length_append]
    omega
  have checkLimit : checkTime≤210000*((store 17).length+1)^6:=by apply checkBound.trans;gcongr
  change headerTime≤1820*((store 17).length+1)^3 at headerBound
  have cube : ((store 17).length+1)^3≤((store 17).length+1)^6:=Nat.pow_le_pow_right (by omega) (by decide)
  have one : 1≤((store 17).length+1)^6:=Nat.one_le_pow _ _ (by omega)
  exact ⟨headerTime+1+checkTime,by omega,headerRun.sequence checkRun⟩
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def StateCovered (done : Finset Nat) (state : CanonicalState) : Prop :=
  ∀ j, j < state.1.size → ∃ i ∈ done, state.2[i]?.getD 0 = j
structure SafeState (source : Vista) (done : Finset Nat) (state : CanonicalState) : Prop
    extends StateMaps source done state where
  validNodes : NodesValid ⟨state.1, 0⟩
  distinct : state.1.toList.Nodup
  covered : StateCovered done state
theorem StateMaps.nodeReady {source : Vista} {done : Finset Nat} {state : CanonicalState}
    (invariant : StateMaps source done state) (i : Nat) (inside : i < source.nodes.size)
    (valid : nodeValid source i = true) (references : ReferencesIn (source.node i) done) :
    NodeReady ⟨state.1, 0⟩ (referenceMap state.2 (source.node i)) := by
  have fields (j : Nat) (hj : j ∈ done) :
      ((Vista.mk state.1 0).node (state.2[j]?.getD 0)).level = (source.node j).level ∧
      ((Vista.mk state.1 0).node (state.2[j]?.getD 0)).leader = (source.node j).leader := by
    rw [invariant.relabels j hj]
    exact ⟨rfl, rfl⟩
  rcases nodeReady_of_check source i inside valid with ⟨zero, parent, degree, incoming⟩ |
      ⟨positive, p, hp, _, level, leader, _, incoming⟩
  · left
    simp only [referenceMap, zero, parent, degree, incoming, Option.map_none, List.foldl_nil, and_self]
  · right
    have pdone := references.1 p hp
    refine ⟨positive, state.2[p]?.getD 0, by simp only [referenceMap, hp, Option.map_some],
      invariant.bounded p pdone, ?_, ?_, referenceMap_countsSorted _ _, ?_⟩
    · exact (congrArg (· + 1) (fields p pdone).1).trans level
    · exact (fields p pdone).2.trans leader
    · apply referenceMap_keys (fun j => j < state.1.size ∧
        ((Vista.mk state.1 0).node j).level + 1 = (source.node i).level)
      intro e he
      have edone := references.2 e he
      exact ⟨invariant.bounded e.1 edone,
        (congrArg (· + 1) (fields e.1 edone).1).trans (incoming e he).2⟩
theorem SafeState.insert {source : Vista} {done : Finset Nat} {state : CanonicalState}
    (invariant : SafeState source done state) (index : Nat)
    (inside : index < source.nodes.size) (fresh : index ∉ done)
    (valid : nodeValid source index = true)
    (references : ReferencesIn (source.node index) done) :
    SafeState source (insert index done) (canonicalInsert source state index) := by
  let next := intern state.1 (referenceMap state.2 (source.node index))
  have mapInside : index < state.2.size := by rw [invariant.mapSize]; exact inside
  refine ⟨invariant.toStateMaps.insert index inside fresh references,
    intern_nodesValid _ _ invariant.validNodes
      (invariant.toStateMaps.nodeReady index inside valid references),
    intern_nodup _ _ invariant.distinct, ?_⟩
  intro j hj
  change j < next.1.size at hj
  change ∃ i ∈ Insert.insert index done, (state.2.set! index next.2)[i]?.getD 0 = j
  by_cases old : j < state.1.size
  · obtain ⟨i, hi, equal⟩ := invariant.covered j old
    refine ⟨i, Finset.mem_insert_of_mem hi, ?_⟩
    have neq : index ≠ i := fun eq => fresh (eq ▸ hi)
    simpa only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg neq] using equal
  · have equal : next.2 = j := by
      dsimp only [next] at hj ⊢
      unfold intern at hj ⊢
      split at hj <;> rename_i found
      · exact False.elim (old hj)
      · simp only [Array.size_push] at hj
        omega
    exact ⟨index, Finset.mem_insert_self _ _, by simp [mapInside, equal]⟩
theorem SafeState.fold_independent {source : Vista} (order : List Nat)
    (distinct : order.Nodup) {done : Finset Nat} {state : CanonicalState}
    (invariant : SafeState source done state)
    (inside : ∀ i ∈ order, i < source.nodes.size)
    (fresh : ∀ i ∈ order, i ∉ done)
    (valid : ∀ i ∈ order, nodeValid source i = true)
    (references : ∀ i ∈ order, ReferencesIn (source.node i) done) :
    SafeState source (order.toFinset ∪ done) (order.foldl (canonicalInsert source) state) := by
  induction order generalizing done state with
  | nil => simpa using invariant
  | cons i rest ih =>
      obtain ⟨notMem, distinct⟩ := List.nodup_cons.mp distinct
      have next := invariant.insert i (inside i (by simp)) (fresh i (by simp))
        (valid i (by simp)) (references i (by simp))
      have result := ih distinct next
        (fun j hj => inside j (by simp [hj]))
        (by
          intro j hj h
          rcases Finset.mem_insert.mp h with h | h
          · exact notMem (h ▸ hj)
          · exact fresh j (by simp [hj]) h)
        (fun j hj => valid j (by simp [hj]))
        (fun j hj => (references j (by simp [hj])).mono (Finset.subset_insert i done))
      simpa only [List.toFinset_cons, List.foldl_cons, Finset.insert_union,
        Finset.union_insert] using result
theorem SafeState.level {source : Vista} (valid : NodesValid source)
    (level : Nat) {state : CanonicalState}
    (invariant : SafeState source (lowerNodes source level) state) :
    SafeState source (lowerNodes source (level + 1)) (canonicalLevel source state level) := by
  let order := (levelNodes source level).mergeSort (fun i j =>
    lexLE (referenceMap state.2 (source.node i)).key (referenceMap state.2 (source.node j)).key)
  have member : ∀ i ∈ order, i < source.nodes.size ∧ (source.node i).level = level := by
    intro i hi
    simpa only [order, List.mem_mergeSort, levelNodes, List.mem_filter, List.mem_range,
      beq_iff_eq] using hi
  have result := invariant.fold_independent order ((levelNodes_nodup source level).mergeSort)
    (fun i hi => (member i hi).1)
    (by intro i hi hm; have a := member i hi; have b := (mem_lowerNodes _ _ _).mp hm; omega)
    (fun i hi => valid i (member i hi).1)
    (by
      intro i hi
      have h := nodesValid_references source valid i (member i hi).1
      simpa only [(member i hi).2] using h)
  have orderSet : order.toFinset = (levelNodes source level).toFinset := by
    ext i
    simp only [List.mem_toFinset, order, List.mem_mergeSort]
  change SafeState source (lowerNodes source (level + 1))
    (order.foldl (canonicalInsert source) state)
  simpa only [lowerNodes_succ, orderSet] using result
theorem canonicalState_safe (source : Vista) (valid : NodesValid source) :
    SafeState source
      (lowerNodes source (source.nodes.foldl (fun n node => max n node.level) 0 + 1))
      (canonicalState source) := by
  have prefixInvariant (levels : Nat) : SafeState source (lowerNodes source levels)
      ((List.range levels).foldl (canonicalLevel source) (#[], Array.replicate source.nodes.size 0)) := by
    induction levels with
    | zero =>
        simp only [List.range_zero, List.foldl_nil, lowerNodes_zero]
        refine ⟨?_, ?_, by simp, ?_⟩
        · exact ⟨by simp, by simp, by simp, by simp, by simp⟩
        · intro i hi; simp at hi
        · intro j hj; simp at hj
    | succ levels ih =>
        simpa only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil] using
          ih.level valid levels
  exact prefixInvariant _
theorem canonicalize_nodesValid (source : Vista) (valid : NodesValid source) :
    NodesValid (canonicalize source) := by
  rw [canonicalize_eq_fold]
  exact (canonicalState_safe source valid).validNodes
theorem canonicalize_nodup (source : Vista) (valid : NodesValid source) :
    (canonicalize source).nodes.toList.Nodup := by
  rw [canonicalize_eq_fold]
  exact (canonicalState_safe source valid).distinct
theorem canonicalize_covered (source : Vista) (valid : NodesValid source)
    (j : Nat) (inside : j < (canonicalize source).nodes.size) :
    ∃ i, i < source.nodes.size ∧ (canonicalState source).2[i]?.getD 0 = j := by
  rw [canonicalize_eq_fold] at inside
  obtain ⟨i, hi, equal⟩ := (canonicalState_safe source valid).covered j inside
  exact ⟨i, ((mem_lowerNodes _ _ _).mp hi).1, equal⟩
theorem referenceMap_incoming_mem (mapping : Array Nat) (node : Node)
    (edge : Nat × Nat) (member : edge ∈ node.incoming) (positive : 0 < edge.2) :
    ∃ mapped ∈ (referenceMap mapping node).incoming, mapped.1 = mapping[edge.1]?.getD 0 := by
  have occurs : mapping[edge.1]?.getD 0 ∈ bundleMessages id (referenceMap mapping node).incoming := by
    rw [bundleMessages_referenceMap]
    exact (mem_bundleMessages _ _ _).mpr ⟨edge, member, positive, rfl⟩
  obtain ⟨mapped, hm, _, equal⟩ := (mem_bundleMessages _ _ _).mp occurs
  exact ⟨mapped, hm, equal⟩
theorem DagReach.relabels {source target : Vista} (mapping : Array Nat)
    (valid : NodesValid source) (relabels : Relabels source target mapping)
    (bounded : ∀ i, i < source.nodes.size → mapping[i]?.getD 0 < target.nodes.size)
    {a b : Nat} (reach : DagReach source a b) :
    DagReach target (mapping[a]?.getD 0) (mapping[b]?.getD 0) := by
  induction reach with
  | root => exact .root
  | @parent i p _ inside parent ih =>
      apply ih.parent (bounded i inside)
      rw [relabels i inside]
      simp only [referenceMap, parent, Option.map_some]
  | @incoming i edge _ inside incoming ih =>
      have nonzero : (source.node i).level ≠ 0 := by
        intro zero
        have empty := (nodeValid_zero source i (valid i inside) zero).2.2
        rw [empty] at incoming
        contradiction
      obtain ⟨_, _, _, _, _, sorted, _⟩ := nodeValid_positive source i (valid i inside) nonzero
      have positive := (sparse_of_countsSorted _ sorted).2 edge incoming
      obtain ⟨mapped, hm, equal⟩ := referenceMap_incoming_mem mapping (source.node i) edge incoming positive
      rw [← equal]
      apply ih.incoming (bounded i inside)
      rw [relabels i inside]
      exact hm
theorem canonicalize_allReachable (source : Vista) (valid : NodesValid source)
    (reachable : AllReachable source) : AllReachable (canonicalize source) := by
  have correct := canonicalState_correct_of_references source (nodesValid_references source valid)
  have relabels := canonicalize_relabels_of_references source (nodesValid_references source valid)
  intro j hj
  obtain ⟨i, hi, equal⟩ := canonicalize_covered source valid j hj
  have result := (reachable i hi).relabels (canonicalState source).2 valid relabels (by simpa only [canonicalize_eq_fold] using correct.2.1)
  simpa only [canonicalize_eq_fold, equal] using result
theorem eraseDups_eq_of_nodup {α : Type} [BEq α] [LawfulBEq α]
    (list : List α) (distinct : list.Nodup) : list.eraseDups = list := by
  induction list with
  | nil => rfl
  | cons a rest ih =>
      obtain ⟨absent, tail⟩ := List.nodup_cons.mp distinct
      have filtered : rest.filter (fun b => !b == a) = rest := by
        apply List.filter_eq_self.mpr
        intro b hb
        have neq : b ≠ a := by intro equal; exact absent (equal ▸ hb)
        simp [neq]
      rw [List.eraseDups_cons, filtered, ih tail]
theorem valid_of_properties (vista : Vista) (inside : vista.bottom < vista.nodes.size)
    (valid : NodesValid vista) (distinct : vista.nodes.toList.Nodup) (reachable : AllReachable vista) :
    vista.valid = true := by
  have nodup : vista.nodes.toList.eraseDups.length = vista.nodes.size := by
    rw [eraseDups_eq_of_nodup _ distinct]
    exact Array.length_toList
  simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  exact ⟨⟨⟨inside, List.all_eq_true.mpr (fun i hi => valid i (List.mem_range.mp hi))⟩, nodup⟩,
    closure_complete vista (nodesValid_topological vista valid) inside reachable⟩
theorem canonicalize_valid_of_properties (source : Vista)
    (inside : source.bottom < source.nodes.size) (valid : NodesValid source)
    (reachable : AllReachable source) : (canonicalize source).valid = true := by
  apply valid_of_properties _ _ (canonicalize_nodesValid source valid)
    (canonicalize_nodup source valid) (canonicalize_allReachable source valid reachable)
  rw [canonicalize_eq_fold]
  exact (canonicalState_correct_of_references source (nodesValid_references source valid)).2.1 _ inside
theorem canonicalize_valid (source : Vista) (valid : source.valid = true) :
    (canonicalize source).valid = true := by
  apply canonicalize_valid_of_properties source _ (nodesValid_of_valid source valid)
    (allReachable_of_valid source valid)
  simp only [Vista.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  exact valid.1.1.1
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def distinctEarlier (nodes : Array Node) (index : Nat) : Bool :=
  (List.range index).all (fun earlier =>
    nodes[earlier]?.getD default != nodes[index]?.getD default)
def distinctNodesCheck (nodes : Array Node) : Bool :=
  (List.range nodes.size).all (distinctEarlier nodes)
theorem distinctEarlier_iff (nodes : Array Node) (index : Nat) (inside : index < nodes.size) :
    distinctEarlier nodes index=true ↔
      ∀ earlier (before : earlier < index), nodes[earlier]'(before.trans inside) ≠ nodes[index] := by
  simp only [distinctEarlier,List.all_eq_true,List.mem_range,bne_iff_ne]
  constructor <;> intro checked earlier before
  · simpa only [Array.getElem?_eq_getElem (before.trans inside),Array.getElem?_eq_getElem inside,
      Option.getD_some] using checked earlier before
  · simpa only [Array.getElem?_eq_getElem (before.trans inside),Array.getElem?_eq_getElem inside,
      Option.getD_some] using checked earlier before
theorem distinctNodesCheck_iff_nodup (nodes : Array Node) :
    distinctNodesCheck nodes=true ↔ nodes.toList.Nodup := by
  rw [distinctNodesCheck,List.all_eq_true,List.nodup_iff_getElem?_ne_getElem?]
  constructor
  · intro checked earlier index before inside
    have indexInside : index < nodes.size := by simpa only [Array.length_toList] using inside
    have unequal := (distinctEarlier_iff nodes index indexInside).mp
      (checked index (List.mem_range.mpr indexInside)) earlier before
    simpa only [List.getElem?_eq_getElem (before.trans inside),List.getElem?_eq_getElem inside,
      Array.getElem_toList,ne_eq,Option.some.injEq] using unequal
  · intro distinct index member
    have inside := List.mem_range.mp member
    apply (distinctEarlier_iff nodes index inside).mpr
    intro earlier before
    have unequal := distinct earlier index before (by simpa only [Array.length_toList] using inside)
    have earlierInside : earlier < nodes.toList.length := by
      simpa only [Array.length_toList] using before.trans inside
    have indexInside : index < nodes.toList.length := by
      simpa only [Array.length_toList] using inside
    simpa only [List.getElem?_eq_getElem earlierInside,List.getElem?_eq_getElem indexInside,
      Array.getElem_toList,ne_eq,Option.some.injEq] using unequal
theorem distinctNodesCheck_iff_eraseDups (nodes : Array Node) :
    distinctNodesCheck nodes=true ↔ nodes.toList.eraseDups.length=nodes.size := by
  rw [distinctNodesCheck_iff_nodup]
  constructor
  · intro distinct
    rw [eraseDups_eq_of_nodup nodes.toList distinct,Array.length_toList]
  · intro sameLength
    have properties := eraseDups_sublist_nodup nodes.toList
    have equal : nodes.toList.eraseDups=nodes.toList :=
      properties.1.eq_of_length (by simpa only [Array.length_toList] using sameLength)
    rw [←equal]
    exact properties.2
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagValidation
theorem distinctRange_iff (values : List Executable.Node) (current : Executable.Node) (start count : Nat) :
    distinctRange values current start count=true ↔
      ∀ i,start≤ i → i<start+count → current≠values[i]?.getD default := by
  induction count generalizing start with
  | zero=>
    simp only [distinctRange,Nat.add_zero,true_iff]
    intro i lower upper
    omega
  | succ count ih=>
    rw [distinctRange,Bool.and_eq_true,ih,decide_eq_true_eq]
    constructor
    · rintro ⟨first,rest⟩ i lower upper
      by_cases equal : i=start
      · simpa only [equal] using first
      · exact rest i (by omega) (by omega)
    · intro all
      exact ⟨all start le_rfl (by omega),fun i lower upper=>all i (by omega) (by omega)⟩
theorem distinctRange_prefix (values : List Executable.Node) (current : Executable.Node) (count : Nat) :
    distinctRange values current 0 count=(List.range count).all (fun i=>values[i]?.getD default != current):=by
  apply Bool.eq_iff_iff.mpr
  simp only [distinctRange_iff,List.all_eq_true,List.mem_range,Nat.zero_add,Nat.zero_le,forall_true_left,bne_iff_ne]
  apply forall_congr'
  intro i
  exact imp_congr_right (fun _=>ne_comm)
theorem distinctAllRange_iff (values : List Executable.Node) (start count : Nat) :
    distinctAllRange values start count=true ↔
      ∀ i,start≤ i → i<start+count → distinctRange values (values[i]?.getD default) 0 i=true := by
  induction count generalizing start with
  | zero=>
    simp only [distinctAllRange,Nat.add_zero,true_iff]
    intro i lower upper
    omega
  | succ count ih=>
    rw [distinctAllRange,Bool.and_eq_true,ih]
    constructor
    · rintro ⟨first,rest⟩ i lower upper
      by_cases equal : i=start
      · simpa only [equal] using first
      · exact rest i (by omega) (by omega)
    · intro all
      exact ⟨all start le_rfl (by omega),fun i lower upper=>all i (by omega) (by omega)⟩
theorem distinctAllRange_array (nodes : Array Executable.Node) :
    distinctAllRange nodes.toList 0 nodes.size=Executable.distinctNodesCheck nodes:=by
  apply Bool.eq_iff_iff.mpr
  simp only [distinctAllRange_iff,Executable.distinctNodesCheck,List.all_eq_true,List.mem_range,
    Nat.zero_add,Nat.zero_le,forall_true_left]
  apply forall_congr'
  intro i
  apply imp_congr_right
  intro _
  rw [distinctRange_prefix]
  simp [Executable.distinctEarlier]
theorem distinctAllRange_eraseDups (nodes : Array Executable.Node) :
    distinctAllRange nodes.toList 0 nodes.size=true ↔ nodes.toList.eraseDups.length=nodes.size := by
  rw [distinctAllRange_array,Executable.distinctNodesCheck_iff_eraseDups]
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagValidation
def semanticCheck (vista : Executable.Vista) : Bool:=
  nodeRangeCheck vista.nodes.toList 0 vista.nodes.size &&
    distinctAllRange vista.nodes.toList 0 vista.nodes.size && coverCheck vista.nodes.toList vista.bottom
theorem semanticCheck_eq_valid (vista : Executable.Vista) : semanticCheck vista=vista.valid:=by
  apply Bool.eq_iff_iff.mpr
  simp only [semanticCheck,Bool.and_eq_true,nodeRangeCheck_vista,distinctAllRange_eraseDups]
  constructor
  · rintro ⟨⟨nodes,distinct⟩,cover⟩
    have nodeValid : Executable.NodesValid vista:=by
      simpa only [Executable.NodesValid,List.all_eq_true,List.mem_range] using nodes
    have last : vista.bottom+1=vista.nodes.size:=by
      have both : vista.bottom+1=vista.nodes.toList.length ∧ coverRange vista.nodes.toList 0 (vista.nodes.toList.length-1)=true:=by
        simpa only [coverCheck,Bool.and_eq_true,beq_iff_eq] using cover
      simpa only [Array.length_toList] using both.1
    have inside : vista.bottom<vista.nodes.size:=by omega
    have closed : (Executable.closure vista).all id=true:=by
      rw [←coverCheck_eq_closure vista nodeValid inside]
      exact cover
    simp only [Executable.Vista.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
    exact ⟨⟨⟨inside,nodes⟩,distinct⟩,closed⟩
  · intro valid
    have parts : vista.bottom<vista.nodes.size ∧
        (List.range vista.nodes.size).all (Executable.nodeValid vista)=true ∧
        vista.nodes.toList.eraseDups.length=vista.nodes.size ∧ (Executable.closure vista).all id=true:=by
      simpa only [Executable.Vista.valid,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,and_assoc] using valid
    have nodeValid : Executable.NodesValid vista:=by
      simpa only [Executable.NodesValid,List.all_eq_true,List.mem_range] using parts.2.1
    exact ⟨⟨parts.2.1,parts.2.2.1⟩,by rw [coverCheck_eq_closure vista nodeValid parts.1];exact parts.2.2.2⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def scanStore (input flags : List Bool) : Store 33:=fun r=>if r=17 then input else if r=1 then flags else []
def validatorStore (input flags : List Bool) : Store 35:=fun r=>if r=35 then input else if r=1 then flags else []
def validationRoles : Fin 35 ↪ Fin 37 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 37=>r.val) same
def validationPass (routine : Routine 33) : Routine 35:=
  sequence (ofProgram (ListPrograms.copyProgram 34 35 17 36))
    (sequence (mapRegisters validationRoles routine) (clear 17))
theorem validationPass_executes (routine : Routine 33) (input rest before after : List Bool)
    (time : Nat) (ran : Executes routine (scanStore input before) time (scanStore rest after)) :
    Executes (validationPass routine) (validatorStore input before)
      (5*input.length+2+1+(time+1+(rest.length+1))) (validatorStore input after):=by
  have copying:=copy_executes 34 35 17 36 (by decide) (by decide) (by decide) (validatorStore input before)
    (by simp [validatorStore])
  simp only [validatorStore,ite_true,
    show (17:Fin 37)≠35 by decide,show (17:Fin 37)≠1 by decide,if_false,List.append_nil] at copying
  let copied:=Function.update (validatorStore input before) 17 input
  let result:=Function.update (validatorStore input after) 17 rest
  have relocated : Executes (mapRegisters validationRoles routine) copied time result:=by
    apply relocate_executes_frame routine validationRoles copied result (scanStore input before)
      (scanStore rest after) time _ _ _ ran
    · funext r;fin_cases r <;> simp [copied,validatorStore,scanStore,validationRoles]
    · intro r;fin_cases r <;> simp [result,validatorStore,scanStore,validationRoles]
    · intro r outside
      have n1 : r≠1:=by intro same;subst r;exact outside 1 rfl
      have n17 : r≠17:=by intro same;subst r;exact outside 17 rfl
      simp [result,copied,validatorStore,n1,n17]
  have clearing:=clear_executes (17:Fin 37) result
  have suffix : result 17=rest:=by simp [result]
  rw [suffix] at clearing
  have final : Function.update result 17 []=validatorStore input after:=by
    funext r
    by_cases same : r=17
    · subst r;simp [validatorStore]
    · simp [result,same]
  rw [final] at clearing
  exact copying.sequence (relocated.sequence clearing)
@[simp] theorem vista_code_list (vista : Executable.Vista) :
    Encoding.vista.encode vista=(Encoding.list Encoding.node).encode vista.nodes.toList++Encoding.natural.encode vista.bottom:=rfl
def tableSuffix (vista : Executable.Vista) : List Bool:=
  Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
theorem tableSuffix_length (vista : Executable.Vista) : (tableSuffix vista).length≤(Encoding.vista.encode vista).length:=by
  rw [vista_code_list]
  change (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length≤
    ((Encoding.natural.encode vista.nodes.toList.length++Encoding.sequence Encoding.node vista.nodes.toList)++Encoding.natural.encode vista.bottom).length
  simp only [List.length_append]
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem scanStore_work (input flags : List Bool) (r : Fin 35) (small : r.val<17) (ne : r≠1) :
    scanStore input flags r=[]:=by
  have n17 : r≠17:=by intro equal;subst r;norm_num at small
  simp [scanStore,n17,ne]
theorem nodesPass_executes (vista : Executable.Vista) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 223000000*((Encoding.vista.encode vista).length+1)^6,
      Executes (validationPass nodesPrefixRoutine) (validatorStore (Encoding.vista.encode vista) (accepted::tail)) time
        (validatorStore (Encoding.vista.encode vista)
          ((accepted && nodeRangeCheck vista.nodes.toList 0 vista.nodes.size)::tail)):=by
  let start:=scanStore (Encoding.vista.encode vista) (accepted::tail)
  have work:=scanStore_work (Encoding.vista.encode vista) (accepted::tail)
  have extra (r : Fin 35) (member : r∈({18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34}:Finset (Fin 35))) : start r=[]:=by
    fin_cases r <;> simp_all [start,scanStore]
  obtain ⟨time,bound,ran⟩:=nodesPrefix_executes start accepted tail (by simp [start,scanStore]) work extra
    vista.nodes.toList (Encoding.natural.encode vista.bottom) (by simp [start,scanStore])
  have final : nodesPrefixStore start accepted tail vista.nodes.toList (Encoding.natural.encode vista.bottom)=
      scanStore (tableSuffix vista) ((accepted && nodeRangeCheck vista.nodes.toList 0 vista.nodes.size)::tail):=by
    funext r
    by_cases r1 : r=1 <;> by_cases r17 : r=17 <;>
      simp [nodesPrefixStore,scanStore,start,tableSuffix,r1,r17]
  rw [final] at ran
  have passed:=validationPass_executes nodesPrefixRoutine _ _ _ _ time ran
  have suffix:=tableSuffix_length vista
  change time≤222000000*((Encoding.vista.encode vista).length+1)^6 at bound
  have linear:=Nat.le_self_pow (by decide : 6≠0) ((Encoding.vista.encode vista).length+1)
  exact ⟨_,by omega,passed⟩
theorem distinctPass_executes (vista : Executable.Vista) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 221000*((Encoding.vista.encode vista).length+1)^6,
      Executes (validationPass distinctPrefixRoutine) (validatorStore (Encoding.vista.encode vista) (accepted::tail)) time
        (validatorStore (Encoding.vista.encode vista)
          ((accepted && distinctAllRange vista.nodes.toList 0 vista.nodes.size)::tail)):=by
  let start:=scanStore (Encoding.vista.encode vista) (accepted::tail)
  have work:=scanStore_work (Encoding.vista.encode vista) (accepted::tail)
  have extra (r : Fin 35) (member : r∈({18,19,20,27,28,29}:Finset (Fin 35))) : start r=[]:=by
    fin_cases r <;> simp_all [start,scanStore]
  obtain ⟨time,bound,ran⟩:=distinctPrefix_executes start accepted tail (by simp [start,scanStore]) work extra
    vista.nodes.toList (Encoding.natural.encode vista.bottom) (by simp [start,scanStore])
  have final : distinctPrefixStore start accepted tail vista.nodes.toList (Encoding.natural.encode vista.bottom)=
      scanStore (tableSuffix vista) ((accepted && distinctAllRange vista.nodes.toList 0 vista.nodes.size)::tail):=by
    funext r
    by_cases r1 : r=1 <;> by_cases r17 : r=17 <;>
      simp [distinctPrefixStore,scanStore,start,tableSuffix,r1,r17]
  rw [final] at ran
  have passed:=validationPass_executes distinctPrefixRoutine _ _ _ _ time ran
  have suffix:=tableSuffix_length vista
  change time≤220000*((Encoding.vista.encode vista).length+1)^6 at bound
  have linear:=Nat.le_self_pow (by decide : 6≠0) ((Encoding.vista.encode vista).length+1)
  exact ⟨_,by omega,passed⟩
theorem coverPass_executes (vista : Executable.Vista) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 104000*((Encoding.vista.encode vista).length+1)^5,
      Executes (validationPass coverPrefix) (validatorStore (Encoding.vista.encode vista) (accepted::tail)) time
        (validatorStore (Encoding.vista.encode vista) ((accepted && coverCheck vista.nodes.toList vista.bottom)::tail)):=by
  let start:=scanStore (Encoding.vista.encode vista) (accepted::tail)
  have work:=scanStore_work (Encoding.vista.encode vista) (accepted::tail)
  have extra (r : Fin 35) (member : r∈({21,22,23,24,25,26,27,28,30,31,34}:Finset (Fin 35))) : start r=[]:=by
    fin_cases r <;> simp_all [start,scanStore]
  obtain ⟨time,bound,ran⟩:=coverPrefix_executes start accepted tail (by simp [start,scanStore]) work extra
    vista.nodes.toList vista.bottom (by simp [start,scanStore])
  have final : coverPrefixStore start accepted tail vista.nodes.toList vista.bottom=
      scanStore (tableSuffix vista) ((accepted && coverCheck vista.nodes.toList vista.bottom)::tail):=by
    funext r
    by_cases r1 : r=1 <;> by_cases r17 : r=17 <;>
      simp [coverPrefixStore,scanStore,start,tableSuffix,r1,r17]
  rw [final] at ran
  have passed:=validationPass_executes coverPrefix _ _ _ _ time ran
  have suffix:=tableSuffix_length vista
  change time≤103000*((Encoding.vista.encode vista).length+1)^5 at bound
  have linear:=Nat.le_self_pow (by decide : 5≠0) ((Encoding.vista.encode vista).length+1)
  exact ⟨_,by omega,passed⟩
def semanticRoutine : Routine 35:=sequence (validationPass nodesPrefixRoutine)
  (sequence (validationPass distinctPrefixRoutine) (validationPass coverPrefix))
theorem semanticRoutine_executes (vista : Executable.Vista) (accepted : Bool) (tail : List Bool) :
    ∃ time ≤ 224000000*((Encoding.vista.encode vista).length+1)^6,
      Executes semanticRoutine (validatorStore (Encoding.vista.encode vista) (accepted::tail)) time
        (validatorStore (Encoding.vista.encode vista) ((accepted && vista.valid)::tail)):=by
  obtain ⟨nodeTime,nodeBound,nodeRun⟩:=nodesPass_executes vista accepted tail
  obtain ⟨distinctTime,distinctBound,distinctRun⟩:=distinctPass_executes vista
    (accepted && nodeRangeCheck vista.nodes.toList 0 vista.nodes.size) tail
  obtain ⟨coverTime,coverBound,coverRun⟩:=coverPass_executes vista
    ((accepted && nodeRangeCheck vista.nodes.toList 0 vista.nodes.size) &&
      distinctAllRange vista.nodes.toList 0 vista.nodes.size) tail
  have flags : (((accepted && nodeRangeCheck vista.nodes.toList 0 vista.nodes.size) &&
      distinctAllRange vista.nodes.toList 0 vista.nodes.size) && coverCheck vista.nodes.toList vista.bottom)=
      (accepted && vista.valid):=by
    rw [←semanticCheck_eq_valid]
    simp only [semanticCheck,Bool.and_assoc]
  rw [flags] at coverRun
  have fifth : ((Encoding.vista.encode vista).length+1)^5≤((Encoding.vista.encode vista).length+1)^6:=
    Nat.pow_le_pow_right (by omega) (by decide)
  have one : 1≤((Encoding.vista.encode vista).length+1)^6:=Nat.one_le_pow _ _ (by omega)
  exact ⟨nodeTime+1+(distinctTime+1+coverTime),by omega,nodeRun.sequence (distinctRun.sequence coverRun)⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.EncodingPrograms.VerifiedParser
set_option backward.isDefEq.respectTransparency false
variable {α : Type} {codec : Encoding.Codec α}
def recognition {extra : Nat} (parser : VerifiedParser (extra+2) 0 1 2 α codec) : Routine (extra+2) :=
  Routine.sequence (Routine.pushBit 1 true)
    (Routine.sequence parser.routine
      (Routine.sequence (Routine.ofProgram (Compare.equalityProgram (extra+2) 0 3 1))
        (Routine.ofProgram (combineFlagsProgram (extra+2) 1))))
def exactEffect {extra : Nat} (parser : VerifiedParser (extra+2) 0 1 2 α codec) (input : List Bool) : Bool :=
  (parser.effect input).accepted && decide ((parser.effect input).suffix=[])
theorem exactEffect_decodeExact {extra : Nat} (parser : VerifiedParser (extra+2) 0 1 2 α codec)
    (input : List Bool) : parser.exactEffect input=(codec.decodeExact input).isSome := by
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro accepted
    have both : (parser.effect input).accepted=true ∧ (parser.effect input).suffix=[] := by
      simpa [exactEffect] using accepted
    obtain ⟨value,split,_⟩:=parser.sound input both.1
    have encoded : codec.encode value=input := by simpa only [both.2,List.append_nil] using split
    rw [(Encoding.Codec.decodeExact_iff _ input value).mpr encoded]
    rfl
  · intro accepted
    obtain ⟨value,decoded⟩:=Option.isSome_iff_exists.mp accepted
    have encoded:=(Encoding.Codec.decodeExact_iff _ input value).mp decoded
    have parsed : parser.effect input=⟨[],codec.encode value,true⟩ := by
      rw [←encoded]
      simpa only [List.append_nil] using parser.roundtrip value []
    simp [exactEffect,parsed]
theorem recognition_computes {extra : Nat} (parser : VerifiedParser (extra+2) 0 1 2 α codec) :
    ComputesIn parser.recognition.program (fun input => [(codec.decodeExact input).isSome])
      (Complexity.polynomial (parser.coefficient+20) (max 1 parser.exponent)) := by
  intro input
  let start : Fin (extra+4) → List Bool := fun r => if r=0 then input else []
  let initialized := Function.update start 1 [true]
  have pushing := Routine.pushBit_executes (registers := extra+2) 1 true start
  have initSource : initialized 0=input := by simp [initialized,start]
  have initStatus : initialized 1=true::[] := by simp [initialized]
  have initWork (r : Fin (extra+4)) (member : r∈parser.work) : initialized r=[] := by
    obtain ⟨rs,rt,_⟩:=parser.separate r member
    simp [initialized,start,rs,rt]
  obtain ⟨parseTime,parseBound,parseRun⟩:=parser.executes initialized true [] initStatus initWork
  rw [initSource] at parseBound parseRun
  let parsed:=parseStore 0 1 2 initialized true [] (parser.effect input)
  have source : parsed 0=(parser.effect input).suffix := by simp [parsed,parseStore]
  have n30 : (3:Fin (extra+4))≠0 := by
    norm_num [Fin.ext_iff]
    rw [Nat.mod_eq_of_lt (by omega : 3<extra+4)]
    decide
  have n31 : (3:Fin (extra+4))≠1 := by
    norm_num [Fin.ext_iff]
    rw [Nat.mod_eq_of_lt (by omega : 3<extra+4)]
    decide
  have n32 : (3:Fin (extra+4))≠2 := by
    norm_num [Fin.ext_iff]
    rw [Nat.mod_eq_of_lt (by omega : 3<extra+4),Nat.mod_eq_of_lt (by omega : 2<extra+4)]
    decide
  have scratch : parsed 3=[] := by simp [parsed,parseStore,initialized,start,n30,n31,n32]
  have status : parsed 1=[(parser.effect input).accepted] := by simp [parsed,parseStore]
  have comparing:=Compare.equality_executes (extra+2) 0 3 1 (Ne.symm n30) (by norm_num [Fin.ext_iff]) n31 parsed
  rw [source,scratch,status] at comparing
  let compared:=Function.update (Function.update (Function.update parsed 0 []) 3 []) 1
    [decide ((parser.effect input).suffix=[]),(parser.effect input).accepted]
  have combining:=combineFlags_executes (extra+2) 1 compared (parser.effect input).accepted
    (decide ((parser.effect input).suffix=[])) [] (by simp [compared])
  have combined := pushing.sequence (parseRun.sequence (comparing.sequence combining))
  obtain ⟨finish,ran,halted,result⟩:=combined
  refine ⟨1+1+(parseTime+1+(Compare.equalityCost (parser.effect input).suffix []+1+3)),finish,?_,⟨ran,halted⟩,?_⟩
  · have suffixBound:=parser.suffix_le input
    have compareBound:=Compare.equalityCost_le (parser.effect input).suffix []
    simp only [List.length_nil,Nat.add_zero] at compareBound
    let E:=max 1 parser.exponent
    have powers : (input.length+1)^parser.exponent≤(input.length+1)^E := Nat.pow_le_pow_right (by omega) (le_max_right _ _)
    have linear : input.length+1≤(input.length+1)^E := Nat.le_self_pow (by dsimp [E];omega) _
    unfold Complexity.polynomial at parseBound ⊢
    nlinarith [Nat.mul_le_mul_left parser.coefficient powers]
  · rw [result]
    change [parser.exactEffect input]=_
    rw [parser.exactEffect_decodeExact]
theorem recognition_computesCleanIn {extra : Nat} (parser : VerifiedParser (extra+2) 0 1 2 α codec) :
    Complexity.ComputesCleanIn (Compiler.compile parser.recognition.program)
      (fun input => [(codec.decodeExact input).isSome])
      (Complexity.polynomial (20*(parser.coefficient+extra+27)^2) (2*(max 1 parser.exponent+1))) := by
  have result:=Compiler.computesCleanIn_polynomial (parser.coefficient+20) (max 1 parser.exponent) parser.recognition_computes
  rw [show parser.coefficient+extra+27=parser.coefficient+20+(extra+2)+5 by omega]
  exact result
end Counting.StackMachine.EncodingPrograms.VerifiedParser
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms.DagParser
def vistaRecognitionProgram : Program := vista.recognition.program
def nodeRecognitionProgram : Program := node.recognition.program
theorem vista_serialization_computes : ComputesIn vistaRecognitionProgram
    (fun input => [(Encoding.vista.decodeExact input).isSome])
    (Complexity.polynomial 3910 4) := by
  exact vista.recognition_computes
theorem vista_serialization_computesCleanIn : Complexity.ComputesCleanIn
    (Compiler.compile vistaRecognitionProgram)
    (fun input => [(Encoding.vista.decodeExact input).isSome])
    (Complexity.polynomial 308898000 10) := by
  exact vista.recognition_computesCleanIn
theorem node_serialization_computesCleanIn : Complexity.ComputesCleanIn
    (Compiler.compile nodeRecognitionProgram)
    (fun input => [(Encoding.node.decodeExact input).isSome])
    (Complexity.polynomial 85615220 8) := by
  exact node.recognition_computesCleanIn
def verifierInputRecognitionProgram : Program := verifierInput.recognition.program
theorem verifier_input_serialization_computesCleanIn : Complexity.ComputesCleanIn
    (Compiler.compile verifierInputRecognitionProgram)
    (fun input => [(Encoding.verifierInput.decodeExact input).isSome])
    (Complexity.polynomial 689842580 10) := by
  exact verifierInput.recognition_computesCleanIn
end Counting.StackMachine.EncodingPrograms.DagParser
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Realizability
def Realizable (ell N : Nat) {t : Nat} (H : FullHistory t) : Prop :=
  ∃ (A : Type) (finite : Fintype A),
    letI : Fintype A := finite
    ∃ (G : Nat → A → A → Nat) (leader : A → Bool) (observer : A),
      Fintype.card A = N ∧ Admissible ell G leader ∧ history G leader t observer = H
variable {ell N t : Nat} {H : FullHistory t} {k : Counts}
theorem Certificate.realizable (cert : Certificate ell N t H k) : Realizable ell N H := by
  by_cases singleton : N = 1
  · subst N
    obtain ⟨G, valid, hist⟩ := cert.singleton_realization
    exact ⟨Unit, inferInstance, G, (fun _ => true), (), by simp, valid, hist⟩
  · have many : 1 < N := by have := cert.leaders_positive; have := cert.order_ge_leaders; omega
    obtain ⟨G, valid, a, hist⟩ := cert.realization_of_many many
    exact ⟨CountAllocation.Population N ell, inferInstance, G,
      CountAllocation.populationLeader N ell, a,
      CountAllocation.population_card N ell cert.order_ge_leaders, valid, hist⟩
theorem Realizable.exists_certificate (realizable : Realizable ell N H) :
    ∃ k, Certificate ell N t H k := by
  obtain ⟨A, finite, G, leader, observer, order, valid, hist⟩ := realizable
  letI : Fintype A := finite
  obtain ⟨k, cert⟩ := exists_certificate_of_actual G leader valid t observer
  exact ⟨k, order ▸ hist ▸ cert⟩
theorem fixed_order_iff_certificate : Realizable ell N H ↔ ∃ k, Certificate ell N t H k :=
  ⟨Realizable.exists_certificate, fun ⟨_, cert⟩ => cert.realizable⟩
end Counting.Realizability
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier
open Counting.Executable Counting.TimingProtocolLocal
noncomputable def encodeCounts (vista : Vista) (k : Realizability.Counts) : Array ℕ :=
  Array.ofFn (fun i : Fin vista.nodes.size =>
    k (vista.node i.val).level (decodeNode vista (vista.node i.val).level i.val))
@[simp] theorem encodeCounts_size (vista : Vista) (k : Realizability.Counts) :
    (encodeCounts vista k).size = vista.nodes.size := Array.size_ofFn
theorem encodeCounts_get (vista : Vista) (k : Realizability.Counts) (r i : ℕ)
    (inside : i < vista.nodes.size) (level : (vista.node i).level = r) :
    weight (encodeCounts vista k) i = k r (decodeNode vista r i) := by
  unfold weight encodeCounts
  rw [Array.getElem?_ofFn, dif_pos inside, Option.getD_some]
  subst r
  rfl
theorem encodeCounts_agree (vista : Vista) (valid : vista.valid = true) (k : Realizability.Counts) :
    Realizability.CountsAgree (levels (vista.node vista.bottom).level vista.denotes)
      k (decodedWeight vista (encodeCounts vista k)) := by
  intro r H visible
  rw [← decodedLevel_eq_levels vista valid] at visible
  obtain ⟨i, inside, level, rfl⟩ := (mem_decodedLevel _ _ _).mp visible
  rw [decodedWeight_decode vista valid (encodeCounts vista k) r i
    ((mem_levelNodes _ _ _).mpr ⟨inside, level⟩)]
  exact (encodeCounts_get vista k r i inside level).symm
theorem verify_encodeCounts (vista : Vista) (valid : vista.valid = true) (ell N : ℕ)
    (k : Realizability.Counts)
    (cert : Realizability.Certificate ell N (vista.node vista.bottom).level vista.denotes k) :
    verify vista (encodeCounts vista k) ell N = true := by
  apply (verify_iff_certificate _ _ _ _).mpr
  exact ⟨valid, encodeCounts_size vista k, cert.congr_counts (encodeCounts_agree vista valid k)⟩
theorem verify_sound (vista : Vista) (weights : Array ℕ) (ell N : ℕ)
    (accepted : verify vista weights ell N = true) : Realizability.Realizable ell N vista.denotes :=
  ((verify_iff_certificate vista weights ell N).mp accepted).2.2.realizable
theorem exists_verified_iff (vista : Vista) (ell N : ℕ) :
    (∃ weights, verify vista weights ell N = true) ↔
      vista.valid = true ∧ Realizability.Realizable ell N vista.denotes := by
  constructor
  · rintro ⟨weights, accepted⟩
    exact ⟨((verify_iff_certificate vista weights ell N).mp accepted).1,
      verify_sound vista weights ell N accepted⟩
  · rintro ⟨valid, realization⟩
    obtain ⟨k, cert⟩ := realization.exists_certificate
    exact ⟨encodeCounts vista k, verify_encodeCounts vista valid ell N k cert⟩
end Counting.RealizabilityVerifier
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.RealizabilityVerifier
open Counting.Executable Counting.TimingProtocolLocal
open scoped BigOperators
def payloadBits (weights : Array ℕ) : ℕ :=
  ∑ i : Fin weights.size, Nat.size (weight weights i.val)
theorem valid_level_le_index (vista : Vista) (valid : vista.valid = true) (i : ℕ)
    (inside : i < vista.nodes.size) : (vista.node i).level ≤ i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
      by_cases zero : (vista.node i).level = 0
      · omega
      · obtain ⟨p, _, before, level, _, _, _⟩ :=
          nodeValid_positive vista i (nodeValid_of_valid vista valid i inside) zero
        have prior := ih p before (before.trans inside)
        omega
theorem valid_depth_lt_size (vista : Vista) (valid : vista.valid = true) :
    (vista.node vista.bottom).level < vista.nodes.size :=
  (valid_level_le_index vista valid vista.bottom (bottom_inside vista valid)).trans_lt
    (bottom_inside vista valid)
theorem accepted_weight_le_order (vista : Vista) (weights : Array ℕ) (ell N : ℕ)
    (accepted : verify vista weights ell N = true) (i : ℕ) (inside : i < vista.nodes.size) :
    weight weights i ≤ N := by
  obtain ⟨valid, _, cert⟩ := (verify_iff_certificate vista weights ell N).mp accepted
  have bound := cert.count_le_order (vista.node i).level
    ⟨decodeNode vista (vista.node i).level i, stored_history_visible vista valid i inside⟩
  rw [decodedWeight_decode vista valid weights _ i
    ((mem_levelNodes _ _ _).mpr ⟨inside, rfl⟩)] at bound
  exact bound
theorem accepted_payload_bound (vista : Vista) (weights : Array ℕ) (ell N : ℕ)
    (accepted : verify vista weights ell N = true) :
    payloadBits weights ≤ vista.nodes.size * Nat.size N := by
  have length := ((verify_iff_certificate vista weights ell N).mp accepted).2.1
  calc
    _ ≤ ∑ _i : Fin weights.size, Nat.size N := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.size_le_size (accepted_weight_le_order vista weights ell N accepted i.val (by
        simpa only [length] using i.isLt))
    _ = _ := by simp [length]
theorem exists_bounded_verified (vista : Vista) (valid : vista.valid = true) (ell N : ℕ)
    (realization : Realizability.Realizable ell N vista.denotes) :
    ∃ weights, verify vista weights ell N = true ∧
      payloadBits weights ≤ vista.nodes.size * Nat.size N := by
  obtain ⟨weights, accepted⟩ := (exists_verified_iff vista ell N).mpr ⟨valid, realization⟩
  exact ⟨weights, accepted, accepted_payload_bound vista weights ell N accepted⟩
theorem roundVertex_card_bound (N : ℕ) (vista : Vista) (weights : Array ℕ) (r : ℕ) :
    Fintype.card (RoundVertex N vista weights r) ≤ 2 * vista.nodes.size + 1 := by
  have oldBound : Fintype.card (LevelIndex vista r) ≤ vista.nodes.size := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le
      (fun i : Fin vista.nodes.size => (vista.node i.val).level = r)
  have newBound : Fintype.card (LevelIndex vista (r + 1)) ≤ vista.nodes.size := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le
      (fun i : Fin vista.nodes.size => (vista.node i.val).level = r + 1)
  have outsideBound : outsideSize N vista weights r ≤ 1 := by
    unfold outsideSize
    split_ifs <;> omega
  change Fintype.card (LevelIndex vista (r + 1) ⊕
    (LevelIndex vista r ⊕ Fin (outsideSize N vista weights r))) ≤ _
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega
end Counting.RealizabilityVerifier
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
def fixedOrderInput : Codec (Executable.Vista × Nat × Nat) :=
  product vista (product natural natural)
theorem node_positive_length (n : Executable.Node) : 1 ≤ (node.encode n).length := by
  rw [node_length]
  unfold nodeBits
  omega
theorem node_sequence_length (nodes : List Executable.Node) :
    nodes.length ≤ (nodes.map nodeBits).sum := by
  induction nodes with
  | nil => rfl
  | cons head tail ih =>
      have positive := node_positive_length head
      rw [node_length] at positive
      simp only [List.length_cons, List.map_cons, List.sum_cons]
      omega
theorem vista_nodes_le_length (v : Executable.Vista) : v.nodes.size ≤ (vista.encode v).length := by
  have bound := node_sequence_length v.nodes.toList
  rw [Array.length_toList] at bound
  rw [vista_length]
  omega
theorem fixedOrderInput_length (v : Executable.Vista) (ell order : Nat) :
    (fixedOrderInput.encode (v, ell, order)).length = (vista.encode v).length +
      (2 * ell.size + 1) + (2 * order.size + 1) := by
  simp only [fixedOrderInput, product, List.length_append, natural_length]
  omega
theorem fixedOrderInput_nodes_le (v : Executable.Vista) (ell order : Nat) :
    v.nodes.size ≤ (fixedOrderInput.encode (v, ell, order)).length := by
  have := vista_nodes_le_length v
  rw [fixedOrderInput_length]
  omega
theorem fixedOrderInput_orderBits_le (v : Executable.Vista) (ell order : Nat) :
    order.size ≤ (fixedOrderInput.encode (v, ell, order)).length := by
  rw [fixedOrderInput_length]
  omega
theorem accepted_counts_le (v : Executable.Vista) (weights : Array Nat) (ell order : Nat)
    (accepted : RealizabilityVerifier.verify v weights ell order = true) :
    ∀ count ∈ weights.toList, count ≤ order := by
  intro count member
  obtain ⟨i, inside, equal⟩ := List.mem_iff_getElem.mp member
  have inArray : i < weights.size := by simpa only [Array.length_toList] using inside
  have size := ((RealizabilityVerifier.verify_iff_certificate v weights ell order).mp accepted).2.1
  have bound := RealizabilityVerifier.accepted_weight_le_order v weights ell order accepted i (by
    simpa only [size] using inArray)
  simp only [RealizabilityVerifier.weight, Array.getElem?_eq_getElem inArray, Option.getD_some] at bound
  rw [Array.getElem_toList inArray] at equal
  exact equal ▸ bound
theorem accepted_counts_encoded_linear (v : Executable.Vista) (weights : Array Nat) (ell order : Nat)
    (accepted : RealizabilityVerifier.verify v weights ell order = true) :
    ((list natural).encode weights.toList).length ≤ 5 * v.nodes.size * (order.size + 1) + 1 := by
  have bound := natural_list_length_le weights.toList order (accepted_counts_le v weights ell order accepted)
  have size := ((RealizabilityVerifier.verify_iff_certificate v weights ell order).mp accepted).2.1
  have header : v.nodes.size.size ≤ v.nodes.size := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [Array.length_toList, size] at bound
  nlinarith
theorem accepted_counts_encoded_bound (v : Executable.Vista) (weights : Array Nat) (ell order : Nat)
    (accepted : RealizabilityVerifier.verify v weights ell order = true) :
    ((list natural).encode weights.toList).length ≤
      3 * ((fixedOrderInput.encode (v, ell, order)).length + 1) ^ 2 := by
  have payload := natural_list_length_le weights.toList order (accepted_counts_le v weights ell order accepted)
  have count := ((RealizabilityVerifier.verify_iff_certificate v weights ell order).mp accepted).2.1
  have nodes := fixedOrderInput_nodes_le v ell order
  have orderBits := fixedOrderInput_orderBits_le v ell order
  have header : v.nodes.size.size ≤ v.nodes.size := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [Array.length_toList, count] at payload
  nlinarith [Nat.mul_le_mul nodes (show 2 * order.size + 1 ≤
    2 * (fixedOrderInput.encode (v, ell, order)).length + 1 by omega)]
theorem exists_encoded_bounded_certificate (v : Executable.Vista) (valid : v.valid = true)
    (ell order : Nat) (realizable : Realizability.Realizable ell order v.denotes) :
    ∃ weights : Array Nat, RealizabilityVerifier.verify v weights ell order = true ∧
      ((list natural).encode weights.toList).length ≤
        3 * ((fixedOrderInput.encode (v, ell, order)).length + 1) ^ 2 := by
  obtain ⟨weights, accepted⟩ := (RealizabilityVerifier.exists_verified_iff v ell order).mpr ⟨valid, realizable⟩
  exact ⟨weights, accepted, accepted_counts_encoded_bound v weights ell order accepted⟩
end Counting.Encoding
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def tableHeaderRoles : FullListWorkspace 35 :=
  ⟨![17,1,2,3,20,4,5,6,7,8,9,10,11,12,13,14,15],by decide⟩
abbrev prepareTable : Routine 50 := sequence (ofProgram (ListPrograms.copyProgram 49 40 17 51))
  (readListHeader 35 tableHeaderRoles)
def tableFile (store : Store 50) (vista : Executable.Vista) : Store 50 :=
  Function.update (Function.update store 17
    (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom))
      20 (List.replicate vista.nodes.size true)
theorem prepareTable_executes (store : Store 50) (vista : Executable.Vista)
    (source : store 40=Encoding.vista.encode vista)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (e17 : store 17=[]) (e51 : store 51=[])
    (empty : ∀ i : Fin 17,i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17)) →
      store (tableHeaderRoles i)=[]) :
    ∃ time ≤ 2000*((Encoding.vista.encode vista).length+1)^3,
      Executes prepareTable store time (tableFile store vista) := by
  have a:=copy_executes 49 (40:Fin 52) 17 51 (by decide) (by decide) (by decide) store e51
  rw [source,e17,List.append_nil] at a
  let copied:=Function.update store 17 (Encoding.vista.encode vista)
  obtain ⟨time,bound,b⟩:=readListHeader_canonical 35 tableHeaderRoles copied accepted tail
    (by simp [copied,tableHeaderRoles,status]) (by
      intro i member
      have different : tableHeaderRoles i≠17 := by
        fin_cases i <;> simp_all [tableHeaderRoles]
      simpa [copied,different] using empty i member)
    Encoding.node (by intro node;exact Encoding.node_positive_length node)
    vista.nodes.toList (Encoding.natural.encode vista.bottom)
    (by simp only [copied,tableHeaderRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero,
      Function.update_self];rfl)
  have final : Function.update (Function.update copied (tableHeaderRoles 0)
      (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom))
      (tableHeaderRoles 4) (List.replicate vista.nodes.toList.length true)=tableFile store vista := by
    simp [copied,tableHeaderRoles,tableFile]
  rw [final] at b
  change time ≤ 1820*((Encoding.vista.encode vista).length+1)^3 at bound
  have linear : (Encoding.vista.encode vista).length+1 ≤
      ((Encoding.vista.encode vista).length+1)^3 := Nat.le_self_pow (by decide) _
  exact ⟨_,by omega,a.sequence b⟩
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def supplyHeaderRoles : Fin 20 ↪ Fin 30 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 30=>r.val) same
def supplyHeader : Routine 28:=mapRegisters supplyHeaderRoles DagValidation.selectedHeader
def supplyHeaderStore (store : Store 28) (node : Executable.Node) : Store 28:=
  fun r=>if r=19 then DagValidation.nodeSuffix node else if r=0 then node.level.bits
    else if r=2 then (DagValidation.parentCode node).bits else if r=3 then [node.leader] else store r
theorem supplyHeader_executes (store : Store 28) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 30,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (nodes : List Executable.Node) (index : Fin nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) :
    ∃ time ≤ 7000*((store 17).length+1)^4,
      Executes supplyHeader store time (supplyHeaderStore store nodes[index]):=by
  let original : Store 18:=store ∘ supplyHeaderRoles
  have originalWork (r : Fin 17) (different : r≠1) : original (DagParser.nodeRoles r)=[]:=by
    apply work (supplyHeaderRoles (DagParser.nodeRoles r)) (by exact r.isLt)
    intro same
    apply different
    apply Fin.ext
    simpa [supplyHeaderRoles,DagParser.nodeRoles] using congrArg (fun r:Fin 30=>r.val) same
  obtain ⟨time,bound,ran⟩:=DagValidation.selectedHeader_get original accepted tail status originalWork e19
    nodes index suffix input counter
  have relocated : Executes supplyHeader store time (supplyHeaderStore store nodes[index]):=by
    apply relocate_executes_frame DagValidation.selectedHeader supplyHeaderRoles store _ original
      (DagValidation.selectedHeaderStore original nodes[index]) time rfl _ _ ran
    · intro r
      fin_cases r <;> simp [supplyHeaderStore,DagValidation.selectedHeaderStore,original,supplyHeaderRoles]
    · intro r outside
      have n0 : r≠0:=by intro same;subst r;exact outside 0 rfl
      have n2 : r≠2:=by intro same;subst r;exact outside 2 rfl
      have n3 : r≠3:=by intro same;subst r;exact outside 3 rfl
      have n19 : r≠19:=by intro same;subst r;exact outside 19 rfl
      simp [supplyHeaderStore,n0,n2,n3,n19]
  change time≤(2*(store 18).length+3)*2029*((store 17).length+1)^3+
    6*(store 17).length+7*(store 18).length+6*(Encoding.node.encode nodes[index]).length+36 at bound
  rw [counter] at bound
  have entryCount:=DagValidation.node_sequence_count_le nodes
  have entryLength:=DagValidation.node_sequence_member_le nodes nodes[index] (List.getElem_mem index.isLt)
  have indexBound : index.val≤(store 17).length:=by rw [input,List.length_append];have:=index.isLt;omega
  have nodeBound : (Encoding.node.encode nodes[index]).length≤(store 17).length:=by rw [input,List.length_append];omega
  let S:=(store 17).length+1
  have factor : 2*index.val+3≤3*S:=by dsimp only [S];omega
  have leading : (2*index.val+3)*2029*((store 17).length+1)^3≤6087*S^4:=by
    calc
      _ ≤ (3*S)*2029*S^3:=by gcongr
      _ = _:=by ring
  have linear : S≤S^4:=Nat.le_self_pow (by decide) _
  refine ⟨time,?_,relocated⟩
  change time≤7000*S^4
  dsimp only [S] at leading linear ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def headerRoles : Fin 30 ↪ Fin 32 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 32=>r.val) equal)⟩
def compareRoles : Fin 6 ↪ Fin 32 := ⟨![0,30,31,4,5,6],by decide⟩
def metadata : List (Fin 32) := [0,2,3,19]
def headerStore (store : Store 30) (node : Executable.Node) : Store 30 :=
  fun r=>if r=0 then node.level.bits else if r=2 then (DagValidation.parentCode node).bits
    else if r=3 then [node.leader] else if r=19 then DagValidation.nodeSuffix node else store r
abbrev selectedLevel : Routine 30 := sequence (relocate RealizabilityCheck.supplyHeader headerRoles)
  (sequence (Compare.preservingEquality 26 compareRoles) (clearRegisters metadata))
theorem selectedLevel_executes (store : Store 30) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 32,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (nodes : List Executable.Node) (index : Fin nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) (target : Nat) (query : store 30=target.bits) :
    ∃ time ≤ 8000*((store 17).length+target.size+1)^4,
      Executes selectedLevel store time
        (Function.update store 31 (decide (nodes[index].level=target)::store 31)) := by
  let localStore : Store 28 := store ∘ headerRoles
  have localWork (r : Fin 30) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    apply work (headerRoles r) small
    intro equal
    apply different
    exact Fin.ext (congrArg (fun i:Fin 32=>i.val) equal)
  obtain ⟨headerTime,headerBound,read⟩ := RealizabilityCheck.supplyHeader_executes localStore accepted tail status
    localWork e19 nodes index suffix input counter
  let node := nodes[index]
  let parsed := headerStore store node
  have a : Executes (relocate RealizabilityCheck.supplyHeader headerRoles) store headerTime parsed := by
    apply relocate_executes_frame RealizabilityCheck.supplyHeader headerRoles _ _ _ _ headerTime rfl _ _ read
    · intro r;fin_cases r <;> simp [parsed,headerStore,RealizabilityCheck.supplyHeaderStore,localStore,headerRoles,node]
    · intro r outside
      have n0 : r≠0 := by intro eq;subst r;exact outside 0 rfl
      have n2 : r≠2 := by intro eq;subst r;exact outside 2 rfl
      have n3 : r≠3 := by intro eq;subst r;exact outside 3 rfl
      have n19 : r≠19 := by intro eq;subst r;exact outside 19 rfl
      simp [parsed,headerStore,n0,n2,n3,n19]
  have b := Compare.preservingEquality_executes 26 compareRoles parsed
    (by simp [compareRoles,parsed,headerStore,work]) (by simp [compareRoles,parsed,headerStore,work])
    (by simp [compareRoles,parsed,headerStore,work])
  have left : parsed (compareRoles 0)=node.level.bits := rfl
  have right : parsed (compareRoles 1)=target.bits := by simp [parsed,headerStore,compareRoles,query]
  have flag : parsed (compareRoles 2)=store 31 := rfl
  rw [left,right,flag] at b
  have bitsEqual : node.level.bits=target.bits ↔ node.level=target := Encoding.bits_injective.eq_iff
  simp only [bitsEqual] at b
  let compared := Function.update parsed 31 (decide (node.level=target)::store 31)
  have bRun : Executes (Compare.preservingEquality 26 compareRoles) parsed
      (Compare.preservingCost node.level.bits target.bits) compared := b
  have nodeLength := DagValidation.node_sequence_member_le nodes node (List.getElem_mem index.isLt)
  have nodeBound : (Encoding.node.encode node).length ≤ (store 17).length := by
    rw [input,List.length_append];omega
  have metadataSize := DagValidation.node_metadata_size_le node
  have tailBound := DagValidation.nodeSuffix_length_le node
  have positive : 0<(Encoding.node.encode node).length := by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have clearBound (r : Fin 32) (member : r∈metadata) : (compared r).length ≤ (Encoding.node.encode node).length := by
    simp only [metadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · change node.level.bits.length ≤ _;rw [Encoding.bits_length];omega
    · change (DagValidation.parentCode node).bits.length ≤ _;rw [Encoding.bits_length];omega
    · change 1 ≤ _;omega
    · change (DagValidation.nodeSuffix node).length ≤ _;exact tailBound
  obtain ⟨clearTime,clearLimit,c⟩ := DagValidation.clear_selected_executes metadata compared
    (Encoding.node.encode node).length clearBound
  have result : clearedStore metadata compared=Function.update store 31 (decide (node.level=target)::store 31) := by
    funext r;fin_cases r <;> simp [clearedStore,metadata,compared,parsed,headerStore,work,e19]
  rw [result] at c
  refine ⟨_,?_,a.sequence (bRun.sequence c)⟩
  have comparison := Compare.preservingCost_le node.level.bits target.bits
  simp only [Encoding.bits_length] at comparison
  let size := (store 17).length+target.size+1
  have raised : ((store 17).length+1)^4 ≤ size^4 := Nat.pow_le_pow_left (by dsimp only [size];omega) 4
  have linear : size ≤ size^4 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ size^4 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
  have sourceSize : (store 17).length ≤ size := by dsimp only [size];omega
  have targetSize : target.size ≤ size := by dsimp only [size];omega
  change headerTime ≤ 7000*((store 17).length+1)^4 at headerBound
  change clearTime ≤ 4*((Encoding.node.encode node).length+2) at clearLimit
  change _ ≤ 8000*size^4
  omega
end Counting.StackMachine.AuditPropagation
end


