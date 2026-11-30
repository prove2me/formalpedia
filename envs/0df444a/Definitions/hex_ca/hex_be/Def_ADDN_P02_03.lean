-- Prove2me | Definitions.hex_ca.hex_be.Def_ADDN_P02_03
-- name    : ADDN_P02_03
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:53:31.710156+00:00
-- url     : https://prove2.me/theorems/cabec705-78a6-52d2-8d4e-fbb8f168572d
-- title:
--   ADDN library part P02-3
-- statement:
--   Part 3 of segment `P02` of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagNodePositive`, `Counting.StackDagNodeSemantics`, `Counting.StackDagNodeCheck`, `Counting.StackDagReferenceNode`, `Counting.StackDagReferenceNodes` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ADDN_P02_02`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_cb.hex_21.Def_ADDN_P02_02

section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
def positiveParentRoles : Fin 28 ↪ Fin 35 where
  toFun r:=⟨r.val,by have:=r.isLt;omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 35=>r.val) equal
def positiveNodeRoutine : Routine 33:=
  sequence (ofProgram (ListPrograms.copyProgram 32 29 25 4))
    (sequence (mapRegisters positiveParentRoles parentReferenceClean)
      (sequence (ofProgram (FieldAccess.skipProgram 33 28)) fullIncomingPrefix))
def positiveNodeCondition (values : List Executable.Node) (current : Nat) (node : Executable.Node) : Bool:=
  parentCheck values current node && incomingCondition values current node.level node.incoming
def positiveNodeStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current : Nat) (node : Executable.Node) : Store 33:=
  Function.update (Function.update (Function.update store 22 []) 28 []) 1
    ((accepted && positiveNodeCondition values current node)::tail)
theorem positiveNode_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,25,26,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (current : Nat) (node : Executable.Node) (inside : current<values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (level : store 21=node.level.bits) (reference : store 22=(parentCode node).bits)
    (leader : store 23=[node.leader]) (currentBits : store 24=current.bits) (budget : (store 29).length=current)
    (input : store 28=nodeSuffix node) :
    ∃ time ≤ 900000*((store 17).length+(Encoding.node.encode node).length+current.size+1)^5,
      Executes positiveNodeRoutine store time (positiveNodeStore store accepted tail values current node) := by
  have copied:=copy_executes 32 29 25 4 (by decide) (by decide) (by decide) store
    (work 4 (by decide) (by decide))
  rw [extraWork 25 (by decide),List.append_nil] at copied
  let ready:=Function.update store 25 (store 29)
  let localStore : Store 26:=ready ∘ positiveParentRoles
  have localWork (r : Fin 28) (small : r.val<17) (ne : r≠1) : localStore r=[]:=by
    have n1 : positiveParentRoles r≠1:=by intro eq;apply ne;apply Fin.ext;exact congrArg (fun r:Fin 35=>r.val) eq
    have n25 : positiveParentRoles r≠25:=by intro eq;have:=congrArg (fun r:Fin 35=>r.val) eq;dsimp [positiveParentRoles] at this;omega
    simp [localStore,ready,n25,work _ small n1]
  have localExtra (r : Fin 28) (member : r∈({18,19,20,26}:Finset (Fin 28))) : localStore r=[]:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl
    all_goals simp [localStore,ready,positiveParentRoles,extraWork]
  obtain ⟨parentTime,parentBound,parentRun⟩:=parentReferenceClean_executes localStore accepted tail
    (by simp [localStore,ready,positiveParentRoles,status]) localWork localExtra values current node inside sourceSuffix
    (by simp [localStore,ready,positiveParentRoles,source])
    (by simp [localStore,ready,positiveParentRoles,level])
    (by simp [localStore,ready,positiveParentRoles,reference])
    (by simp [localStore,ready,positiveParentRoles,leader])
    (by simp [localStore,ready,positiveParentRoles,currentBits])
    (by simp [localStore,ready,positiveParentRoles,budget])
  let parentFlag:=accepted && parentCheck values current node
  let checked:=Function.update (Function.update store 22 []) 1 (parentFlag::tail)
  have relocated : Executes (mapRegisters positiveParentRoles parentReferenceClean) ready parentTime checked:=by
    apply relocate_executes_frame parentReferenceClean positiveParentRoles ready checked localStore
      (parentCleanStore localStore accepted tail values current node) parentTime rfl _ _ parentRun
    · intro r
      fin_cases r <;> simp [checked,parentCleanStore,localStore,ready,positiveParentRoles,parentFlag,extraWork]
    · intro r outside
      have n1 : r≠1:=by intro eq;subst r;exact outside 1 rfl
      have n22 : r≠22:=by intro eq;subst r;exact outside 22 rfl
      have n25 : r≠25:=by intro eq;subst r;exact outside 25 rfl
      simp [checked,ready,n1,n22,n25]
  have checkedInput : checked 28=Encoding.frame node.degree.bits++
      (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming:=by
    simpa [checked,nodeSuffix,Encoding.natural] using input
  have skipped:=FieldAccess.skip_executes 33 28 checked
  rw [checkedInput,FieldAccess.skipCost_frame,FieldAccess.skipRest_frame,Encoding.bits_length] at skipped
  let incomingWord:=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming
  let middle:=Function.update checked 28 incomingWord
  have middleWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : middle r=[]:=by
    have n22 : r≠22:=by intro eq;subst r;norm_num at small
    have n28 : r≠28:=by intro eq;subst r;norm_num at small
    simp [middle,checked,ne,n22,n28,work r small ne]
  have middleExtra (r : Fin 35) (member : r∈({18,19,20,22,25,26,30,31,32,33,34}:Finset (Fin 35))) : middle r=[]:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [middle,checked,extraWork]
  obtain ⟨incomingTime,incomingBound,incomingRun⟩:=fullIncomingPrefix_executes middle parentFlag tail
    (by simp [middle,checked]) middleWork middleExtra values current node.level inside sourceSuffix
    (by simp [middle,checked,source]) (by simp [middle,checked,level])
    (by simp [middle,checked,currentBits]) (by simp [middle,checked,budget]) node.incoming []
    (by simp [middle,incomingWord])
  have final : fullIncomingStore middle parentFlag tail values current node.level node.incoming []=
      positiveNodeStore store accepted tail values current node:=by
    funext r
    by_cases r1 : r=1
    · subst r;simp [fullIncomingStore,positiveNodeStore,parentFlag,positiveNodeCondition,Bool.and_assoc]
    · by_cases r28 : r=28
      · subst r;simp [fullIncomingStore,positiveNodeStore]
      · simp [fullIncomingStore,positiveNodeStore,middle,checked,r1,r28]
  rw [final] at incomingRun
  have parentSource : localStore 17=store 17:=by simp [localStore,ready,positiveParentRoles]
  rw [parentSource] at parentBound
  have middleSource : middle 17=store 17:=by simp [middle,checked]
  have middleInput : middle 28=incomingWord:=by simp [middle]
  rw [middleSource,middleInput] at incomingBound
  have currentBound : current≤(store 17).length:=by
    have count:=node_sequence_count_le values
    rw [source,List.length_append]
    omega
  have suffixSize:=nodeSuffix_length_le node
  have nodeFields:=node_metadata_size_le node
  have incomingSize : incomingWord.length≤(Encoding.node.encode node).length:=by
    have length : incomingWord.length≤(nodeSuffix node).length:=by
      simp [nodeSuffix,incomingWord]
    exact length.trans suffixSize
  have degreeSize : node.degree.size≤(Encoding.node.encode node).length:=by
    have length : node.degree.size≤(nodeSuffix node).length:=by
      simp [nodeSuffix,Encoding.natural_length]
      omega
    exact length.trans suffixSize
  let S:=(store 17).length+(Encoding.node.encode node).length+current.size+1
  have positiveS : 1≤S:=by dsimp [S];omega
  have parentLimit : parentTime≤10020*S^4:=by apply parentBound.trans;gcongr;dsimp [S];omega
  have incomingLimit : incomingTime≤832000*S^5:=by
    have base : (store 17).length+incomingWord.length+node.level.size+current.size+1≤2*S:=by dsimp [S];omega
    calc
      incomingTime≤26000*(2*S)^5:=incomingBound.trans (by gcongr)
      _=832000*S^5:=by ring
  have fourth : S^4≤S^5:=Nat.pow_le_pow_right positiveS (by decide)
  have linear : S≤S^5:=Nat.le_self_pow (by decide) _
  have indexS : current≤S:=by dsimp [S];omega
  have degreeS : node.degree.size≤S:=by dsimp [S];omega
  refine ⟨_,?_,copied.sequence (relocated.sequence (skipped.sequence incomingRun))⟩
  rw [budget]
  change (5*current+2)+1+(parentTime+1+(2*node.degree.size+1+1+incomingTime))≤900000*S^5
  omega
theorem positiveNodeCondition_vista (vista : Executable.Vista) (current : Nat)
    (noninitial : (vista.node current).level≠0) :
    positiveNodeCondition vista.nodes.toList current (vista.node current)=Executable.nodeValid vista current := by
  rw [positiveNodeCondition,parentCheck_vista,incomingCondition_vista]
  unfold Executable.nodeValid
  simp only [beq_iff_eq,noninitial,↓reduceIte]
  cases (vista.node current).parent <;> simp [Bool.and_assoc]
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def nodeSemanticsRoutine : Routine 33:=
  sequence (emptyFlag 21 4) (branchRoutine 4 initialNodeRoutine positiveNodeRoutine)
def nodeCondition (values : List Executable.Node) (current : Nat) (node : Executable.Node) : Bool:=
  if node.level=0 then initialNodeCondition node else positiveNodeCondition values current node
def nodeSemanticsStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current : Nat) (node : Executable.Node) : Store 33:=
  Function.update (Function.update (Function.update store 22 []) 28 []) 1
    ((accepted && nodeCondition values current node)::tail)
theorem nodeSemantics_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,25,26,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (current : Nat) (node : Executable.Node) (inside : current<values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (level : store 21=node.level.bits) (reference : store 22=(parentCode node).bits)
    (leader : store 23=[node.leader]) (currentBits : store 24=current.bits) (budget : (store 29).length=current)
    (input : store 28=nodeSuffix node) :
    ∃ time ≤ 900010*((store 17).length+(Encoding.node.encode node).length+current.size+1)^5,
      Executes nodeSemanticsRoutine store time (nodeSemanticsStore store accepted tail values current node) := by
  have emptiness:=emptyFlag_executes (21:Fin 35) 4 store
  have flagEmpty:=work 4 (by decide) (by decide)
  have test : (store 21=[]) ↔ node.level=0:=by
    rw [level]
    change node.level.bits=Nat.bits 0 ↔ node.level=0
    exact Encoding.bits_injective.eq_iff
  simp only [flagEmpty,test] at emptiness
  let tested:=Function.update store 4 [decide (node.level=0)]
  have restored : Function.update tested 4 []=store:=by
    rw [Function.update_idem,←flagEmpty,Function.update_eq_self]
  let S:=(store 17).length+(Encoding.node.encode node).length+current.size+1
  have positiveS : 1≤S:=by dsimp [S];omega
  have linear : S≤S^5:=Nat.le_self_pow (by decide) _
  have nodeLength : (Encoding.node.encode node).length+1≤S:=by dsimp [S];omega
  have flagCost : emptyFlagCost (store 21)≤3:=by unfold emptyFlagCost;split <;> decide
  by_cases initial : node.level=0
  · obtain ⟨time,bounded,ran⟩:=initialNode_executes store accepted tail status work node level reference input
    have final : initialNodeStore store accepted tail node=nodeSemanticsStore store accepted tail values current node:=by
      simp only [initialNodeStore,nodeSemanticsStore,nodeCondition,initial,↓reduceIte]
    rw [final] at ran
    have branch:=branch_executes_true 4 initialNodeRoutine positiveNodeRoutine tested
      (nodeSemanticsStore store accepted tail values current node) [] time
      (by simp [tested,initial]) (restored.symm ▸ ran)
    refine ⟨emptyFlagCost (store 21)+1+(1+time),?_,emptiness.sequence branch⟩
    change emptyFlagCost (store 21)+1+(1+time)≤900010*S^5
    omega
  · obtain ⟨time,bounded,ran⟩:=positiveNode_executes store accepted tail status work extraWork values current node inside
      sourceSuffix source level reference leader currentBits budget input
    have final : positiveNodeStore store accepted tail values current node=nodeSemanticsStore store accepted tail values current node:=by
      simp only [positiveNodeStore,nodeSemanticsStore,nodeCondition,initial,↓reduceIte]
    rw [final] at ran
    have branch:=branch_executes_false 4 initialNodeRoutine positiveNodeRoutine tested
      (nodeSemanticsStore store accepted tail values current node) [] time
      (by simp [tested,initial]) (restored.symm ▸ ran)
    refine ⟨emptyFlagCost (store 21)+1+(1+time),?_,emptiness.sequence branch⟩
    change time≤900000*S^5 at bounded
    change emptyFlagCost (store 21)+1+(1+time)≤900010*S^5
    omega
theorem nodeCondition_vista (vista : Executable.Vista) (current : Nat) :
    nodeCondition vista.nodes.toList current (vista.node current)=Executable.nodeValid vista current:=by
  unfold nodeCondition
  split
  · exact initialNodeCondition_vista vista current (by assumption)
  · exact positiveNodeCondition_vista vista current (by assumption)
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def nodeCheckHeaderRoles : HeaderWorkspace 29:=⟨![28,21,22,23,1,4],by decide⟩
def nodeCheckRoutine : Routine 33:=
  sequence (headerRoutine 29 nodeCheckHeaderRoles)
    (sequence (ofProgram (combineFlagsProgram 33 1))
      (sequence nodeSemanticsRoutine (sequence (clear 21) (clear 23))))
def nodeCheckStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current : Nat) (node : Executable.Node) : Store 33:=
  Function.update (Function.update store 28 []) 1 ((accepted && nodeCondition values current node)::tail)
theorem nodeCheck_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,21,22,23,25,26,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (current : Nat) (node : Executable.Node) (inside : current<values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (currentBits : store 24=current.bits) (budget : (store 29).length=current)
    (input : store 28=Encoding.node.encode node) :
    ∃ time ≤ 901000*((store 17).length+(store 28).length+current.size+1)^5,
      Executes nodeCheckRoutine store time (nodeCheckStore store accepted tail values current node) := by
  obtain ⟨headerTime,headerBound,headerRun⟩:=header_executes 29 nodeCheckHeaderRoles store
    (work 4 (by decide) (by decide))
  have parsed : header (store 28)=⟨node.level.bits,(parentCode node).bits,[node.leader],nodeSuffix node,true⟩:=by
    rw [input]
    simpa only [List.append_nil,nodeSuffix] using header_node node []
  let readStore:=Function.update (Function.update (Function.update (Function.update (Function.update
    store 28 (nodeSuffix node)) 21 node.level.bits) 22 (parentCode node).bits) 23 [node.leader]) 1 (true::accepted::tail)
  have readEq : headerStore 29 nodeCheckHeaderRoles store=readStore:=by
    funext r
    fin_cases r <;> simp [headerStore,nodeCheckHeaderRoles,parsed,readStore,extraWork,status]
  rw [readEq] at headerRun
  have combined:=combineFlags_executes 33 1 readStore accepted true tail (by simp [readStore])
  let ready:=Function.update readStore 1 (accepted::tail)
  have combinedRun : Executes (ofProgram (combineFlagsProgram 33 1)) readStore 3 ready:=by
    simpa only [Bool.and_true] using combined
  have readyWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : ready r=[]:=by
    have n21 : r≠21:=by intro eq;subst r;norm_num at small
    have n22 : r≠22:=by intro eq;subst r;norm_num at small
    have n23 : r≠23:=by intro eq;subst r;norm_num at small
    have n28 : r≠28:=by intro eq;subst r;norm_num at small
    simp [ready,readStore,ne,n21,n22,n23,n28,work r small ne]
  have readyExtra (r : Fin 35) (member : r∈({18,19,20,25,26,30,31,32,33,34}:Finset (Fin 35))) : ready r=[]:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [ready,readStore,extraWork]
  obtain ⟨checkTime,checkBound,checkRun⟩:=nodeSemantics_executes ready accepted tail
    (by simp [ready]) readyWork readyExtra values current node inside sourceSuffix
    (by simp [ready,readStore,source])
    (by simp [ready,readStore]) (by simp [ready,readStore]) (by simp [ready,readStore])
    (by simp [ready,readStore,currentBits]) (by simp [ready,readStore,budget]) (by simp [ready,readStore])
  let checked:=nodeSemanticsStore ready accepted tail values current node
  have levelValue : checked 21=node.level.bits:=by simp [checked,nodeSemanticsStore,ready,readStore]
  have levelClear:=clear_executes (21:Fin 35) checked
  rw [levelValue,Encoding.bits_length] at levelClear
  let middle:=Function.update checked 21 []
  have leaderValue : middle 23=[node.leader]:=by simp [middle,checked,nodeSemanticsStore,ready,readStore]
  have leaderClear:=clear_executes (23:Fin 35) middle
  rw [leaderValue] at leaderClear
  have final : Function.update middle 23 []=nodeCheckStore store accepted tail values current node:=by
    funext r
    fin_cases r <;> simp [middle,checked,nodeSemanticsStore,ready,readStore,nodeCheckStore,extraWork]
  rw [final] at leaderClear
  have sameSource : ready 17=store 17:=by simp [ready,readStore]
  rw [sameSource] at checkBound
  change headerTime≤6*(store 28).length+17 at headerBound
  have fields:=node_metadata_size_le node
  let S:=(store 17).length+(store 28).length+current.size+1
  have limit : checkTime≤900010*S^5:=by simpa only [S,input] using checkBound
  have linear : S≤S^5:=Nat.le_self_pow (by decide) _
  have inputLimit : (store 28).length≤S:=by dsimp [S];omega
  have levelLimit : node.level.size≤S:=by rw [←input] at fields;omega
  refine ⟨_,?_,headerRun.sequence (combinedRun.sequence (checkRun.sequence (levelClear.sequence leaderClear)))⟩
  change headerTime+1+(3+1+(checkTime+1+(node.level.size+1+1+([node.leader].length+1))))≤901000*S^5
  simp only [List.length_cons,List.length_nil]
  have positiveS : 1≤S:=by dsimp [S];omega
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def referenceParentRoles : Fin 6 ↪ Fin 35:=⟨![22,24,1,2,3,4],by decide⟩
def referenceNode : Routine 33:=sequence (headerRoutine 29 nodeCheckHeaderRoles)
  (sequence (ofProgram (combineFlagsProgram 33 1))
    (sequence (distinctGuard 29 referenceParentRoles)
      (sequence (clear 21) (sequence (clear 22) (sequence (clear 23)
        (sequence (ofProgram (FieldAccess.skipProgram 33 28)) referenceIncoming))))))
def noNodeReference (target : Nat) (node : Executable.Node) : Bool:=
  decide (node.parent≠some target) && noIncomingReference target node.incoming
def referenceNodeStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (target : Nat) (node : Executable.Node) (suffix : List Bool) : Store 33:=
  Function.update (Function.update store 28 suffix) 1 ((accepted && noNodeReference target node)::tail)
theorem parentCode_ne_iff (node : Executable.Node) (target : Nat) :
    parentCode node≠target+1 ↔ node.parent≠some target:=by
  cases parent:node.parent <;> simp [parentCode,parent]
theorem referenceNode_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({21,22,23,30,31}:Finset (Fin 35)) → store r=[])
    (target : Nat) (targetCode : store 26=target.bits) (targetPlus : store 24=(target+1).bits)
    (node : Executable.Node) (suffix : List Bool) (input : store 28=Encoding.node.encode node++suffix) :
    ∃ time ≤ 2200*((store 28).length+target.size+1)^3,
      Executes referenceNode store time (referenceNodeStore store accepted tail target node suffix) := by
  obtain ⟨headerTime,headerBound,headerRun⟩:=header_executes 29 nodeCheckHeaderRoles store (work 4 (by decide) (by decide))
  have parsed:=header_node node suffix
  rw [←input] at parsed
  let rest:=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming++suffix
  let readStore:=Function.update (Function.update (Function.update (Function.update (Function.update
    store 28 (Encoding.natural.encode node.degree++rest)) 21 node.level.bits) 22 (parentCode node).bits)
    23 [node.leader]) 1 (true::accepted::tail)
  have readEq : headerStore 29 nodeCheckHeaderRoles store=readStore:=by
    funext r
    fin_cases r <;> simp [headerStore,nodeCheckHeaderRoles,parsed,readStore,rest,extraWork,status,List.append_assoc]
  rw [readEq] at headerRun
  have combined:=combineFlags_executes 33 1 readStore accepted true tail (by simp [readStore])
  let ready:=Function.update readStore 1 (accepted::tail)
  have combinedRun : Executes (ofProgram (combineFlagsProgram 33 1)) readStore 3 ready:=by
    simpa only [Bool.and_true] using combined
  have compared:=distinctGuard_executes 29 referenceParentRoles ready accepted tail
    (by simp [referenceParentRoles,ready]) (by simp [referenceParentRoles,ready,readStore,work])
    (by simp [referenceParentRoles,ready,readStore,work]) (by simp [referenceParentRoles,ready,readStore,work])
  have predicate : (!decide (ready (referenceParentRoles 0)=ready (referenceParentRoles 1)))=decide (node.parent≠some target):=by
    change (!decide (ready 22=ready 24))=decide (node.parent≠some target)
    have first : ready 22=(parentCode node).bits:=by simp [ready,readStore]
    have second : ready 24=(target+1).bits:=by simp [ready,readStore,targetPlus]
    rw [first,second]
    simp only [Encoding.bits_injective.eq_iff,←decide_not,parentCode_ne_iff]
  rw [predicate] at compared
  let parentAccepted:=accepted && decide (node.parent≠some target)
  let checked:=Function.update ready 1 (parentAccepted::tail)
  have clearingLevel:=clear_executes (21:Fin 35) checked
  have levelValue : checked 21=node.level.bits:=by simp [checked,ready,readStore]
  rw [levelValue,Encoding.bits_length] at clearingLevel
  let noLevel:=Function.update checked 21 []
  have clearingParent:=clear_executes (22:Fin 35) noLevel
  have parentValue : noLevel 22=(parentCode node).bits:=by simp [noLevel,checked,ready,readStore]
  rw [parentValue,Encoding.bits_length] at clearingParent
  let noParent:=Function.update noLevel 22 []
  have clearingLeader:=clear_executes (23:Fin 35) noParent
  have leaderValue : noParent 23=[node.leader]:=by simp [noParent,noLevel,checked,ready,readStore]
  rw [leaderValue] at clearingLeader
  let clean:=Function.update noParent 23 []
  have skipping:=FieldAccess.skip_executes 33 28 clean
  have degreeWord : clean 28=Encoding.frame node.degree.bits++rest:=by simp [clean,noParent,noLevel,checked,ready,readStore,Encoding.natural]
  rw [degreeWord,FieldAccess.skipCost_frame,FieldAccess.skipRest_frame,Encoding.bits_length] at skipping
  let incomingStore:=Function.update clean 28 rest
  have incomingWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : incomingStore r=[]:=by
    have n21 : r≠21:=by intro eq;subst r;norm_num at small
    have n22 : r≠22:=by intro eq;subst r;norm_num at small
    have n23 : r≠23:=by intro eq;subst r;norm_num at small
    have n28 : r≠28:=by intro eq;subst r;norm_num at small
    simp [incomingStore,clean,noParent,noLevel,checked,ready,readStore,ne,n21,n22,n23,n28,work r small ne]
  obtain ⟨incomingTime,incomingBound,incomingRun⟩:=referenceIncoming_executes incomingStore parentAccepted tail
    (by simp [incomingStore,clean,noParent,noLevel,checked]) incomingWork
    (by simp [incomingStore,clean,noParent])
    (by simp [incomingStore,clean,noParent,noLevel,checked,ready,readStore,extraWork])
    (by simp [incomingStore,clean,noParent,noLevel,checked,ready,readStore,extraWork]) target
    (by simp [incomingStore,clean,noParent,noLevel,checked,ready,readStore,targetCode]) node.incoming suffix
    (by simp [incomingStore,rest])
  have final : referencePrefixStore incomingStore parentAccepted tail target node.incoming suffix=
      referenceNodeStore store accepted tail target node suffix:=by
    funext r
    fin_cases r <;> simp [referencePrefixStore,referenceNodeStore,noNodeReference,incomingStore,clean,noParent,
      noLevel,checked,ready,readStore,parentAccepted,extraWork,Bool.and_assoc]
  rw [final] at incomingRun
  have first : ready (referenceParentRoles 0)=(parentCode node).bits:=by simp [referenceParentRoles,ready,readStore]
  have second : ready (referenceParentRoles 1)=(target+1).bits:=by simp [referenceParentRoles,ready,readStore,targetPlus]
  have compareBound:=Compare.preservingCost_le (ready (referenceParentRoles 0)) (ready (referenceParentRoles 1))
  rw [first,second,Encoding.bits_length,Encoding.bits_length] at compareBound
  have successorSize : (target+1).size≤target.size+1:=by
    have bound:=increment_length_le target.bits
    simpa only [Machine.increment_bits,Encoding.bits_length] using bound
  have fields:=node_metadata_size_le node
  have restBound : rest.length≤(store 28).length:=by
    rw [input]
    have small:=nodeSuffix_length_le node
    have restSmall : rest.length≤(nodeSuffix node).length+suffix.length:=by
      simp only [rest,nodeSuffix,List.length_append]
      omega
    simp only [List.length_append]
    omega
  have degreeBound : node.degree.size≤(store 28).length:=by
    rw [input]
    have small:=nodeSuffix_length_le node
    have degree : node.degree.size≤(nodeSuffix node).length:=by simp only [nodeSuffix,List.length_append,Encoding.natural_length];omega
    simp only [List.length_append]
    omega
  have nodeBound : (Encoding.node.encode node).length≤(store 28).length:=by rw [input,List.length_append];omega
  have incomingSource : incomingStore 28=rest:=by simp [incomingStore]
  rw [incomingSource] at incomingBound
  have incomingLimit : incomingTime≤2000*((store 28).length+target.size+1)^3:=by apply incomingBound.trans;gcongr
  change headerTime≤6*(store 28).length+17 at headerBound
  have linear:=Nat.le_self_pow (by decide : 3≠0) ((store 28).length+target.size+1)
  refine ⟨_,?_,headerRun.sequence (combinedRun.sequence (compared.sequence (clearingLevel.sequence
    (clearingParent.sequence (clearingLeader.sequence (skipping.sequence incomingRun))))))⟩
  rw [first,second]
  simp only [List.length_cons,List.length_nil]
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def noTableReference (target : Nat) (nodes : List Executable.Node) : Bool:=nodes.all (noNodeReference target)
def referenceNodesStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (target : Nat) (nodes : List Executable.Node) (suffix : List Bool) : Store 33:=
  Function.update (Function.update (Function.update store 27 []) 28 suffix) 1
    ((accepted && noTableReference target nodes)::tail)
theorem referenceNodes_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({21,22,23,30,31}:Finset (Fin 35)) → store r=[])
    (target : Nat) (targetCode : store 26=target.bits) (targetPlus : store 24=(target+1).bits)
    (nodes : List Executable.Node) (suffix : List Bool)
    (input : store 28=Encoding.sequence Encoding.node nodes++suffix)
    (bits : List Bool) (counter : store 27=bits) (countEq : bits.length=nodes.length) :
    ∃ time ≤ nodes.length*(2200*((store 28).length+target.size+1)^3+2)+1,
      Executes (forEach 27 referenceNode) store time (referenceNodesStore store accepted tail target nodes suffix) := by
  induction nodes generalizing store accepted bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 27=[]:=counter.trans emptyBits
    have source : store 28=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (27:Fin 35) referenceNode store empty
    have same : referenceNodesStore store accepted tail target [] suffix=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r27 : r=27 <;> by_cases r28 : r=28 <;>
        simp [referenceNodesStore,noTableReference,r1,r27,r28,status,empty,source]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,same.symm⟩
  | cons node nodes ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      let consumed:=Function.update store 27 bits
      let remaining:=Encoding.sequence Encoding.node nodes++suffix
      have headInput : consumed 28=Encoding.node.encode node++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (28:Fin 35)≠27),Encoding.sequence,List.append_assoc] using input
      have consumedWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : consumed r=[]:=by
        have n27 : r≠27:=by intro eq;subst r;norm_num at small
        simp [consumed,n27,work r small ne]
      have consumedExtra (r : Fin 35) (member : r∈({21,22,23,30,31}:Finset (Fin 35))) : consumed r=[]:=by
        have n27 : r≠27:=by intro eq;subst r;exact (by decide : (27:Fin 35)∉({21,22,23,30,31}:Finset (Fin 35))) member
        simp [consumed,n27,extraWork r member]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=referenceNode_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork consumedExtra target (by simp [consumed,targetCode])
        (by simp [consumed,targetPlus]) node remaining headInput
      let middle:=referenceNodeStore consumed accepted tail target node remaining
      let nextAccepted:=accepted && noNodeReference target node
      have middleWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : middle r=[]:=by
        have n28 : r≠28:=by intro eq;subst r;norm_num at small
        simp [middle,referenceNodeStore,ne,n28,consumedWork r small ne]
      have middleExtra (r : Fin 35) (member : r∈({21,22,23,30,31}:Finset (Fin 35))) : middle r=[]:=by
        have n1 : r≠1:=by intro eq;subst r;exact (by decide : (1:Fin 35)∉({21,22,23,30,31}:Finset (Fin 35))) member
        have n28 : r≠28:=by intro eq;subst r;exact (by decide : (28:Fin 35)∉({21,22,23,30,31}:Finset (Fin 35))) member
        simp [middle,referenceNodeStore,n1,n28,consumedExtra r member]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted
        (by simp [middle,referenceNodeStore,nextAccepted]) middleWork middleExtra
        (by simp [middle,referenceNodeStore,consumed,targetCode])
        (by simp [middle,referenceNodeStore,consumed,targetPlus]) (by simp [middle,referenceNodeStore,remaining])
        bits (by simp [middle,referenceNodeStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (27:Fin 35) referenceNode store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : referenceNodesStore middle nextAccepted tail target nodes suffix=
          referenceNodesStore store accepted tail target (node::nodes) suffix:=by
        funext r
        by_cases r1 : r=1 <;> by_cases r27 : r=27 <;> by_cases r28 : r=28 <;>
          simp [referenceNodesStore,noTableReference,middle,referenceNodeStore,consumed,nextAccepted,
            r1,r27,r28,Bool.and_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have inputSame : consumed 28=store 28:=by simp [consumed]
        rw [inputSame] at bodyBound
        have remainingLength : (middle 28).length≤(store 28).length:=by
          rw [input]
          simp only [middle,referenceNodeStore,Function.update_of_ne (by decide : (28:Fin 35)≠1),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append]
          omega
        have tailLimit : tailTime≤nodes.length*(2200*((store 28).length+target.size+1)^3+2)+1:=by
          apply tailBound.trans;gcongr
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.DagValidation
end


