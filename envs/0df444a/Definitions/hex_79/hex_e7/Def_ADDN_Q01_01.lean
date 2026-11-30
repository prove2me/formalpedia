-- Prove2me | Definitions.hex_79.hex_e7.Def_ADDN_Q01_01
-- name    : ADDN_Q01_01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:33:53.303367+00:00
-- url     : https://prove2.me/theorems/79e7acbb-cbe5-5474-9844-960c1c49394d
-- title:
--   ADDN library part Q01_01
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagReferenceTarget`, `Counting.StackDagCoverSpec`, `Counting.StackDagCoverStep`, `Counting.StackDagCoverLoop`, `Counting.StackDagReadSuffix`, `Counting.StackDagBottomCheck`, `Counting.StackDagCoverCount`, `Counting.DagSemanticsValidityClosure`, `Counting.DagClosureCriterion`, `Counting.StackDagCoverCriterion`, `Counting.StackDagCoverPrefix`, `Counting.StackDagNodeAt`, `Counting.StackDagDistinctItem`, `Counting.StackDagDistinctLoop`, `Counting.StackDagDistinctPrevious`, `Counting.StackDagDistinctAt`, `Counting.StackDagDistinctAll` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01

section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def referenceTarget : Routine 33:=sequence (pushBit 1 true)
  (sequence (ofProgram (ListPrograms.copyProgram 32 17 28 2))
    (sequence (ofProgram (ListPrograms.copyProgram 32 25 27 2))
      (sequence (forEach 27 referenceNode) (sequence (clear 28)
        (sequence (negateFlag 33 1) (ofProgram (combineFlagsProgram 33 1)))))))
theorem referenceTarget_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({21,22,23,27,28,30,31}:Finset (Fin 35)) → store r=[])
    (target : Nat) (targetCode : store 26=target.bits) (targetPlus : store 24=(target+1).bits)
    (nodes : List Executable.Node) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node nodes++suffix) (count : (store 25).length=nodes.length) :
    ∃ time ≤ 2500*((store 17).length+target.size+1)^4,
      Executes referenceTarget store time
        (Function.update store 1 ((accepted && !noTableReference target nodes)::tail)) := by
  have starting:=pushBit_executes (1:Fin 35) true store
  rw [status] at starting
  let initialized:=Function.update store 1 (true::accepted::tail)
  have copying:=copy_executes 32 17 28 2 (by decide) (by decide) (by decide) initialized
    (by simp [initialized,work])
  have sourceValue : initialized 17=store 17:=by simp [initialized]
  have emptyOutput : initialized 28=[]:=by simp [initialized,extraWork]
  rw [sourceValue,emptyOutput,List.append_nil] at copying
  let copied:=Function.update initialized 28 (store 17)
  have counting:=copy_executes 32 25 27 2 (by decide) (by decide) (by decide) copied
    (by simp [copied,initialized,work])
  have countValue : copied 25=store 25:=by simp [copied,initialized]
  have emptyCounter : copied 27=[]:=by simp [copied,initialized,extraWork]
  rw [countValue,emptyCounter,List.append_nil,count] at counting
  let ready:=Function.update copied 27 (store 25)
  have readyWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : ready r=[]:=by
    have n27 : r≠27:=by intro eq;subst r;norm_num at small
    have n28 : r≠28:=by intro eq;subst r;norm_num at small
    simp [ready,copied,initialized,ne,n27,n28,work r small ne]
  have readyExtra (r : Fin 35) (member : r∈({21,22,23,30,31}:Finset (Fin 35))) : ready r=[]:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    all_goals simp [ready,copied,initialized,extraWork]
  obtain ⟨loopTime,loopBound,loopRun⟩:=referenceNodes_executes ready true (accepted::tail)
    (by simp [ready,copied,initialized]) readyWork readyExtra target
    (by simp [ready,copied,initialized,targetCode]) (by simp [ready,copied,initialized,targetPlus]) nodes suffix
    (by simp [ready,copied,source]) (store 25) (by simp [ready]) count
  let checked:=referenceNodesStore ready true (accepted::tail) target nodes suffix
  have checkedFlag : checked 1=noTableReference target nodes::accepted::tail:=by simp [checked,referenceNodesStore]
  have clearing:=clear_executes (28:Fin 35) checked
  have checkedSuffix : checked 28=suffix:=by simp [checked,referenceNodesStore]
  rw [checkedSuffix] at clearing
  let cleaned:=Function.update checked 28 []
  have negating:=negateFlag_executes 33 1 cleaned (noTableReference target nodes) (accepted::tail)
    (by simp [cleaned,checkedFlag])
  let negated:=Function.update cleaned 1 ((!noTableReference target nodes)::accepted::tail)
  have combining:=combineFlags_executes 33 1 negated accepted (!noTableReference target nodes) tail (by simp [negated])
  have final : Function.update negated 1 ((accepted && !noTableReference target nodes)::tail)=
      Function.update store 1 ((accepted && !noTableReference target nodes)::tail):=by
    funext r
    by_cases r1 : r=1 <;> by_cases r27 : r=27 <;> by_cases r28 : r=28 <;>
      simp [negated,cleaned,checked,referenceNodesStore,ready,copied,initialized,r1,r27,r28,extraWork]
  rw [final] at combining
  have nodesBound : nodes.length≤(store 17).length:=by
    have bounded:=node_sequence_count_le nodes
    rw [source,List.length_append]
    omega
  have suffixBound : suffix.length≤(store 17).length:=by rw [source,List.length_append];omega
  have inputSame : ready 28=store 17:=by simp [ready,copied]
  rw [inputSame] at loopBound
  let S:=(store 17).length+target.size+1
  have spos : 1≤S:=by dsimp only [S];omega
  have nodesS : nodes.length≤S:=by dsimp only [S];omega
  have loopLimit : loopTime≤2200*S^4+2*S+1:=by
    have bounded : loopTime≤S*(2200*S^3+2)+1:=loopBound.trans (by gcongr)
    nlinarith [show S*S^3=S^4 by ring]
  have linear : S≤S^4:=Nat.le_self_pow (by decide) _
  have one : 1≤S^4:=Nat.one_le_pow _ _ spos
  refine ⟨_,?_,starting.sequence (copying.sequence (counting.sequence (loopRun.sequence
    (clearing.sequence (negating.sequence combining)))))⟩
  change _≤2500*S^4
  dsimp only [S] at *
  omega
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagValidation
def coverRange (nodes : List Executable.Node) : Nat → Nat → Bool
  | _,0=>true
  | target,count+1=>(!noTableReference target nodes) && coverRange nodes (target+1) count
theorem coverRange_iff (nodes : List Executable.Node) (start count : Nat) :
    coverRange nodes start count=true ↔
      ∀ target,start≤target → target<start+count → noTableReference target nodes=false := by
  induction count generalizing start with
  | zero=>
    simp only [coverRange,Nat.add_zero,true_iff]
    intro target lower upper
    omega
  | succ count ih=>
    rw [coverRange,Bool.and_eq_true,ih]
    simp only [Bool.not_eq_true']
    constructor
    · rintro ⟨first,rest⟩ target lower upper
      by_cases same : target=start
      · simpa only [same] using first
      · exact rest target (by omega) (by omega)
    · intro all
      exact ⟨all start le_rfl (by omega),fun target lower upper=>all target (by omega) (by omega)⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def coverStep : Routine 33:=sequence referenceTarget
  (sequence (incrementRoutine 32 2 26 3) (incrementRoutine 32 2 24 3))
def coverStepStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (nodes : List Executable.Node) (target : Nat) : Store 33:=
  Function.update (Function.update (Function.update store 1
    ((accepted && !noTableReference target nodes)::tail)) 26 (target+1).bits) 24 (target+2).bits
theorem coverStep_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({21,22,23,27,28,30,31}:Finset (Fin 35)) → store r=[])
    (nodes : List Executable.Node) (target : Nat) (inside : target<nodes.length)
    (targetCode : store 26=target.bits) (targetPlus : store 24=(target+1).bits)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (count : (store 25).length=nodes.length) :
    ∃ time ≤ 42000*((store 17).length+1)^4,
      Executes coverStep store time (coverStepStore store accepted tail nodes target) := by
  obtain ⟨checkTime,checkBound,checking⟩:=referenceTarget_executes store accepted tail status work extraWork target
    targetCode targetPlus nodes suffix source count
  let checked:=Function.update store 1 ((accepted && !noTableReference target nodes)::tail)
  obtain ⟨firstTime,firstBound,firstRun⟩:=increment_natural 32 2 26 3
    (by decide) (by decide) (by decide) checked
    (by simp [checked,work]) (by simp [checked,work]) target (by simp [checked,targetCode])
  let middle:=Function.update checked 26 (target+1).bits
  obtain ⟨secondTime,secondBound,secondRun⟩:=increment_natural 32 2 24 3
    (by decide) (by decide) (by decide) middle
    (by simp [middle,checked,work]) (by simp [middle,checked,work]) (target+1) (by simp [middle,checked,targetPlus])
  have nodeBound : nodes.length≤(store 17).length:=by
    have bounded:=node_sequence_count_le nodes
    rw [source,List.length_append]
    omega
  have size : target.size≤target:=Nat.size_le.mpr Nat.lt_two_pow_self
  have plusSize : (target+1).size≤target+1:=Nat.size_le.mpr Nat.lt_two_pow_self
  let S:=(store 17).length+1
  have spos : 1≤S:=by dsimp only [S];omega
  have targetBound : target+1≤S:=by dsimp only [S];omega
  have base : (store 17).length+target.size+1≤2*S:=by dsimp only [S];omega
  have checkLimit : checkTime≤40000*S^4:=by
    calc
      checkTime≤2500*(2*S)^4:=checkBound.trans (by gcongr)
      _=40000*S^4:=by ring
  have linear : S≤S^4:=Nat.le_self_pow (by decide) _
  have one : 1≤S^4:=Nat.one_le_pow _ _ spos
  exact ⟨checkTime+1+(firstTime+1+secondTime),by change _≤42000*S^4;omega,checking.sequence (firstRun.sequence secondRun)⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def coverLoopStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (nodes : List Executable.Node) (start count : Nat) : Store 33:=
  Function.update (Function.update (Function.update (Function.update store 34 []) 26 (start+count).bits)
    24 (start+count+1).bits) 1 ((accepted && coverRange nodes start count)::tail)
theorem coverLoop_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({21,22,23,27,28,30,31}:Finset (Fin 35)) → store r=[])
    (nodes : List Executable.Node) (start count : Nat) (inside : start+count≤nodes.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node nodes++sourceSuffix)
    (currentBits : store 26=start.bits) (currentPlus : store 24=(start+1).bits)
    (nodeCount : (store 25).length=nodes.length)
    (bits : List Bool) (counter : store 34=bits) (countEq : bits.length=count) :
    ∃ time ≤ count*(42000*((store 17).length+1)^4+2)+1,
      Executes (forEach 34 coverStep) store time (coverLoopStore store accepted tail nodes start count) := by
  induction count generalizing store accepted start bits with
  | zero=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 34=[]:=counter.trans emptyBits
    obtain ⟨ran,halted⟩:=repeat_empty (34:Fin 35) coverStep store empty
    have same : coverLoopStore store accepted tail nodes start 0=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r24 : r=24 <;> by_cases r26 : r=26 <;> by_cases r34 : r=34 <;>
        simp [coverLoopStore,coverRange,r1,r24,r26,r34,currentBits,currentPlus,status,empty]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,same.symm⟩
  | succ count ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      let consumed:=Function.update store 34 bits
      have consumedWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : consumed r=[]:=by
        have n34 : r≠34:=by intro eq;subst r;norm_num at small
        simp [consumed,n34,work r small ne]
      have consumedExtra (r : Fin 35) (member : r∈({21,22,23,27,28,30,31}:Finset (Fin 35))) : consumed r=[]:=by
        have n34 : r≠34:=by intro eq;subst r;exact (by decide : (34:Fin 35)∉({21,22,23,27,28,30,31}:Finset (Fin 35))) member
        simp [consumed,n34,extraWork r member]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=coverStep_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork consumedExtra nodes start (by omega)
        (by simp [consumed,currentBits]) (by simp [consumed,currentPlus]) sourceSuffix
        (by simp [consumed,source]) (by simp [consumed,nodeCount])
      let middle:=coverStepStore consumed accepted tail nodes start
      let nextAccepted:=accepted && !noTableReference start nodes
      have middleWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : middle r=[]:=by
        have n24 : r≠24:=by intro eq;subst r;norm_num at small
        have n26 : r≠26:=by intro eq;subst r;norm_num at small
        simp [middle,coverStepStore,ne,n24,n26,consumedWork r small ne]
      have middleExtra (r : Fin 35) (member : r∈({21,22,23,27,28,30,31}:Finset (Fin 35))) : middle r=[]:=by
        have n1 : r≠1:=by intro eq;subst r;exact (by decide : (1:Fin 35)∉({21,22,23,27,28,30,31}:Finset (Fin 35))) member
        have n24 : r≠24:=by intro eq;subst r;exact (by decide : (24:Fin 35)∉({21,22,23,27,28,30,31}:Finset (Fin 35))) member
        have n26 : r≠26:=by intro eq;subst r;exact (by decide : (26:Fin 35)∉({21,22,23,27,28,30,31}:Finset (Fin 35))) member
        simp [middle,coverStepStore,n1,n24,n26,consumedExtra r member]
      have sourceSame : middle 17=store 17:=by simp [middle,coverStepStore,consumed]
      have nextStatus : middle 1=nextAccepted::tail:=by simp [middle,coverStepStore,nextAccepted]
      have nextIndex : middle 26=(start+1).bits:=by simp [middle,coverStepStore]
      have nextPlus : middle 24=(start+1+1).bits:=by simp [middle,coverStepStore,Nat.add_assoc]
      have nextNodeCount : (middle 25).length=nodes.length:=by simp [middle,coverStepStore,consumed,nodeCount]
      have nextCounter : middle 34=bits:=by simp [middle,coverStepStore,consumed]
      have nextCount : bits.length=count:=by simpa using countEq
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted nextStatus
        middleWork middleExtra (start+1) (by omega) (sourceSame.trans source) nextIndex nextPlus nextNodeCount bits nextCounter nextCount
      have firstRun:=repeat_iteration (34:Fin 35) coverStep store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : coverLoopStore middle nextAccepted tail nodes (start+1) count=
          coverLoopStore store accepted tail nodes start (count+1):=by
        funext r
        by_cases r1 : r=1
        · subst r;simp [coverLoopStore,coverRange,nextAccepted,Bool.and_assoc]
        · by_cases r24 : r=24
          · subst r
            change (start+1+count+1).bits=(start+(count+1)+1).bits
            congr 1;omega
          · by_cases r26 : r=26
            · subst r
              change (start+1+count).bits=(start+(count+1)).bits
              congr 1;omega
            · by_cases r34 : r=34
              · subst r;simp [coverLoopStore]
              · simp [coverLoopStore,middle,coverStepStore,consumed,r1,r24,r26,r34]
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
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def referenceReadSuffix : Routine 33:=sequence (pushBit 1 true)
  (sequence (ofProgram (ListPrograms.copyProgram 32 17 28 2))
    (sequence (ofProgram (ListPrograms.copyProgram 32 25 27 2))
      (sequence (forEach 27 referenceNode) (dropFlag 33 1))))
theorem referenceReadSuffix_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({21,22,23,27,28,30,31}:Finset (Fin 35)) → store r=[])
    (target : Nat) (targetCode : store 26=target.bits) (targetPlus : store 24=(target+1).bits)
    (nodes : List Executable.Node) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node nodes++suffix) (count : (store 25).length=nodes.length) :
    ∃ time ≤ 2400*((store 17).length+target.size+1)^4,
      Executes referenceReadSuffix store time (Function.update store 28 suffix) := by
  have starting:=pushBit_executes (1:Fin 35) true store
  rw [status] at starting
  let initialized:=Function.update store 1 (true::accepted::tail)
  have copying:=copy_executes 32 17 28 2 (by decide) (by decide) (by decide) initialized
    (by simp [initialized,work])
  have sourceValue : initialized 17=store 17:=by simp [initialized]
  have emptyOutput : initialized 28=[]:=by simp [initialized,extraWork]
  rw [sourceValue,emptyOutput,List.append_nil] at copying
  let copied:=Function.update initialized 28 (store 17)
  have counting:=copy_executes 32 25 27 2 (by decide) (by decide) (by decide) copied
    (by simp [copied,initialized,work])
  have countValue : copied 25=store 25:=by simp [copied,initialized]
  have emptyCounter : copied 27=[]:=by simp [copied,initialized,extraWork]
  rw [countValue,emptyCounter,List.append_nil,count] at counting
  let ready:=Function.update copied 27 (store 25)
  have readyWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : ready r=[]:=by
    have n27 : r≠27:=by intro eq;subst r;norm_num at small
    have n28 : r≠28:=by intro eq;subst r;norm_num at small
    simp [ready,copied,initialized,ne,n27,n28,work r small ne]
  have readyExtra (r : Fin 35) (member : r∈({21,22,23,30,31}:Finset (Fin 35))) : ready r=[]:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    all_goals simp [ready,copied,initialized,extraWork]
  obtain ⟨loopTime,loopBound,loopRun⟩:=referenceNodes_executes ready true (accepted::tail)
    (by simp [ready,copied,initialized]) readyWork readyExtra target
    (by simp [ready,copied,initialized,targetCode]) (by simp [ready,copied,initialized,targetPlus]) nodes suffix
    (by simp [ready,copied,source]) (store 25) (by simp [ready]) count
  let checked:=referenceNodesStore ready true (accepted::tail) target nodes suffix
  have checkedFlag : checked 1=noTableReference target nodes::accepted::tail:=by simp [checked,referenceNodesStore]
  have dropping:=dropFlag_executes 33 1 checked (noTableReference target nodes) (accepted::tail) checkedFlag
  have final : Function.update checked 1 (accepted::tail)=Function.update store 28 suffix:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r27 : r=27 <;> by_cases r28 : r=28 <;>
      simp [checked,referenceNodesStore,ready,copied,initialized,r1,r27,r28,extraWork,status]
  rw [final] at dropping
  have nodesBound : nodes.length≤(store 17).length:=by
    have bounded:=node_sequence_count_le nodes
    rw [source,List.length_append]
    omega
  have inputSame : ready 28=store 17:=by simp [ready,copied]
  rw [inputSame] at loopBound
  let S:=(store 17).length+target.size+1
  have spos : 1≤S:=by dsimp only [S];omega
  have nodesS : nodes.length≤S:=by dsimp only [S];omega
  have loopLimit : loopTime≤2200*S^4+2*S+1:=by
    have bounded : loopTime≤S*(2200*S^3+2)+1:=loopBound.trans (by gcongr)
    nlinarith [show S*S^3=S^4 by ring]
  have linear : S≤S^4:=Nat.le_self_pow (by decide) _
  have one : 1≤S^4:=Nat.one_le_pow _ _ spos
  refine ⟨_,?_,starting.sequence (copying.sequence (counting.sequence (loopRun.sequence
    dropping)))⟩
  change _≤2400*S^4
  dsimp only [S] at *
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def bottomCompareRoles : Fin 6 ↪ Fin 35:=⟨![22,26,1,2,3,4],by decide⟩
def bottomCheck : Routine 33:=sequence (ofProgram (flaggedProgram 31 28 22 4 1))
  (sequence (ofProgram (combineFlagsProgram 33 1))
    (sequence (equalityGuard 29 bottomCompareRoles) (clear 22)))
theorem bottomCheck_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e22 : store 22=[])
    (expected bottom : Nat) (expectedCode : store 26=expected.bits)
    (suffix : List Bool) (input : store 28=Encoding.natural.encode bottom++suffix) :
    ∃ time ≤ 30*((store 28).length+expected.size+1),
      Executes bottomCheck store time
        (Function.update (Function.update store 28 suffix) 1 ((accepted && decide (bottom=expected))::tail)) := by
  obtain ⟨parseTime,parseBound,parsing⟩:=flagged_executes 31 28 22 4 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) store e4
  rw [flagged_result_updates 31 28 22 4 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) store e4] at parsing
  have parsed : Encoding.unframe (store 28)=some (bottom.bits,suffix):=by
    rw [input]
    exact Encoding.unframe_frame _ _
  let readStore:=Function.update (Function.update (Function.update store 28 suffix) 22 bottom.bits) 1 (true::accepted::tail)
  have parsingAs : Executes (ofProgram (flaggedProgram 31 28 22 4 1)) store parseTime readStore:=by
    simpa [unframePayload,unframeSuffix,parsed,e22,status,readStore] using parsing
  have combined:=combineFlags_executes 33 1 readStore accepted true tail (by simp [readStore])
  let ready:=Function.update readStore 1 (accepted::tail)
  have combining : Executes (ofProgram (combineFlagsProgram 33 1)) readStore 3 ready:=by
    simpa only [Bool.and_true] using combined
  have compared:=equalityGuard_executes 29 bottomCompareRoles ready accepted tail
    (by simp [bottomCompareRoles,ready]) (by simp [bottomCompareRoles,ready,readStore,e2])
    (by simp [bottomCompareRoles,ready,readStore,e3]) (by simp [bottomCompareRoles,ready,readStore,e4])
  have first : ready (bottomCompareRoles 0)=bottom.bits:=by simp [bottomCompareRoles,ready,readStore]
  have second : ready (bottomCompareRoles 1)=expected.bits:=by simp [bottomCompareRoles,ready,readStore,expectedCode]
  have predicate : decide (ready (bottomCompareRoles 0)=ready (bottomCompareRoles 1))=decide (bottom=expected):=by
    rw [first,second]
    simp only [Encoding.bits_injective.eq_iff]
  rw [predicate] at compared
  let checked:=Function.update ready 1 ((accepted && decide (bottom=expected))::tail)
  have clearing:=clear_executes (22:Fin 35) checked
  have selected : checked 22=bottom.bits:=by simp [checked,ready,readStore]
  rw [selected,Encoding.bits_length] at clearing
  have final : Function.update checked 22 []=
      Function.update (Function.update store 28 suffix) 1 ((accepted && decide (bottom=expected))::tail):=by
    funext r
    by_cases r1 : r=1 <;> by_cases r22 : r=22 <;> by_cases r28 : r=28 <;>
      simp [checked,ready,readStore,r1,r22,r28,e22]
  rw [final] at clearing
  have compareBound:=Compare.preservingCost_le (ready (bottomCompareRoles 0)) (ready (bottomCompareRoles 1))
  rw [first,second,Encoding.bits_length,Encoding.bits_length] at compareBound
  have inputLength : bottom.size≤(store 28).length:=by
    rw [input,List.length_append,Encoding.natural_length]
    omega
  change parseTime≤3*(store 28).length+4 at parseBound
  refine ⟨_,?_,parsingAs.sequence (combining.sequence (compared.sequence clearing))⟩
  rw [first,second]
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
def coverFromCount : Routine 33:=sequence (pushBit 24 true)
  (sequence (ofProgram (ListPrograms.copyProgram 32 25 34 2))
    (sequence (discardBit 34) (sequence (forEach 34 coverStep)
      (sequence referenceReadSuffix (sequence bottomCheck
        (sequence (emptyFlag 25 1) (sequence (negateFlag 33 1)
          (sequence (ofProgram (combineFlagsProgram 33 1)) (sequence (clear 24) (clear 26))))))))))
def coverCheck (nodes : List Executable.Node) (bottom : Nat) : Bool:=
  bottom+1==nodes.length && coverRange nodes 0 (nodes.length-1)
theorem cover_check_flags (nodes : List Executable.Node) (bottom : Nat) :
    ((coverRange nodes 0 (nodes.length-1) && decide (bottom=nodes.length-1)) &&
      !decide (nodes.length=0))=coverCheck nodes bottom:=by
  apply Bool.eq_iff_iff.mpr
  simp only [coverCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',decide_eq_false_iff_not,beq_iff_eq]
  constructor
  · rintro ⟨⟨covered,last⟩,nonempty⟩
    exact ⟨by omega,covered⟩
  · rintro ⟨last,covered⟩
    exact ⟨⟨covered,by omega⟩,by omega⟩
theorem coverFromCount_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({21,22,23,24,26,27,28,30,31,34}:Finset (Fin 35)) → store r=[])
    (nodes : List Executable.Node) (bottom : Nat)
    (source : store 17=Encoding.sequence Encoding.node nodes++Encoding.natural.encode bottom)
    (nodeCount : (store 25).length=nodes.length) :
    ∃ time ≤ 100000*((store 17).length+1)^5,
      Executes coverFromCount store time (Function.update store 1 ((accepted && coverCheck nodes bottom)::tail)) := by
  have starting:=pushBit_executes (24:Fin 35) true store
  rw [extraWork 24 (by decide)] at starting
  let initialized:=Function.update store 24 [true]
  have copying:=copy_executes 32 25 34 2 (by decide) (by decide) (by decide) initialized
    (by simp [initialized,work])
  have sourceCount : initialized 25=store 25:=by simp [initialized]
  have counterEmpty : initialized 34=[]:=by simp [initialized,extraWork]
  rw [sourceCount,counterEmpty,List.append_nil,nodeCount] at copying
  let copied:=Function.update initialized 34 (store 25)
  have discarding:=discardBit_executes (34:Fin 35) copied
  have copiedCounter : copied 34=store 25:=by simp [copied]
  rw [copiedCounter] at discarding
  let ready:=Function.update copied 34 (store 25).tail
  have readyWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : ready r=[]:=by
    have n24 : r≠24:=by intro eq;subst r;norm_num at small
    have n34 : r≠34:=by intro eq;subst r;norm_num at small
    simp [ready,copied,initialized,n24,n34,work r small ne]
  have readyExtra (r : Fin 35) (member : r∈({21,22,23,27,28,30,31}:Finset (Fin 35))) : ready r=[]:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [ready,copied,initialized,extraWork]
  obtain ⟨loopTime,loopBound,loopRun⟩:=coverLoop_executes ready accepted tail
    (by simp [ready,copied,initialized,status]) readyWork readyExtra nodes 0 (nodes.length-1)
    (by omega) (Encoding.natural.encode bottom) (by simp [ready,copied,initialized,source])
    (by simp [ready,copied,initialized,extraWork]) (by simp [ready,copied,initialized])
    (by simp [ready,copied,initialized,nodeCount]) (store 25).tail (by simp [ready])
    (by simp [List.length_tail,nodeCount])
  let scanned:=coverLoopStore ready accepted tail nodes 0 (nodes.length-1)
  let covered:=accepted && coverRange nodes 0 (nodes.length-1)
  have scannedStatus : scanned 1=covered::tail:=by simp [scanned,coverLoopStore,covered]
  have scannedWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : scanned r=[]:=by
    have n24 : r≠24:=by intro eq;subst r;norm_num at small
    have n26 : r≠26:=by intro eq;subst r;norm_num at small
    have n34 : r≠34:=by intro eq;subst r;norm_num at small
    simp [scanned,coverLoopStore,ne,n24,n26,n34,readyWork r small ne]
  have scannedExtra (r : Fin 35) (member : r∈({21,22,23,27,28,30,31}:Finset (Fin 35))) : scanned r=[]:=by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [scanned,coverLoopStore,ready,copied,initialized,extraWork]
  have scannedSource : scanned 17=store 17:=by simp [scanned,coverLoopStore,ready,copied,initialized]
  have scannedCount : scanned 25=store 25:=by simp [scanned,coverLoopStore,ready,copied,initialized]
  have scannedTarget : scanned 26=(nodes.length-1).bits:=by simp [scanned,coverLoopStore]
  have scannedPlus : scanned 24=(nodes.length-1+1).bits:=by simp [scanned,coverLoopStore]
  obtain ⟨readTime,readBound,reading⟩:=referenceReadSuffix_executes scanned covered tail scannedStatus scannedWork scannedExtra
    (nodes.length-1) scannedTarget scannedPlus nodes (Encoding.natural.encode bottom)
    (scannedSource.trans source) (by rw [scannedCount];exact nodeCount)
  let selected:=Function.update scanned 28 (Encoding.natural.encode bottom)
  obtain ⟨bottomTime,bottomBound,bottomRun⟩:=bottomCheck_executes selected covered tail
    (by simp [selected,scannedStatus]) (by simp [selected,scannedWork]) (by simp [selected,scannedWork])
    (by simp [selected,scannedWork]) (by simp [selected,scannedExtra])
    (nodes.length-1) bottom (by simp [selected,scannedTarget]) [] (by simp [selected])
  let checked:=Function.update (Function.update selected 28 []) 1
    ((covered && decide (bottom=nodes.length-1))::tail)
  let lastAccepted:=covered && decide (bottom=nodes.length-1)
  have emptyTest:=emptyFlag_executes (25:Fin 35) 1 checked
  have countValue : checked 25=store 25:=by simp [checked,selected,scannedCount]
  have statusValue : checked 1=lastAccepted::tail:=by simp [checked,lastAccepted]
  rw [countValue,statusValue] at emptyTest
  have emptyIff : store 25=[] ↔ nodes.length=0:=by rw [←List.length_eq_zero_iff,nodeCount]
  simp only [emptyIff] at emptyTest
  let tested:=Function.update checked 1 (decide (nodes.length=0)::lastAccepted::tail)
  have negating:=negateFlag_executes 33 1 tested (decide (nodes.length=0)) (lastAccepted::tail) (by simp [tested])
  let negated:=Function.update tested 1 ((!decide (nodes.length=0))::lastAccepted::tail)
  have combining:=combineFlags_executes 33 1 negated lastAccepted (!decide (nodes.length=0)) tail (by simp [negated])
  have flagEqual : (lastAccepted && !decide (nodes.length=0))=(accepted && coverCheck nodes bottom):=by
    dsimp only [lastAccepted,covered]
    simpa only [Bool.and_assoc] using congrArg (fun b=>accepted && b) (cover_check_flags nodes bottom)
  rw [flagEqual] at combining
  let allChecked:=Function.update negated 1 ((accepted && coverCheck nodes bottom)::tail)
  have clearPlus:=clear_executes (24:Fin 35) allChecked
  have plusValue : allChecked 24=(nodes.length-1+1).bits:=by
    simp [allChecked,negated,tested,checked,selected,scannedPlus]
  rw [plusValue,Encoding.bits_length] at clearPlus
  let noPlus:=Function.update allChecked 24 []
  have clearTarget:=clear_executes (26:Fin 35) noPlus
  have targetValue : noPlus 26=(nodes.length-1).bits:=by
    simp [noPlus,allChecked,negated,tested,checked,selected,scannedTarget]
  rw [targetValue,Encoding.bits_length] at clearTarget
  have final : Function.update noPlus 26 []=Function.update store 1 ((accepted && coverCheck nodes bottom)::tail):=by
    funext r
    fin_cases r <;> simp [noPlus,allChecked,negated,tested,checked,selected,scanned,coverLoopStore,
      ready,copied,initialized,extraWork]
  rw [final] at clearTarget
  have nodeBound : nodes.length≤(store 17).length:=by
    have bounded:=node_sequence_count_le nodes
    rw [source,List.length_append]
    omega
  have bottomLength : (Encoding.natural.encode bottom).length≤(store 17).length:=by rw [source,List.length_append];omega
  have size : (nodes.length-1).size≤nodes.length-1:=Nat.size_le.mpr Nat.lt_two_pow_self
  have plusSize : (nodes.length-1+1).size≤nodes.length-1+1:=Nat.size_le.mpr Nat.lt_two_pow_self
  have loopSource : ready 17=store 17:=by simp [ready,copied,initialized]
  rw [loopSource] at loopBound
  rw [scannedSource] at readBound
  have bottomSource : selected 28=Encoding.natural.encode bottom:=by simp [selected]
  rw [bottomSource] at bottomBound
  let S:=(store 17).length+1
  have spos : 1≤S:=by dsimp only [S];omega
  have nodesS : nodes.length≤S:=by dsimp only [S];omega
  have base : (store 17).length+(nodes.length-1).size+1≤2*S:=by dsimp only [S];omega
  have loopLimit : loopTime≤42000*S^5+2*S+1:=by
    have upper : loopTime≤S*(42000*S^4+2)+1:=loopBound.trans (by gcongr;omega)
    nlinarith [show S*S^4=S^5 by ring]
  have readLimit : readTime≤38400*S^4:=by
    calc
      readTime≤2400*(2*S)^4:=readBound.trans (by gcongr)
      _=38400*S^4:=by ring
  have fourth : S^4≤S^5:=Nat.pow_le_pow_right spos (by decide)
  have linear : S≤S^5:=Nat.le_self_pow (by decide) _
  have one : 1≤S^5:=Nat.one_le_pow _ _ spos
  have emptyCost : emptyFlagCost (store 25)≤3:=by unfold emptyFlagCost;split <;> omega
  refine ⟨_,?_,starting.sequence (copying.sequence (discarding.sequence (loopRun.sequence
    (reading.sequence (bottomRun.sequence (emptyTest.sequence (negating.sequence
      (combining.sequence (clearPlus.sequence clearTarget)))))))))⟩
  change _≤100000*S^5
  dsimp only [S] at *
  omega
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
inductive DagReach (vista : Vista) (root : Nat) : Nat → Prop
  | root : DagReach vista root root
  | parent {i p} : DagReach vista root i → i < vista.nodes.size →
      (vista.node i).parent = some p → DagReach vista root p
  | incoming {i edge} : DagReach vista root i → i < vista.nodes.size →
      edge ∈ (vista.node i).incoming → DagReach vista root edge.1
def AllReachable (vista : Vista) : Prop :=
  ∀ i, i < vista.nodes.size → DagReach vista vista.bottom i
theorem allReachable_of_valid (vista : Vista) (valid : vista.valid = true) : AllReachable vista :=
  valid_nodes_induction vista valid (DagReach vista vista.bottom) DagReach.root
    (fun _ hi reached _ hp => reached.parent hi hp)
    (fun _ hi reached _ he => reached.incoming hi he)
theorem DagReach.trans {vista : Vista} {a b c : Nat}
    (first : DagReach vista a b) (second : DagReach vista b c) : DagReach vista a c := by
  induction second with
  | root => exact first
  | parent _ inside parent ih => exact ih.parent inside parent
  | incoming _ inside incoming ih => exact ih.incoming inside incoming
theorem DagReach.extends {source target : Vista} (extension : Extends source target)
    (size : source.nodes.size ≤ target.nodes.size) {a b : Nat}
    (reach : DagReach source a b) : DagReach target a b := by
  induction reach with
  | root => exact .root
  | parent _ inside parent ih =>
      exact ih.parent (inside.trans_le size) (by rw [extension _ inside]; exact parent)
  | incoming _ inside incoming ih =>
      exact ih.incoming (inside.trans_le size) (by rw [extension _ inside]; exact incoming)
def FlagsLE (left right : Array Bool) : Prop :=
  ∀ i : Nat, left[i]?.getD false = true → right[i]?.getD false = true
theorem FlagsLE.refl (seen : Array Bool) : FlagsLE seen seen := fun _ h => h
theorem FlagsLE.trans {a b c : Array Bool} (ab : FlagsLE a b) (bc : FlagsLE b c) : FlagsLE a c :=
  fun i h => bc i (ab i h)
theorem flagsLE_set (seen : Array Bool) (index : Nat) : FlagsLE seen (seen.set! index true) := by
  intro i hi
  by_cases eq : index = i
  · subst index
    have inside : i < seen.size := by
      by_contra h
      simp only [Array.getElem?_eq_none (Nat.le_of_not_gt h), Option.getD_none] at hi
      contradiction
    simp [inside]
  · simpa only [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds, if_neg eq] using hi
theorem markIncoming_monotone (seen : Array Bool) (incoming : List (Nat × Nat)) :
    FlagsLE seen (markIncoming seen incoming) := by
  induction incoming generalizing seen with
  | nil => exact .refl seen
  | cons edge rest ih => exact (flagsLE_set seen edge.1).trans (ih _)
theorem markIncoming_marks (seen : Array Bool) (incoming : List (Nat × Nat))
    (edge : Nat × Nat) (member : edge ∈ incoming) (inside : edge.1 < seen.size) :
    (markIncoming seen incoming)[edge.1]?.getD false = true := by
  induction incoming generalizing seen with
  | nil => contradiction
  | cons first rest ih =>
      rcases List.mem_cons.mp member with equal | member
      · subst edge
        exact markIncoming_monotone (seen.set! first.1 true) rest first.1 (by simp [inside])
      · exact ih _ member (by simpa using inside)
theorem closeNode_monotone (vista : Vista) (seen : Array Bool) (i : Nat) :
    FlagsLE seen (closeNode vista seen i) := by
  unfold closeNode
  split
  · dsimp only
    cases hp : (vista.node i).parent with
    | none => exact markIncoming_monotone seen _
    | some p => exact (flagsLE_set seen p).trans (markIncoming_monotone _ _)
  · exact .refl seen
theorem closeNode_parent (vista : Vista) (seen : Array Bool) (i p : Nat)
    (marked : seen[i]?.getD false = true) (parent : (vista.node i).parent = some p)
    (inside : p < seen.size) : (closeNode vista seen i)[p]?.getD false = true := by
  simp only [closeNode, marked, if_true, parent]
  exact markIncoming_monotone (seen.set! p true) _ p (by simp [inside])
theorem closeNode_incoming (vista : Vista) (seen : Array Bool) (i : Nat) (edge : Nat × Nat)
    (marked : seen[i]?.getD false = true) (member : edge ∈ (vista.node i).incoming)
    (inside : edge.1 < seen.size) : (closeNode vista seen i)[edge.1]?.getD false = true := by
  simp only [closeNode, marked, if_true]
  apply markIncoming_marks _ _ edge member
  cases (vista.node i).parent <;> simpa using inside
def closurePass (vista : Vista) (seen : Array Bool) : Array Bool :=
  (List.range vista.nodes.size).foldl (closeNode vista) seen
def closurePasses (vista : Vista) : Nat → Array Bool
  | 0 => (Array.replicate vista.nodes.size false).set! vista.bottom true
  | n+1 => closurePass vista (closurePasses vista n)
theorem closeNodes_monotone (vista : Vista) (order : List Nat) (seen : Array Bool) :
    FlagsLE seen (order.foldl (closeNode vista) seen) := by
  induction order generalizing seen with
  | nil => exact .refl seen
  | cons i rest ih => exact (closeNode_monotone vista seen i).trans (ih _)
theorem closeNodes_size (vista : Vista) (order : List Nat) (seen : Array Bool) :
    (order.foldl (closeNode vista) seen).size = seen.size := by
  induction order generalizing seen with
  | nil => rfl
  | cons i rest ih => exact (ih _).trans (closeNode_size vista seen i)
theorem closeNodes_step (vista : Vista) (order : List Nat) (seen : Array Bool)
    (i : Nat) (member : i ∈ order) (marked : seen[i]?.getD false = true)
    (p : Nat) (inside : p < seen.size)
    (reference : (vista.node i).parent = some p ∨ ∃ edge ∈ (vista.node i).incoming, edge.1 = p) :
    (order.foldl (closeNode vista) seen)[p]?.getD false = true := by
  induction order generalizing seen with
  | nil => contradiction
  | cons first rest ih =>
      rcases List.mem_cons.mp member with equal | member
      · subst i
        apply closeNodes_monotone vista rest (closeNode vista seen first) p
        rcases reference with parent | ⟨edge, he, rfl⟩
        · exact closeNode_parent vista seen first p marked parent inside
        · exact closeNode_incoming vista seen first edge marked he inside
      · exact ih _ member (closeNode_monotone vista seen first i marked)
          (by simpa only [closeNode_size] using inside)
theorem closurePasses_size (vista : Vista) (n : Nat) :
    (closurePasses vista n).size = vista.nodes.size := by
  induction n with
  | zero => simp [closurePasses]
  | succ n ih => exact (closeNodes_size _ _ _).trans ih
theorem closurePasses_mono (vista : Vista) (n m : Nat) (le : n ≤ m) :
    FlagsLE (closurePasses vista n) (closurePasses vista m) := by
  induction m, le using Nat.le_induction with
  | base => exact .refl _
  | succ m _ ih => exact ih.trans (closeNodes_monotone vista _ _)
theorem closurePasses_step (vista : Vista) (n i p : Nat)
    (inside : i < vista.nodes.size) (targetInside : p < vista.nodes.size)
    (marked : (closurePasses vista n)[i]?.getD false = true)
    (reference : (vista.node i).parent = some p ∨ ∃ edge ∈ (vista.node i).incoming, edge.1 = p) :
    (closurePasses vista (n+1))[p]?.getD false = true :=
  closeNodes_step vista _ _ i (List.mem_range.mpr inside) marked p
    (by simpa only [closurePasses_size] using targetInside) reference
theorem closure_eq_passes (vista : Vista) : closure vista = closurePasses vista vista.nodes.size := by
  have fold (n : Nat) : (List.range n).foldl (fun seen _ => closurePass vista seen)
      ((Array.replicate vista.nodes.size false).set! vista.bottom true) = closurePasses vista n := by
    induction n with
    | zero => rfl
    | succ n ih =>
        simp only [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih, closurePasses]
  rw [closure_eq_fold]
  exact fold vista.nodes.size
theorem DagReach.marked {vista : Vista} (topological : Topological vista)
    (bottomInside : vista.bottom < vista.nodes.size) {i : Nat}
    (reach : DagReach vista vista.bottom i) :
    i < vista.nodes.size ∧
      (closurePasses vista (vista.nodes.size - 1 - i))[i]?.getD false = true := by
  induction reach with
  | root =>
      refine ⟨bottomInside, closurePasses_mono vista 0 _ (Nat.zero_le _) _ ?_⟩
      simp [closurePasses, bottomInside]
  | @parent i p _ inside parent ih =>
      have less := (topological i inside).1 p parent
      have targetInside := less.trans inside
      refine ⟨targetInside, closurePasses_mono vista (vista.nodes.size - 1 - i + 1) _
        (by omega) p ?_⟩
      exact closurePasses_step vista _ i p inside targetInside ih.2 (Or.inl parent)
  | @incoming i edge _ inside incoming ih =>
      have less := (topological i inside).2 edge incoming
      have targetInside := less.trans inside
      refine ⟨targetInside, closurePasses_mono vista (vista.nodes.size - 1 - i + 1) _
        (by omega) edge.1 ?_⟩
      exact closurePasses_step vista _ i edge.1 inside targetInside ih.2 (Or.inr ⟨edge, incoming, rfl⟩)
theorem closure_complete (vista : Vista) (topological : Topological vista)
    (bottomInside : vista.bottom < vista.nodes.size) (reachable : AllReachable vista) :
    (closure vista).all id = true := by
  rw [Array.all_eq_true]
  intro i hi
  have inside : i < vista.nodes.size := by simpa only [closure_size] using hi
  have marked := (reachable i inside).marked topological bottomInside
  have final := closurePasses_mono vista (vista.nodes.size - 1 - i) vista.nodes.size
    (by omega) i marked.2
  rw [← closure_eq_passes] at final
  simpa only [Array.getElem?_eq_getElem hi, Option.getD_some, id_eq] using final
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
def DagReference (vista : Vista) (source target : Nat) : Prop :=
  (vista.node source).parent=some target ∨
    ∃ edge∈(vista.node source).incoming,edge.1=target
theorem DagReference.lt {vista : Vista} (topological : Topological vista)
    {source target : Nat} (inside : source<vista.nodes.size)
    (reference : DagReference vista source target) : target<source := by
  rcases reference with parent | ⟨edge,member,rfl⟩
  · exact (topological source inside).1 target parent
  · exact (topological source inside).2 edge member
theorem DagReach.of_reference {vista : Vista} {root source target : Nat}
    (reached : DagReach vista root source) (inside : source<vista.nodes.size)
    (reference : DagReference vista source target) : DagReach vista root target := by
  rcases reference with parent | ⟨edge,member,rfl⟩
  · exact reached.parent inside parent
  · exact reached.incoming inside member
theorem DagReach.le_root {vista : Vista} (topological : Topological vista)
    {root target : Nat} (reached : DagReach vista root target) : target≤root := by
  induction reached with
  | root => exact Nat.le_refl _
  | @parent source target _ inside parent ih =>
      exact ((topological source inside).1 target parent).le.trans ih
  | @incoming source edge _ inside member ih =>
      exact ((topological source inside).2 edge member).le.trans ih
theorem DagReach.exists_predecessor {vista : Vista} {root target : Nat}
    (reached : DagReach vista root target) (different : target≠root) :
    ∃ source,source<vista.nodes.size ∧ DagReference vista source target := by
  cases reached with
  | root => exact False.elim (different rfl)
  | @parent source target _ inside parent => exact ⟨source,inside,Or.inl parent⟩
  | @incoming source edge _ inside member => exact ⟨source,inside,Or.inr ⟨edge,member,rfl⟩⟩
theorem allReachable_of_closure_all (vista : Vista) (all : (closure vista).all id=true) :
    AllReachable vista := by
  have marked := closure_marked (DagReach vista vista.bottom) vista DagReach.root
    (fun _ inside reached _ parent => reached.parent inside parent)
    (fun _ inside reached edge member => reached.incoming inside member)
  intro i inside
  have closureInside : i<(closure vista).size := by simpa only [closure_size] using inside
  have seen := (Array.all_eq_true.mp all) i closureInside
  exact marked i (by simpa only [Array.getElem?_eq_getElem closureInside,Option.getD_some,id_eq] using seen)
def BackwardCover (vista : Vista) : Prop :=
  vista.bottom+1=vista.nodes.size ∧
    ∀ target,target<vista.bottom →
      ∃ source,target<source ∧ source<vista.nodes.size ∧ DagReference vista source target
theorem backwardCover_of_allReachable (vista : Vista) (topological : Topological vista)
    (bottomInside : vista.bottom<vista.nodes.size) (reachable : AllReachable vista) :
    BackwardCover vista := by
  have lastInside : vista.nodes.size-1<vista.nodes.size := by omega
  have lastBelow := (reachable (vista.nodes.size-1) lastInside).le_root topological
  refine ⟨by omega,?_⟩
  intro target below
  obtain ⟨source,inside,reference⟩ := (reachable target (by omega)).exists_predecessor (by omega)
  exact ⟨source,reference.lt topological inside,inside,reference⟩
theorem allReachable_of_backwardCover (vista : Vista) (cover : BackwardCover vista) :
    AllReachable vista := by
  have descend (distance : Nat) : ∀ target,target≤vista.bottom → vista.bottom-target=distance →
      DagReach vista vista.bottom target := by
    induction distance using Nat.strong_induction_on with
    | h distance ih =>
      intro target below distanceEq
      by_cases same : target=vista.bottom
      · subst target;exact .root
      obtain ⟨source,later,inside,reference⟩ := cover.2 target (by omega)
      have sourceBelow : source≤vista.bottom := by have last:=cover.1;omega
      have nearer : vista.bottom-source<distance := by omega
      exact (ih (vista.bottom-source) nearer source sourceBelow rfl).of_reference inside reference
  intro target inside
  exact descend (vista.bottom-target) target (by have last:=cover.1;omega) rfl
theorem closure_all_iff_backwardCover (vista : Vista) (topological : Topological vista)
    (bottomInside : vista.bottom<vista.nodes.size) :
    (closure vista).all id=true ↔ BackwardCover vista := by
  constructor
  · intro closed
    exact backwardCover_of_allReachable vista topological bottomInside (allReachable_of_closure_all vista closed)
  · intro cover
    exact closure_complete vista topological bottomInside (allReachable_of_backwardCover vista cover)
theorem nodesValid_closure_iff_backwardCover (vista : Vista) (nodes : NodesValid vista)
    (bottomInside : vista.bottom<vista.nodes.size) :
    (closure vista).all id=true ↔ BackwardCover vista :=
  closure_all_iff_backwardCover vista (nodesValid_topological vista nodes) bottomInside
def referenceCheck (vista : Vista) (source target : Nat) : Bool :=
  (vista.node source).parent==some target ||
    (vista.node source).incoming.any (fun edge => edge.1==target)
theorem referenceCheck_iff (vista : Vista) (source target : Nat) :
    referenceCheck vista source target=true ↔ DagReference vista source target := by
  simp [referenceCheck,DagReference]
def backwardCoverCheck (vista : Vista) : Bool :=
  vista.bottom+1==vista.nodes.size &&
    (List.range vista.nodes.size).all (fun target => target==vista.bottom ||
      (List.range vista.nodes.size).any (fun source => target<source && referenceCheck vista source target))
theorem backwardCoverCheck_iff (vista : Vista) :
    backwardCoverCheck vista=true ↔ BackwardCover vista := by
  simp only [backwardCoverCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,List.any_eq_true,decide_eq_true_eq,referenceCheck_iff]
  constructor
  · rintro ⟨last,covered⟩
    refine ⟨last,?_⟩
    intro target below
    rcases covered target (by omega) with same | ⟨source,inside,later,reference⟩
    · omega
    · exact ⟨source,later,inside,reference⟩
  · rintro ⟨last,covered⟩
    refine ⟨last,?_⟩
    intro target inside
    by_cases same : target=vista.bottom
    · exact Or.inl same
    obtain ⟨source,later,inside,reference⟩ := covered target (by omega)
    exact Or.inr ⟨source,inside,later,reference⟩
theorem backwardCoverCheck_eq_closure_all (vista : Vista) (topological : Topological vista)
    (bottomInside : vista.bottom<vista.nodes.size) :
    backwardCoverCheck vista=(closure vista).all id := by
  apply Bool.eq_iff_iff.mpr
  exact (backwardCoverCheck_iff vista).trans (closure_all_iff_backwardCover vista topological bottomInside).symm
def backwardCoverAnyCheck (vista : Vista) : Bool :=
  vista.bottom+1==vista.nodes.size &&
    (List.range vista.nodes.size).all (fun target => target==vista.bottom ||
      (List.range vista.nodes.size).any (fun source => referenceCheck vista source target))
theorem backwardCoverAnyCheck_eq (vista : Vista) (topological : Topological vista) :
    backwardCoverAnyCheck vista=backwardCoverCheck vista := by
  apply Bool.eq_iff_iff.mpr
  simp only [backwardCoverAnyCheck,backwardCoverCheck,Bool.and_eq_true,beq_iff_eq,
    List.all_eq_true,List.mem_range,Bool.or_eq_true,List.any_eq_true,
    decide_eq_true_eq,referenceCheck_iff]
  constructor
  · rintro ⟨last,covered⟩
    refine ⟨last,?_⟩
    intro target inside
    rcases covered target inside with same | ⟨source,sourceInside,reference⟩
    · exact Or.inl same
    · exact Or.inr ⟨source,sourceInside,reference.lt topological sourceInside,reference⟩
  · rintro ⟨last,covered⟩
    refine ⟨last,?_⟩
    intro target inside
    rcases covered target inside with same | ⟨source,sourceInside,_,reference⟩
    · exact Or.inl same
    · exact Or.inr ⟨source,sourceInside,reference⟩
theorem backwardCoverAnyCheck_eq_closure_all (vista : Vista) (topological : Topological vista)
    (bottomInside : vista.bottom < vista.nodes.size) :
    backwardCoverAnyCheck vista=(closure vista).all id := by
  rw [backwardCoverAnyCheck_eq vista topological]
  exact backwardCoverCheck_eq_closure_all vista topological bottomInside
end Counting.Executable
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagValidation
open Executable
theorem noNodeReference_false_iff (target : Nat) (node : Node) :
    noNodeReference target node=false ↔
      node.parent=some target ∨ ∃ edge∈node.incoming,edge.1=target := by
  simp [noNodeReference,noIncomingReference]
  tauto
theorem noTableReference_false_iff (target : Nat) (vista : Vista) :
    noTableReference target vista.nodes.toList=false ↔
      ∃ source,source < vista.nodes.size ∧ DagReference vista source target := by
  simp only [noTableReference,List.all_eq_false,Bool.not_eq_true,noNodeReference_false_iff]
  constructor
  · rintro ⟨node,member,reference⟩
    obtain ⟨source,inside,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp member)
    exact ⟨source,inside,by
      simpa only [DagReference,Vista.node,Array.getElem?_eq_getElem inside,Option.getD_some] using reference⟩
  · rintro ⟨source,inside,reference⟩
    refine ⟨vista.nodes[source],Array.mem_toList_iff.mpr (Array.getElem_mem inside),?_⟩
    simpa only [DagReference,Vista.node,Array.getElem?_eq_getElem inside,Option.getD_some] using reference
theorem coverRange_eq_backwardCoverAnyCheck (vista : Vista) :
    (vista.bottom+1==vista.nodes.size && coverRange vista.nodes.toList 0 (vista.nodes.size-1))=
      backwardCoverAnyCheck vista := by
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.and_eq_true,beq_iff_eq,coverRange_iff,Nat.zero_add,Nat.zero_le,
    true_implies,noTableReference_false_iff,backwardCoverAnyCheck,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,List.any_eq_true,referenceCheck_iff]
  constructor
  · rintro ⟨last,covered⟩
    refine ⟨last,?_⟩
    intro target inside
    by_cases same : target=vista.bottom
    · exact Or.inl same
    · exact Or.inr (covered target (by omega))
  · rintro ⟨last,covered⟩
    refine ⟨last,?_⟩
    intro target before
    rcases covered target (by omega) with same | reference
    · omega
    · exact reference
theorem coverRange_eq_closure_all (vista : Vista) (nodes : NodesValid vista)
    (bottomInside : vista.bottom < vista.nodes.size) :
    (vista.bottom+1==vista.nodes.size && coverRange vista.nodes.toList 0 (vista.nodes.size-1))=
      (closure vista).all id := by
  rw [coverRange_eq_backwardCoverAnyCheck]
  exact backwardCoverAnyCheck_eq_closure_all vista (nodesValid_topological vista nodes) bottomInside
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def coverPrefixHeaderRoles : FullListWorkspace 18:=
  ⟨![17,1,0,2,25,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def coverPrefix : Routine 33:=sequence (readListHeader 18 coverPrefixHeaderRoles)
  (sequence coverFromCount (clear 25))
def coverPrefixStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (nodes : List Executable.Node) (bottom : Nat) : Store 33:=
  Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes++Encoding.natural.encode bottom))
    1 ((accepted && coverCheck nodes bottom)::tail)
theorem coverPrefix_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({21,22,23,24,25,26,27,28,30,31,34}:Finset (Fin 35)) → store r=[])
    (nodes : List Executable.Node) (bottom : Nat)
    (source : store 17=(Encoding.list Encoding.node).encode nodes++Encoding.natural.encode bottom) :
    ∃ time ≤ 103000*((store 17).length+1)^5,
      Executes coverPrefix store time (coverPrefixStore store accepted tail nodes bottom) := by
  have positive (node : Executable.Node) : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
  have headerWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (coverPrefixHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [coverPrefixHeaderRoles,work,extraWork]
  obtain ⟨headerTime,headerBound,headerRun⟩:=readListHeader_canonical 18 coverPrefixHeaderRoles store accepted tail
    status headerWork Encoding.node positive nodes (Encoding.natural.encode bottom) source
  let ready:=Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes++Encoding.natural.encode bottom))
    25 (List.replicate nodes.length true)
  have readyWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : ready r=[]:=by
    have n17 : r≠17:=by intro eq;subst r;norm_num at small
    have n25 : r≠25:=by intro eq;subst r;norm_num at small
    simp [ready,n17,n25,work r small ne]
  have readyExtra (r : Fin 35) (member : r∈({21,22,23,24,26,27,28,30,31,34}:Finset (Fin 35))) : ready r=[]:=by
    have n17 : r≠17:=by intro eq;subst r;exact (by decide : (17:Fin 35)∉({21,22,23,24,26,27,28,30,31,34}:Finset (Fin 35))) member
    have n25 : r≠25:=by intro eq;subst r;exact (by decide : (25:Fin 35)∉({21,22,23,24,26,27,28,30,31,34}:Finset (Fin 35))) member
    have original : r∈({21,22,23,24,25,26,27,28,30,31,34}:Finset (Fin 35)):=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at member ⊢
      tauto
    simp [ready,n17,n25,extraWork r original]
  obtain ⟨checkTime,checkBound,checkRun⟩:=coverFromCount_executes ready accepted tail
    (by simp [ready,status]) readyWork readyExtra nodes bottom (by simp [ready]) (by simp [ready])
  let checked:=Function.update ready 1 ((accepted && coverCheck nodes bottom)::tail)
  have clearing:=clear_executes (25:Fin 35) checked
  have counter : checked 25=List.replicate nodes.length true:=by simp [checked,ready]
  rw [counter,List.length_replicate] at clearing
  have final : Function.update checked 25 []=coverPrefixStore store accepted tail nodes bottom:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r25 : r=25 <;>
      simp [checked,ready,coverPrefixStore,r1,r17,r25,extraWork]
  rw [final] at clearing
  have readyLength : (ready 17).length≤(store 17).length:=by
    rw [source]
    change (Encoding.sequence Encoding.node nodes++Encoding.natural.encode bottom).length≤
      ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++Encoding.natural.encode bottom).length
    simp only [List.length_append]
    omega
  have nodeLength : nodes.length≤(store 17).length:=by
    have count:=node_sequence_count_le nodes
    rw [source]
    change nodes.length≤((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++Encoding.natural.encode bottom).length
    simp only [List.length_append]
    omega
  have checkLimit : checkTime≤100000*((store 17).length+1)^5:=by apply checkBound.trans;gcongr
  change headerTime≤1820*((store 17).length+1)^3 at headerBound
  have cube : ((store 17).length+1)^3≤((store 17).length+1)^5:=Nat.pow_le_pow_right (by omega) (by decide)
  have linear : (store 17).length+1≤((store 17).length+1)^5:=Nat.le_self_pow (by decide) _
  exact ⟨headerTime+1+(checkTime+1+(nodes.length+1)),by omega,headerRun.sequence (checkRun.sequence clearing)⟩
theorem coverCheck_eq_closure (vista : Executable.Vista) (nodes : Executable.NodesValid vista)
    (inside : vista.bottom<vista.nodes.size) :
    coverCheck vista.nodes.toList vista.bottom=(Executable.closure vista).all id:=by
  simpa only [coverCheck,Array.length_toList] using coverRange_eq_closure_all vista nodes inside
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
def nodeAtReadRoles : Fin 20 ↪ Fin 35 where
  toFun r:=if r.val<18 then ⟨r.val,by omega⟩ else if r=18 then 29 else 28
  inj':=by intro a b equal;fin_cases a <;> fin_cases b <;> simp_all
def nodeAtRoutine : Routine 33:=sequence (mapRegisters nodeAtReadRoles DagParser.preservingNodeRead) nodeCheckRoutine
theorem nodeAt_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 35,r∈({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35)) → store r=[])
    (values : List Executable.Node) (index : Fin values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (currentBits : store 24=index.val.bits) (budget : (store 29).length=index.val) :
    ∃ time ≤ 220000000*((store 17).length+1)^5,
      Executes nodeAtRoutine store time
        (Function.update store 1 ((accepted && nodeCondition values index.val values[index])::tail)) := by
  let localStore : Store 18:=store ∘ nodeAtReadRoles
  have localWork (r : Fin 17) (ne : r≠1) : localStore (DagParser.nodeRoles r)=[]:=by
    have small : r.val<18:=by have:=r.isLt;omega
    have rsmall : (nodeAtReadRoles (DagParser.nodeRoles r)).val<17:=by
      simp [nodeAtReadRoles,DagParser.nodeRoles,small]
    have rne : nodeAtReadRoles (DagParser.nodeRoles r)≠1:=by
      intro eq;apply ne;apply Fin.ext
      simpa [nodeAtReadRoles,small,DagParser.nodeRoles] using congrArg (fun r:Fin 35=>r.val) eq
    exact work _ rsmall rne
  obtain ⟨readTime,readBound,readRun⟩:=DagParser.preservingNodeRead_get localStore accepted tail
    (by simp [localStore,nodeAtReadRoles,status]) localWork
    (by simp [localStore,nodeAtReadRoles,extraWork]) values index sourceSuffix
    (by simp [localStore,nodeAtReadRoles,source])
    (by simp [localStore,nodeAtReadRoles,budget])
  let readStore:=Function.update store 28 (Encoding.node.encode values[index])
  have relocated : Executes (mapRegisters nodeAtReadRoles DagParser.preservingNodeRead) store readTime readStore:=by
    apply relocate_executes_frame DagParser.preservingNodeRead nodeAtReadRoles store readStore localStore
      (Function.update localStore 19 (Encoding.node.encode values[index])) readTime rfl _ _ readRun
    · intro r;fin_cases r <;> simp [readStore,localStore,nodeAtReadRoles]
    · intro r outside
      have n28 : r≠28:=by intro eq;subst r;exact outside 19 rfl
      simp [readStore,n28]
  have readWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : readStore r=[]:=by
    have n28 : r≠28:=by intro eq;subst r;norm_num at small
    simp [readStore,n28,work r small ne]
  have readExtra (r : Fin 35) (member : r∈({18,19,20,21,22,23,25,26,30,31,32,33,34}:Finset (Fin 35))) : readStore r=[]:=by
    have n28 : r≠28:=by
      intro eq;subst r
      exact (by decide : (28:Fin 35)∉({18,19,20,21,22,23,25,26,30,31,32,33,34}:Finset (Fin 35))) member
    have original : r∈({18,19,20,21,22,23,25,26,28,30,31,32,33,34}:Finset (Fin 35)):=by
      simp only [Finset.mem_insert,Finset.mem_singleton] at member ⊢
      tauto
    simp [readStore,n28,extraWork r original]
  obtain ⟨checkTime,checkBound,checkRun⟩:=nodeCheck_executes readStore accepted tail
    (by simp [readStore,status]) readWork readExtra values index.val values[index] index.isLt sourceSuffix
    (by simp [readStore,source]) (by simp [readStore,currentBits]) (by simp [readStore,budget])
    (by simp [readStore])
  have restored : nodeCheckStore readStore accepted tail values index.val values[index]=
      Function.update store 1 ((accepted && nodeCondition values index.val values[index])::tail):=by
    funext r
    by_cases r1 : r=1
    · subst r;simp [nodeCheckStore]
    · by_cases r28 : r=28
      · subst r;simp [nodeCheckStore,extraWork]
      · simp [nodeCheckStore,readStore,r1,r28]
  rw [restored] at checkRun
  have readSource : localStore 17=store 17:=by simp [localStore,nodeAtReadRoles]
  have readIndex : (localStore 18).length=index.val:=by simp [localStore,nodeAtReadRoles,budget]
  rw [readSource,readIndex] at readBound
  have checkSource : readStore 17=store 17:=by simp [readStore]
  have checkInput : readStore 28=Encoding.node.encode values[index]:=by simp [readStore]
  rw [checkSource,checkInput] at checkBound
  have count:=node_sequence_count_le values
  have member:=node_sequence_member_le values values[index] (List.getElem_mem index.isLt)
  have indexBound : index.val≤(store 17).length:=by rw [source,List.length_append];have:=index.isLt;omega
  have nodeLength : (Encoding.node.encode values[index]).length≤(store 17).length:=by rw [source,List.length_append];omega
  have indexSize : index.val.size≤ index.val:=Nat.size_le.mpr Nat.lt_two_pow_self
  let S:=(store 17).length+1
  have positiveS : 1≤S:=by dsimp only [S];omega
  have base : (store 17).length+(Encoding.node.encode values[index]).length+index.val.size+1≤3*S:=by dsimp only [S];omega
  have checkLimit : checkTime≤218943000*S^5:=by
    calc
      checkTime≤901000*(3*S)^5:=checkBound.trans (by gcongr)
      _=218943000*S^5:=by ring
  have factor : 2*index.val+3≤3*S:=by dsimp only [S];omega
  have readLimit : readTime≤6100*S^4+14:=by
    have bounded : readTime≤6087*S^4+13*(store 17).length+14:=by
      have part : (2*index.val+3)*2029*((store 17).length+1)^3≤6087*S^4:=by
        calc
          _≤(3*S)*2029*S^3:=by gcongr
          _=6087*S^4:=by ring
      omega
    have linear : S≤S^4:=Nat.le_self_pow (by decide) _
    dsimp [S] at bounded linear ⊢
    omega
  have fourth : S^4≤S^5:=Nat.pow_le_pow_right positiveS (by decide)
  have fifth : 1≤S^5:=Nat.one_le_pow _ _ positiveS
  exact ⟨readTime+1+checkTime,by change _≤220000000*S^5;omega,relocated.sequence checkRun⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def distinctReadRoles : Fin 20 ↪ Fin 35 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 35=>r.val) equal
def distinctCompareRoles : Fin 6 ↪ Fin 35:=⟨![28,19,1,2,3,4],by decide⟩
def distinctItemRoutine : Routine 33:=sequence (mapRegisters distinctReadRoles DagParser.preservingNodeRead)
  (sequence (distinctGuard 29 distinctCompareRoles) (sequence (clear 19) (pushBit 18 true)))
def distinctItemStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (other current : Executable.Node) : Store 33:=
  Function.update (Function.update store 1 ((accepted && decide (current≠other))::tail)) 18 (true::store 18)
theorem distinctItem_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (output : store 19=[])
    (values : List Executable.Node) (index : Fin values.length)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (budget : (store 18).length=index.val)
    (current : Executable.Node) (currentCode : store 28=Encoding.node.encode current) :
    ∃ time ≤ 10000*((store 17).length+(store 28).length+1)^4,
      Executes distinctItemRoutine store time (distinctItemStore store accepted tail values[index] current) := by
  let localStore : Store 18:=store ∘ distinctReadRoles
  have localWork (r : Fin 17) (ne : r≠1) : localStore (DagParser.nodeRoles r)=[]:=by
    apply work
    · simp [distinctReadRoles,DagParser.nodeRoles]
    · intro eq;apply ne;apply Fin.ext
      simpa [distinctReadRoles,DagParser.nodeRoles] using congrArg (fun r:Fin 35=>r.val) eq
  obtain ⟨readTime,readBound,readRun⟩:=DagParser.preservingNodeRead_get localStore accepted tail
    (by simpa [localStore,distinctReadRoles] using status) localWork
    (by simpa [localStore,distinctReadRoles] using output) values index suffix
    (by simpa [localStore,distinctReadRoles] using source)
    (by simpa [localStore,distinctReadRoles] using budget)
  let selected:=Function.update store 19 (Encoding.node.encode values[index])
  have reading : Executes (mapRegisters distinctReadRoles DagParser.preservingNodeRead) store readTime selected:=by
    apply relocate_executes_frame DagParser.preservingNodeRead distinctReadRoles store selected localStore
      (Function.update localStore 19 (Encoding.node.encode values[index])) readTime rfl _ _ readRun
    · intro r;fin_cases r <;> simp [selected,localStore,distinctReadRoles]
    · intro r outside
      have ne : r≠19:=by intro eq;subst r;exact outside 19 rfl
      simp [selected,ne]
  have comparing:=distinctGuard_executes 29 distinctCompareRoles selected accepted tail
    (by simp [distinctCompareRoles,selected,status])
    (by simp [distinctCompareRoles,selected,work])
    (by simp [distinctCompareRoles,selected,work])
    (by simp [distinctCompareRoles,selected,work])
  have wordPredicate : (!decide (selected (distinctCompareRoles 0)=selected (distinctCompareRoles 1)))=
      decide (current≠values[index]):=by
    simpa [selected,distinctCompareRoles,currentCode] using canonical_nodes_distinct current values[index]
  rw [wordPredicate] at comparing
  let checked:=Function.update selected 1 ((accepted && decide (current≠values[index]))::tail)
  have clearing:=clear_executes (19:Fin 35) checked
  have checkedOutput : checked 19=Encoding.node.encode values[index]:=by simp [checked,selected]
  rw [checkedOutput] at clearing
  let clean:=Function.update checked 19 []
  have pushing:=pushBit_executes (18:Fin 35) true clean
  have final : Function.update clean 18 (true::clean 18)=distinctItemStore store accepted tail values[index] current:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r18 : r=18 <;> by_cases r19 : r=19 <;>
      simp [distinctItemStore,clean,checked,selected,r1,r18,r19,output]
  rw [final] at pushing
  have compareSource : selected (distinctCompareRoles 0)=store 28:=by simp [selected,distinctCompareRoles]
  have compareOther : selected (distinctCompareRoles 1)=Encoding.node.encode values[index]:=by simp [selected,distinctCompareRoles]
  have compareBound:=Compare.preservingCost_le (selected (distinctCompareRoles 0)) (selected (distinctCompareRoles 1))
  rw [compareSource,compareOther] at compareBound
  have readSource : localStore 17=store 17:=by rfl
  have readIndex : (localStore 18).length=index.val:=budget
  rw [readSource,readIndex] at readBound
  have count:=node_sequence_count_le values
  have member:=node_sequence_member_le values values[index] (List.getElem_mem index.isLt)
  have indexBound : index.val≤(store 17).length:=by rw [source,List.length_append];have:=index.isLt;omega
  have selectedLength : (Encoding.node.encode values[index]).length≤(store 17).length:=by rw [source,List.length_append];omega
  let S:=(store 17).length+(store 28).length+1
  have spos : 1≤S:=by dsimp only [S];omega
  have factor : 2*index.val+3≤3*S:=by dsimp only [S];omega
  have inputBound : (store 17).length+1≤S:=by dsimp only [S];omega
  have readLimit : readTime≤6087*S^4+13*S+14:=by
    have leading : (2*index.val+3)*2029*((store 17).length+1)^3≤6087*S^4:=by
      calc
        _≤(3*S)*2029*S^3:=by gcongr
        _=6087*S^4:=by ring
    have input : (store 17).length≤S:=by omega
    omega
  have compareLimit : Compare.preservingCost (selected (distinctCompareRoles 0)) (selected (distinctCompareRoles 1))≤6*S+11:=by
    rw [compareSource,compareOther]
    have pair : (store 28).length+(Encoding.node.encode values[index]).length≤S:=by dsimp only [S];omega
    omega
  have selectedS : (Encoding.node.encode values[index]).length≤S:=by omega
  have power : S≤S^4:=Nat.le_self_pow (by decide) _
  refine ⟨readTime+1+(Compare.preservingCost (selected (distinctCompareRoles 0)) (selected (distinctCompareRoles 1))+7+1+
    ((Encoding.node.encode values[index]).length+1+1+1)),?_,reading.sequence (comparing.sequence (clearing.sequence pushing))⟩
  change _≤10000*S^4
  have one : 1≤S^4:=Nat.one_le_pow _ _ spos
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def distinctRange (values : List Executable.Node) (current : Executable.Node) : Nat → Nat → Bool
  | _,0=>true
  | start,count+1=>decide (current≠values[start]?.getD default) && distinctRange values current (start+1) count
def distinctLoopStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current : Executable.Node) (start count : Nat) : Store 33:=
  Function.update (Function.update (Function.update store 20 []) 18 (List.replicate count true++store 18))
    1 ((accepted && distinctRange values current start count)::tail)
theorem distinctLoop_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (output : store 19=[])
    (values : List Executable.Node) (start count : Nat) (inside : start+count≤values.length)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (budget : (store 18).length=start)
    (current : Executable.Node) (currentCode : store 28=Encoding.node.encode current)
    (bits : List Bool) (counter : store 20=bits) (countEq : bits.length=count) :
    ∃ time ≤ count*(10000*((store 17).length+(store 28).length+1)^4+2)+1,
      Executes (forEach 20 distinctItemRoutine) store time (distinctLoopStore store accepted tail values current start count) := by
  induction count generalizing store accepted start bits with
  | zero=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 20=[]:=counter.trans emptyBits
    obtain ⟨ran,halted⟩:=repeat_empty (20:Fin 35) distinctItemRoutine store empty
    have same : distinctLoopStore store accepted tail values current start 0=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r18 : r=18 <;> by_cases r20 : r=20 <;>
        simp [distinctLoopStore,distinctRange,r1,r18,r20,status,empty]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,same.symm⟩
  | succ count ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      have indexBound : start<values.length:=by omega
      let index:Fin values.length:=⟨start,indexBound⟩
      let consumed:=Function.update store 20 bits
      have consumedWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : consumed r=[]:=by
        have n20 : r≠20:=by intro eq;subst r;norm_num at small
        simp [consumed,n20,work r small ne]
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=distinctItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,output]) values index suffix
        (by simp [consumed,source]) (by simp [consumed,index,budget]) current
        (by simp [consumed,currentCode])
      let middle:=distinctItemStore consumed accepted tail values[index] current
      let nextAccepted:=accepted && decide (current≠values[index])
      have middleWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : middle r=[]:=by
        have n18 : r≠18:=by intro eq;subst r;norm_num at small
        simp [middle,distinctItemStore,ne,n18,consumedWork r small ne]
      have sourceSame : middle 17=store 17:=by simp [middle,distinctItemStore,consumed]
      have currentSame : middle 28=store 28:=by simp [middle,distinctItemStore,consumed]
      have nextStatus : middle 1=nextAccepted::tail:=by simp [middle,distinctItemStore,nextAccepted]
      have nextOutput : middle 19=[]:=by simp [middle,distinctItemStore,consumed,output]
      have nextBudget : (middle 18).length=start+1:=by simp [middle,distinctItemStore,consumed,budget]
      have nextCounter : middle 20=bits:=by simp [middle,distinctItemStore,consumed]
      have nextCount : bits.length=count:=by simpa using countEq
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted nextStatus
        middleWork nextOutput (start+1) (by omega) (sourceSame.trans source) nextBudget
        (currentSame.trans currentCode) bits nextCounter nextCount
      have firstRun:=repeat_iteration (20:Fin 35) distinctItemRoutine store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have selected : values[index]=values[start]?.getD default:=by simp [index,indexBound]
      have final : distinctLoopStore middle nextAccepted tail values current (start+1) count=
          distinctLoopStore store accepted tail values current start (count+1):=by
        funext r
        by_cases r1 : r=1
        · subst r;simp [distinctLoopStore,distinctRange,nextAccepted,selected,Bool.and_assoc]
        · by_cases r18 : r=18
          · subst r;simp [distinctLoopStore,middle,distinctItemStore,consumed,List.replicate_succ',List.append_assoc]
          · by_cases r20 : r=20
            · subst r;simp [distinctLoopStore]
            · simp [distinctLoopStore,middle,distinctItemStore,consumed,r1,r18,r20]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have inputSame : consumed 17=store 17:=by simp [consumed]
        have codeSame : consumed 28=store 28:=by simp [consumed]
        rw [inputSame,codeSame] at bodyBound
        rw [sourceSame,currentSame] at tailBound
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def distinctPreviousRoutine : Routine 33:=sequence (ofProgram (ListPrograms.copyProgram 32 29 20 2))
  (sequence (forEach 20 distinctItemRoutine) (clear 18))
theorem distinctPrevious_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[])
    (values : List Executable.Node) (index : Fin values.length)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (budget : (store 29).length=index.val)
    (currentCode : store 28=Encoding.node.encode values[index]) :
    ∃ time ≤ 180000*((store 17).length+1)^5,
      Executes distinctPreviousRoutine store time
        (Function.update store 1 ((accepted && distinctRange values values[index] 0 index.val)::tail)) := by
  have copying:=copy_executes 32 29 20 2 (by decide) (by decide) (by decide) store (work 2 (by decide) (by decide))
  rw [budget,e20,List.append_nil] at copying
  let ready:=Function.update store 20 (store 29)
  have readyWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : ready r=[]:=by
    have n20 : r≠20:=by intro eq;subst r;norm_num at small
    simp [ready,n20,work r small ne]
  obtain ⟨loopTime,loopBound,loopRun⟩:=distinctLoop_executes ready accepted tail
    (by simp [ready,status]) readyWork (by simp [ready,e19]) values 0 index.val (by have:=index.isLt;omega)
    suffix (by simp [ready,source]) (by simp [ready,e18]) values[index]
    (by simp [ready,currentCode]) (store 29) (by simp [ready]) budget
  let checked:=distinctLoopStore ready accepted tail values values[index] 0 index.val
  have unary : checked 18=List.replicate index.val true:=by simp [checked,distinctLoopStore,ready,e18]
  have clearing:=clear_executes (18:Fin 35) checked
  rw [unary,List.length_replicate] at clearing
  have final : Function.update checked 18 []=
      Function.update store 1 ((accepted && distinctRange values values[index] 0 index.val)::tail):=by
    funext r
    by_cases r1 : r=1 <;> by_cases r18 : r=18 <;> by_cases r20 : r=20 <;>
      simp [checked,distinctLoopStore,ready,r1,r18,r20,e18,e20]
  rw [final] at clearing
  have count:=node_sequence_count_le values
  have member:=node_sequence_member_le values values[index] (List.getElem_mem index.isLt)
  have indexBound : index.val≤(store 17).length:=by rw [source,List.length_append];have:=index.isLt;omega
  have selectedLength : (store 28).length≤(store 17).length:=by rw [currentCode,source,List.length_append];omega
  have readSource : ready 17=store 17:=by simp [ready]
  have readCurrent : ready 28=store 28:=by simp [ready]
  rw [readSource,readCurrent] at loopBound
  let S:=(store 17).length+1
  have spos : 1≤S:=by dsimp only [S];omega
  have base : (store 17).length+(store 28).length+1≤2*S:=by dsimp only [S];omega
  have indexS : index.val≤S:=by dsimp only [S];omega
  have loopLimit : loopTime≤160000*S^5+2*S+1:=by
    have leading : index.val*(10000*((store 17).length+(store 28).length+1)^4+2)+1≤
        S*(10000*(2*S)^4+2)+1:=by gcongr
    have expanded : S*(10000*(2*S)^4+2)+1=160000*S^5+2*S+1:=by ring
    omega
  have linear : S≤S^5:=Nat.le_self_pow (by decide) _
  have one : 1≤S^5:=Nat.one_le_pow _ _ spos
  exact ⟨5*index.val+2+1+(loopTime+1+(index.val+1)),by change _≤180000*S^5;omega,
    copying.sequence (loopRun.sequence clearing)⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def distinctAtRoutine : Routine 33:=sequence (mapRegisters nodeAtReadRoles DagParser.preservingNodeRead)
  (sequence distinctPreviousRoutine (sequence (clear 28) (pushBit 29 true)))
def distinctAtStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (index : Fin values.length) : Store 33:=
  Function.update (Function.update store 1 ((accepted && distinctRange values values[index] 0 index.val)::tail))
    29 (true::store 29)
theorem distinctAt_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[]) (e28 : store 28=[])
    (values : List Executable.Node) (index : Fin values.length)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (budget : (store 29).length=index.val) :
    ∃ time ≤ 200000*((store 17).length+1)^5,
      Executes distinctAtRoutine store time (distinctAtStore store accepted tail values index) := by
  let localStore : Store 18:=store ∘ nodeAtReadRoles
  have localWork (r : Fin 17) (ne : r≠1) : localStore (DagParser.nodeRoles r)=[]:=by
    have small : r.val<18:=by have:=r.isLt;omega
    have rsmall : (nodeAtReadRoles (DagParser.nodeRoles r)).val<17:=by simp [nodeAtReadRoles,DagParser.nodeRoles,small]
    have rne : nodeAtReadRoles (DagParser.nodeRoles r)≠1:=by
      intro eq;apply ne;apply Fin.ext
      simpa [nodeAtReadRoles,small,DagParser.nodeRoles] using congrArg (fun r:Fin 35=>r.val) eq
    exact work _ rsmall rne
  obtain ⟨readTime,readBound,readRun⟩:=DagParser.preservingNodeRead_get localStore accepted tail
    (by simp [localStore,nodeAtReadRoles,status]) localWork
    (by simp [localStore,nodeAtReadRoles,e28]) values index suffix
    (by simp [localStore,nodeAtReadRoles,source]) (by simp [localStore,nodeAtReadRoles,budget])
  let selected:=Function.update store 28 (Encoding.node.encode values[index])
  have reading : Executes (mapRegisters nodeAtReadRoles DagParser.preservingNodeRead) store readTime selected:=by
    apply relocate_executes_frame DagParser.preservingNodeRead nodeAtReadRoles store selected localStore
      (Function.update localStore 19 (Encoding.node.encode values[index])) readTime rfl _ _ readRun
    · intro r;fin_cases r <;> simp [selected,localStore,nodeAtReadRoles]
    · intro r outside
      have n28 : r≠28:=by intro eq;subst r;exact outside 19 rfl
      simp [selected,n28]
  have selectedWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : selected r=[]:=by
    have n28 : r≠28:=by intro eq;subst r;norm_num at small
    simp [selected,n28,work r small ne]
  obtain ⟨checkTime,checkBound,checking⟩:=distinctPrevious_executes selected accepted tail
    (by simp [selected,status]) selectedWork (by simp [selected,e18]) (by simp [selected,e19])
    (by simp [selected,e20]) values index suffix (by simp [selected,source])
    (by simp [selected,budget]) (by simp [selected])
  let checked:=Function.update selected 1 ((accepted && distinctRange values values[index] 0 index.val)::tail)
  have clearing:=clear_executes (28:Fin 35) checked
  have checkedCode : checked 28=Encoding.node.encode values[index]:=by simp [checked,selected]
  rw [checkedCode] at clearing
  let cleaned:=Function.update checked 28 []
  have pushing:=pushBit_executes (29:Fin 35) true cleaned
  have final : Function.update cleaned 29 (true::cleaned 29)=distinctAtStore store accepted tail values index:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r28 : r=28 <;> by_cases r29 : r=29 <;>
      simp [distinctAtStore,cleaned,checked,selected,r1,r28,r29,e28]
  rw [final] at pushing
  have readSource : localStore 17=store 17:=by simp [localStore,nodeAtReadRoles]
  have readIndex : (localStore 18).length=index.val:=by simp [localStore,nodeAtReadRoles,budget]
  rw [readSource,readIndex] at readBound
  have checkSource : selected 17=store 17:=by simp [selected]
  rw [checkSource] at checkBound
  have count:=node_sequence_count_le values
  have member:=node_sequence_member_le values values[index] (List.getElem_mem index.isLt)
  have indexBound : index.val≤(store 17).length:=by rw [source,List.length_append];have:=index.isLt;omega
  have nodeLength : (Encoding.node.encode values[index]).length≤(store 17).length:=by rw [source,List.length_append];omega
  let S:=(store 17).length+1
  have spos : 1≤S:=by dsimp only [S];omega
  have factor : 2*index.val+3≤3*S:=by dsimp only [S];omega
  have readLimit : readTime≤6100*S^4+14:=by
    have leading : (2*index.val+3)*2029*((store 17).length+1)^3≤6087*S^4:=by
      calc
        _≤(3*S)*2029*S^3:=by gcongr
        _=6087*S^4:=by ring
    have linear : S≤S^4:=Nat.le_self_pow (by decide) _
    dsimp only [S] at leading linear ⊢
    omega
  have fourth : S^4≤S^5:=Nat.pow_le_pow_right spos (by decide)
  have linear : S≤S^5:=Nat.le_self_pow (by decide) _
  have one : 1≤S^5:=Nat.one_le_pow _ _ spos
  refine ⟨readTime+1+(checkTime+1+((Encoding.node.encode values[index]).length+1+1+1)),?_,
    reading.sequence (checking.sequence (clearing.sequence pushing))⟩
  change _≤200000*S^5
  dsimp only [S] at *
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def distinctAllRange (values : List Executable.Node) : Nat → Nat → Bool
  | _,0=>true
  | start,count+1=>distinctRange values (values[start]?.getD default) 0 start && distinctAllRange values (start+1) count
def distinctAllLoopStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (start count : Nat) : Store 33:=
  Function.update (Function.update (Function.update store 27 []) 29 (List.replicate count true++store 29))
    1 ((accepted && distinctAllRange values start count)::tail)
theorem distinctAllLoop_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[]) (e28 : store 28=[])
    (values : List Executable.Node) (start count : Nat) (inside : start+count≤values.length)
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (budget : (store 29).length=start)
    (bits : List Bool) (counter : store 27=bits) (countEq : bits.length=count) :
    ∃ time ≤ count*(200000*((store 17).length+1)^5+2)+1,
      Executes (forEach 27 distinctAtRoutine) store time (distinctAllLoopStore store accepted tail values start count) := by
  induction count generalizing store accepted start bits with
  | zero=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 27=[]:=counter.trans emptyBits
    obtain ⟨ran,halted⟩:=repeat_empty (27:Fin 35) distinctAtRoutine store empty
    have same : distinctAllLoopStore store accepted tail values start 0=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r27 : r=27 <;> by_cases r29 : r=29 <;>
        simp [distinctAllLoopStore,distinctAllRange,r1,r27,r29,status,empty]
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
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=distinctAt_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e18]) (by simp [consumed,e19])
        (by simp [consumed,e20]) (by simp [consumed,e28]) values index suffix
        (by simp [consumed,source]) (by simp [consumed,index,budget])
      let middle:=distinctAtStore consumed accepted tail values index
      let nextAccepted:=accepted && distinctRange values values[index] 0 start
      have middleWork (r : Fin 35) (small : r.val<17) (ne : r≠1) : middle r=[]:=by
        have n29 : r≠29:=by intro eq;subst r;norm_num at small
        simp [middle,distinctAtStore,ne,n29,consumedWork r small ne]
      have sourceSame : middle 17=store 17:=by simp [middle,distinctAtStore,consumed]
      have nextStatus : middle 1=nextAccepted::tail:=by simp [middle,distinctAtStore,nextAccepted,index]
      have next18 : middle 18=[]:=by simp [middle,distinctAtStore,consumed,e18]
      have next19 : middle 19=[]:=by simp [middle,distinctAtStore,consumed,e19]
      have next20 : middle 20=[]:=by simp [middle,distinctAtStore,consumed,e20]
      have next28 : middle 28=[]:=by simp [middle,distinctAtStore,consumed,e28]
      have nextBudget : (middle 29).length=start+1:=by simp [middle,distinctAtStore,consumed,budget]
      have nextCounter : middle 27=bits:=by simp [middle,distinctAtStore,consumed]
      have nextCount : bits.length=count:=by simpa using countEq
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted nextStatus
        middleWork next18 next19 next20 next28 (start+1) (by omega) (sourceSame.trans source) nextBudget bits nextCounter nextCount
      have firstRun:=repeat_iteration (27:Fin 35) distinctAtRoutine store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have selected : values[index]=values[start]?.getD default:=by simp [index,indexBound]
      have final : distinctAllLoopStore middle nextAccepted tail values (start+1) count=
          distinctAllLoopStore store accepted tail values start (count+1):=by
        funext r
        by_cases r1 : r=1
        · subst r;simp [distinctAllLoopStore,distinctAllRange,nextAccepted,selected,Bool.and_assoc]
        · by_cases r27 : r=27
          · subst r;simp [distinctAllLoopStore]
          · by_cases r29 : r=29
            · subst r;simp [distinctAllLoopStore,middle,distinctAtStore,consumed,List.replicate_succ',List.append_assoc]
            · simp [distinctAllLoopStore,middle,distinctAtStore,consumed,r1,r27,r29]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have inputSame : consumed 17=store 17:=by simp [consumed]
        rw [inputSame] at bodyBound
        rw [sourceSame] at tailBound
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
def distinctAllFromCount : Routine 33:=sequence (forEach 27 distinctAtRoutine) (clear 29)
theorem distinctAllFromCount_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (values : List Executable.Node) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (counter : (store 27).length=values.length) :
    ∃ time ≤ 210000*((store 17).length+1)^6,
      Executes distinctAllFromCount store time
        (Function.update (Function.update store 27 []) 1 ((accepted && distinctAllRange values 0 values.length)::tail)) := by
  obtain ⟨loopTime,loopBound,loopRun⟩:=distinctAllLoop_executes store accepted tail status work e18 e19 e20 e28
    values 0 values.length (by omega) suffix source (by simp [e29]) (store 27) rfl counter
  let checked:=distinctAllLoopStore store accepted tail values 0 values.length
  have unary : checked 29=List.replicate values.length true:=by simp [checked,distinctAllLoopStore,e29]
  have clearing:=clear_executes (29:Fin 35) checked
  rw [unary,List.length_replicate] at clearing
  have final : Function.update checked 29 []=
      Function.update (Function.update store 27 []) 1 ((accepted && distinctAllRange values 0 values.length)::tail):=by
    funext r
    by_cases r1 : r=1 <;> by_cases r27 : r=27 <;> by_cases r29 : r=29 <;>
      simp [checked,distinctAllLoopStore,r1,r27,r29,e29]
  rw [final] at clearing
  have count:=node_sequence_count_le values
  have nodesBound : values.length≤(store 17).length:=by rw [source,List.length_append];omega
  let S:=(store 17).length+1
  have positiveS : 1≤S:=by dsimp only [S];omega
  have nodesS : values.length≤S:=by dsimp only [S];omega
  have loopLimit : loopTime≤200000*S^6+2*S+1:=by
    have upper : loopTime≤S*(200000*S^5+2)+1:=loopBound.trans (by gcongr)
    nlinarith [show S*S^5=S^6 by ring]
  have linear : S≤S^6:=Nat.le_self_pow (by decide) _
  have one : 1≤S^6:=Nat.one_le_pow _ _ positiveS
  exact ⟨loopTime+1+(values.length+1),by change _≤210000*S^6;omega,loopRun.sequence clearing⟩
end Counting.StackMachine.DagValidation
end


