-- Prove2me | Definitions.hex_f3.hex_17.Def_ADDN_A03_043
-- name    : ADDN_A03_043
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:50:32.471154+00:00
-- url     : https://prove2.me/theorems/f31706e5-264b-5645-8ce0-d4e9c7443c94
-- title:
--   ADDN library part A03_043
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackLexStep`, `Counting.StackRealizabilityLevelLoop`, `Counting.StackRealizabilityLevelPrefix`, `Counting.StackRealizabilityLevelPreserved`, `Counting.StackRealizabilityMaskSpec`, `Counting.RealizabilityMaskValuesSpec`, `Counting.StackRealizabilityInitialItem`, `Counting.StackRealizabilityInitialSpec`, `Counting.StackRealizabilityInitialLoop`, `Counting.StackRealizabilityLevelVisible`, `Counting.NetworkVistaSenderLayout` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A02_021`, `Definitions.Def_ADDN_A02_027`, `Definitions.Def_ADDN_A02_045`, `Definitions.Def_ADDN_A02_049`, `Definitions.Def_ADDN_A02_062`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_20.hex_40.Def_ADDN_A02_021
import Definitions.hex_54.hex_80.Def_ADDN_A02_027
import Definitions.hex_39.hex_59.Def_ADDN_A02_045
import Definitions.hex_1b.hex_2e.Def_ADDN_A02_049
import Definitions.hex_aa.hex_e4.Def_ADDN_A02_062

section
namespace Counting.StackMachine.Lexicographic
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def stateStore (store : Store 14) (value : LexState) : Store 14 :=
  Function.update (Function.update (Function.update (Function.update store
    10 (Encoding.sequence Encoding.natural value.left))
    11 (Encoding.sequence Encoding.natural value.right)) 2 [value.unresolved]) 3 [value.answer]
def streamStep : Routine 14 :=
  branchNonempty 10 (branchNonempty 11 readPair shortRight) (skip 14)
def streamStepCost (value : LexState) : Nat :=
  match value.left,value.right with
  | [],_ => 1
  | _::_,[] => (Encoding.sequence Encoding.natural value.left).length+
      (if value.unresolved then 18 else 9)
  | a::_,b::_ => readPairCost a b value.unresolved+6
private theorem branchNonempty_nonempty {registers : Nat} (source : Fin (registers+2))
    (yes no : Routine registers) (store result : Store registers) (time : Nat)
    (nonempty : store source≠[]) (executed : Executes yes store time result) :
    Executes (branchNonempty source yes no) store (time+3) result := by
  cases h : store source with
  | nil => exact False.elim (nonempty h)
  | cons bit rest => exact branchNonempty_cons source yes no store result bit rest time h executed
private theorem encoded_cons_nonempty (head : Nat) (tail : List Nat) :
    Encoding.sequence Encoding.natural (head::tail)≠[] := by
  intro empty
  have lengths := congrArg List.length empty
  simp only [Encoding.sequence,List.length_append,Encoding.natural,Encoding.frame_length,List.length_nil] at lengths
  omega
theorem streamStep_executes (store : Store 14) (value : LexState)
    (empty : ∀ r : Fin 16,r=0 ∨ r=1 ∨ (4≤ r.val ∧ r.val≤9) ∨ r=12 → store r=[]) :
    Executes streamStep (stateStore store value) (streamStepCost value) (stateStore store value.advance) := by
  rcases value with ⟨left,right,unresolved,answer⟩
  cases left with
  | nil =>
    exact branchNonempty_empty (10:Fin 16) (branchNonempty 11 readPair shortRight) (skip 14)
      _ _ 0 (by simp [stateStore,Encoding.sequence]) (skip_executes _)
  | cons a left =>
    have firstNonempty : stateStore store ⟨a::left,right,unresolved,answer⟩ 10≠[] := by
      simpa [stateStore] using encoded_cons_nonempty a left
    cases right with
    | nil =>
      have short := shortRight_executes (stateStore store ⟨a::left,[],unresolved,answer⟩) unresolved answer
        (by simp [stateStore]) (by simp [stateStore])
      have final : shortResult (stateStore store ⟨a::left,[],unresolved,answer⟩) unresolved answer=
          stateStore store (LexState.advance ⟨a::left,[],unresolved,answer⟩) := by
        funext r
        fin_cases r <;> simp [shortResult,stateStore,LexState.advance,Encoding.sequence]
      rw [final] at short
      have choose := branchNonempty_empty (11:Fin 16) readPair shortRight _ _ _
        (by simp [stateStore,Encoding.sequence]) short
      have outer := branchNonempty_nonempty (10:Fin 16) (branchNonempty 11 readPair shortRight) (skip 14)
        _ _ _ firstNonempty choose
      convert outer using 1 <;> first | rfl | (cases unresolved <;> simp [streamStepCost,stateStore] <;> omega)
    | cons b right =>
      have compare := readPair_executes (stateStore store ⟨a::left,b::right,unresolved,answer⟩) a b
        (Encoding.sequence Encoding.natural left) (Encoding.sequence Encoding.natural right) unresolved answer
        (by simp [stateStore,Encoding.sequence]) (by simp [stateStore,Encoding.sequence])
        (by simp [stateStore]) (by simp [stateStore]) (by
          intro r allowed
          fin_cases r <;> simp_all [stateStore])
      have final : readPairResult (stateStore store ⟨a::left,b::right,unresolved,answer⟩)
          a b (Encoding.sequence Encoding.natural left) (Encoding.sequence Encoding.natural right) unresolved answer=
          stateStore store (LexState.advance ⟨a::left,b::right,unresolved,answer⟩) := by
        funext r
        fin_cases r <;> simp [readPairResult,stateStore,LexState.advance]
      rw [final] at compare
      have secondNonempty : stateStore store ⟨a::left,b::right,unresolved,answer⟩ 11≠[] := by
        simpa [stateStore] using encoded_cons_nonempty b right
      have choose := branchNonempty_nonempty (11:Fin 16) readPair shortRight _ _ _ secondNonempty compare
      have outer := branchNonempty_nonempty (10:Fin 16) (branchNonempty 11 readPair shortRight) (skip 14)
        _ _ _ firstNonempty choose
      convert outer using 1 <;> rfl
theorem streamStepCost_le (value : LexState) : streamStepCost value≤60*(value.encodedLength+1) := by
  rcases value with ⟨left,right,unresolved,answer⟩
  cases left with
  | nil => simp [streamStepCost,LexState.encodedLength];omega
  | cons a left =>
    cases right with
    | nil => cases unresolved <;> simp [streamStepCost,LexState.encodedLength,Encoding.sequence] <;> omega
    | cons b right =>
      have bound := readPairCost_le a b unresolved
      simp only [streamStepCost,LexState.encodedLength,Encoding.sequence,List.length_append,
        Encoding.natural,Encoding.frame_length]
      omega
end Counting.StackMachine.Lexicographic
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def levelLoopStore (store : Store 25) (nodes : List Executable.Node) (target start total : Nat)
    (values : List Nat) (suffix : List Bool) : Store 25:=
  Function.update (Function.update (Function.update (Function.update store 23 []) 20 suffix)
    21 (total+levelRangeSum nodes target start values).bits)
      18 (List.replicate values.length true++store 18)
theorem levelLoop_executes (store : Store 25) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 27,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e26 : store 26=[])
    (nodes : List Executable.Node) (start : Nat) (values : List Nat) (inside : start+values.length ≤ nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (indexCounter : (store 18).length=start)
    (target total : Nat) (level : store 22=target.bits) (e25 : store 25=[])
    (accumulator : store 21=total.bits)
    (suffix : List Bool) (input : store 20=Encoding.sequence Encoding.natural values++suffix)
    (bits : List Bool) (counter : store 23=bits) (countEq : bits.length=values.length) :
    ∃ time ≤ values.length*(8000*((store 17).length+(store 20).length+total.size+
        target.size+1)^4+2)+1,
      Executes (forEach 23 levelItem) store time (levelLoopStore store nodes target start total values suffix):=by
  induction values generalizing store start total bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 23=[]:=counter.trans emptyBits
    have source : store 20=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (23:Fin 27) levelItem store empty
    have final : levelLoopStore store nodes target start total [] suffix=store:=by
      funext r
      by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r21 : r=21 <;>
        by_cases r23 : r=23 <;>
        simp [levelLoopStore,levelRangeSum,r18,r20,r21,r23,empty,source,accumulator]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons value values ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      have indexBound : start<nodes.length:=by simp only [List.length_cons] at inside;omega
      let index : Fin nodes.length:=⟨start,indexBound⟩
      let consumed:=Function.update store 23 bits
      let remaining:=Encoding.sequence Encoding.natural values++suffix
      have consumedWork (r : Fin 27) (small : r.val<17) (different : r≠1) : consumed r=[]:=by
        have n23 : r≠23:=by intro same;subst r;norm_num at small
        simp [consumed,n23,work r small different]
      have headInput : consumed 20=Encoding.natural.encode value++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (20:Fin 27)≠23),
          Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=levelItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e19])
        (by simp [consumed,e24]) (by simp [consumed,e26]) nodes index nodeSuffix
        (by simp [consumed,nodeInput]) (by simp [consumed,index,indexCounter]) target total value
        (by simp [consumed,level]) (by simp [consumed,e25]) (by simp [consumed,accumulator]) remaining headInput
      let middle:=levelItemStore consumed nodes[index] target total value remaining
      let nextTotal:=total+levelContribution nodes[index] target value
      have middleWork (r : Fin 27) (small : r.val<17) (different : r≠1) : middle r=[]:=by
        have n18 : r≠18:=by intro same;subst r;norm_num at small
        have n20 : r≠20:=by intro same;subst r;norm_num at small
        have n21 : r≠21:=by intro same;subst r;norm_num at small
        simp [middle,levelItemStore,n18,n20,n21,consumedWork r small different]
      have sourceSame : middle 17=store 17:=by simp [middle,levelItemStore,consumed]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle
        (by simp [middle,levelItemStore,consumed,status]) middleWork
        (by simp [middle,levelItemStore,consumed,e19]) (by simp [middle,levelItemStore,consumed,e24])
        (by simp [middle,levelItemStore,consumed,e26]) (start+1) (by simp only [List.length_cons] at inside;omega)
        (sourceSame.trans nodeInput) (by simp [middle,levelItemStore,consumed,indexCounter])
        nextTotal (by simp [middle,levelItemStore,consumed,level])
        (by simp [middle,levelItemStore,consumed,e25]) (by simp [middle,levelItemStore,nextTotal])
        (by simp [middle,levelItemStore,remaining]) bits
        (by simp [middle,levelItemStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (23:Fin 27) levelItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have selected : nodes[index]=nodes[start]?.getD default:=by simp [index,indexBound]
      have final : levelLoopStore middle nodes target (start+1) nextTotal values suffix=
          levelLoopStore store nodes target start total (value::values) suffix:=by
        funext r
        by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r21 : r=21 <;> by_cases r23 : r=23 <;>
          simp [levelLoopStore,levelRangeSum,middle,levelItemStore,consumed,nextTotal,selected,
            r18,r20,r21,r23,Nat.add_assoc,List.replicate_succ',List.append_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have nodeSame : consumed 17=store 17:=by simp [consumed]
        have weightSame : consumed 20=store 20:=by simp [consumed]
        rw [nodeSame,weightSame] at bodyBound
        rw [sourceSame] at tailBound
        have sourceSize : (middle 20).length+nextTotal.size ≤ (store 20).length+total.size:=by
          have sizeBound:=level_total_size nodes[index] target total value
          rw [input]
          simp only [middle,levelItemStore,Function.update_of_ne (by decide : (20:Fin 27)≠18),
            Function.update_of_ne (by decide : (20:Fin 27)≠21),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append,Encoding.natural_length]
          dsimp only [nextTotal]
          omega
        have tailLimit : tailTime ≤ values.length*(8000*
            ((store 17).length+(store 20).length+total.size+target.size+1)^4+2)+1:=by
          apply tailBound.trans
          have totalSize : (store 17).length+(middle 20).length+nextTotal.size+target.size+1 ≤
              (store 17).length+(store 20).length+total.size+target.size+1:=by omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left totalSize 4)) 2)) 1
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def levelNodeHeaderRoles : FullListWorkspace 10:=⟨![17,1,0,2,23,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def levelWeightHeaderRoles : FullListWorkspace 10:=⟨![20,1,0,2,26,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def levelPrefix : Routine 25:=sequence (readListHeader 10 levelNodeHeaderRoles)
  (sequence (readListHeader 10 levelWeightHeaderRoles)
    (sequence (clear 26) (sequence (forEach 23 levelItem) (clear 18))))
def levelPrefixStore (store : Store 25) (nodes : List Executable.Node) (values : List Nat)
    (target total : Nat) (nodeSuffix weightSuffix : List Bool) : Store 25:=
  Function.update (Function.update (Function.update store
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
    21 (total+levelRangeSum nodes target 0 values).bits
theorem levelPrefix_executes (store : Store 25) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 27,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e23 : store 23=[]) (e24 : store 24=[]) (e26 : store 26=[])
    (nodes : List Executable.Node) (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 17=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 20=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target total : Nat) (level : store 22=target.bits) (e25 : store 25=[]) (accumulator : store 21=total.bits) :
    ∃ time ≤ 13000*((store 17).length+(store 20).length+total.size+target.size+1)^5,
      Executes levelPrefix store time (levelPrefixStore store nodes values target total nodeSuffix weightSuffix):=by
  have nodePositive (node : Executable.Node) : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have countPositive (value : Nat) : 0<(Encoding.natural.encode value).length:=by simp only [Encoding.natural_length];omega
  have nodeWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (levelNodeHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [levelNodeHeaderRoles,work,e23]
  obtain ⟨nodeTime,nodeBound,nodeRead⟩:=readListHeader_canonical 10 levelNodeHeaderRoles store accepted tail
    status nodeWork Encoding.node nodePositive nodes nodeSuffix nodeInput
  let nodeReady:=Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes++nodeSuffix))
    23 (List.replicate nodes.length true)
  have weightWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      nodeReady (levelWeightHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [nodeReady,levelWeightHeaderRoles,work,e26]
  obtain ⟨weightTime,weightBound,weightRead⟩:=readListHeader_canonical 10 levelWeightHeaderRoles nodeReady accepted tail
    (by simp [levelWeightHeaderRoles,nodeReady,status]) weightWork Encoding.natural countPositive values weightSuffix
    (by simp [levelWeightHeaderRoles,nodeReady,weightInput])
  let bothReady:=Function.update (Function.update nodeReady 20 (Encoding.sequence Encoding.natural values++weightSuffix))
    26 (List.replicate values.length true)
  have clearing:=clear_executes (26:Fin 27) bothReady
  have countAt : bothReady 26=List.replicate values.length true:=by simp [bothReady]
  rw [countAt,List.length_replicate] at clearing
  let ready:=Function.update bothReady 26 []
  have readyWork (r : Fin 27) (small : r.val<17) (different : r≠1) : ready r=[]:=by
    have n17 : r≠17:=by intro same;subst r;norm_num at small
    have n20 : r≠20:=by intro same;subst r;norm_num at small
    have n23 : r≠23:=by intro same;subst r;norm_num at small
    have n26 : r≠26:=by intro same;subst r;norm_num at small
    simp [ready,bothReady,nodeReady,n17,n20,n23,n26,work r small different]
  obtain ⟨loopTime,loopBound,loopRun⟩:=levelLoop_executes ready accepted tail
    (by simp [ready,bothReady,nodeReady,status]) readyWork
    (by simp [ready,bothReady,nodeReady,e19]) (by simp [ready,bothReady,nodeReady,e24]) (by simp [ready])
    nodes 0 values (by omega) nodeSuffix (by simp [ready,bothReady,nodeReady])
    (by simp [ready,bothReady,nodeReady,e18]) target total
    (by simp [ready,bothReady,nodeReady,level]) (by simp [ready,bothReady,nodeReady,e25])
    (by simp [ready,bothReady,nodeReady,accumulator])
    weightSuffix (by simp [ready,bothReady]) (List.replicate nodes.length true)
    (by simp [ready,bothReady,nodeReady]) (by simp [length])
  let scanned:=levelLoopStore ready nodes target 0 total values weightSuffix
  have clearIndex:=clear_executes (18:Fin 27) scanned
  have indexAt : scanned 18=List.replicate values.length true:=by
    simp [scanned,levelLoopStore,ready,bothReady,nodeReady,e18]
  rw [indexAt,List.length_replicate] at clearIndex
  have final : Function.update scanned 18 []=levelPrefixStore store nodes values target total nodeSuffix weightSuffix:=by
    funext r
    fin_cases r <;> simp [scanned,levelLoopStore,ready,bothReady,nodeReady,levelPrefixStore,e18,e23,e26]
  rw [final] at clearIndex
  have nodeShorter : (ready 17).length≤(store 17).length:=by
    rw [nodeInput]
    change (Encoding.sequence Encoding.node nodes++nodeSuffix).length≤
      ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append];omega
  have weightShorter : (ready 20).length≤(store 20).length:=by
    rw [weightInput]
    change (Encoding.sequence Encoding.natural values++weightSuffix).length≤
      ((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++weightSuffix).length
    simp only [List.length_append];omega
  have countBound : values.length≤(store 17).length:=by
    have count:=DagValidation.node_sequence_count_le nodes
    rw [nodeInput]
    change values.length≤((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append];omega
  let S:=(store 17).length+(store 20).length+total.size+target.size+1
  have positive : 1≤ S:=by dsimp only [S];omega
  have countS : values.length≤ S:=by dsimp only [S];omega
  have readNode : nodeTime≤1820*S^3:=by apply nodeBound.trans;gcongr;change (store 17).length+1≤ S;dsimp only [S];omega
  have readWeight : weightTime≤1820*S^3:=by apply weightBound.trans;gcongr;change (store 20).length+1≤ S;dsimp only [S];omega
  have inputS : (ready 17).length+(ready 20).length+total.size+target.size+1≤ S:=by dsimp only [S];omega
  have loopLimit : loopTime≤8000*S^5+2*S+1:=by
    have bound : loopTime≤ S*(8000*S^4+2)+1:=loopBound.trans (by gcongr)
    nlinarith
  have cube : S^3≤ S^5:=Nat.pow_le_pow_right positive (by decide)
  have linear : S≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^5:=Nat.one_le_pow _ _ positive
  exact ⟨_,by change _≤13000*S^5;omega,
    nodeRead.sequence (weightRead.sequence (clearing.sequence (loopRun.sequence clearIndex)))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def levelPassRoles : Fin 27 ↪ Fin 36 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b same;apply Fin.ext;exact congrArg (fun r : Fin 36 => r.val) same
def levelPassBody : Routine 34 := mapRegisters levelPassRoles levelPrefix
def levelPreserved : Routine 34 := preservedPass levelPassBody
theorem levelPreserved_executes (store : Store 34) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e17 : store 17=[]) (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e26 : store 26=[]) (e33 : store 33=[])
    (nodes : List Executable.Node) (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 34=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 35=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target total : Nat) (level : store 22=target.bits) (e25 : store 25=[])
    (accumulator : store 21=total.bits) :
    ∃ time ≤ 15000*((store 34).length+(store 35).length+total.size+target.size+1)^5,
      Executes levelPreserved store time
        (Function.update store 21 (total+levelRangeSum nodes target 0 values).bits) := by
  let prepared := preparedPassStore store
  let localStore : Store 25 := prepared ∘ levelPassRoles
  have localWork (r : Fin 27) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    have n17 : levelPassRoles r≠17 := by
      intro same
      have equal := congrArg (fun r : Fin 36 => r.val) same
      change r.val=17 at equal
      omega
    have n20 : levelPassRoles r≠20 := by
      intro same
      have equal := congrArg (fun r : Fin 36 => r.val) same
      change r.val=20 at equal
      omega
    have ne1 : levelPassRoles r≠1 := by
      intro same
      apply different
      apply Fin.ext
      exact congrArg (fun r : Fin 36 => r.val) same
    have actual := work (levelPassRoles r) small ne1
    simpa only [localStore,Function.comp_apply,prepared,preparedPassStore,
      Function.update_of_ne n20,Function.update_of_ne n17] using actual
  obtain ⟨time,bound,run⟩ := levelPrefix_executes localStore accepted tail
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using status) localWork
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using e18)
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using e19)
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using e23)
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using e24)
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using e26)
    nodes values length nodeSuffix weightSuffix
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using nodeInput)
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using weightInput)
    target total
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using level)
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using e25)
    (by simpa [localStore,prepared,preparedPassStore,levelPassRoles] using accumulator)
  let scanned := Function.update (Function.update (Function.update prepared
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
    21 (total+levelRangeSum nodes target 0 values).bits
  have scanRun : Executes levelPassBody prepared time scanned := by
    apply relocate_executes_frame levelPrefix levelPassRoles prepared scanned localStore _ time rfl _ _ run
    · intro r
      fin_cases r <;> simp [scanned,levelPrefixStore,localStore,levelPassRoles]
    · intro r outside
      have n17 : r≠17 := by intro same;subst r;exact outside 17 rfl
      have n20 : r≠20 := by intro same;subst r;exact outside 20 rfl
      have n21 : r≠21 := by intro same;subst r;exact outside 21 rfl
      simp [scanned,n17,n20,n21]
  have execution := preservedPass_executes levelPassBody store scanned time e17 e20 e33 scanRun
  have final : finishedPassStore scanned=Function.update store 21
      (total+levelRangeSum nodes target 0 values).bits := by
    funext r
    fin_cases r <;> simp [finishedPassStore,scanned,prepared,preparedPassStore,e17,e20]
  rw [final] at execution
  have nodeLimit : (scanned 17).length ≤ (store 34).length := by
    simp only [scanned,Function.update_of_ne (by decide : (17:Fin 36)≠21),
      Function.update_of_ne (by decide : (17:Fin 36)≠20),Function.update_self,nodeInput]
    change (Encoding.sequence Encoding.node nodes++nodeSuffix).length ≤
      ((Encoding.natural.encode nodes.length++Encoding.sequence Encoding.node nodes)++nodeSuffix).length
    simp only [List.length_append]
    omega
  have weightLimit : (scanned 20).length ≤ (store 35).length := by
    simp [scanned,weightInput]
  change time ≤ 13000*((store 34).length+(store 35).length+total.size+target.size+1)^5 at bound
  let S := (store 34).length+(store 35).length+total.size+target.size+1
  have linear : S ≤ S^5 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 15000*S^5;dsimp only [S] at linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open RealizabilityVerifier
theorem nodeMask_bitAt (vista : Executable.Vista) (predicate : Executable.Node → Bool)
    (slot : CompactGraph.Slot vista) :
    BitGraph.bitAt (vista.nodes.toList.map predicate++[false]) slot.val=
      (decide (slot.val<vista.nodes.size) && predicate (vista.node slot.val)):=by
  by_cases inside : slot.val<vista.nodes.size
  · unfold BitGraph.bitAt
    rw [List.getElem?_append_left (by simpa using inside),List.getElem?_map]
    simp [Executable.Vista.node,inside]
  · have last : slot.val=vista.nodes.size:=by have bound:=slot.isLt;omega
    unfold BitGraph.bitAt
    rw [List.getElem?_append_right (by simp [last])]
    simp [last]
theorem maskSlots_old (vista : Executable.Vista) (round : Nat) (slot : CompactGraph.Slot vista) :
    BitGraph.bitAt (vista.nodes.toList.map (fun node=>decide (node.level=round))++[false]) slot.val=
      CompactGraph.isOld vista round slot:=by
  rw [nodeMask_bitAt]
  simp [CompactGraph.isOld]
theorem maskSlots_new (vista : Executable.Vista) (round : Nat) (slot : CompactGraph.Slot vista) :
    BitGraph.bitAt (vista.nodes.toList.map (fun node=>decide (node.level=round+1))++[false]) slot.val=
      CompactGraph.isNew vista round slot:=by
  rw [nodeMask_bitAt]
  simp [CompactGraph.isNew]
theorem maskSlots_degree (vista : Executable.Vista) (slot : CompactGraph.Slot vista) :
    BitGraph.bitAt (vista.nodes.toList.map (fun node=>decide (0<node.degree))++[false]) slot.val=
      decide (0<(vista.node slot.val).degree):=by
  rw [nodeMask_bitAt]
  by_cases inside : slot.val<vista.nodes.size
  · simp [inside]
  · have missing : vista.nodes[slot.val]?=none:=Array.getElem?_eq_none (by omega)
    simp [inside,Executable.Vista.node]
    rfl
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
open RealizabilityVerifier RealizabilityVerifier.CompactGraph
theorem vectorBits_eq_of_bitAt {size : Nat} (bits : List Bool) (field : Fin size → Bool)
    (length : bits.length=size) (values : ∀ j : Fin size,BitGraph.bitAt bits j.val=field j) :
    bits=vectorBits field := by
  apply List.ext_getElem (length.trans (vectorBits_length field).symm)
  intro i hi hj
  let j : Fin size := ⟨i,by omega⟩
  have same := values j
  rw [←bitAt_vectorBits field j] at same
  simpa only [BitGraph.bitAt,j,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem hj,Option.getD_some] using same
theorem maskSlots_old_values (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat) :
    vista.nodes.toList.map (fun node=>decide (node.level=r))++[false]=
      vectorBits (actualFields N vista weights r).isOld := by
  apply vectorBits_eq_of_bitAt
  · simp
  · exact maskSlots_old vista r
theorem maskSlots_new_values (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat) :
    vista.nodes.toList.map (fun node=>decide (node.level=r+1))++[false]=
      vectorBits (actualFields N vista weights r).isNew := by
  apply vectorBits_eq_of_bitAt
  · simp
  · exact maskSlots_new vista r
theorem maskSlots_degree_values (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat) :
    vista.nodes.toList.map (fun node=>decide (0<node.degree))++[false]=
      vectorBits (actualFields N vista weights r).degreePositive := by
  apply vectorBits_eq_of_bitAt
  · simp
  · exact maskSlots_degree vista
theorem maskSlots_outside_values (N : Nat) (vista : Executable.Vista) (weights : Array Nat) (r : Nat) :
    List.replicate vista.nodes.size false++[decide (0<hidden N vista weights r)]=
      vectorBits (actualFields N vista weights r).isOutside := by
  apply vectorBits_eq_of_bitAt
  · simp
  · intro j
    by_cases inside : j.val<vista.nodes.size
    · unfold BitGraph.bitAt
      rw [List.getElem?_append_left (by simpa using inside)]
      simp [inside,actualFields,isOutside,show j.val≠vista.nodes.size by omega]
    · have last : j.val=vista.nodes.size := by have := j.isLt;omega
      unfold BitGraph.bitAt
      rw [List.getElem?_append_right (by simp [last])]
      simp [last,actualFields,isOutside]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def initialMetadata : List (Fin 26):=[0,2,3,19]
def initialItem : Routine 24:=sequence initialHeader
  (sequence (ofProgram (unframeProgram 23 20 24 4))
    (sequence initialSum (sequence (clearRegisters initialMetadata) (pushBit 18 true))))
def initialContribution (node : Executable.Node) (leader : Bool) (value : Nat) : Nat:=
  if node.level=0 ∧ node.leader=leader then value else 0
def initialItemStore (store : Store 24) (node : Executable.Node) (leaders nonleaders value : Nat)
    (suffix : List Bool) : Store 24:=
  Function.update (Function.update (Function.update (Function.update store 20 suffix)
    21 (leaders+initialContribution node true value).bits)
    22 (nonleaders+initialContribution node false value).bits) 18 (true::store 18)
theorem initialItem_executes (store : Store 24) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 26,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (nodes : List Executable.Node) (index : Fin nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (counter : (store 18).length=index.val)
    (leaders nonleaders value : Nat) (first : store 21=leaders.bits) (second : store 22=nonleaders.bits)
    (suffix : List Bool) (input : store 20=Encoding.natural.encode value++suffix) :
    ∃ time ≤ 8000*((store 17).length+(store 20).length+leaders.size+nonleaders.size+1)^4,
      Executes initialItem store time (initialItemStore store nodes[index] leaders nonleaders value suffix):=by
  obtain ⟨headerTime,headerBound,headerRun⟩:=initialHeader_executes store accepted tail status work e19
    nodes index nodeSuffix nodeInput counter
  let node:=nodes[index]
  let parsed:=initialHeaderStore store node
  have parsing:=unframe_canonical_executes 23 20 24 4 (by decide) (by decide) (by decide)
    parsed value.bits suffix (by simp [parsed,initialHeaderStore,input,Encoding.natural])
    (by simp [parsed,initialHeaderStore,work])
  have outputEmpty : parsed 24=[]:=by simp [parsed,initialHeaderStore,e24]
  rw [outputEmpty,List.append_nil] at parsing
  let ready:=Function.update (Function.update parsed 20 suffix) 24 value.bits
  obtain ⟨sumTime,sumBound,sumRun⟩:=initialSum_executes ready node.level node.leader leaders nonleaders value
    (by simp [ready,parsed,initialHeaderStore]) (by simp [ready,parsed,initialHeaderStore])
    (by simp [ready,parsed,initialHeaderStore,first]) (by simp [ready,parsed,initialHeaderStore,second])
    (by simp [ready]) (by simp [ready,parsed,initialHeaderStore,work])
    (by simp [ready,parsed,initialHeaderStore,work]) (by simp [ready,parsed,initialHeaderStore,e25])
  let summed:=initialSumStore ready node.level node.leader leaders nonleaders value
  have metadata:=DagValidation.node_metadata_size_le node
  have suffixSize:=DagValidation.nodeSuffix_length_le node
  have codePositive : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have cleanupBound (r : Fin 26) (member : r∈initialMetadata) :
      (summed r).length≤(Encoding.node.encode node).length:=by
    simp only [initialMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl
    · change node.level.bits.length≤ _;rw [Encoding.bits_length];omega
    · change (DagValidation.parentCode node).bits.length≤ _;rw [Encoding.bits_length];omega
    · change (if node.level=0 then [] else [node.leader]).length≤ _
      split_ifs <;> simp only [List.length_nil,List.length_cons] <;> omega
    · exact suffixSize
  obtain ⟨clearTime,clearBound,clearing⟩:=DagValidation.clear_selected_executes initialMetadata summed
    (Encoding.node.encode node).length cleanupBound
  let cleaned:=clearedStore initialMetadata summed
  have pushing:=pushBit_executes (18:Fin 26) true cleaned
  have indexValue : cleaned 18=store 18:=by
    simp [cleaned,clearedStore,initialMetadata,summed,initialSumStore,ready,parsed,initialHeaderStore]
  rw [indexValue] at pushing
  have final : Function.update cleaned 18 (true::store 18)=initialItemStore store node leaders nonleaders value suffix:=by
    funext r
    fin_cases r <;> simp [cleaned,clearedStore,initialMetadata,summed,initialSumStore,ready,parsed,
      initialHeaderStore,initialItemStore,initialContribution,work,e19,e24]
  rw [final] at pushing
  have entryLength:=DagValidation.node_sequence_member_le nodes node (List.getElem_mem index.isLt)
  have nodeLength : (Encoding.node.encode node).length≤(store 17).length:=by rw [nodeInput,List.length_append];omega
  have valueLength : value.size≤(store 20).length:=by rw [input,List.length_append,Encoding.natural_length];omega
  let S:=(store 17).length+(store 20).length+leaders.size+nonleaders.size+1
  have headerLimit : headerTime≤7000*S^4:=by apply headerBound.trans;gcongr;dsimp only [S];omega
  have linear : S≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change clearTime≤4*((Encoding.node.encode node).length+2) at clearBound
  refine ⟨_,?_,headerRun.sequence (parsing.sequence (sumRun.sequence (clearing.sequence pushing)))⟩
  rw [Encoding.bits_length]
  change _≤8000*S^4
  dsimp only [S] at headerLimit linear one ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def initialRangeSum (nodes : List Executable.Node) (leader : Bool) : Nat → List Nat → Nat
  | _,[]=>0
  | start,value::values=>initialContribution (nodes[start]?.getD default) leader value+
      initialRangeSum nodes leader (start+1) values
theorem initial_totals_size (node : Executable.Node) (leaders nonleaders value : Nat) :
    (leaders+initialContribution node true value).size+
      (nonleaders+initialContribution node false value).size≤ leaders.size+nonleaders.size+value.size+1:=by
  have first:=nat_add_size_le leaders value
  have second:=nat_add_size_le nonleaders value
  by_cases level : node.level=0
  · cases label:node.leader <;> simp [initialContribution,level,label] <;> omega
  · simp only [initialContribution,level,false_and,if_false,Nat.add_zero]
    omega
theorem initialRangeSum_eq_map_range (nodes : List Executable.Node) (leader : Bool) (start : Nat)
    (values : List Nat) : initialRangeSum nodes leader start values=
      ((List.range values.length).map (fun offset=>
        initialContribution (nodes[start+offset]?.getD default) leader (values[offset]?.getD 0))).sum:=by
  induction values generalizing start with
  | nil=>simp [initialRangeSum]
  | cons value values ih=>
    rw [initialRangeSum,ih]
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,
      Nat.add_zero,List.getElem?_cons_zero,Option.getD_some]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro offset _
    simp only [Function.comp_apply,List.getElem?_cons_succ]
    rw [show start+1+offset=start+(offset+1) by omega]
theorem initialRangeSum_vista (vista : Executable.Vista) (weights : Array Nat) (leader : Bool)
    (length : weights.size=vista.nodes.size) :
    initialRangeSum vista.nodes.toList leader 0 weights.toList=
      RealizabilityVerifier.initialCount vista weights leader:=by
  rw [initialRangeSum_eq_map_range,RealizabilityVerifier.initialCount_scan]
  simp only [Array.length_toList,length,Nat.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index member
  have nodeInside : index<vista.nodes.size:=List.mem_range.mp member
  have weightInside : index<weights.size:=by omega
  have nodeList : index<vista.nodes.toList.length:=by simpa only [Array.length_toList] using nodeInside
  have weightList : index<weights.toList.length:=by simpa only [Array.length_toList] using weightInside
  simp only [initialContribution,List.getElem?_eq_getElem nodeList,List.getElem?_eq_getElem weightList,
    Option.getD_some,Array.getElem_toList,Executable.Vista.node,Array.getElem?_eq_getElem nodeInside,
    RealizabilityVerifier.weight,Array.getElem?_eq_getElem weightInside]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def initialLoopStore (store : Store 24) (nodes : List Executable.Node) (start leaders nonleaders : Nat)
    (values : List Nat) (suffix : List Bool) : Store 24:=
  Function.update (Function.update (Function.update (Function.update (Function.update store 23 []) 20 suffix)
    21 (leaders+initialRangeSum nodes true start values).bits)
    22 (nonleaders+initialRangeSum nodes false start values).bits)
      18 (List.replicate values.length true++store 18)
theorem initialLoop_executes (store : Store 24) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 26,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (nodes : List Executable.Node) (start : Nat) (values : List Nat) (inside : start+values.length≤ nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (indexCounter : (store 18).length=start)
    (leaders nonleaders : Nat) (first : store 21=leaders.bits) (second : store 22=nonleaders.bits)
    (suffix : List Bool) (input : store 20=Encoding.sequence Encoding.natural values++suffix)
    (bits : List Bool) (counter : store 23=bits) (countEq : bits.length=values.length) :
    ∃ time ≤ values.length*(8000*((store 17).length+(store 20).length+leaders.size+nonleaders.size+1)^4+2)+1,
      Executes (forEach 23 initialItem) store time (initialLoopStore store nodes start leaders nonleaders values suffix):=by
  induction values generalizing store start leaders nonleaders bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 23=[]:=counter.trans emptyBits
    have source : store 20=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (23:Fin 26) initialItem store empty
    have final : initialLoopStore store nodes start leaders nonleaders [] suffix=store:=by
      funext r
      by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r21 : r=21 <;>
        by_cases r22 : r=22 <;> by_cases r23 : r=23 <;>
        simp [initialLoopStore,initialRangeSum,r18,r20,r21,r22,r23,empty,source,first,second]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons value values ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      have indexBound : start<nodes.length:=by simp only [List.length_cons] at inside;omega
      let index : Fin nodes.length:=⟨start,indexBound⟩
      let consumed:=Function.update store 23 bits
      let remaining:=Encoding.sequence Encoding.natural values++suffix
      have consumedWork (r : Fin 26) (small : r.val<17) (different : r≠1) : consumed r=[]:=by
        have n23 : r≠23:=by intro same;subst r;norm_num at small
        simp [consumed,n23,work r small different]
      have headInput : consumed 20=Encoding.natural.encode value++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (20:Fin 26)≠23),
          Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=initialItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e19])
        (by simp [consumed,e24]) (by simp [consumed,e25]) nodes index nodeSuffix
        (by simp [consumed,nodeInput]) (by simp [consumed,index,indexCounter]) leaders nonleaders value
        (by simp [consumed,first]) (by simp [consumed,second]) remaining headInput
      let middle:=initialItemStore consumed nodes[index] leaders nonleaders value remaining
      let nextLeaders:=leaders+initialContribution nodes[index] true value
      let nextNonleaders:=nonleaders+initialContribution nodes[index] false value
      have middleWork (r : Fin 26) (small : r.val<17) (different : r≠1) : middle r=[]:=by
        have n18 : r≠18:=by intro same;subst r;norm_num at small
        have n20 : r≠20:=by intro same;subst r;norm_num at small
        have n21 : r≠21:=by intro same;subst r;norm_num at small
        have n22 : r≠22:=by intro same;subst r;norm_num at small
        simp [middle,initialItemStore,n18,n20,n21,n22,consumedWork r small different]
      have sourceSame : middle 17=store 17:=by simp [middle,initialItemStore,consumed]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle
        (by simp [middle,initialItemStore,consumed,status]) middleWork
        (by simp [middle,initialItemStore,consumed,e19]) (by simp [middle,initialItemStore,consumed,e24])
        (by simp [middle,initialItemStore,consumed,e25]) (start+1) (by simp only [List.length_cons] at inside;omega)
        (sourceSame.trans nodeInput) (by simp [middle,initialItemStore,consumed,indexCounter])
        nextLeaders nextNonleaders (by simp [middle,initialItemStore,nextLeaders])
        (by simp [middle,initialItemStore,nextNonleaders]) (by simp [middle,initialItemStore,remaining])
        bits (by simp [middle,initialItemStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (23:Fin 26) initialItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have selected : nodes[index]=nodes[start]?.getD default:=by simp [index,indexBound]
      have final : initialLoopStore middle nodes (start+1) nextLeaders nextNonleaders values suffix=
          initialLoopStore store nodes start leaders nonleaders (value::values) suffix:=by
        funext r
        by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r21 : r=21 <;>
          by_cases r22 : r=22 <;> by_cases r23 : r=23 <;>
          simp [initialLoopStore,initialRangeSum,middle,initialItemStore,consumed,
            nextLeaders,nextNonleaders,selected,r18,r20,r21,r22,r23,Nat.add_assoc,
            List.replicate_succ',List.append_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have nodeSame : consumed 17=store 17:=by simp [consumed]
        have weightSame : consumed 20=store 20:=by simp [consumed]
        rw [nodeSame,weightSame] at bodyBound
        rw [sourceSame] at tailBound
        have sourceSize : (middle 20).length+nextLeaders.size+nextNonleaders.size≤
            (store 20).length+leaders.size+nonleaders.size:=by
          have sizeBound:=initial_totals_size nodes[index] leaders nonleaders value
          rw [input]
          simp only [middle,initialItemStore,Function.update_of_ne (by decide : (20:Fin 26)≠18),
            Function.update_of_ne (by decide : (20:Fin 26)≠22),
            Function.update_of_ne (by decide : (20:Fin 26)≠21),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append,Encoding.natural_length]
          dsimp only [nextLeaders,nextNonleaders]
          omega
        have tailLimit : tailTime≤ values.length*(8000*
            ((store 17).length+(store 20).length+leaders.size+nonleaders.size+1)^4+2)+1:=by
          apply tailBound.trans
          have totalSize : (store 17).length+(middle 20).length+nextLeaders.size+nextNonleaders.size+1≤
              (store 17).length+(store 20).length+leaders.size+nonleaders.size+1:=by omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left totalSize 4)) 2)) 1
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
theorem levelRangeSum_vista (vista : Executable.Vista) (weights : Array Nat) (r : Nat)
    (length : weights.size=vista.nodes.size) :
    levelRangeSum vista.nodes.toList r 0 weights.toList=
      ((Executable.levelNodes vista r).map (RealizabilityVerifier.weight weights)).sum:=by
  rw [levelRangeSum_eq_map_range,Executable.levelNodes,RealizabilityVerifier.filtered_sum_scan]
  simp only [Array.length_toList,length,Nat.zero_add,beq_iff_eq]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index member
  have nodeInside : index<vista.nodes.size:=List.mem_range.mp member
  have weightInside : index<weights.size:=by omega
  have nodeList : index<vista.nodes.toList.length:=by simpa only [Array.length_toList] using nodeInside
  have weightList : index<weights.toList.length:=by simpa only [Array.length_toList] using weightInside
  simp only [levelContribution,List.getElem?_eq_getElem nodeList,List.getElem?_eq_getElem weightList,
    Option.getD_some,Array.getElem_toList,Executable.Vista.node,Array.getElem?_eq_getElem nodeInside,
    RealizabilityVerifier.weight,Array.getElem?_eq_getElem weightInside]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.NetworkVista
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def senderViewRoles : Fin 20 ↪ Fin 40 :=
  ⟨![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,21,18,27],by decide⟩
def senderRowRoles : Fin 20 ↪ Fin 40 :=
  ⟨![0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,22,18,28],by decide⟩
def senderBundleRoles : Fin 16 ↪ Fin 40 :=
  ⟨![27,28,23,24,25,29,30,31,32,33,34,35,36,37,38,39],by decide⟩
def senderItem : Routine 38 := sequence (relocate (Forward.parseForward DagParser.vista) senderViewRoles)
  (sequence (relocate (Forward.parseForward NetworkRecognition.row) senderRowRoles)
    (sequence (relocate appendReceivedBundle senderBundleRoles)
      (sequence (clear 27) (clear 28))))
def senderItemStore (store:Store 38) (vista:Executable.Vista) (amount:Nat)
    (viewSuffix rowSuffix:List Bool) : Store 38 :=
  let consumed:=Function.update (Function.update store 21 viewSuffix) 22 rowSuffix
  if amount=0 then consumed else
    Function.update (Function.update consumed
      24 (((Encoding.product Encoding.vista Encoding.natural).encode (vista,amount)).reverse++store 24))
      25 (true::store 25)
def SenderEmpty (store:Store 38) : Prop :=
  (∀r:Fin 40,r.val<17 → r≠1 → store r=[]) ∧
  (∀r:Fin 40,27≤ r.val → r.val≤36 → store r=[])
theorem Forward.work_small {α:Type} {codec:Encoding.Codec α}
    (parser:VerifiedParser 15 0 1 2 α codec) (r:Fin 20)
    (member:r∈(Forward.wideParser parser).work) : r.val<17 ∧ r≠1 := by
  change r∈parser.work.map Forward.parserRoles at member
  obtain ⟨i,inside,rfl⟩:=Finset.mem_map.mp member
  obtain ⟨i0,i1,_⟩:=parser.separate i inside
  constructor
  · simp [Forward.parserRoles,i0]
  · intro same
    apply i1
    apply Forward.parserRoles.injective
    exact same
theorem senderView_work (store:Store 38) (empty:SenderEmpty store) (r:Fin 20)
    (member:r∈(Forward.wideParser DagParser.vista).work) : store (senderViewRoles r)=[] := by
  obtain ⟨small,n1⟩:=Forward.work_small DagParser.vista r member
  apply empty.1
  · fin_cases r <;> simp_all [senderViewRoles]
  · intro same
    apply n1
    exact senderViewRoles.injective same
theorem senderRow_work (store:Store 38) (empty:SenderEmpty store) (r:Fin 20)
    (member:r∈(Forward.wideParser NetworkRecognition.row).work) : store (senderRowRoles r)=[] := by
  obtain ⟨small,n1⟩:=Forward.work_small NetworkRecognition.row r member
  apply empty.1
  · fin_cases r <;> simp_all [senderRowRoles]
  · intro same
    apply n1
    exact senderRowRoles.injective same
end Counting.StackMachine.NetworkVista
end


