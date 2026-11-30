-- Prove2me | Definitions.hex_1e.hex_80.Def_ADDN_A02_019
-- name    : ADDN_A02_019
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:39:35.687567+00:00
-- url     : https://prove2.me/theorems/1e80eaba-a6fd-5353-8d1d-edb42e882664
-- title:
--   ADDN library part A02_019
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilityChildItem`, `Counting.StackRealizabilityChildSpec`, `Counting.StackRealizabilityChildLoop`, `Counting.StackRealizabilityChildPrefix`, `Counting.StackRealizabilityChildPreserved`, `Counting.StackAuditPropagationStep`, `Counting.StackAuditPropagationUpdateCurrent`, `Counting.StackAuditPropagationLevelItem`, `Counting.AuditPropagationLevelOrder`, `Counting.StackLookupPreserving` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A01_010`, `Definitions.Def_ADDN_A01_020`, `Definitions.Def_ADDN_A01_032`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_66.hex_48.Def_ADDN_A01_010
import Definitions.hex_6e.hex_14.Def_ADDN_A01_020
import Definitions.hex_6e.hex_2c.Def_ADDN_A01_032
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def childMetadata : List (Fin 27):=[0,2,3,19,24]
def childItem : Routine 25:=sequence childHeader
  (sequence (ofProgram (unframeProgram 24 20 24 4))
    (sequence childFieldsSum (sequence (clearRegisters childMetadata) (pushBit 18 true))))
def childItemStore (store : Store 25) (node : Executable.Node) (target old total value : Nat)
    (suffix : List Bool) : Store 25:=
  Function.update (Function.update (Function.update store 20 suffix)
    21 (total+childContribution node target old value).bits) 18 (true::store 18)
theorem childItem_executes (store : Store 25) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 27,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e26 : store 26=[])
    (nodes : List Executable.Node) (index : Fin nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (counter : (store 18).length=index.val)
    (target old total value : Nat) (level : store 22=target.bits) (parent : store 25=(old+1).bits)
    (accumulator : store 21=total.bits)
    (suffix : List Bool) (input : store 20=Encoding.natural.encode value++suffix) :
    ∃ time ≤ 8000*((store 17).length+(store 20).length+total.size+target.size+(old+1).size+1)^4,
      Executes childItem store time (childItemStore store nodes[index] target old total value suffix):=by
  obtain ⟨headerTime,headerBound,headerRun⟩:=childHeader_executes store accepted tail status work e19
    nodes index nodeSuffix nodeInput counter
  let node:=nodes[index]
  let parsed:=childHeaderStore store node
  have parsing:=unframe_canonical_executes 24 20 24 4 (by decide) (by decide) (by decide)
    parsed value.bits suffix (by simp [parsed,childHeaderStore,input,Encoding.natural])
    (by simp [parsed,childHeaderStore,work])
  have outputEmpty : parsed 24=[]:=by simp [parsed,childHeaderStore,e24]
  rw [outputEmpty,List.append_nil] at parsing
  let ready:=Function.update (Function.update parsed 20 suffix) 24 value.bits
  obtain ⟨sumTime,sumBound,sumRun⟩:=childFieldsSum_executes ready node target old value total
    (by simp [ready,parsed,childHeaderStore]) (by simp [ready,parsed,childHeaderStore])
    (by simp [ready,parsed,childHeaderStore,level]) (by simp [ready,parsed,childHeaderStore,parent])
    (by simp [ready]) (by simp [ready,parsed,childHeaderStore,accumulator])
    (by simp [ready,parsed,childHeaderStore,work]) (by simp [ready,parsed,childHeaderStore,work])
    (by simp [ready,parsed,childHeaderStore,work]) (by simp [ready,parsed,childHeaderStore,e26])
  let summed:=Function.update ready 21 (total+childContribution node target old value).bits
  have metadata:=DagValidation.node_metadata_size_le node
  have suffixSize:=DagValidation.nodeSuffix_length_le node
  have codePositive : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have cleanupBound (r : Fin 27) (member : r∈childMetadata) :
      (summed r).length ≤ (Encoding.node.encode node).length+value.size:=by
    simp only [childMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl
    · change node.level.bits.length ≤ _;rw [Encoding.bits_length];omega
    · change (DagValidation.parentCode node).bits.length ≤ _;rw [Encoding.bits_length];omega
    · change [node.leader].length ≤ _;simp only [List.length_cons,List.length_nil];omega
    · change (DagValidation.nodeSuffix node).length ≤ _;omega
    · change value.bits.length ≤ _;rw [Encoding.bits_length];omega
  obtain ⟨clearTime,clearBound,clearing⟩:=DagValidation.clear_selected_executes childMetadata summed
    ((Encoding.node.encode node).length+value.size) cleanupBound
  let cleaned:=clearedStore childMetadata summed
  have pushing:=pushBit_executes (18:Fin 27) true cleaned
  have indexValue : cleaned 18=store 18:=by
    simp [cleaned,clearedStore,childMetadata,summed,ready,parsed,childHeaderStore]
  rw [indexValue] at pushing
  have final : Function.update cleaned 18 (true::store 18)=childItemStore store node target old total value suffix:=by
    funext r
    fin_cases r <;> simp [cleaned,clearedStore,childMetadata,summed,ready,parsed,
      childHeaderStore,childItemStore,work,e19,e24]
  rw [final] at pushing
  have entryLength:=DagValidation.node_sequence_member_le nodes node (List.getElem_mem index.isLt)
  have nodeLength : (Encoding.node.encode node).length ≤ (store 17).length:=by rw [nodeInput,List.length_append];omega
  have valueLength : value.size ≤ (store 20).length:=by rw [input,List.length_append,Encoding.natural_length];omega
  let S:=(store 17).length+(store 20).length+total.size+target.size+(old+1).size+1
  have headerLimit : headerTime ≤ 7000*S^4:=by
    apply headerBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 4)
  have linear : S ≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change clearTime ≤ 5*((Encoding.node.encode node).length+value.size+2) at clearBound
  refine ⟨_,?_,headerRun.sequence (parsing.sequence (sumRun.sequence (clearing.sequence pushing)))⟩
  rw [Encoding.bits_length]
  change _ ≤ 8000*S^4
  dsimp only [S] at headerLimit linear one ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def childRangeSum (nodes : List Executable.Node) (target old : Nat) : Nat → List Nat → Nat
  | _,[]=>0
  | start,value::values=>childContribution (nodes[start]?.getD default) target old value+
      childRangeSum nodes target old (start+1) values
theorem child_total_size (node : Executable.Node) (target old total value : Nat) :
    (total+childContribution node target old value).size ≤ total.size+value.size+1:=by
  have sum:=nat_add_size_le total value
  by_cases selected : node.level=target ∧ node.parent=some old
  · simpa only [childContribution,if_pos selected] using sum
  · simp only [childContribution,if_neg selected,Nat.add_zero]
    omega
theorem childRangeSum_eq_map_range (nodes : List Executable.Node) (target old start : Nat)
    (values : List Nat) : childRangeSum nodes target old start values=
      ((List.range values.length).map (fun offset=>
        childContribution (nodes[start+offset]?.getD default) target old (values[offset]?.getD 0))).sum:=by
  induction values generalizing start with
  | nil=>simp [childRangeSum]
  | cons value values ih=>
    rw [childRangeSum,ih]
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,
      Nat.add_zero,List.getElem?_cons_zero,Option.getD_some]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro offset _
    simp only [Function.comp_apply,List.getElem?_cons_succ]
    rw [show start+1+offset=start+(offset+1) by omega]
theorem childRangeSum_vista (vista : Executable.Vista) (weights : Array Nat) (r old : Nat)
    (length : weights.size=vista.nodes.size) :
    childRangeSum vista.nodes.toList (r+1) old 0 weights.toList=
      RealizabilityVerifier.childCount vista weights r old:=by
  rw [childRangeSum_eq_map_range,RealizabilityVerifier.childCount_scan]
  simp only [Array.length_toList,length,Nat.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index member
  have nodeInside : index<vista.nodes.size:=List.mem_range.mp member
  have weightInside : index<weights.size:=by omega
  have nodeList : index<vista.nodes.toList.length:=by simpa only [Array.length_toList] using nodeInside
  have weightList : index<weights.toList.length:=by simpa only [Array.length_toList] using weightInside
  simp only [childContribution,List.getElem?_eq_getElem nodeList,List.getElem?_eq_getElem weightList,
    Option.getD_some,Array.getElem_toList,Executable.Vista.node,Array.getElem?_eq_getElem nodeInside,
    RealizabilityVerifier.weight,Array.getElem?_eq_getElem weightInside]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def childLoopStore (store : Store 25) (nodes : List Executable.Node) (target old start total : Nat)
    (values : List Nat) (suffix : List Bool) : Store 25:=
  Function.update (Function.update (Function.update (Function.update store 23 []) 20 suffix)
    21 (total+childRangeSum nodes target old start values).bits)
      18 (List.replicate values.length true++store 18)
theorem childLoop_executes (store : Store 25) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 27,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e26 : store 26=[])
    (nodes : List Executable.Node) (start : Nat) (values : List Nat) (inside : start+values.length ≤ nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (indexCounter : (store 18).length=start)
    (target old total : Nat) (level : store 22=target.bits) (parent : store 25=(old+1).bits)
    (accumulator : store 21=total.bits)
    (suffix : List Bool) (input : store 20=Encoding.sequence Encoding.natural values++suffix)
    (bits : List Bool) (counter : store 23=bits) (countEq : bits.length=values.length) :
    ∃ time ≤ values.length*(8000*((store 17).length+(store 20).length+total.size+
        target.size+(old+1).size+1)^4+2)+1,
      Executes (forEach 23 childItem) store time (childLoopStore store nodes target old start total values suffix):=by
  induction values generalizing store start total bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 23=[]:=counter.trans emptyBits
    have source : store 20=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (23:Fin 27) childItem store empty
    have final : childLoopStore store nodes target old start total [] suffix=store:=by
      funext r
      by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r21 : r=21 <;>
        by_cases r23 : r=23 <;>
        simp [childLoopStore,childRangeSum,r18,r20,r21,r23,empty,source,accumulator]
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
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=childItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e19])
        (by simp [consumed,e24]) (by simp [consumed,e26]) nodes index nodeSuffix
        (by simp [consumed,nodeInput]) (by simp [consumed,index,indexCounter]) target old total value
        (by simp [consumed,level]) (by simp [consumed,parent]) (by simp [consumed,accumulator]) remaining headInput
      let middle:=childItemStore consumed nodes[index] target old total value remaining
      let nextTotal:=total+childContribution nodes[index] target old value
      have middleWork (r : Fin 27) (small : r.val<17) (different : r≠1) : middle r=[]:=by
        have n18 : r≠18:=by intro same;subst r;norm_num at small
        have n20 : r≠20:=by intro same;subst r;norm_num at small
        have n21 : r≠21:=by intro same;subst r;norm_num at small
        simp [middle,childItemStore,n18,n20,n21,consumedWork r small different]
      have sourceSame : middle 17=store 17:=by simp [middle,childItemStore,consumed]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle
        (by simp [middle,childItemStore,consumed,status]) middleWork
        (by simp [middle,childItemStore,consumed,e19]) (by simp [middle,childItemStore,consumed,e24])
        (by simp [middle,childItemStore,consumed,e26]) (start+1) (by simp only [List.length_cons] at inside;omega)
        (sourceSame.trans nodeInput) (by simp [middle,childItemStore,consumed,indexCounter])
        nextTotal (by simp [middle,childItemStore,consumed,level])
        (by simp [middle,childItemStore,consumed,parent]) (by simp [middle,childItemStore,nextTotal])
        (by simp [middle,childItemStore,remaining]) bits
        (by simp [middle,childItemStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (23:Fin 27) childItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have selected : nodes[index]=nodes[start]?.getD default:=by simp [index,indexBound]
      have final : childLoopStore middle nodes target old (start+1) nextTotal values suffix=
          childLoopStore store nodes target old start total (value::values) suffix:=by
        funext r
        by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r21 : r=21 <;> by_cases r23 : r=23 <;>
          simp [childLoopStore,childRangeSum,middle,childItemStore,consumed,nextTotal,selected,
            r18,r20,r21,r23,Nat.add_assoc,List.replicate_succ',List.append_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have nodeSame : consumed 17=store 17:=by simp [consumed]
        have weightSame : consumed 20=store 20:=by simp [consumed]
        rw [nodeSame,weightSame] at bodyBound
        rw [sourceSame] at tailBound
        have sourceSize : (middle 20).length+nextTotal.size ≤ (store 20).length+total.size:=by
          have sizeBound:=child_total_size nodes[index] target old total value
          rw [input]
          simp only [middle,childItemStore,Function.update_of_ne (by decide : (20:Fin 27)≠18),
            Function.update_of_ne (by decide : (20:Fin 27)≠21),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append,Encoding.natural_length]
          dsimp only [nextTotal]
          omega
        have tailLimit : tailTime ≤ values.length*(8000*
            ((store 17).length+(store 20).length+total.size+target.size+(old+1).size+1)^4+2)+1:=by
          apply tailBound.trans
          have totalSize : (store 17).length+(middle 20).length+nextTotal.size+target.size+(old+1).size+1 ≤
              (store 17).length+(store 20).length+total.size+target.size+(old+1).size+1:=by omega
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
def childNodeHeaderRoles : FullListWorkspace 10:=⟨![17,1,0,2,23,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def childWeightHeaderRoles : FullListWorkspace 10:=⟨![20,1,0,2,26,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def childPrefix : Routine 25:=sequence (readListHeader 10 childNodeHeaderRoles)
  (sequence (readListHeader 10 childWeightHeaderRoles)
    (sequence (clear 26) (sequence (forEach 23 childItem) (clear 18))))
def childPrefixStore (store : Store 25) (nodes : List Executable.Node) (values : List Nat)
    (target old total : Nat) (nodeSuffix weightSuffix : List Bool) : Store 25:=
  Function.update (Function.update (Function.update store
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
    21 (total+childRangeSum nodes target old 0 values).bits
theorem childPrefix_executes (store : Store 25) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 27,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e23 : store 23=[]) (e24 : store 24=[]) (e26 : store 26=[])
    (nodes : List Executable.Node) (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 17=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 20=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old total : Nat) (level : store 22=target.bits) (parent : store 25=(old+1).bits) (accumulator : store 21=total.bits) :
    ∃ time ≤ 13000*((store 17).length+(store 20).length+total.size+target.size+(old+1).size+1)^5,
      Executes childPrefix store time (childPrefixStore store nodes values target old total nodeSuffix weightSuffix):=by
  have nodePositive (node : Executable.Node) : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have countPositive (value : Nat) : 0<(Encoding.natural.encode value).length:=by simp only [Encoding.natural_length];omega
  have nodeWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (childNodeHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [childNodeHeaderRoles,work,e23]
  obtain ⟨nodeTime,nodeBound,nodeRead⟩:=readListHeader_canonical 10 childNodeHeaderRoles store accepted tail
    status nodeWork Encoding.node nodePositive nodes nodeSuffix nodeInput
  let nodeReady:=Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes++nodeSuffix))
    23 (List.replicate nodes.length true)
  have weightWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      nodeReady (childWeightHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [nodeReady,childWeightHeaderRoles,work,e26]
  obtain ⟨weightTime,weightBound,weightRead⟩:=readListHeader_canonical 10 childWeightHeaderRoles nodeReady accepted tail
    (by simp [childWeightHeaderRoles,nodeReady,status]) weightWork Encoding.natural countPositive values weightSuffix
    (by simp [childWeightHeaderRoles,nodeReady,weightInput])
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
  obtain ⟨loopTime,loopBound,loopRun⟩:=childLoop_executes ready accepted tail
    (by simp [ready,bothReady,nodeReady,status]) readyWork
    (by simp [ready,bothReady,nodeReady,e19]) (by simp [ready,bothReady,nodeReady,e24]) (by simp [ready])
    nodes 0 values (by omega) nodeSuffix (by simp [ready,bothReady,nodeReady])
    (by simp [ready,bothReady,nodeReady,e18]) target old total
    (by simp [ready,bothReady,nodeReady,level]) (by simp [ready,bothReady,nodeReady,parent])
    (by simp [ready,bothReady,nodeReady,accumulator])
    weightSuffix (by simp [ready,bothReady]) (List.replicate nodes.length true)
    (by simp [ready,bothReady,nodeReady]) (by simp [length])
  let scanned:=childLoopStore ready nodes target old 0 total values weightSuffix
  have clearIndex:=clear_executes (18:Fin 27) scanned
  have indexAt : scanned 18=List.replicate values.length true:=by
    simp [scanned,childLoopStore,ready,bothReady,nodeReady,e18]
  rw [indexAt,List.length_replicate] at clearIndex
  have final : Function.update scanned 18 []=childPrefixStore store nodes values target old total nodeSuffix weightSuffix:=by
    funext r
    fin_cases r <;> simp [scanned,childLoopStore,ready,bothReady,nodeReady,childPrefixStore,e18,e23,e26]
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
  let S:=(store 17).length+(store 20).length+total.size+target.size+(old+1).size+1
  have positive : 1≤ S:=by dsimp only [S];omega
  have countS : values.length≤ S:=by dsimp only [S];omega
  have readNode : nodeTime≤1820*S^3:=by apply nodeBound.trans;gcongr;change (store 17).length+1≤ S;dsimp only [S];omega
  have readWeight : weightTime≤1820*S^3:=by apply weightBound.trans;gcongr;change (store 20).length+1≤ S;dsimp only [S];omega
  have inputS : (ready 17).length+(ready 20).length+total.size+target.size+(old+1).size+1≤ S:=by dsimp only [S];omega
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
def childPassRoles : Fin 27 ↪ Fin 36 where
  toFun r := ⟨r.val,by omega⟩
  inj' := by intro a b same;apply Fin.ext;exact congrArg (fun r : Fin 36 => r.val) same
def childPassBody : Routine 34 := mapRegisters childPassRoles childPrefix
def childPreserved : Routine 34 := preservedPass childPassBody
theorem childPreserved_executes (store : Store 34) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e17 : store 17=[]) (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e26 : store 26=[]) (e33 : store 33=[])
    (nodes : List Executable.Node) (values : List Nat) (length : values.length=nodes.length)
    (nodeSuffix weightSuffix : List Bool)
    (nodeInput : store 34=(Encoding.list Encoding.node).encode nodes++nodeSuffix)
    (weightInput : store 35=(Encoding.list Encoding.natural).encode values++weightSuffix)
    (target old total : Nat) (level : store 22=target.bits) (parent : store 25=(old+1).bits)
    (accumulator : store 21=total.bits) :
    ∃ time ≤ 15000*((store 34).length+(store 35).length+total.size+target.size+(old+1).size+1)^5,
      Executes childPreserved store time
        (Function.update store 21 (total+childRangeSum nodes target old 0 values).bits) := by
  let prepared := preparedPassStore store
  let localStore : Store 25 := prepared ∘ childPassRoles
  have localWork (r : Fin 27) (small : r.val<17) (different : r≠1) : localStore r=[] := by
    have n17 : childPassRoles r≠17 := by
      intro same
      have equal := congrArg (fun r : Fin 36 => r.val) same
      change r.val=17 at equal
      omega
    have n20 : childPassRoles r≠20 := by
      intro same
      have equal := congrArg (fun r : Fin 36 => r.val) same
      change r.val=20 at equal
      omega
    have ne1 : childPassRoles r≠1 := by
      intro same
      apply different
      apply Fin.ext
      exact congrArg (fun r : Fin 36 => r.val) same
    have actual := work (childPassRoles r) small ne1
    simpa only [localStore,Function.comp_apply,prepared,preparedPassStore,
      Function.update_of_ne n20,Function.update_of_ne n17] using actual
  obtain ⟨time,bound,run⟩ := childPrefix_executes localStore accepted tail
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using status) localWork
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using e18)
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using e19)
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using e23)
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using e24)
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using e26)
    nodes values length nodeSuffix weightSuffix
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using nodeInput)
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using weightInput)
    target old total
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using level)
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using parent)
    (by simpa [localStore,prepared,preparedPassStore,childPassRoles] using accumulator)
  let scanned := Function.update (Function.update (Function.update prepared
    17 (Encoding.sequence Encoding.node nodes++nodeSuffix)) 20 weightSuffix)
    21 (total+childRangeSum nodes target old 0 values).bits
  have scanRun : Executes childPassBody prepared time scanned := by
    apply relocate_executes_frame childPrefix childPassRoles prepared scanned localStore _ time rfl _ _ run
    · intro r
      fin_cases r <;> simp [scanned,childPrefixStore,localStore,childPassRoles]
    · intro r outside
      have n17 : r≠17 := by intro same;subst r;exact outside 17 rfl
      have n20 : r≠20 := by intro same;subst r;exact outside 20 rfl
      have n21 : r≠21 := by intro same;subst r;exact outside 21 rfl
      simp [scanned,n17,n20,n21]
  have execution := preservedPass_executes childPassBody store scanned time e17 e20 e33 scanRun
  have final : finishedPassStore scanned=Function.update store 21
      (total+childRangeSum nodes target old 0 values).bits := by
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
  change time ≤ 13000*((store 34).length+(store 35).length+total.size+target.size+(old+1).size+1)^5 at bound
  let S := (store 34).length+(store 35).length+total.size+target.size+(old+1).size+1
  have linear : S ≤ S^5 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  exact ⟨_,by change _ ≤ 15000*S^5;dsimp only [S] at linear one ⊢;omega,execution⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def writeRoles : Fin 6 ↪ Fin 36 := ⟨![35,31,21,2,3,4],by decide⟩
abbrev updateNode : Routine 34 := sequence RealizabilityCheck.childPreserved
  (FieldAccess.writePayload 30 writeRoles)
theorem childRangeSum_size (nodes : List Executable.Node) (target old start : Nat) (values : List Nat) :
    (RealizabilityCheck.childRangeSum nodes target old start values).size ≤
      (Encoding.sequence Encoding.natural values).length := by
  induction values generalizing start with
  | nil => simp [RealizabilityCheck.childRangeSum,Encoding.sequence]
  | cons value values ih =>
    have bounded := RealizabilityCheck.child_total_size (nodes[start]?.getD default) target old
      (RealizabilityCheck.childRangeSum nodes target old (start+1) values) value
    have tail := ih (start+1)
    rw [Nat.add_comm] at bounded
    simpa only [RealizabilityCheck.childRangeSum,Encoding.sequence,List.length_append,
      Encoding.natural_length] using (show
        (RealizabilityCheck.childContribution (nodes[start]?.getD default) target old value+
          RealizabilityCheck.childRangeSum nodes target old (start+1) values).size ≤
        2*value.size+1+(Encoding.sequence Encoding.natural values).length by omega)
theorem updateNode_executes (store : Store 34) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e17 : store 17=[]) (e18 : store 18=[]) (e19 : store 19=[]) (e20 : store 20=[])
    (e21 : store 21=[]) (e23 : store 23=[]) (e24 : store 24=[]) (e26 : store 26=[]) (e33 : store 33=[])
    (vista : Executable.Vista) (weights : Array Nat) (length : weights.size=vista.nodes.size)
    (nodeInput : store 34=Encoding.vista.encode vista)
    (weightInput : store 35=(Encoding.array Encoding.natural).encode weights)
    (r old : Nat) (inside : old<weights.size)
    (level : store 22=(r+1).bits) (parent : store 25=(old+1).bits)
    (index : store 31=List.replicate (old+1) true) :
    ∃ time ≤ 15000*((store 34).length+(store 35).length+(r+1).size+(old+1).size+1)^5+
        22*(store 35).length+3*(old+1)+22,
      Executes updateNode store time
        (Function.update (Function.update store 31 []) 35
          ((Encoding.array Encoding.natural).encode
            (weights.setIfInBounds old (RealizabilityVerifier.childCount vista weights r old)))) := by
  have nodeWord : store 34=(Encoding.list Encoding.node).encode vista.nodes.toList++
      Encoding.natural.encode vista.bottom := by
    simpa only [Encoding.vista,Encoding.transport,Encoding.product,Encoding.array] using nodeInput
  have weightWord : store 35=(Encoding.list Encoding.natural).encode weights.toList++[] := by
    simpa only [List.append_nil,Encoding.array,Encoding.transport] using weightInput
  obtain ⟨scanTime,scanBound,scanning⟩ := RealizabilityCheck.childPreserved_executes store accepted tail status work
    e17 e18 e19 e20 e23 e24 e26 e33 vista.nodes.toList weights.toList
    (by simpa only [Array.length_toList] using length) (Encoding.natural.encode vista.bottom) []
    nodeWord weightWord (r+1) old 0 level parent e21
  rw [Nat.zero_add,RealizabilityCheck.childRangeSum_vista vista weights r old length] at scanning
  let total := RealizabilityVerifier.childCount vista weights r old
  let scanned := Function.update store 21 total.bits
  obtain ⟨writeTime,writeBound,writing⟩ := FieldAccess.writePayload_executes 30 writeRoles scanned
    (by simp [writeRoles,scanned,work]) (by simp [writeRoles,scanned,work]) (by simp [writeRoles,scanned,work])
  have source : scanned (writeRoles 0)=(Encoding.array Encoding.natural).encode weights := by
    simp [writeRoles,scanned,weightInput]
  have counter : scanned (writeRoles 1)=List.replicate (old+1) true := by simp [writeRoles,scanned,index]
  have payload : scanned (writeRoles 2)=total.bits := by simp [writeRoles,scanned]
  have output : FieldAccess.writePayloadResult writeRoles scanned=
      Function.update (Function.update store 31 []) 35
        ((Encoding.array Encoding.natural).encode (weights.setIfInBounds old total)) := by
    unfold FieldAccess.writePayloadResult
    rw [source,counter,payload,List.length_replicate]
    change Function.update (Function.update (Function.update scanned 31 []) 21 []) 35
      (FieldAccess.replaceFieldWord ((Encoding.array Encoding.natural).encode weights) (old+1)
        (Encoding.natural.encode total))=_
    rw [FieldAccess.replaceFieldWord_naturalArray weights old total inside]
    funext target
    by_cases a : target=35 <;> by_cases b : target=31 <;> by_cases c : target=21 <;>
      simp [scanned,a,b,c,e21]
  rw [output] at writing
  refine ⟨_,?_,scanning.sequence writing⟩
  rw [source,counter,payload,List.length_replicate,Encoding.bits_length,←weightInput] at writeBound
  have totalSize := childRangeSum_size vista.nodes.toList (r+1) old 0 weights.toList
  rw [RealizabilityCheck.childRangeSum_vista vista weights r old length] at totalSize
  have fieldBound : (Encoding.sequence Encoding.natural weights.toList).length ≤ (store 35).length := by
    rw [weightWord,List.length_append]
    change _ ≤ (Encoding.natural.encode weights.toList.length++Encoding.sequence Encoding.natural weights.toList).length+0
    rw [List.length_append]
    omega
  change total.size ≤ _ at totalSize
  change scanTime ≤ 15000*((store 34).length+(store 35).length+0+(r+1).size+(old+1).size+1)^5 at scanBound
  simp only [Nat.add_zero] at scanBound
  omega
theorem updateNode_cost_polynomial (nodes weights level parent index : Nat) :
    15000*(nodes+weights+level+parent+1)^5+22*weights+3*index+22 ≤
      17000*(nodes+weights+level+parent+index+1)^5 := by
  let size := nodes+weights+level+parent+index+1
  have raised : (nodes+weights+level+parent+1)^5 ≤ size^5 :=
    Nat.pow_le_pow_left (by dsimp only [size];omega) 5
  have linear : size ≤ size^5 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ size^5 := Nat.one_le_pow _ _ (by dsimp only [size];omega)
  have weightSize : weights ≤ size := by dsimp only [size];omega
  have indexSize : index ≤ size := by dsimp only [size];omega
  change _ ≤ 17000*size^5
  omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def updateCurrentRoles : Fin 36 ↪ Fin 40 :=
  ⟨fun r=>⟨if r.val=17 then 37 else if r.val=18 then 38 else r.val,by
    split_ifs <;> have := r.isLt <;> omega⟩,by
    intro a b equal
    have same := congrArg (fun r:Fin 40=>r.val) equal
    dsimp only at same
    apply Fin.ext
    split_ifs at same <;> have := a.isLt <;> have := b.isLt <;> omega⟩
abbrev updateCurrent : Routine 38 := sequence prepareNodeIndex
  (sequence (relocate updateNode updateCurrentRoles) (clear 25))
theorem updateCurrent_executes (store : Store 38) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 40,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e20 : store 20=[]) (e21 : store 21=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (e26 : store 26=[]) (e31 : store 31=[]) (e33 : store 33=[])
    (e37 : store 37=[]) (e38 : store 38=[])
    (vista : Executable.Vista) (weights : Array Nat) (length : weights.size=vista.nodes.size)
    (nodeInput : store 34=Encoding.vista.encode vista)
    (weightInput : store 35=(Encoding.array Encoding.natural).encode weights)
    (r old : Nat) (inside : old<weights.size)
    (level : store 22=(r+1).bits) (counter : store 18=List.replicate old true) :
    ∃ time ≤ 20000*((store 34).length+(store 35).length+(r+1).size+old+2)^5,
      Executes updateCurrent store time
        (Function.update store 35 ((Encoding.array Encoding.natural).encode
          (weights.setIfInBounds old (RealizabilityVerifier.childCount vista weights r old)))) := by
  obtain ⟨prepareTime,prepareBound,a⟩ := prepareNodeIndex_executes store old counter
    (work _ (by decide) (by decide)) e25 e26 e31
  let prepared := Function.update (Function.update store 31 (List.replicate (old+1) true)) 25 (old+1).bits
  let localStore : Store 34 := prepared ∘ updateCurrentRoles
  have localWork (i : Fin 36) (small : i.val<17) (different : i≠1) : localStore i=[] := by
    have n17 : i.val≠17 := by omega
    have n18 : i.val≠18 := by omega
    have roleSmall : (updateCurrentRoles i).val<17 := by simp [updateCurrentRoles,n17,n18,small]
    have roleDifferent : updateCurrentRoles i≠1 := by
      intro same
      apply different
      apply Fin.ext
      have sameVal := congrArg (fun j:Fin 40=>j.val) same
      simpa [updateCurrentRoles,n17,n18] using sameVal
    have n25 : updateCurrentRoles i≠25 := by intro same;rw [same] at roleSmall;norm_num at roleSmall
    have n31 : updateCurrentRoles i≠31 := by intro same;rw [same] at roleSmall;norm_num at roleSmall
    simp [localStore,prepared,n25,n31,work _ roleSmall roleDifferent]
  obtain ⟨updateTime,updateBound,body⟩ := updateNode_executes localStore accepted tail
    (by simpa [localStore,prepared,updateCurrentRoles] using status) localWork
    (by simp [localStore,prepared,updateCurrentRoles,e37]) (by simp [localStore,prepared,updateCurrentRoles,e38])
    (by simp [localStore,prepared,updateCurrentRoles,e19]) (by simp [localStore,prepared,updateCurrentRoles,e20])
    (by simp [localStore,prepared,updateCurrentRoles,e21]) (by simp [localStore,prepared,updateCurrentRoles,e23])
    (by simp [localStore,prepared,updateCurrentRoles,e24]) (by simp [localStore,prepared,updateCurrentRoles,e26])
    (by simp [localStore,prepared,updateCurrentRoles,e33]) vista weights length
    (by simpa [localStore,prepared,updateCurrentRoles] using nodeInput)
    (by simpa [localStore,prepared,updateCurrentRoles] using weightInput) r old inside
    (by simpa [localStore,prepared,updateCurrentRoles] using level)
    (by simp [localStore,prepared,updateCurrentRoles]) (by simp [localStore,prepared,updateCurrentRoles])
  let resultWord := (Encoding.array Encoding.natural).encode
    (weights.setIfInBounds old (RealizabilityVerifier.childCount vista weights r old))
  let updated := Function.update (Function.update prepared 31 []) 35 resultWord
  have b : Executes (relocate updateNode updateCurrentRoles) prepared updateTime updated := by
    apply relocate_executes_frame updateNode updateCurrentRoles _ _ _ _ updateTime rfl _ _ body
    · intro i;fin_cases i <;> simp [updated,localStore,updateCurrentRoles,resultWord]
    · intro i outside
      have n31 : i≠31 := by intro same;subst i;exact outside 31 rfl
      have n35 : i≠35 := by intro same;subst i;exact outside 35 rfl
      simp [updated,n31,n35]
  have c := clear_executes (25:Fin 40) updated
  have queryAt : updated 25=(old+1).bits := by simp [updated,prepared]
  rw [queryAt,Encoding.bits_length] at c
  have finish : Function.update updated 25 []=Function.update store 35 resultWord := by
    funext i
    by_cases i25 : i=25 <;> by_cases i31 : i=31 <;> by_cases i35 : i=35 <;>
      simp [updated,prepared,i25,i31,i35,e25,e31]
  rw [finish] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  have nodeAt : localStore 34=store 34 := by simp [localStore,prepared,updateCurrentRoles]
  have weightAt : localStore 35=store 35 := by simp [localStore,prepared,updateCurrentRoles]
  rw [nodeAt,weightAt] at updateBound
  have binary : (old+1).size ≤ old+1 := Nat.size_le.mpr Nat.lt_two_pow_self
  let size := (store 34).length+(store 35).length+(r+1).size+old+2
  have raised : ((store 34).length+(store 35).length+(r+1).size+(old+1).size+1)^5 ≤ size^5 :=
    Nat.pow_le_pow_left (by dsimp only [size];omega) 5
  have one : 1 ≤ size := by dsimp only [size];omega
  have indexSize : old+1 ≤ size := by dsimp only [size];omega
  have weightSize : (store 35).length ≤ size := by dsimp only [size];omega
  have p2 : (old+1)^2 ≤ size^2 := Nat.pow_le_pow_left indexSize 2
  have p25 : size^2 ≤ size^5 := Nat.pow_le_pow_right one (by decide)
  have linear : size ≤ size^5 := Nat.le_self_pow (by decide) _
  have positive : 1 ≤ size^5 := Nat.one_le_pow _ _ one
  change _ ≤ 20000*size^5
  omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def levelSelectRoles : Fin 32 ↪ Fin 40 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 40=>r.val) equal)⟩
abbrev levelChoice : Routine 38 := sequence (relocate selectedLevel levelSelectRoles)
  (branchRoutine 31 updateCurrent (skip 38))
abbrev levelItem : Routine 38 := sequence levelChoice (pushBit 18 true)
def levelChoiceWeights (vista : Executable.Vista) (r old : Nat) (weights : Array Nat) : Array Nat :=
  if (vista.node old).level=r then
    weights.setIfInBounds old (RealizabilityVerifier.childCount vista weights r old) else weights
theorem levelChoice_executes (store : Store 38) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ i : Fin 40,i.val<17 → i≠1 → store i=[])
    (e19 : store 19=[]) (e20 : store 20=[]) (e21 : store 21=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (e26 : store 26=[]) (e31 : store 31=[]) (e33 : store 33=[])
    (e37 : store 37=[]) (e38 : store 38=[])
    (vista : Executable.Vista) (weights : Array Nat) (length : weights.size=vista.nodes.size)
    (nodeInput : store 34=Encoding.vista.encode vista)
    (table : store 17=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (weightInput : store 35=(Encoding.array Encoding.natural).encode weights)
    (r : Nat) (old : Fin vista.nodes.size)
    (level : store 22=(r+1).bits) (query : store 30=r.bits)
    (counter : store 18=List.replicate old.val true) :
    ∃ time ≤ 8000*((store 17).length+r.size+1)^4+
      20000*((store 34).length+(store 35).length+(r+1).size+old.val+2)^5+2,
      Executes levelChoice store time
        (Function.update store 35 ((Encoding.array Encoding.natural).encode (levelChoiceWeights vista r old.val weights))) := by
  let localStore : Store 30 := store ∘ levelSelectRoles
  have localWork (i : Fin 32) (small : i.val<17) (different : i≠1) : localStore i=[] := by
    apply work (levelSelectRoles i) small
    intro same;apply different
    exact Fin.ext (congrArg (fun j:Fin 40=>j.val) same)
  let index : Fin vista.nodes.toList.length := ⟨old.val,by simpa only [Array.length_toList] using old.isLt⟩
  have nodeEq : vista.nodes.toList[index]=(vista.node old.val) := by
    simp [index,Executable.Vista.node]
  obtain ⟨readTime,readBound,read⟩ := selectedLevel_executes localStore accepted tail status localWork e19
    vista.nodes.toList index (Encoding.natural.encode vista.bottom) table
    (by change (store 18).length=old.val;rw [counter,List.length_replicate]) r query
  rw [nodeEq] at read
  let flagged := Function.update store 31 [decide ((vista.node old.val).level=r)]
  have a : Executes (relocate selectedLevel levelSelectRoles) store readTime flagged := by
    apply relocate_executes_frame selectedLevel levelSelectRoles _ _ _ _ readTime rfl _ _ read
    · intro i;fin_cases i <;> simp [flagged,localStore,levelSelectRoles,e31]
    · intro i outside
      have n31 : i≠31 := by intro same;subst i;exact outside 31 rfl
      simp [flagged,n31]
  have restored : Function.update flagged 31 []=store := by
    simp only [flagged,Function.update_idem]
    rw [←e31,Function.update_eq_self]
  by_cases selected : (vista.node old.val).level=r
  · obtain ⟨time,bounded,body⟩ := updateCurrent_executes store accepted tail status work
      e19 e20 e21 e23 e24 e25 e26 e31 e33 e37 e38 vista weights length nodeInput weightInput
      r old.val (by rw [length];exact old.isLt) level counter
    have ready : Executes updateCurrent (Function.update flagged 31 []) time
        (Function.update store 35 ((Encoding.array Encoding.natural).encode (levelChoiceWeights vista r old.val weights))) := by
      rw [restored]
      simpa only [levelChoiceWeights,selected,if_true] using body
    have b := branch_executes_true (31:Fin 40) updateCurrent (skip 38) flagged _ [] time
      (by simp [flagged,selected]) ready
    refine ⟨_,?_,a.sequence b⟩
    change readTime ≤ 8000*((store 17).length+r.size+1)^4 at readBound
    omega
  · have body : Executes (skip 38) (Function.update flagged 31 []) 0 store := by
      rw [restored];exact skip_executes store
    have b := branch_executes_false (31:Fin 40) updateCurrent (skip 38) flagged store [] 0
      (by simp [flagged,selected]) body
    have final : Function.update store 35 ((Encoding.array Encoding.natural).encode (levelChoiceWeights vista r old.val weights))=store := by
      rw [levelChoiceWeights,if_neg selected,←weightInput,Function.update_eq_self]
    rw [final]
    refine ⟨_,?_,a.sequence b⟩
    change readTime ≤ 8000*((store 17).length+r.size+1)^4 at readBound
    omega
theorem levelItem_executes (store : Store 38) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ i : Fin 40,i.val<17 → i≠1 → store i=[])
    (e19 : store 19=[]) (e20 : store 20=[]) (e21 : store 21=[])
    (e23 : store 23=[]) (e24 : store 24=[]) (e25 : store 25=[])
    (e26 : store 26=[]) (e31 : store 31=[]) (e33 : store 33=[])
    (e37 : store 37=[]) (e38 : store 38=[])
    (vista : Executable.Vista) (weights : Array Nat) (length : weights.size=vista.nodes.size)
    (nodeInput : store 34=Encoding.vista.encode vista)
    (table : store 17=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom)
    (weightInput : store 35=(Encoding.array Encoding.natural).encode weights)
    (r : Nat) (old : Fin vista.nodes.size)
    (level : store 22=(r+1).bits) (query : store 30=r.bits)
    (counter : store 18=List.replicate old.val true) :
    ∃ time ≤ 30000*((store 17).length+(store 34).length+(store 35).length+
        r.size+(r+1).size+old.val+2)^5,
      Executes levelItem store time
        (Function.update (Function.update store 35 ((Encoding.array Encoding.natural).encode
          (levelChoiceWeights vista r old.val weights))) 18 (List.replicate (old.val+1) true)) := by
  obtain ⟨time,bounded,a⟩ := levelChoice_executes store accepted tail status work e19 e20 e21 e23 e24 e25
    e26 e31 e33 e37 e38 vista weights length nodeInput table weightInput r old level query counter
  have b := pushBit_executes (18:Fin 40) true
    (Function.update store 35 ((Encoding.array Encoding.natural).encode (levelChoiceWeights vista r old.val weights)))
  simp only [Function.update_of_ne (by decide : (18:Fin 40)≠35),counter,←List.replicate_succ] at b
  refine ⟨_,?_,a.sequence b⟩
  let size := (store 17).length+(store 34).length+(store 35).length+r.size+(r+1).size+old.val+2
  have a4 : ((store 17).length+r.size+1)^4 ≤ size^4 := Nat.pow_le_pow_left (by dsimp only [size];omega) 4
  have b5 : ((store 34).length+(store 35).length+(r+1).size+old.val+2)^5 ≤ size^5 :=
    Nat.pow_le_pow_left (by dsimp only [size];omega) 5
  have one : 1 ≤ size := by dsimp only [size];omega
  have a5 : size^4 ≤ size^5 := Nat.pow_le_pow_right one (by decide)
  have positive : 1 ≤ size^5 := Nat.one_le_pow _ _ one
  change _ ≤ 30000*size^5
  omega
end Counting.StackMachine.AuditPropagation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPropagation
def levelScan (vista : Executable.Vista) (r start : Nat) : Nat → Array Nat → Array Nat
  | 0,weights => weights
  | count+1,weights => levelScan vista r (start+1) count (levelChoiceWeights vista r start weights)
@[simp] theorem levelChoiceWeights_size (vista : Executable.Vista) (r old : Nat) (weights : Array Nat) :
    (levelChoiceWeights vista r old weights).size=weights.size := by
  unfold levelChoiceWeights
  split_ifs <;> simp
@[simp] theorem levelScan_size (vista : Executable.Vista) (r start count : Nat) (weights : Array Nat) :
    (levelScan vista r start count weights).size=weights.size := by
  induction count generalizing start weights with
  | zero => rfl
  | succ count ih => simp only [levelScan,ih,levelChoiceWeights_size]
theorem levelScan_add (vista : Executable.Vista) (r start first second : Nat) (weights : Array Nat) :
    levelScan vista r start (first+second) weights=
      levelScan vista r (start+first) second (levelScan vista r start first weights) := by
  induction first generalizing start weights with
  | zero => simp only [Nat.zero_add,Nat.add_zero,levelScan]
  | succ first ih =>
    rw [show first+1+second=(first+second)+1 by omega,levelScan,ih,levelScan]
    congr 1
    omega
theorem levelScan_eq_updateNodes (vista : Executable.Vista) (r start count : Nat) (weights : Array Nat) :
    levelScan vista r start count weights=
      Executable.updateNodes vista r
        ((List.range' start count).filter (fun i=>(vista.node i).level==r)) weights := by
  induction count generalizing start weights with
  | zero => rfl
  | succ count ih =>
    rw [levelScan,ih,List.range'_succ]
    by_cases selected : (vista.node start).level=r
    · simp only [List.filter_cons,selected,beq_self_eq_true,if_true,levelChoiceWeights,
        Executable.updateNodes,List.foldl_cons,Array.set!_eq_setIfInBounds]
      rfl
    · simp only [List.filter_cons,show ((vista.node start).level==r)=false by simp [selected],if_false,
        levelChoiceWeights,selected,Bool.false_eq_true,if_false]
theorem levelScan_full (vista : Executable.Vista) (r : Nat) (weights : Array Nat) :
    levelScan vista r 0 vista.nodes.size weights=Executable.propagateLevel vista weights r := by
  rw [levelScan_eq_updateNodes]
  simp only [←List.range_eq_range',Executable.updateNodes,Executable.propagateLevel,Executable.levelNodes]
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.Lookup
set_option backward.isDefEq.respectTransparency false
def preservingLookup (extra : Nat) (w : Fin 7 ↪ Fin (extra+7)) : Routine (extra+5) :=
  Routine.sequence (Routine.ofProgram (ListPrograms.copyProgram (extra+4) (w 0) (w 4) (w 6)))
    (Routine.sequence (Routine.ofProgram (ListPrograms.copyProgram (extra+4) (w 1) (w 5) (w 6)))
      (Routine.sequence (Routine.ofProgram (dropProgram (extra+5) (w 4) (w 5)))
        (Routine.sequence (Routine.ofProgram (headProgram (extra+5) (w 4) (w 2) (w 3)))
          (Routine.clear (w 4)))))
def lookupCost (input index : List Bool) : Nat :=
  5*input.length+2+1+(5*index.length+2+1+(2*index.length+1+1+
    (headCost (input.drop index.length)+1+((input.drop index.length).tail.length+1))))
theorem lookupCost_le (input index : List Bool) :
    lookupCost input index ≤ 6*input.length+7*index.length+13 := by
  have headBound := headCost_le (input.drop index.length)
  simp only [lookupCost,List.length_tail,List.length_drop]
  omega
theorem preservingLookup_executes (extra : Nat) (w : Fin 7 ↪ Fin (extra+7))
    (store : Fin (extra+7) → List Bool)
    (sourceEmpty : store (w 4)=[]) (indexEmpty : store (w 5)=[]) (workEmpty : store (w 6)=[]) :
    Routine.Executes (preservingLookup extra w) store
      (lookupCost (store (w 0)) (store (w 1)))
      (Function.update (Function.update store (w 2)
        ((store (w 0))[(store (w 1)).length]?.toList++store (w 2)))
        (w 3) ((store (w 0))[(store (w 1)).length]?.isSome::store (w 3))) := by
  have distinct (i j : Fin 7) (h : i ≠ j) : w i ≠ w j := fun eq => h (w.injective eq)
  let first := Function.update store (w 4) (store (w 0))
  let second := Function.update first (w 5) (store (w 1))
  let suffix := (store (w 0)).drop (store (w 1)).length
  let dropped := Function.update (Function.update second (w 5) []) (w 4) suffix
  let read := Function.update (Function.update (Function.update dropped (w 4) suffix.tail)
    (w 2) (suffix.head?.toList++store (w 2))) (w 3) (suffix.head?.isSome::store (w 3))
  have copiedSource : Routine.Executes
      (Routine.ofProgram (ListPrograms.copyProgram (extra+4) (w 0) (w 4) (w 6)))
      store (5*(store (w 0)).length+2) first := by
    simpa +instances only [ListPrograms.copyProgram,first,sourceEmpty,List.append_nil] using
      Routine.copy_executes (extra+4) (w 0) (w 4) (w 6)
        (distinct 0 4 (by decide)) (distinct 0 6 (by decide)) (distinct 4 6 (by decide)) store workEmpty
  have firstAt (i : Fin 7) (h : i≠4) : first (w i)=store (w i) := by
    simp only [first,Function.update_of_ne (distinct i 4 h)]
  have copiedIndex : Routine.Executes
      (Routine.ofProgram (ListPrograms.copyProgram (extra+4) (w 1) (w 5) (w 6)))
      first (5*(store (w 1)).length+2) second := by
    have run := Routine.copy_executes (extra+4) (w 1) (w 5) (w 6)
      (distinct 1 5 (by decide)) (distinct 1 6 (by decide)) (distinct 5 6 (by decide)) first
      (by rw [firstAt 6 (by decide),workEmpty])
    simpa +instances only [ListPrograms.copyProgram,firstAt 1 (by decide),firstAt 5 (by decide),
      indexEmpty,List.append_nil,second] using run
  have droppedRun : Routine.Executes (Routine.ofProgram (dropProgram (extra+5) (w 4) (w 5)))
      second (2*(store (w 1)).length+1) dropped := by
    simpa +instances only [dropProgram,second,first,Function.update_self,
      Function.update_of_ne (distinct 4 5 (by decide)),suffix,dropped] using
      drop_executes (extra+5) (w 4) (w 5) (distinct 4 5 (by decide)) second
  have droppedSource : dropped (w 4)=suffix := by simp [dropped]
  have droppedOutput : dropped (w 2)=store (w 2) := by
    simp [dropped,second,first,w.injective.eq_iff]
  have droppedStatus : dropped (w 3)=store (w 3) := by
    simp [dropped,second,first,w.injective.eq_iff]
  have readRun : Routine.Executes (Routine.ofProgram (headProgram (extra+5) (w 4) (w 2) (w 3)))
      dropped (headCost suffix) read := by
    have run := head_executes (extra+5) (w 4) (w 2) (w 3)
      (distinct 4 2 (by decide)) (distinct 4 3 (by decide)) (distinct 2 3 (by decide)) dropped
    simpa +instances only [headProgram,droppedSource,droppedOutput,droppedStatus,read] using run
  have cleared := Routine.clear_executes (registers := extra+5) (w 4) read
  have readSource : read (w 4)=suffix.tail := by simp [read,w.injective.eq_iff]
  rw [readSource] at cleared
  have restored : Function.update read (w 4) [] =
      Function.update (Function.update store (w 2) (suffix.head?.toList++store (w 2)))
        (w 3) (suffix.head?.isSome::store (w 3)) := by
    funext r
    by_cases a : r=w 4
    · subst r; simp [read,sourceEmpty,w.injective.eq_iff]
    · by_cases b : r=w 5
      · subst r; simp [read,dropped,indexEmpty,w.injective.eq_iff]
      · by_cases c : r=w 2
        · subst r; simp [read,w.injective.eq_iff]
        · by_cases d : r=w 3
          · subst r; simp [read,w.injective.eq_iff]
          · simp [read,dropped,second,first,a,b,c,d]
  rw [restored] at cleared
  have combined := copiedSource.sequence (copiedIndex.sequence (droppedRun.sequence (readRun.sequence cleared)))
  simpa only [preservingLookup,lookupCost,suffix,List.head?_drop] using combined
end Counting.StackMachine.Lookup
end


