-- Prove2me | Definitions.hex_26.hex_8b.Def_ADDN_A03_022
-- name    : ADDN_A03_022
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:03:07.13668+00:00
-- url     : https://prove2.me/theorems/268bc696-f3fc-5eed-8a6f-a19126faa6eb
-- title:
--   ADDN library part A03_022
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilitySupplyItem`, `Counting.StackRealizabilitySupplySpec`, `Counting.StackRealizabilitySupplyLoop`, `Counting.StackAuditDescendantLoop`, `Counting.StackAuditDescendantAll`, `Counting.StackAuditDescendantHeader`, `Counting.StackAuditDescendantCompare`, `Counting.StackAuditDescendantWeight`, `Counting.StackAuditDescendantCheck`, `Counting.DagKeySize` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A02_004`, `Definitions.Def_ADDN_A02_027`, `Definitions.Def_ADDN_A02_031`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_5c.hex_a8.Def_ADDN_A02_004
import Definitions.hex_54.hex_80.Def_ADDN_A02_027
import Definitions.hex_4a.hex_1c.Def_ADDN_A02_031
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def supplyMetadata : List (Fin 30):=[0,2,3,19,24,27]
def supplyItem : Routine 28:=sequence supplyHeader
  (sequence (ofProgram (unframeProgram 27 20 24 4))
    (sequence (ofProgram (unframeProgram 27 19 27 4))
      (sequence supplyFieldsSum (sequence (clearRegisters supplyMetadata) (pushBit 18 true)))))
def supplyItemStore (store : Store 28) (node : Executable.Node) (target old total value : Nat)
    (suffix : List Bool) : Store 28:=
  Function.update (Function.update (Function.update store 20 suffix)
    26 (total+supplyContribution node target old value).bits) 18 (true::store 18)
theorem node_supply_fields_size (node : Executable.Node) :
    node.degree.size+node.level.size+(DagValidation.parentCode node).size ≤ (Encoding.node.encode node).length:=by
  rw [Encoding.node_length]
  unfold Encoding.nodeBits DagValidation.parentCode
  omega
theorem supplyItem_executes (store : Store 28) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 30,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (nodes : List Executable.Node) (index : Fin nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (counter : (store 18).length=index.val)
    (target old total value : Nat) (level : store 22=target.bits) (parent : store 25=(old+1).bits)
    (accumulator : store 26=total.bits)
    (suffix : List Bool) (input : store 20=Encoding.natural.encode value++suffix) :
    ∃ time ≤ 100000*((store 17).length+(store 20).length+total.size+target.size+(old+1).size+1)^4,
      Executes supplyItem store time (supplyItemStore store nodes[index] target old total value suffix):=by
  obtain ⟨headerTime,headerBound,headerRun⟩:=supplyHeader_executes store accepted tail status work e19
    nodes index nodeSuffix nodeInput counter
  let node:=nodes[index]
  let parsed:=supplyHeaderStore store node
  have parsing:=unframe_canonical_executes 27 20 24 4 (by decide) (by decide) (by decide)
    parsed value.bits suffix (by simp [parsed,supplyHeaderStore,input,Encoding.natural])
    (by simp [parsed,supplyHeaderStore,work])
  have outputEmpty : parsed 24=[]:=by simp [parsed,supplyHeaderStore,e24]
  rw [outputEmpty,List.append_nil] at parsing
  let ready:=Function.update (Function.update parsed 20 suffix) 24 value.bits
  let incoming:=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming
  have parsingDegree:=unframe_canonical_executes 27 19 27 4 (by decide) (by decide) (by decide)
    ready node.degree.bits incoming
    (by simp [ready,parsed,supplyHeaderStore,DagValidation.nodeSuffix,incoming,Encoding.natural])
    (by simp [ready,parsed,supplyHeaderStore,work])
  have degreeEmpty : ready 27=[]:=by simp [ready,parsed,supplyHeaderStore,e27]
  rw [degreeEmpty,List.append_nil] at parsingDegree
  let withDegree:=Function.update (Function.update ready 19 incoming) 27 node.degree.bits
  have arithWork (r : Fin 30) (lower : 4 ≤ r.val) (upper : r.val<17) : withDegree r=[]:=by
    have n0 : r≠0:=by intro same;subst r;norm_num at lower
    have n1 : r≠1:=by intro same;subst r;norm_num at lower
    have n2 : r≠2:=by intro same;subst r;norm_num at lower
    have n3 : r≠3:=by intro same;subst r;norm_num at lower
    have n19 : r≠19:=by intro same;subst r;norm_num at upper
    have n20 : r≠20:=by intro same;subst r;norm_num at upper
    have n24 : r≠24:=by intro same;subst r;norm_num at upper
    have n27 : r≠27:=by intro same;subst r;norm_num at upper
    simp [withDegree,ready,parsed,supplyHeaderStore,n0,n2,n3,n19,n20,n24,n27,work r upper n1]
  obtain ⟨sumTime,sumBound,sumRun⟩:=supplyFieldsSum_executes withDegree node target old value total
    (by simp [withDegree,ready,parsed,supplyHeaderStore]) (by simp [withDegree,ready,parsed,supplyHeaderStore])
    (by simp [withDegree,ready,parsed,supplyHeaderStore,level]) (by simp [withDegree,ready,parsed,supplyHeaderStore,parent])
    (by simp [withDegree,ready]) (by simp [withDegree])
    (by simp [withDegree,ready,parsed,supplyHeaderStore,accumulator]) arithWork
    (by simp [withDegree,ready,parsed,supplyHeaderStore,e28]) (by simp [withDegree,ready,parsed,supplyHeaderStore,e29])
  let summed:=Function.update withDegree 26 (total+supplyContribution node target old value).bits
  have metadata:=node_supply_fields_size node
  have suffixSize:=DagValidation.nodeSuffix_length_le node
  have incomingSize : incoming.length ≤ (Encoding.node.encode node).length:=by
    change (Encoding.natural.encode node.degree++incoming).length ≤ _ at suffixSize
    simp only [List.length_append] at suffixSize
    omega
  have codePositive : 0<(Encoding.node.encode node).length:=by
    rw [Encoding.node_length];unfold Encoding.nodeBits;omega
  have cleanupBound (r : Fin 30) (member : r∈supplyMetadata) :
      (summed r).length ≤ (Encoding.node.encode node).length+value.size:=by
    simp only [supplyMetadata,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · change node.level.bits.length ≤ _;rw [Encoding.bits_length];omega
    · change (DagValidation.parentCode node).bits.length ≤ _;rw [Encoding.bits_length];omega
    · change [node.leader].length ≤ _;simp only [List.length_cons,List.length_nil];omega
    · change incoming.length ≤ _;omega
    · change value.bits.length ≤ _;rw [Encoding.bits_length];omega
    · change node.degree.bits.length ≤ _;rw [Encoding.bits_length];omega
  obtain ⟨clearTime,clearBound,clearing⟩:=DagValidation.clear_selected_executes supplyMetadata summed
    ((Encoding.node.encode node).length+value.size) cleanupBound
  let cleaned:=clearedStore supplyMetadata summed
  have pushing:=pushBit_executes (18:Fin 30) true cleaned
  have indexValue : cleaned 18=store 18:=by
    simp [cleaned,clearedStore,supplyMetadata,summed,withDegree,ready,parsed,supplyHeaderStore]
  rw [indexValue] at pushing
  have final : Function.update cleaned 18 (true::store 18)=supplyItemStore store node target old total value suffix:=by
    funext r
    fin_cases r <;> simp [cleaned,clearedStore,supplyMetadata,summed,withDegree,ready,parsed,
      supplyHeaderStore,supplyItemStore,work,e19,e24,e27]
  rw [final] at pushing
  have entryLength:=DagValidation.node_sequence_member_le nodes node (List.getElem_mem index.isLt)
  have nodeLength : (Encoding.node.encode node).length ≤ (store 17).length:=by rw [nodeInput,List.length_append];omega
  have valueLength : value.size ≤ (store 20).length:=by rw [input,List.length_append,Encoding.natural_length];omega
  let S:=(store 17).length+(store 20).length+total.size+target.size+(old+1).size+1
  have headerLimit : headerTime ≤ 7000*S^4:=by
    apply headerBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 4)
  have sumLimit : sumTime ≤ 84000*S^3:=by
    apply sumBound.trans
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [S];omega) 3)
  have positive : 1 ≤ S:=by dsimp only [S];omega
  have cube : S^3 ≤ S^4:=Nat.pow_le_pow_right positive (by decide)
  have linear : S ≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^4:=Nat.one_le_pow _ _ positive
  change clearTime ≤ 6*((Encoding.node.encode node).length+value.size+2) at clearBound
  refine ⟨_,?_,headerRun.sequence (parsing.sequence (parsingDegree.sequence (sumRun.sequence (clearing.sequence pushing))))⟩
  simp only [Encoding.bits_length]
  change _ ≤ 100000*S^4
  dsimp only [S] at headerLimit sumLimit cube linear one ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.RealizabilityCheck
def supplyRangeSum (nodes : List Executable.Node) (target old : Nat) : Nat → List Nat → Nat
  | _,[]=>0
  | start,value::values=>supplyContribution (nodes[start]?.getD default) target old value+
      supplyRangeSum nodes target old (start+1) values
theorem supply_total_size (node : Executable.Node) (target old total value : Nat) :
    (total+supplyContribution node target old value).size ≤ total.size+value.size+node.degree.size+1:=by
  have sum:=nat_add_size_le total (value*node.degree)
  have product:=NaturalCall.product_bits_length value.bits node.degree.bits
  simp only [Encoding.value_bits,Encoding.bits_length] at product
  by_cases selected : node.level=target ∧ node.parent=some old
  · simp only [supplyContribution,if_pos selected]
    omega
  · simp only [supplyContribution,if_neg selected,Nat.add_zero]
    omega
theorem supplyRangeSum_eq_map_range (nodes : List Executable.Node) (target old start : Nat)
    (values : List Nat) : supplyRangeSum nodes target old start values=
      ((List.range values.length).map (fun offset=>
        supplyContribution (nodes[start+offset]?.getD default) target old (values[offset]?.getD 0))).sum:=by
  induction values generalizing start with
  | nil=>simp [supplyRangeSum]
  | cons value values ih=>
    rw [supplyRangeSum,ih]
    simp only [List.length_cons,List.range_succ_eq_map,List.map_cons,List.map_map,List.sum_cons,
      Nat.add_zero,List.getElem?_cons_zero,Option.getD_some]
    congr 1
    apply congrArg List.sum
    apply List.map_congr_left
    intro offset _
    simp only [Function.comp_apply,List.getElem?_cons_succ]
    rw [show start+1+offset=start+(offset+1) by omega]
theorem supplyRangeSum_vista (vista : Executable.Vista) (weights : Array Nat) (r old : Nat)
    (length : weights.size=vista.nodes.size) :
    supplyRangeSum vista.nodes.toList (r+1) old 0 weights.toList=
      RealizabilityVerifier.supply vista weights r old:=by
  rw [supplyRangeSum_eq_map_range,RealizabilityVerifier.supply_scan]
  simp only [Array.length_toList,length,Nat.zero_add]
  apply congrArg List.sum
  apply List.map_congr_left
  intro index member
  have nodeInside : index<vista.nodes.size:=List.mem_range.mp member
  have weightInside : index<weights.size:=by omega
  have nodeList : index<vista.nodes.toList.length:=by simpa only [Array.length_toList] using nodeInside
  have weightList : index<weights.toList.length:=by simpa only [Array.length_toList] using weightInside
  simp only [supplyContribution,List.getElem?_eq_getElem nodeList,List.getElem?_eq_getElem weightList,
    Option.getD_some,Array.getElem_toList,Executable.Vista.node,Array.getElem?_eq_getElem nodeInside,
    RealizabilityVerifier.weight,Array.getElem?_eq_getElem weightInside]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def supplyLoopStore (store : Store 28) (nodes : List Executable.Node) (target old start total : Nat)
    (values : List Nat) (suffix : List Bool) : Store 28:=
  Function.update (Function.update (Function.update (Function.update store 23 []) 20 suffix)
    26 (total+supplyRangeSum nodes target old start values).bits)
      18 (List.replicate values.length true++store 18)
theorem supplyLoop_executes (store : Store 28) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 30,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (e24 : store 24=[]) (e27 : store 27=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (nodes : List Executable.Node) (start : Nat) (values : List Nat) (inside : start+values.length ≤ nodes.length)
    (nodeSuffix : List Bool) (nodeInput : store 17=Encoding.sequence Encoding.node nodes++nodeSuffix)
    (indexCounter : (store 18).length=start)
    (target old total : Nat) (level : store 22=target.bits) (parent : store 25=(old+1).bits)
    (accumulator : store 26=total.bits)
    (suffix : List Bool) (input : store 20=Encoding.sequence Encoding.natural values++suffix)
    (bits : List Bool) (counter : store 23=bits) (countEq : bits.length=values.length) :
    ∃ time ≤ values.length*(100000*((store 17).length+(store 20).length+total.size+
        target.size+(old+1).size+1+values.length*(store 17).length)^4+2)+1,
      Executes (forEach 23 supplyItem) store time (supplyLoopStore store nodes target old start total values suffix):=by
  induction values generalizing store start total bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 23=[]:=counter.trans emptyBits
    have source : store 20=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (23:Fin 30) supplyItem store empty
    have final : supplyLoopStore store nodes target old start total [] suffix=store:=by
      funext r
      by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r26 : r=26 <;>
        by_cases r23 : r=23 <;>
        simp [supplyLoopStore,supplyRangeSum,r18,r20,r26,r23,empty,source,accumulator]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons value values ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      have indexBound : start<nodes.length:=by simp only [List.length_cons] at inside;omega
      let index : Fin nodes.length:=⟨start,indexBound⟩
      let consumed:=Function.update store 23 bits
      let remaining:=Encoding.sequence Encoding.natural values++suffix
      have consumedWork (r : Fin 30) (small : r.val<17) (different : r≠1) : consumed r=[]:=by
        have n23 : r≠23:=by intro same;subst r;norm_num at small
        simp [consumed,n23,work r small different]
      have headInput : consumed 20=Encoding.natural.encode value++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (20:Fin 30)≠23),
          Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=supplyItem_executes consumed accepted tail
        (by simp [consumed,status]) consumedWork (by simp [consumed,e19])
        (by simp [consumed,e24]) (by simp [consumed,e27]) (by simp [consumed,e28]) (by simp [consumed,e29]) nodes index nodeSuffix
        (by simp [consumed,nodeInput]) (by simp [consumed,index,indexCounter]) target old total value
        (by simp [consumed,level]) (by simp [consumed,parent]) (by simp [consumed,accumulator]) remaining headInput
      let middle:=supplyItemStore consumed nodes[index] target old total value remaining
      let nextTotal:=total+supplyContribution nodes[index] target old value
      have middleWork (r : Fin 30) (small : r.val<17) (different : r≠1) : middle r=[]:=by
        have n18 : r≠18:=by intro same;subst r;norm_num at small
        have n20 : r≠20:=by intro same;subst r;norm_num at small
        have n26 : r≠26:=by intro same;subst r;norm_num at small
        simp [middle,supplyItemStore,n18,n20,n26,consumedWork r small different]
      have sourceSame : middle 17=store 17:=by simp [middle,supplyItemStore,consumed]
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle
        (by simp [middle,supplyItemStore,consumed,status]) middleWork
        (by simp [middle,supplyItemStore,consumed,e19]) (by simp [middle,supplyItemStore,consumed,e24])
        (by simp [middle,supplyItemStore,consumed,e27]) (by simp [middle,supplyItemStore,consumed,e28])
        (by simp [middle,supplyItemStore,consumed,e29]) (start+1) (by simp only [List.length_cons] at inside;omega)
        (sourceSame.trans nodeInput) (by simp [middle,supplyItemStore,consumed,indexCounter])
        nextTotal (by simp [middle,supplyItemStore,consumed,level])
        (by simp [middle,supplyItemStore,consumed,parent]) (by simp [middle,supplyItemStore,nextTotal])
        (by simp [middle,supplyItemStore,remaining]) bits
        (by simp [middle,supplyItemStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (23:Fin 30) supplyItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have selected : nodes[index]=nodes[start]?.getD default:=by simp [index,indexBound]
      have final : supplyLoopStore middle nodes target old (start+1) nextTotal values suffix=
          supplyLoopStore store nodes target old start total (value::values) suffix:=by
        funext r
        by_cases r18 : r=18 <;> by_cases r20 : r=20 <;> by_cases r26 : r=26 <;> by_cases r23 : r=23 <;>
          simp [supplyLoopStore,supplyRangeSum,middle,supplyItemStore,consumed,nextTotal,selected,
            r18,r20,r26,r23,Nat.add_assoc,List.replicate_succ',List.append_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have nodeSame : consumed 17=store 17:=by simp [consumed]
        have weightSame : consumed 20=store 20:=by simp [consumed]
        rw [nodeSame,weightSame] at bodyBound
        rw [sourceSame] at tailBound
        have degreeBound : nodes[index].degree.size ≤ (store 17).length:=by
          have fields:=node_supply_fields_size nodes[index]
          have member:=DagValidation.node_sequence_member_le nodes nodes[index] (List.getElem_mem index.isLt)
          rw [nodeInput,List.length_append]
          omega
        have sourceSize : (middle 20).length+nextTotal.size ≤ (store 20).length+total.size+(store 17).length:=by
          have sizeBound:=supply_total_size nodes[index] target old total value
          rw [input]
          simp only [middle,supplyItemStore,Function.update_of_ne (by decide : (20:Fin 30)≠18),
            Function.update_of_ne (by decide : (20:Fin 30)≠26),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append,Encoding.natural_length]
          dsimp only [nextTotal]
          omega
        let base:=(store 17).length+(store 20).length+total.size+target.size+(old+1).size+1+
          (value::values).length*(store 17).length
        have bodyLimit : bodyTime ≤ 100000*base^4:=by
          apply bodyBound.trans
          exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [base];omega) 4)
        have tailLimit : tailTime ≤ values.length*(100000*base^4+2)+1:=by
          apply tailBound.trans
          have totalSize : (store 17).length+(middle 20).length+nextTotal.size+target.size+(old+1).size+1+
              values.length*(store 17).length ≤ base:=by
            dsimp only [base]
            simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
            omega
          exact Nat.add_le_add_right (Nat.mul_le_mul_left _
            (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left totalSize 4)) 2)) 1
        change bodyTime+2+tailTime ≤ (value::values).length*(100000*base^4+2)+1
        simp only [List.length_cons]
        nlinarith
      · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
        exact tailRun
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def countLoop : Routine 38 := forEach 30 countCurrent
def countLoopResult (store : Store 38) (vista : Executable.Vista)
    (steps last ancestor start count : Nat) : Store 38 :=
  Function.update (Function.update (Function.update (Function.update store 30 []) 36
    (List.replicate count true++store 36)) 37 (start+count+1).bits) 39
      (List.replicate (Executable.descendantCountRange vista steps last ancestor start count) true++store 39)
theorem countLoop_executes (store : Store 38) (vista : Executable.Vista)
    (start last ancestor : Nat) (steps bits : List Bool)
    (inside : start+bits.length ≤ vista.nodes.size)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (indexAt : (store 36).length=start) (current : store 37=(start+1).bits)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (stepBudget : store 38=steps) (counter : store 30=bits) (flag : store 35=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ bits.length*(15000000000*((store 17).length+steps.length+
        (ancestor+1).size+last.size+1)^5+2)+1,
      Executes countLoop store time
        (countLoopResult store vista steps.length last ancestor start bits.length) := by
  induction bits generalizing store start with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (30:Fin 40) countCurrent store counter
    have final : countLoopResult store vista steps.length last ancestor start 0=store := by
      simp only [countLoopResult,List.replicate_zero,List.nil_append,Nat.add_zero,
        Executable.descendantCountRange_zero]
      rw [←current,←counter]
      simp only [Function.update_eq_self]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit bits ih=>
    let consumed:=Function.update store 30 bits
    have validIndex : start < vista.nodes.size := by simp only [List.length_cons] at inside;omega
    let index : Fin vista.nodes.size:=⟨start,validIndex⟩
    have consumedEmpty (r : Fin 40) (small : r.val ≤ 28) (different : r≠17) : consumed r=[] := by
      have n30 : r≠30 := by intro same;subst r;norm_num at small
      simp [consumed,n30,empty r small different]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩:=countCurrent_executes consumed vista index last ancestor steps
      (by simp [consumed,source]) (by simpa [consumed,index] using indexAt)
      (by simp [consumed,index,current]) (by simp [consumed,lastAt]) (by simp [consumed,target])
      (by simp [consumed,stepBudget]) (by simp [consumed,flag]) consumedEmpty
    let hit:=Executable.descendantSelected vista steps.length last ancestor start
    let middle:=countItemResult consumed start hit
    have bodyResult : bodyFinish.store=middle := bodyStore
    have middleEmpty (r : Fin 40) (small : r.val ≤ 28) (different : r≠17) : middle r=[] := by
      have n36 : r≠36 := by intro same;subst r;norm_num at small
      have n37 : r≠37 := by intro same;subst r;norm_num at small
      have n39 : r≠39 := by intro same;subst r;norm_num at small
      simp [middle,countItemResult,n36,n37,n39,consumedEmpty r small different]
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩:=ih middle (start+1)
      (by simp only [List.length_cons] at inside;omega)
      (by simp [middle,countItemResult,consumed,source])
      (by simp [middle,countItemResult,consumed,indexAt])
      (by simp [middle,countItemResult])
      (by simp [middle,countItemResult,consumed,lastAt])
      (by simp [middle,countItemResult,consumed,target])
      (by simp [middle,countItemResult,consumed,stepBudget])
      (by simp [middle,countItemResult,consumed])
      (by simp [middle,countItemResult,consumed,flag]) middleEmpty
    have first:=repeat_iteration (30:Fin 40) countCurrent store bit bits counter bodyTime bodyFinish bodyRun bodyHalt
    have final : countLoopResult middle vista steps.length last ancestor (start+1) bits.length=
        countLoopResult store vista steps.length last ancestor start (bit::bits).length := by
      funext r
      by_cases r30:r=30 <;> by_cases r36:r=36 <;> by_cases r37:r=37 <;> by_cases r39:r=39 <;>
        simp [countLoopResult,middle,countItemResult,consumed,Executable.descendantCountRange_succ,
          hit,r30,r36,r37,r39,←List.append_assoc,List.replicate_succ',
          Nat.add_comm,Nat.add_left_comm] <;> simp only [List.append_assoc,List.singleton_append]
    have sourceSame : (consumed 17).length=(store 17).length := by simp [consumed]
    have tableSame : (middle 17).length=(store 17).length := by simp [middle,countItemResult,consumed]
    rw [sourceSame] at bodyBound
    rw [tableSame] at tailBound
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · simp only [List.length_cons]
      nlinarith only [bodyBound,tailBound]
    · change Machine.run (step (forEach 30 countCurrent).program) (bodyTime+2+tailTime)
        ⟨0,store⟩=some tailFinish
      rw [Machine.run_add,first,Option.bind_some,bodyResult]
      exact tailRun
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def countAll : Routine 38 := sequence (pushBit 37 true)
  (sequence countLoop (sequence (clear 36) (clear 37)))
theorem countAll_executes (store : Store 38) (vista : Executable.Vista)
    (last ancestor : Nat) (steps bits : List Bool)
    (count : bits.length=vista.nodes.size)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (stepBudget : store 38=steps) (counter : store 30=bits)
    (e35 : store 35=[]) (e36 : store 36=[]) (e37 : store 37=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ 16000000000*((store 17).length+steps.length+(ancestor+1).size+last.size+1)^6,
      Executes countAll store time
        (Function.update (Function.update store 30 []) 39
          (List.replicate (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size) true++store 39)) := by
  have a:=pushBit_executes (37:Fin 40) true store
  rw [e37] at a
  let ready:=Function.update store 37 [true]
  obtain ⟨loopTime,loopBound,b⟩:=countLoop_executes ready vista 0 last ancestor steps bits
    (by omega) (by simp [ready,source]) (by simp [ready,e36]) (by simp [ready,Nat.bits])
    (by simp [ready,lastAt]) (by simp [ready,target]) (by simp [ready,stepBudget])
    (by simp [ready,counter]) (by simp [ready,e35]) (by
      intro r small different
      have n37 : r≠37 := by intro same;subst r;norm_num at small
      simp [ready,n37,empty r small different])
  let counted:=countLoopResult ready vista steps.length last ancestor 0 bits.length
  have c:=clear_executes (36:Fin 40) counted
  have indexLength : (counted 36).length=vista.nodes.size := by
    simp [counted,countLoopResult,ready,e36,count]
  rw [indexLength] at c
  let cleared:=Function.update counted 36 []
  have d:=clear_executes (37:Fin 40) cleared
  have codeLength : (cleared 37).length=(vista.nodes.size+1).size := by
    simp [cleared,counted,countLoopResult,count,Encoding.bits_length]
  rw [codeLength] at d
  have final : Function.update cleared 37 []=Function.update (Function.update store 30 []) 39
      (List.replicate (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size) true++store 39) := by
    funext r
    by_cases r30:r=30 <;> by_cases r36:r=36 <;> by_cases r37:r=37 <;> by_cases r39:r=39 <;>
      simp [cleared,counted,countLoopResult,ready,r30,r36,r37,r39,count,e36,e37]
  rw [final] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  have sourceSame : (ready 17).length=(store 17).length := by simp [ready]
  rw [sourceSame,count] at loopBound
  let K:=(store 17).length+steps.length+(ancestor+1).size+last.size+1
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  rw [Array.length_toList,←source] at nodes
  have nodeBound : vista.nodes.size ≤ K := by dsimp only [K];omega
  have codeBound : (vista.nodes.size+1).size ≤ K := by
    have size : (vista.nodes.size+1).size ≤ vista.nodes.size+1 := Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp only [K];omega
  have multiplied:=Nat.mul_le_mul_right (15000000000*K^5+2) nodeBound
  have power : K*K^5=K^6 := by ring
  have linear : K ≤ K^6:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^6:=Nat.one_le_pow _ _ (by dsimp only [K];omega)
  change loopTime ≤ vista.nodes.size*(15000000000*K^5+2)+1 at loopBound
  change 1+1+(loopTime+1+((vista.nodes.size+1)+1+((vista.nodes.size+1).size+1))) ≤ 16000000000*K^6
  nlinarith only [loopBound,multiplied,power,linear,one,nodeBound,codeBound]
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
def tableRoles : FullListWorkspace 23 :=
  ⟨![17,1,2,3,30,4,5,6,7,8,9,10,11,12,13,14,15],by decide⟩
def readTable : Routine 38 := sequence (pushBit 1 true)
  (sequence (readListHeader 23 tableRoles) (clear 1))
def tableReady (store : Store 38) (nodes : Array Executable.Node) : Store 38 :=
  Function.update (Function.update store 17 (Encoding.sequence Encoding.node nodes.toList)) 30
    (List.replicate nodes.size true)
theorem readTable_executes (store : Store 38) (nodes : Array Executable.Node)
    (source : store 17=(Encoding.array Encoding.node).encode nodes)
    (e30 : store 30=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ 2000*((store 17).length+1)^3,
      Executes readTable store time (tableReady store nodes) := by
  have a:=pushBit_executes (1:Fin 40) true store
  rw [empty 1 (by decide) (by decide)] at a
  let ready:=Function.update store 1 [true]
  obtain ⟨headerTime,headerBound,b⟩:=readListHeader_canonical 23 tableRoles ready true []
    (by simp [tableRoles,ready]) (by
      intro r member
      fin_cases r <;> simp_all [tableRoles,ready]) Encoding.node Encoding.node_positive_length
    nodes.toList [] (by simp [tableRoles,ready,source];rfl)
  let read:=Function.update (Function.update ready 17 (Encoding.sequence Encoding.node nodes.toList)) 30
    (List.replicate nodes.size true)
  have output : Function.update (Function.update ready (tableRoles 0)
      (Encoding.sequence Encoding.node nodes.toList++[])) (tableRoles 4) (List.replicate nodes.toList.length true)=read := by
    simp [tableRoles,read]
  rw [output] at b
  have c:=clear_executes (1:Fin 40) read
  have status : read 1=[true] := by simp [read,ready]
  rw [status,List.length_singleton] at c
  have final : Function.update read 1 []=tableReady store nodes := by
    funext r
    by_cases r1:r=1 <;> by_cases r17:r=17 <;> by_cases r30:r=30 <;>
      simp [read,ready,tableReady,r1,r17,r30,empty]
  rw [final] at c
  have sourceSame : (ready (tableRoles 0)).length=(store 17).length := by simp [ready,tableRoles]
  rw [sourceSame] at headerBound
  have one : 1 ≤ ((store 17).length+1)^3:=Nat.one_le_pow _ _ (by omega)
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
def countTable : Routine 38 := sequence readTable countAll
theorem countTable_executes (store : Store 38) (vista : Executable.Vista)
    (last ancestor : Nat) (steps : List Bool)
    (source : store 17=(Encoding.array Encoding.node).encode vista.nodes)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (stepBudget : store 38=steps)
    (e30 : store 30=[]) (e35 : store 35=[]) (e36 : store 36=[]) (e37 : store 37=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ 17000000000*((store 17).length+steps.length+(ancestor+1).size+last.size+1)^6,
      Executes countTable store time
        (Function.update (Function.update store 17 (Encoding.sequence Encoding.node vista.nodes.toList)) 39
          (List.replicate (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size) true++store 39)) := by
  obtain ⟨headerTime,headerBound,a⟩:=readTable_executes store vista.nodes source e30 empty
  let ready:=tableReady store vista.nodes
  obtain ⟨countTime,countBound,b⟩:=countAll_executes ready vista last ancestor steps
    (List.replicate vista.nodes.size true) (by simp)
    (by simp [ready,tableReady]) (by simp [ready,tableReady,lastAt]) (by simp [ready,tableReady,target])
    (by simp [ready,tableReady,stepBudget]) (by simp [ready,tableReady])
    (by simp [ready,tableReady,e35]) (by simp [ready,tableReady,e36]) (by simp [ready,tableReady,e37]) (by
      intro r small different
      have n30 : r≠30 := by intro same;subst r;norm_num at small
      simp [ready,tableReady,different,n30,empty r small different])
  have final : Function.update (Function.update ready 30 []) 39
      (List.replicate (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size) true++ready 39)=
      Function.update (Function.update store 17 (Encoding.sequence Encoding.node vista.nodes.toList)) 39
        (List.replicate (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size) true++store 39) := by
    funext r
    by_cases r17:r=17 <;> by_cases r30:r=30 <;> by_cases r39:r=39 <;>
      simp [ready,tableReady,r17,r30,r39,e30]
  rw [final] at b
  refine ⟨_,?_,a.sequence b⟩
  have shorter : (ready 17).length ≤ (store 17).length := by
    rw [source]
    change (Encoding.sequence Encoding.node vista.nodes.toList).length ≤
      (Encoding.natural.encode vista.nodes.size++Encoding.sequence Encoding.node vista.nodes.toList).length
    simp only [List.length_append]
    omega
  let K:=(store 17).length+steps.length+(ancestor+1).size+last.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have countLimit : countTime ≤ 16000000000*K^6 := countBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [K];omega) 6))
  have headerLimit : headerTime ≤ 2000*K^6 := headerBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [K];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have one : 1 ≤ K^6:=Nat.one_le_pow _ _ positive
  change headerTime+1+countTime ≤ 17000000000*K^6
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def countCompareRoles : Fin 6 ↪ Fin 40 := ⟨![37,31,35,0,1,2],by decide⟩
def countCompare : Routine 38 := sequence countAll
  (sequence (ofProgram (Unary.toBinaryProgram 37 39 37 0))
    (sequence (Binary.preservingComparison 34 countCompareRoles) (clear 37)))
theorem countCompare_executes (store : Store 38) (vista : Executable.Vista)
    (last ancestor weight : Nat) (steps bits : List Bool)
    (count : bits.length=vista.nodes.size)
    (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (weightAt : store 31=weight.bits)
    (stepBudget : store 38=steps) (counter : store 30=bits)
    (e35 : store 35=[]) (e36 : store 36=[]) (e37 : store 37=[]) (e39 : store 39=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ 17000000000*((store 17).length+steps.length+(ancestor+1).size+last.size+weight.size+1)^6,
      Executes countCompare store time
        (Function.update (Function.update store 30 []) 35
          [decide (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size ≤ weight)]) := by
  obtain ⟨countTime,countBound,a⟩:=countAll_executes store vista last ancestor steps bits count
    source lastAt target stepBudget counter e35 e36 e37 empty
  rw [e39,List.append_nil] at a
  let amount:=Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size
  let scanned:=Function.update store 30 []
  let counted:=Function.update scanned 39 (List.replicate amount true)
  obtain ⟨binaryTime,binaryBound,b⟩:=toBinary_executes 37 (39:Fin 40) 37 0
    (by decide) (by decide) (by decide) counted 0
    (by simp [counted,scanned,e37]) (by simp [counted,scanned,empty])
  have unaryLength : (counted 39).length=amount := by simp [counted]
  rw [unaryLength,Nat.zero_add] at b
  rw [unaryLength] at binaryBound
  let converted:=Function.update scanned 37 amount.bits
  have binaryStore : Function.update (Function.update counted 39 []) 37 amount.bits=converted := by
    simp only [counted,Function.update_idem]
    have initialEmpty : scanned 39=[] := by simp [scanned,e39]
    rw [←initialEmpty,Function.update_eq_self]
  rw [binaryStore] at b
  have c:=Binary.preservingComparison_executes 34 countCompareRoles converted
    (by simp [converted,scanned,countCompareRoles,empty])
    (by simp [converted,scanned,countCompareRoles,empty])
    (by simp [converted,scanned,countCompareRoles,empty])
  have left : converted (countCompareRoles 0)=amount.bits := by simp [converted,countCompareRoles]
  have right : converted (countCompareRoles 1)=weight.bits := by simp [converted,scanned,countCompareRoles,weightAt]
  have flag : converted (countCompareRoles 2)=[] := by simp [converted,scanned,countCompareRoles,e35]
  rw [left,right,flag] at c
  have comparison : Binary.compareBits true amount.bits weight.bits=decide (amount ≤ weight) := by
    apply Bool.eq_iff_iff.mpr
    simp [Binary.compareBits_le,Encoding.value_bits]
  rw [comparison] at c
  let compared:=Function.update converted 35 [decide (amount ≤ weight)]
  have d:=clear_executes (37:Fin 40) compared
  have current : compared 37=amount.bits := by simp [compared,converted]
  rw [current,Encoding.bits_length] at d
  have final : Function.update compared 37 []=Function.update scanned 35 [decide (amount ≤ weight)] := by
    funext r
    by_cases r37:r=37
    · subst r;simp [scanned,e37]
    · by_cases r35:r=35
      · subst r;simp [compared]
      · simp [compared,converted,r37,r35]
  rw [final] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  have amountBound : amount ≤ vista.nodes.size:=Executable.descendantCountRange_le vista steps.length last ancestor 0 vista.nodes.size
  have widthBound : amount.size ≤ amount:=Nat.size_le.mpr Nat.lt_two_pow_self
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  rw [Array.length_toList,←source] at nodes
  let K:=(store 17).length+steps.length+(ancestor+1).size+last.size+weight.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have countLimit : countTime ≤ 16000000000*K^6 := countBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [K];omega) 6))
  have amountSize : amount ≤ K := by dsimp only [K];omega
  have binaryLimit : binaryTime ≤ 8*K^2+1 := by
    have product:=Nat.mul_le_mul amountSize (show 0+amount+1 ≤ 2*K by omega)
    have expansion : 4*(K*(2*K))=8*K^2 := by ring
    nlinarith only [binaryBound,product,expansion]
  have comparisonBound:=Binary.preservingCompareCost_le amount.bits weight.bits
  simp only [Encoding.bits_length] at comparisonBound
  have square : K^2 ≤ K^6:=Nat.pow_le_pow_right positive (by decide)
  have linear : K ≤ K^6:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^6:=Nat.one_le_pow _ _ positive
  change countTime+1+(binaryTime+1+(Binary.preservingCompareCost amount.bits weight.bits+1+(amount.size+1))) ≤ 17000000000*K^6
  dsimp only [K] at countLimit binaryLimit square linear one ⊢
  omega
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
def weightRoles : DagUpdate.ReferenceWorkspace 26 :=
  ⟨![32,33,31,0,1,2,3,4,5,6,7,8,9,10],by decide⟩
def readWeight : Routine 38 := DagUpdate.referenceLookup 26 weightRoles
theorem readWeight_executes (store : Store 38) (weights : Array Nat) (ancestor : Nat)
    (source : store 32=(Encoding.array Encoding.natural).encode weights)
    (query : store 33=Encoding.natural.encode ancestor) (e31 : store 31=[])
    (empty : ∀ r : Fin 40,r.val ≤ 10 → store r=[]) :
    ∃ time ≤ 200*((store 32).length+(store 33).length+1)^3,
      Executes readWeight store time
        (Function.update store 31 (weights[ancestor]?.getD 0).bits) := by
  obtain ⟨time,bound,run⟩:=DagUpdate.referenceLookup_executes 26 weightRoles store weights.toList ancestor
    (by simpa [weightRoles,Encoding.array,Encoding.transport] using source) (by simp [weightRoles,query]) (by
      intro r n0 n1 n2
      fin_cases r <;> simp_all [weightRoles])
  refine ⟨time,?_,?_⟩
  · simpa [weightRoles] using bound
  · simpa [readWeight,weightRoles,e31] using run
theorem weight_size_le_encoded (weights : Array Nat) (index : Nat) :
    (weights[index]?.getD 0).size ≤ ((Encoding.array Encoding.natural).encode weights).length := by
  by_cases inside : index<weights.size
  · have member : weights[index]∈weights.toList := by simp
    have bound:=Encoding.array_member_length_le Encoding.natural weights weights[index] member
    simp only [Encoding.natural_length] at bound
    simp only [Array.getElem?_eq_getElem inside,Option.getD_some]
    omega
  · simp [Array.getElem?_eq_none (by omega : weights.size ≤ index)]
end Counting.StackMachine.AuditDescendant
end
section
namespace Counting.StackMachine.AuditDescendant
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def checkAncestor : Routine 38 := sequence readTable
  (sequence readWeight (sequence countCompare (clear 31)))
theorem checkAncestor_executes (store : Store 38) (vista : Executable.Vista)
    (weights : Array Nat) (last ancestor : Nat) (steps : List Bool)
    (source : store 17=(Encoding.array Encoding.node).encode vista.nodes)
    (weightsAt : store 32=(Encoding.array Encoding.natural).encode weights)
    (query : store 33=Encoding.natural.encode ancestor)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (stepBudget : store 38=steps)
    (e30 : store 30=[]) (e31 : store 31=[]) (e35 : store 35=[])
    (e36 : store 36=[]) (e37 : store 37=[]) (e39 : store 39=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ 18000000000*((store 17).length+(store 32).length+(store 33).length+
        steps.length+(ancestor+1).size+last.size+1)^6,
      Executes checkAncestor store time
        (Function.update (Function.update store 17 (Encoding.sequence Encoding.node vista.nodes.toList)) 35
          [decide (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size ≤
            weights[ancestor]?.getD 0)]) := by
  obtain ⟨headerTime,headerBound,a⟩:=readTable_executes store vista.nodes source e30 empty
  let ready:=tableReady store vista.nodes
  obtain ⟨weightTime,weightBound,b⟩:=readWeight_executes ready weights ancestor
    (by simp [ready,tableReady,weightsAt]) (by simp [ready,tableReady,query]) (by simp [ready,tableReady,e31]) (by
      intro r small
      have n17 : r≠17 := by intro same;subst r;norm_num at small
      have n30 : r≠30 := by intro same;subst r;norm_num at small
      simp [ready,tableReady,n17,n30,empty r (by omega) n17])
  let weight:=weights[ancestor]?.getD 0
  let weighted:=Function.update ready 31 weight.bits
  obtain ⟨countTime,countBound,c⟩:=countCompare_executes weighted vista last ancestor weight steps
    (List.replicate vista.nodes.size true) (by simp)
    (by simp [weighted,ready,tableReady]) (by simp [weighted,ready,tableReady,lastAt])
    (by simp [weighted,ready,tableReady,target]) (by simp [weighted])
    (by simp [weighted,ready,tableReady,stepBudget]) (by simp [weighted,ready,tableReady])
    (by simp [weighted,ready,tableReady,e35]) (by simp [weighted,ready,tableReady,e36])
    (by simp [weighted,ready,tableReady,e37]) (by simp [weighted,ready,tableReady,e39]) (by
      intro r small n17
      have n30 : r≠30 := by intro same;subst r;norm_num at small
      have n31 : r≠31 := by intro same;subst r;norm_num at small
      simp [weighted,ready,tableReady,n17,n30,n31,empty r small n17])
  let answer:=decide (Executable.descendantCountRange vista steps.length last ancestor 0 vista.nodes.size ≤ weight)
  let checked:=Function.update (Function.update weighted 30 []) 35 [answer]
  have d:=clear_executes (31:Fin 40) checked
  have weightWord : checked 31=weight.bits := by simp [checked,weighted]
  rw [weightWord,Encoding.bits_length] at d
  have final : Function.update checked 31 []=
      Function.update (Function.update store 17 (Encoding.sequence Encoding.node vista.nodes.toList)) 35 [answer] := by
    funext r
    by_cases r17:r=17 <;> by_cases r30:r=30 <;> by_cases r31:r=31 <;> by_cases r35:r=35 <;>
      simp [checked,weighted,ready,tableReady,r17,r30,r31,r35,e30,e31]
  rw [final] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  have shorter : (weighted 17).length ≤ (store 17).length := by
    rw [source]
    change (Encoding.sequence Encoding.node vista.nodes.toList).length ≤
      (Encoding.natural.encode vista.nodes.size++Encoding.sequence Encoding.node vista.nodes.toList).length
    simp only [List.length_append]
    omega
  have weightSize : weight.size ≤ (store 32).length := by
    rw [weightsAt]
    exact weight_size_le_encoded weights ancestor
  have sameWeights : (ready 32).length=(store 32).length := by simp [ready,tableReady]
  have sameQuery : (ready 33).length=(store 33).length := by simp [ready,tableReady]
  rw [sameWeights,sameQuery] at weightBound
  let K:=(store 17).length+(store 32).length+(store 33).length+steps.length+(ancestor+1).size+last.size+1
  have positive : 1 ≤ K := by dsimp only [K];omega
  have countLimit : countTime ≤ 17000000000*K^6 := countBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [K];omega) 6))
  have headerLimit : headerTime ≤ 2000*K^6 := headerBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [K];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have weightLimit : weightTime ≤ 200*K^6 := weightBound.trans
    (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left (by dsimp only [K];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have linear : K ≤ K^6:=Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^6:=Nat.one_le_pow _ _ positive
  have width : weight.size ≤ K := by dsimp only [K];omega
  change headerTime+1+(weightTime+1+(countTime+1+(weight.size+1))) ≤ 18000000000*K^6
  omega
theorem checkAncestor_auditDescendantAt (store : Store 38) (vista : Executable.Vista)
    (weights : Array Nat) (anchor last ancestor : Nat) (steps : List Bool)
    (stepCount : steps.length=last-anchor)
    (source : store 17=(Encoding.array Encoding.node).encode vista.nodes)
    (weightsAt : store 32=(Encoding.array Encoding.natural).encode weights)
    (query : store 33=Encoding.natural.encode ancestor)
    (lastAt : store 34=last.bits) (target : store 29=(ancestor+1).bits)
    (stepBudget : store 38=steps)
    (e30 : store 30=[]) (e31 : store 31=[]) (e35 : store 35=[])
    (e36 : store 36=[]) (e37 : store 37=[]) (e39 : store 39=[])
    (empty : ∀ r : Fin 40,r.val ≤ 28 → r≠17 → store r=[]) :
    ∃ time ≤ 18000000000*((store 17).length+(store 32).length+(store 33).length+
        steps.length+(ancestor+1).size+last.size+1)^6,
      Executes checkAncestor store time
        (Function.update (Function.update store 17 (Encoding.sequence Encoding.node vista.nodes.toList)) 35
          [Executable.auditDescendantAt vista weights anchor last ancestor]) := by
  obtain ⟨time,bound,run⟩:=checkAncestor_executes store vista weights last ancestor steps source weightsAt query
    lastAt target stepBudget e30 e31 e35 e36 e37 e39 empty
  exact ⟨time,bound,by simpa only [Executable.auditDescendantAt,stepCount] using run⟩
end Counting.StackMachine.AuditDescendant
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem sequence_key_length (node : Node) :
    (Encoding.sequence Encoding.natural node.key).length≤(Encoding.node.encode node).length+2 := by
  have leaderBound : (Encoding.natural.encode (if node.leader then 1 else 0)).length≤3 := by
    cases node.leader <;> decide
  rw [sequence_key]
  simp only [List.length_append,Encoding.node_length,Encoding.nodeBits,
    Encoding.natural_length,Encoding.sequence_length,Encoding.product] at leaderBound ⊢
  omega
end Counting.Executable
end


