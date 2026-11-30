-- Prove2me | Definitions.hex_f4.hex_96.Def_ADDN_Q01_04
-- name    : ADDN_Q01_04
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:18:21.032107+00:00
-- url     : https://prove2.me/theorems/f496d04e-0063-5c64-98ad-e599c084373f
-- title:
--   ADDN library part Q01_04
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackRealizabilityAccumulate`, `Counting.StackRealizabilityCountItem`, `Counting.StackRealizabilityCountsLoop`, `Counting.StackRealizabilityCountsPrefix`, `Counting.EncodingArrayUpdateBounds`, `Counting.StackRealizabilityPreservingSum`, `Counting.StackRealizabilitySelectedSum`, `Counting.StackRealizabilityChildHeader`, `Counting.StackRealizabilityChildFields`, `Counting.StackRealizabilityChildItem`, `Counting.RealizabilityInitialCountScan`, `Counting.StackRealizabilityChildSpec`, `Counting.StackRealizabilityChildLoop`, `Counting.StackRealizabilityChildPrefix`, `Counting.StackRealizabilityPreservingPass`, `Counting.StackRealizabilityChildPreserved`, `Counting.PropagationValueBounds` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms Arithmetic
set_option backward.isDefEq.respectTransparency false
def accumulatorFile (first second reversed framed : List Bool) : Store 2:=
  ![first,second,reversed,framed]
def accumulate : Routine 2:=sequence (ofProgram (Binary.addProgram 1 0 1 2))
  (sequence (ofProgram (Normalize.reversedProgram 2 2 3))
    (ofProgram (unframeProgram 1 3 0 1)))
theorem sum_bits_length (first second : List Bool) :
    (Encoding.value first+Encoding.value second).bits.length≤ first.length+second.length+1:=by
  have normalized:=normalize_length_le (addBits false first second)
  rw [normalize_eq_bits,addBits_value] at normalized
  simp only [Bool.toNat_false,Nat.add_zero] at normalized
  exact normalized.trans (addBits_length false first second)
theorem accumulate_executes (first second : List Bool) :
    ∃ time ≤ 11*(first.length+second.length)+20,
      Executes accumulate (accumulatorFile first second [] []) time
        (accumulatorFile (Encoding.value first+Encoding.value second).bits [] [] []):=by
  obtain ⟨addTime,addBound,added⟩:=binary_add_executes 1 0 1 2 (by decide) (by decide) (by decide)
    (accumulatorFile first second [] [])
  let sum:=addBits false first second
  have addStore : Function.update (Function.update (Function.update
      (accumulatorFile first second [] []) 0 []) 1 []) 2
      ((addBits false first second).reverse++[])=accumulatorFile [] [] sum.reverse []:=by
    funext r;fin_cases r <;> simp [accumulatorFile,sum]
  change Executes (ofProgram (Binary.addProgram 1 0 1 2)) (accumulatorFile first second [] []) addTime
    (Function.update (Function.update (Function.update (accumulatorFile first second [] []) 0 []) 1 []) 2
      ((addBits false first second).reverse++[])) at added
  rw [addStore] at added
  have formatted:=Normalize.reversed_executes 2 2 3 (by decide) (accumulatorFile [] [] sum.reverse [])
  have source : accumulatorFile [] [] sum.reverse [] 2=sum.reverse:=rfl
  have target : accumulatorFile [] [] sum.reverse [] 3=[]:=rfl
  rw [source,target,List.reverse_reverse,normalize_eq_bits,List.append_nil] at formatted
  have sumValue : Encoding.value sum=Encoding.value first+Encoding.value second:=by
    simp only [sum,addBits_value,Bool.toNat_false,Nat.add_zero]
  rw [sumValue] at formatted
  let result:=Encoding.value first+Encoding.value second
  have formatStore : Function.update (Function.update (accumulatorFile [] [] sum.reverse []) 2 []) 3
      (Encoding.frame result.bits)=accumulatorFile [] [] [] (Encoding.frame result.bits):=by
    funext r;fin_cases r <;> rfl
  rw [formatStore] at formatted
  let before:=accumulatorFile [] [] [] (Encoding.frame result.bits)
  have parsed:=unframe_canonical_executes 1 3 0 1 (by decide) (by decide) (by decide)
    before result.bits [] (by simp [before,accumulatorFile]) rfl
  have decoding : Executes (ofProgram (unframeProgram 1 3 0 1)) before (5*result.bits.length+2)
      (accumulatorFile result.bits [] [] []):=by
    convert parsed using 1
    funext r;fin_cases r <;> simp [before,accumulatorFile]
  have stripBound:=Normalize.stripCost_le sum.reverse
  simp only [List.length_reverse] at stripBound
  have sumBound:=addBits_length false first second
  have outputBound:=sum_bits_length first second
  change addTime≤3*(first.length+second.length)+3 at addBound
  exact ⟨_,by dsimp only [sum,result] at stripBound ⊢;omega,
    added.sequence (formatted.sequence decoding)⟩
def accumulateAt {registers : Nat} (roles : Fin 4 ↪ Fin (registers+2)) : Routine registers:=
  mapRegisters roles accumulate
theorem accumulateAt_executes {registers : Nat} (roles : Fin 4 ↪ Fin (registers+2))
    (store : Store registers) (emptyReversed : store (roles 2)=[]) (emptyFramed : store (roles 3)=[]) :
    ∃ time ≤ 11*((store (roles 0)).length+(store (roles 1)).length)+20,
      Executes (accumulateAt roles) store time
        (Function.update (Function.update store (roles 0)
          (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits) (roles 1) []):=by
  obtain ⟨time,bound,ran⟩:=accumulate_executes (store (roles 0)) (store (roles 1))
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame accumulate roles store _
    (accumulatorFile (store (roles 0)) (store (roles 1)) [] [])
    (accumulatorFile (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits [] [] [])
    time _ _ _ ran
  · funext r;fin_cases r <;> simp [accumulatorFile,emptyReversed,emptyFramed]
  · intro r;fin_cases r <;> simp [accumulatorFile,roles.injective.eq_iff,emptyReversed,emptyFramed]
  · intro r outside
    have zero : r≠roles 0:=fun equal=>outside 0 equal.symm
    have one : r≠roles 1:=fun equal=>outside 1 equal.symm
    simp [zero,one]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def countAccumulatorRoles : Fin 4 ↪ Fin 21:=⟨![19,20,2,3],by decide⟩
def countItem : Routine 19:=sequence (ofProgram (unframeProgram 18 17 20 4))
  (sequence (DagValidation.emptyFlag 20 1)
    (sequence (negateFlag 19 1)
      (sequence (ofProgram (combineFlagsProgram 19 1)) (accumulateAt countAccumulatorRoles))))
def countItemStore (store : Store 19) (accepted : Bool) (tail suffix : List Bool) (total value : Nat) : Store 19:=
  Function.update (Function.update (Function.update store 17 suffix) 19 (total+value).bits)
    1 ((accepted && decide (0<value))::tail)
theorem countItem_executes (store : Store 19) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e20 : store 20=[])
    (total value : Nat) (accumulator : store 19=total.bits) (suffix : List Bool)
    (input : store 17=Encoding.natural.encode value++suffix) :
    ∃ time ≤ 40*((store 17).length+total.size+1),
      Executes countItem store time (countItemStore store accepted tail suffix total value):=by
  have parsing:=unframe_canonical_executes 18 17 20 4 (by decide) (by decide) (by decide)
    store value.bits suffix input e4
  rw [e20,List.append_nil] at parsing
  let parsed:=Function.update (Function.update store 17 suffix) 20 value.bits
  have checking:=DagValidation.emptyFlag_executes (20:Fin 21) 1 parsed
  have valueAt : parsed 20=value.bits:=by simp [parsed]
  have statusAt : parsed 1=accepted::tail:=by simp [parsed,status]
  rw [valueAt,statusAt] at checking
  let flagged:=Function.update parsed 1 (decide (value.bits=[])::accepted::tail)
  have negating:=negateFlag_executes 19 1 flagged (decide (value.bits=[])) (accepted::tail)
    (by simp [flagged])
  let inverted:=Function.update flagged 1 ((!decide (value.bits=[]))::accepted::tail)
  have combining:=combineFlags_executes 19 1 inverted accepted (!decide (value.bits=[])) tail
    (by simp [inverted])
  have emptyIff : value.bits=[] ↔ value=0:=by
    constructor
    · intro empty
      have evaluated:=congrArg Encoding.value empty
      simpa only [Encoding.value_bits,Encoding.value] using evaluated
    · intro zero;subst value;rfl
  have positivity : (!decide (value.bits=[]))=decide (0<value):=by
    simp [emptyIff,Nat.pos_iff_ne_zero]
  have joined : Function.update inverted 1 ((accepted && !decide (value.bits=[]))::tail)=
      Function.update parsed 1 ((accepted && decide (0<value))::tail):=by
    simp only [inverted,flagged,Function.update_idem,positivity]
  rw [joined] at combining
  let checked:=Function.update parsed 1 ((accepted && decide (0<value))::tail)
  obtain ⟨sumTime,sumBound,adding⟩:=accumulateAt_executes countAccumulatorRoles checked
    (by simp [countAccumulatorRoles,checked,parsed,e2])
    (by simp [countAccumulatorRoles,checked,parsed,e3])
  have first : checked (countAccumulatorRoles 0)=total.bits:=by
    simp [countAccumulatorRoles,checked,parsed,accumulator]
  have second : checked (countAccumulatorRoles 1)=value.bits:=by
    simp [countAccumulatorRoles,checked,parsed]
  rw [first,second,Encoding.value_bits,Encoding.value_bits] at adding
  rw [first,second,Encoding.bits_length,Encoding.bits_length] at sumBound
  have final : Function.update (Function.update checked (countAccumulatorRoles 0) (total+value).bits)
      (countAccumulatorRoles 1) []=countItemStore store accepted tail suffix total value:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r19 : r=19 <;> by_cases r20 : r=20 <;>
      simp [countAccumulatorRoles,checked,parsed,countItemStore,r1,r17,r19,r20,e20]
  rw [final] at adding
  have valueLength : value.size≤(store 17).length:=by
    rw [input,List.length_append,Encoding.natural_length]
    omega
  have emptyCost : DagValidation.emptyFlagCost value.bits≤3:=by
    unfold DagValidation.emptyFlagCost;split_ifs <;> omega
  refine ⟨_,?_,parsing.sequence (checking.sequence (negating.sequence (combining.sequence adding)))⟩
  rw [Encoding.bits_length]
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def positiveCounts (values : List Nat) : Bool:=values.all (fun value=>decide (0<value))
theorem nat_add_size_le (first second : Nat) : (first+second).size≤ first.size+second.size+1:=by
  simpa only [Encoding.value_bits,Encoding.bits_length] using sum_bits_length first.bits second.bits
def countValuesStore (store : Store 19) (accepted : Bool) (tail suffix : List Bool)
    (total : Nat) (values : List Nat) : Store 19:=
  Function.update (Function.update (Function.update (Function.update store 18 []) 17 suffix)
    19 (total+values.sum).bits) 1 ((accepted && positiveCounts values)::tail)
theorem countValues_executes (store : Store 19) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e20 : store 20=[])
    (total : Nat) (accumulator : store 19=total.bits) (values : List Nat) (suffix : List Bool)
    (input : store 17=Encoding.sequence Encoding.natural values++suffix)
    (bits : List Bool) (counter : store 18=bits) (countEq : bits.length=values.length) :
    ∃ time ≤ values.length*(40*((store 17).length+total.size+1)+2)+1,
      Executes (forEach 18 countItem) store time (countValuesStore store accepted tail suffix total values):=by
  induction values generalizing store accepted total bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 18=[]:=counter.trans emptyBits
    have source : store 17=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (18:Fin 21) countItem store empty
    have final : countValuesStore store accepted tail suffix total []=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r18 : r=18 <;> by_cases r19 : r=19 <;>
        simp [countValuesStore,positiveCounts,r1,r17,r18,r19,status,empty,source,accumulator]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons value values ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      let consumed:=Function.update store 18 bits
      let remaining:=Encoding.sequence Encoding.natural values++suffix
      have headInput : consumed 17=Encoding.natural.encode value++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (17:Fin 21)≠18),
          Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=countItem_executes consumed accepted tail
        (by simp [consumed,status]) (by simp [consumed,e2]) (by simp [consumed,e3])
        (by simp [consumed,e4]) (by simp [consumed,e20]) total value (by simp [consumed,accumulator])
        remaining headInput
      let middle:=countItemStore consumed accepted tail remaining total value
      let nextAccepted:=accepted && decide (0<value)
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted
        (by simp [middle,countItemStore,nextAccepted])
        (by simp [middle,countItemStore,consumed,e2]) (by simp [middle,countItemStore,consumed,e3])
        (by simp [middle,countItemStore,consumed,e4]) (by simp [middle,countItemStore,consumed,e20])
        (total+value) (by simp [middle,countItemStore]) (by simp [middle,countItemStore,remaining])
        bits (by simp [middle,countItemStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (18:Fin 21) countItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : countValuesStore middle nextAccepted tail suffix (total+value) values=
          countValuesStore store accepted tail suffix total (value::values):=by
        funext r
        by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r18 : r=18 <;> by_cases r19 : r=19 <;>
          simp [countValuesStore,positiveCounts,middle,countItemStore,consumed,nextAccepted,
            r1,r17,r18,r19,Bool.and_assoc,Nat.add_assoc]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have sourceSame : consumed 17=store 17:=by simp [consumed]
        rw [sourceSame] at bodyBound
        have sourceSize : (middle 17).length+(total+value).size≤(store 17).length+total.size:=by
          have addedSize:=nat_add_size_le total value
          rw [input]
          simp only [middle,countItemStore,Function.update_of_ne (by decide : (17:Fin 21)≠1),
            Function.update_of_ne (by decide : (17:Fin 21)≠19),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append,Encoding.natural_length]
          omega
        have tailLimit : tailTime≤ values.length*(40*((store 17).length+total.size+1)+2)+1:=by
          apply tailBound.trans
          gcongr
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
set_option maxHeartbeats 1500000
def countsHeaderRoles : FullListWorkspace 4:=⟨![17,1,0,4,18,5,8,9,6,10,11,7,12,13,14,15,16],by decide⟩
def countsPrefix : Routine 19:=sequence (readListHeader 4 countsHeaderRoles)
  (sequence (ofProgram (ListPrograms.copyProgram 18 18 0 4)) (forEach 18 countItem))
def countsPrefixStore (store : Store 19) (accepted : Bool) (tail suffix : List Bool)
    (total : Nat) (values : List Nat) : Store 19:=
  Function.update (Function.update (Function.update (Function.update store 17 suffix)
    0 (List.replicate values.length true)) 19 (total+values.sum).bits)
      1 ((accepted && positiveCounts values)::tail)
theorem countsPrefix_executes (store : Store 19) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 21,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e20 : store 20=[])
    (total : Nat) (accumulator : store 19=total.bits) (values : List Nat) (suffix : List Bool)
    (input : store 17=(Encoding.list Encoding.natural).encode values++suffix) :
    ∃ time ≤ 2000*((store 17).length+total.size+1)^3,
      Executes countsPrefix store time (countsPrefixStore store accepted tail suffix total values):=by
  have positive (value : Nat) : 0<(Encoding.natural.encode value).length:=by
    simp only [Encoding.natural_length];omega
  have headerWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (countsHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [countsHeaderRoles,work,e18]
  obtain ⟨headerTime,headerBound,headerRun⟩:=readListHeader_canonical 4 countsHeaderRoles store accepted tail
    status headerWork Encoding.natural positive values suffix input
  let ready:=Function.update (Function.update store 17 (Encoding.sequence Encoding.natural values++suffix))
    18 (List.replicate values.length true)
  have copying:=copy_executes 18 18 0 4 (by decide) (by decide) (by decide) ready (by simp [ready,work])
  have count : ready 18=List.replicate values.length true:=by simp [ready]
  have empty : ready 0=[]:=by simp [ready,work]
  rw [count,empty,List.append_nil,List.length_replicate] at copying
  let copied:=Function.update ready 0 (List.replicate values.length true)
  obtain ⟨loopTime,loopBound,loopRun⟩:=countValues_executes copied accepted tail
    (by simp [copied,ready,status]) (by simp [copied,ready,work]) (by simp [copied,ready,work])
    (by simp [copied,ready,work]) (by simp [copied,ready,e20]) total (by simp [copied,ready,accumulator])
    values suffix (by simp [copied,ready]) (List.replicate values.length true)
    (by simp [copied,ready]) (by simp)
  have final : countValuesStore copied accepted tail suffix total values=countsPrefixStore store accepted tail suffix total values:=by
    funext r
    by_cases r0 : r=0 <;> by_cases r1 : r=1 <;> by_cases r17 : r=17 <;> by_cases r18 : r=18 <;>
      by_cases r19 : r=19 <;>
      simp [countValuesStore,countsPrefixStore,copied,ready,r0,r1,r17,r18,r19,e18]
  rw [final] at loopRun
  have shorter : (copied 17).length≤(store 17).length:=by
    rw [input]
    change (Encoding.sequence Encoding.natural values++suffix).length≤
      ((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++suffix).length
    simp only [List.length_append]
    omega
  have countBound : values.length≤(store 17).length:=by
    have count:=VerifiedParser.sequence_count_le positive values
    rw [input]
    change values.length≤((Encoding.natural.encode values.length++Encoding.sequence Encoding.natural values)++suffix).length
    simp only [List.length_append]
    omega
  let S:=(store 17).length+total.size+1
  have spos : 1≤ S:=by dsimp only [S];omega
  have countS : values.length≤ S:=by dsimp only [S];omega
  have inputS : (copied 17).length+total.size+1≤ S:=by dsimp only [S];omega
  have loopLimit : loopTime≤40*S^2+2*S+1:=by
    have bounded : loopTime≤ S*(40*S+2)+1:=loopBound.trans (by gcongr)
    nlinarith
  change headerTime≤1820*((store 17).length+1)^3 at headerBound
  have headerLimit : headerTime≤1820*S^3:=by apply headerBound.trans;gcongr;dsimp only [S];omega
  have square : S^2≤ S^3:=Nat.pow_le_pow_right spos (by decide)
  have linear : S≤ S^3:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^3:=Nat.one_le_pow _ _ spos
  exact ⟨headerTime+1+(5*values.length+2+1+loopTime),by change _≤2000*S^3;omega,
    headerRun.sequence (copying.sequence loopRun)⟩
end Counting.StackMachine.RealizabilityCheck
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Encoding
theorem sequence_set_length_le {α : Type} (codec : Codec α) (values : List α)
    (index : Nat) (replacement : α) :
    (sequence codec (values.set index replacement)).length ≤
      (sequence codec values).length+(codec.encode replacement).length := by
  induction values generalizing index with
  | nil=>simp [sequence]
  | cons first rest ih=>
    cases index with
    | zero=>simp only [List.set_cons_zero,sequence,List.length_append];omega
    | succ index=>
      have bound:=ih index
      simp only [List.set_cons_succ,sequence,List.length_append]
      omega
theorem list_set_length_le {α : Type} (codec : Codec α) (values : List α)
    (index : Nat) (replacement : α) :
    ((list codec).encode (values.set index replacement)).length ≤
      ((list codec).encode values).length+(codec.encode replacement).length := by
  have bound:=sequence_set_length_le codec values index replacement
  simp only [list,List.length_set,List.length_append]
  omega
theorem array_setIfInBounds_length_le {α : Type} (codec : Codec α) (values : Array α)
    (index : Nat) (replacement : α) :
    ((array codec).encode (values.setIfInBounds index replacement)).length ≤
      ((array codec).encode values).length+(codec.encode replacement).length := by
  simpa only [array,transport,Array.toList_setIfInBounds] using
    list_set_length_le codec values.toList index replacement
theorem naturalArray_setIfInBounds_length (values : Array Nat) (index replacement : Nat) :
    ((array natural).encode (values.setIfInBounds index replacement)).length ≤
      ((array natural).encode values).length+2*replacement.size+1 := by
  simpa only [natural_length,Nat.add_assoc] using array_setIfInBounds_length_le natural values index replacement
theorem array_updates_length_le {α : Type} (codec : Codec α) (values : Array α)
    (updates : List (Nat×α)) :
    ((array codec).encode (updates.foldl (fun state update=>state.setIfInBounds update.1 update.2) values)).length ≤
      ((array codec).encode values).length+(updates.map (fun update=>(codec.encode update.2).length)).sum := by
  induction updates generalizing values with
  | nil=>simp
  | cons update rest ih=>
    have one:=array_setIfInBounds_length_le codec values update.1 update.2
    have more:=ih (values.setIfInBounds update.1 update.2)
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    omega
end Counting.Encoding
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
def preservingSumRoles {extra : Nat} (roles : Fin 5 ↪ Fin (extra+5)) : Fin 4 ↪ Fin (extra+5) where
  toFun i:=roles (![0,2,3,4] i)
  inj':=by
    intro a b same
    have selected:=roles.injective same
    fin_cases a <;> fin_cases b <;> simp_all
def preservingSum (extra : Nat) (roles : Fin 5 ↪ Fin (extra+5)) : Routine (extra+3):=
  sequence (ofProgram (ListPrograms.copyProgram (extra+2) (roles 1) (roles 2) (roles 4)))
    (accumulateAt (preservingSumRoles roles))
theorem preservingSum_executes (extra : Nat) (roles : Fin 5 ↪ Fin (extra+5))
    (store : Store (extra+3)) (e2 : store (roles 2)=[]) (e3 : store (roles 3)=[]) (e4 : store (roles 4)=[]) :
    ∃ time ≤ 30*((store (roles 0)).length+(store (roles 1)).length+1),
      Executes (preservingSum extra roles) store time
        (Function.update store (roles 0)
          (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits):=by
  have ne (i j : Fin 5) (different : i≠j) : roles i≠roles j:=fun same=>different (roles.injective same)
  have copying:=copy_executes (extra+2) (roles 1) (roles 2) (roles 4)
    (ne 1 2 (by decide)) (ne 1 4 (by decide)) (ne 2 4 (by decide)) store e4
  rw [e2,List.append_nil] at copying
  let copied:=Function.update store (roles 2) (store (roles 1))
  obtain ⟨addTime,addBound,adding⟩:=accumulateAt_executes (preservingSumRoles roles) copied
    (by simp [preservingSumRoles,copied,roles.injective.eq_iff,e3])
    (by simp [preservingSumRoles,copied,roles.injective.eq_iff,e4])
  have first : copied (preservingSumRoles roles 0)=store (roles 0):=by
    simp [preservingSumRoles,copied,roles.injective.eq_iff]
  have second : copied (preservingSumRoles roles 1)=store (roles 1):=by simp [preservingSumRoles,copied]
  rw [first,second] at addBound adding
  change Executes (accumulateAt (preservingSumRoles roles)) copied addTime
    (Function.update (Function.update copied (roles 0)
      (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits) (roles 2) []) at adding
  have final : Function.update (Function.update copied (roles 0)
      (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits) (roles 2) []=
      Function.update store (roles 0)
        (Encoding.value (store (roles 0))+Encoding.value (store (roles 1))).bits:=by
    funext r
    by_cases r0 : r=roles 0 <;> by_cases r2 : r=roles 2 <;>
      simp [copied,r0,r2,roles.injective.eq_iff,e2]
  rw [final] at adding
  exact ⟨_,by omega,copying.sequence adding⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def selectedFirstRoles : Fin 6 ↪ Fin 10:=⟨![0,1,6,7,8,9],by decide⟩
def selectedSecondRoles : Fin 6 ↪ Fin 10:=⟨![2,3,6,7,8,9],by decide⟩
def selectedSumRoles : Fin 5 ↪ Fin 10:=⟨![5,4,7,8,9],by decide⟩
def selectedSum : Routine 8:=sequence (Compare.preservingEquality 4 selectedFirstRoles)
  (sequence (Compare.preservingEquality 4 selectedSecondRoles)
    (sequence (ofProgram (combineFlagsProgram 8 6))
      (branchRoutine 6 (preservingSum 5 selectedSumRoles) (skip 8))))
def selectedSumCondition (store : Store 8) : Bool:=
  decide (store 0=store 1) && decide (store 2=store 3)
theorem selectedSum_executes (store : Store 8)
    (empty : ∀ r : Fin 10,6 ≤ r.val → store r=[]) :
    ∃ time ≤ 60*((store 0).length+(store 1).length+(store 2).length+(store 3).length+
        (store 4).length+(store 5).length+1),
      Executes selectedSum store time
        (if selectedSumCondition store then Function.update store 5
          (Encoding.value (store 5)+Encoding.value (store 4)).bits else store):=by
  let first:=decide (store 0=store 1)
  let second:=decide (store 2=store 3)
  have firstRun:=Compare.preservingEquality_executes 4 selectedFirstRoles store
    (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
  change Executes (Compare.preservingEquality 4 selectedFirstRoles) store
    (Compare.preservingCost (store 0) (store 1)) (Function.update store 6 (first::store 6)) at firstRun
  rw [empty 6 (by decide)] at firstRun
  let firstStore:=Function.update store 6 [first]
  have secondRun:=Compare.preservingEquality_executes 4 selectedSecondRoles firstStore
    (by simp [selectedSecondRoles,firstStore,empty])
    (by simp [selectedSecondRoles,firstStore,empty])
    (by simp [selectedSecondRoles,firstStore,empty])
  change Executes (Compare.preservingEquality 4 selectedSecondRoles) firstStore
    (Compare.preservingCost (firstStore 2) (firstStore 3))
      (Function.update firstStore 6 (decide (firstStore 2=firstStore 3)::firstStore 6)) at secondRun
  have secondResult : Function.update firstStore 6 (decide (firstStore 2=firstStore 3)::firstStore 6)=
      Function.update store 6 [second,first]:=by simp [firstStore,second]
  rw [secondResult] at secondRun
  have secondLeft : firstStore 2=store 2:=by simp [firstStore]
  have secondRight : firstStore 3=store 3:=by simp [firstStore]
  rw [secondLeft,secondRight] at secondRun
  let bothStore:=Function.update store 6 [second,first]
  have combining:=combineFlags_executes 8 6 bothStore first second [] (by simp [bothStore])
  have combinedStore : Function.update bothStore 6 [first&&second]=Function.update store 6 [first&&second]:=by
    simp [bothStore]
  rw [combinedStore] at combining
  let checked:=Function.update store 6 [first&&second]
  have restored : Function.update checked 6 []=store:=by
    simp only [checked,Function.update_idem,←empty 6 (by decide),Function.update_eq_self]
  have firstCost:=Compare.preservingCost_le (store 0) (store 1)
  have secondCost:=Compare.preservingCost_le (store 2) (store 3)
  by_cases selected : (first&&second)=true
  · obtain ⟨sumTime,sumBound,summing⟩:=preservingSum_executes 5 selectedSumRoles store
      (empty 7 (by decide)) (empty 8 (by decide)) (empty 9 (by decide))
    change sumTime ≤ 30*((store 5).length+(store 4).length+1) at sumBound
    change Executes (preservingSum 5 selectedSumRoles) store sumTime
      (Function.update store 5 (Encoding.value (store 5)+Encoding.value (store 4)).bits) at summing
    have branched:=branch_executes_true (6:Fin 10) (preservingSum 5 selectedSumRoles) (skip 8) checked
      _ [] sumTime (by simp [checked,selected]) (by rw [restored];exact summing)
    have condition : selectedSumCondition store=true:=selected
    rw [condition]
    exact ⟨_,by omega,firstRun.sequence (secondRun.sequence (combining.sequence branched))⟩
  · have condition : (first&&second)=false:=Bool.eq_false_iff.mpr selected
    have branched:=branch_executes_false (6:Fin 10) (preservingSum 5 selectedSumRoles) (skip 8) checked
      store [] 0 (by simp [checked,condition]) (by rw [restored];exact Routine.skip_executes store)
    have failed : selectedSumCondition store=false:=condition
    rw [failed]
    exact ⟨_,by omega,firstRun.sequence (secondRun.sequence (combining.sequence branched))⟩
theorem selectedSumCondition_naturals (store : Store 8) (level target parent old : Nat)
    (a : store 0=level.bits) (b : store 1=target.bits) (c : store 2=parent.bits) (d : store 3=old.bits) :
    selectedSumCondition store=decide (level=target ∧ parent=old):=by
  apply Bool.eq_iff_iff.mpr
  simp only [selectedSumCondition,a,b,c,d,Encoding.bits_injective.eq_iff,Bool.and_eq_true,decide_eq_true_eq]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def childHeaderRoles : Fin 20 ↪ Fin 27 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 27=>r.val) same
def childHeader : Routine 25:=mapRegisters childHeaderRoles DagValidation.selectedHeader
def childHeaderStore (store : Store 25) (node : Executable.Node) : Store 25:=
  fun r=>if r=19 then DagValidation.nodeSuffix node else if r=0 then node.level.bits
    else if r=2 then (DagValidation.parentCode node).bits else if r=3 then [node.leader] else store r
theorem childHeader_executes (store : Store 25) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 27,r.val<17 → r≠1 → store r=[])
    (e19 : store 19=[]) (nodes : List Executable.Node) (index : Fin nodes.length)
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node nodes++suffix)
    (counter : (store 18).length=index.val) :
    ∃ time ≤ 7000*((store 17).length+1)^4,
      Executes childHeader store time (childHeaderStore store nodes[index]):=by
  let original : Store 18:=store ∘ childHeaderRoles
  have originalWork (r : Fin 17) (different : r≠1) : original (DagParser.nodeRoles r)=[]:=by
    apply work (childHeaderRoles (DagParser.nodeRoles r)) (by exact r.isLt)
    intro same
    apply different
    apply Fin.ext
    simpa [childHeaderRoles,DagParser.nodeRoles] using congrArg (fun r:Fin 27=>r.val) same
  obtain ⟨time,bound,ran⟩:=DagValidation.selectedHeader_get original accepted tail status originalWork e19
    nodes index suffix input counter
  have relocated : Executes childHeader store time (childHeaderStore store nodes[index]):=by
    apply relocate_executes_frame DagValidation.selectedHeader childHeaderRoles store _ original
      (DagValidation.selectedHeaderStore original nodes[index]) time rfl _ _ ran
    · intro r
      fin_cases r <;> simp [childHeaderStore,DagValidation.selectedHeaderStore,original,childHeaderRoles]
    · intro r outside
      have n0 : r≠0:=by intro same;subst r;exact outside 0 rfl
      have n2 : r≠2:=by intro same;subst r;exact outside 2 rfl
      have n3 : r≠3:=by intro same;subst r;exact outside 3 rfl
      have n19 : r≠19:=by intro same;subst r;exact outside 19 rfl
      simp [childHeaderStore,n0,n2,n3,n19]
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
  have linear : S≤ S^4:=Nat.le_self_pow (by decide) _
  refine ⟨time,?_,relocated⟩
  change time≤7000*S^4
  dsimp only [S] at leading linear ⊢
  omega
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def childSelectedRoles : Fin 10 ↪ Fin 27:=⟨![0,22,2,25,24,21,26,4,5,6],by decide⟩
def childFieldsSum : Routine 25:=mapRegisters childSelectedRoles selectedSum
def childContribution (node : Executable.Node) (target old value : Nat) : Nat:=
  if node.level=target ∧ node.parent=some old then value else 0
theorem parentCode_succ_iff (node : Executable.Node) (old : Nat) :
    DagValidation.parentCode node=old+1 ↔ node.parent=some old:=by
  cases parent:node.parent <;> simp [DagValidation.parentCode,parent]
theorem childFieldsSum_executes (store : Store 25) (node : Executable.Node)
    (target old value total : Nat)
    (level : store 0=node.level.bits) (parent : store 2=(DagValidation.parentCode node).bits)
    (targetInput : store 22=target.bits) (oldInput : store 25=(old+1).bits)
    (weight : store 24=value.bits) (accumulator : store 21=total.bits)
    (e4 : store 4=[]) (e5 : store 5=[]) (e6 : store 6=[]) (e26 : store 26=[]) :
    ∃ time ≤ 60*(node.level.size+target.size+(DagValidation.parentCode node).size+(old+1).size+
        value.size+total.size+1),
      Executes childFieldsSum store time
        (Function.update store 21 (total+childContribution node target old value).bits):=by
  let original : Store 8:=store ∘ childSelectedRoles
  have empty (r : Fin 10) (large : 6 ≤ r.val) : original r=[]:=by
    fin_cases r
    all_goals try norm_num at large
    all_goals simp [original,childSelectedRoles,e4,e5,e6,e26]
  obtain ⟨time,bound,ran⟩:=selectedSum_executes original empty
  have first : original 0=node.level.bits:=by simp [original,childSelectedRoles,level]
  have second : original 1=target.bits:=by simp [original,childSelectedRoles,targetInput]
  have third : original 2=(DagValidation.parentCode node).bits:=by simp [original,childSelectedRoles,parent]
  have fourth : original 3=(old+1).bits:=by simp [original,childSelectedRoles,oldInput]
  have fifth : original 4=value.bits:=by simp [original,childSelectedRoles,weight]
  have sixth : original 5=total.bits:=by simp [original,childSelectedRoles,accumulator]
  rw [first,second,third,fourth,fifth,sixth] at bound
  simp only [Encoding.bits_length] at bound
  have condition:=selectedSumCondition_naturals original node.level target (DagValidation.parentCode node)
    (old+1) first second third fourth
  simp only [parentCode_succ_iff] at condition
  rw [condition,fifth,sixth,Encoding.value_bits,Encoding.value_bits] at ran
  have final : (if decide (node.level=target ∧ node.parent=some old) then
      Function.update original 5 (total+value).bits else original)=
      Function.update original 5 (total+childContribution node target old value).bits:=by
    by_cases selected : node.level=target ∧ node.parent=some old
    · simp [selected,childContribution]
    · simp [selected,childContribution,←sixth]
  rw [final] at ran
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame selectedSum childSelectedRoles store _ original
    (Function.update original 5 (total+childContribution node target old value).bits) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [original,childSelectedRoles]
  · intro r outside
    have n21 : r≠21:=by intro same;subst r;exact outside 5 rfl
    simp [n21]
end Counting.StackMachine.RealizabilityCheck
end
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
namespace Counting.RealizabilityVerifier
open Executable
theorem filtered_sum_scan {α : Type} (values : List α) (predicate : α → Bool) (value : α → Nat) :
    ((values.filter predicate).map value).sum=
      (values.map (fun a => if predicate a then value a else 0)).sum := by
  induction values with
  | nil => rfl
  | cons head rest ih =>
    cases accepted : predicate head <;> simp [accepted,ih]
theorem initialCount_scan (vista : Vista) (weights : Array Nat) (b : Bool) :
    initialCount vista weights b=
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=0 ∧ (vista.node i).leader=b then weight weights i else 0)).sum := by
  rw [initialCount,levelNodes,filtered_sum_scan]
  congr 1
  apply List.map_congr_left
  intro i _member
  by_cases level : (vista.node i).level=0 <;>
    by_cases leader : (vista.node i).leader=b <;> simp [level,leader]
theorem childCount_scan (vista : Vista) (weights : Array Nat) (r old : Nat) :
    childCount vista weights r old=
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=r+1 ∧ (vista.node i).parent=some old then weight weights i else 0)).sum := by
  rw [childCount,children,levelNodes,filtered_sum_scan,filtered_sum_scan]
  congr 1
  apply List.map_congr_left
  intro i _member
  by_cases level : (vista.node i).level=r+1 <;>
    by_cases parent : (vista.node i).parent=some old <;> simp [level,parent]
theorem supply_scan (vista : Vista) (weights : Array Nat) (r old : Nat) :
    supply vista weights r old=
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=r+1 ∧ (vista.node i).parent=some old
        then weight weights i*(vista.node i).degree else 0)).sum := by
  rw [supply,children,levelNodes,filtered_sum_scan,filtered_sum_scan]
  congr 1
  apply List.map_congr_left
  intro i _member
  by_cases level : (vista.node i).level=r+1 <;>
    by_cases parent : (vista.node i).parent=some old <;> simp [level,parent]
theorem demand_scan (vista : Vista) (weights : Array Nat) (r old : Nat) :
    demand vista weights r old=
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=r+1 then weight weights i*countFrom (vista.node i) old else 0)).sum := by
  rw [demand,levelNodes,filtered_sum_scan]
  simp only [beq_iff_eq]
theorem hidden_scan (N : Nat) (vista : Vista) (weights : Array Nat) (r : Nat) :
    hidden N vista weights r=N-
      ((List.range vista.nodes.size).map (fun i =>
        if (vista.node i).level=r+1 then weight weights i else 0)).sum := by
  rw [hidden,levelNodes,filtered_sum_scan]
  simp only [beq_iff_eq]
end Counting.RealizabilityVerifier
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
def preservedPass (body : Routine 34) : Routine 34:=
  sequence (ofProgram (ListPrograms.copyProgram 33 34 17 33))
    (sequence (ofProgram (ListPrograms.copyProgram 33 35 20 33))
      (sequence body (sequence (clear 17) (clear 20))))
def preparedPassStore (store : Store 34) : Store 34:=
  Function.update (Function.update store 17 (store 34)) 20 (store 35)
def finishedPassStore (result : Store 34) : Store 34:=
  Function.update (Function.update result 17 []) 20 []
theorem preservedPass_executes (body : Routine 34) (store result : Store 34) (time : Nat)
    (e17 : store 17=[]) (e20 : store 20=[]) (e33 : store 33=[])
    (bodyRun : Executes body (preparedPassStore store) time result) :
    Executes (preservedPass body) store
      (time+5*((store 34).length+(store 35).length)+(result 17).length+(result 20).length+10)
      (finishedPassStore result):=by
  have first:=copy_executes 33 34 17 33 (by decide) (by decide) (by decide) store e33
  rw [e17,List.append_nil] at first
  let copied:=Function.update store 17 (store 34)
  have second:=copy_executes 33 35 20 33 (by decide) (by decide) (by decide) copied
    (by simp [copied,e33])
  have source : copied 35=store 35:=by simp [copied]
  have destination : copied 20=[]:=by simp [copied,e20]
  rw [source,destination,List.append_nil] at second
  have clearNodes:=clear_executes (17:Fin 36) result
  let noNodes:=Function.update result 17 []
  have clearWeights:=clear_executes (20:Fin 36) noNodes
  have remaining : noNodes 20=result 20:=by simp [noNodes]
  rw [remaining] at clearWeights
  have completed:=first.sequence (second.sequence (bodyRun.sequence (clearNodes.sequence clearWeights)))
  convert completed using 1 <;> first | rfl | omega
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
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
theorem children_length_le_size (vista : Vista) (parent level : Nat) :
    (children vista parent level).length ≤ vista.nodes.size := by
  apply (List.length_filter_le _ _).trans
  simpa only [levelNodes,List.length_range] using
    List.length_filter_le (fun i=>(vista.node i).level==level) (List.range vista.nodes.size)
private theorem bounded_map_sum (indices : List Nat) (value : Nat→Nat) (bound : Nat)
    (bounded : ∀ i∈indices,value i ≤ bound) :
    (indices.map value).sum ≤ indices.length*bound := by
  induction indices with
  | nil=>simp
  | cons i rest ih=>
    have first:=bounded i (by simp)
    have tail:=ih (fun j member=>bounded j (by simp [member]))
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    nlinarith only [first,tail]
theorem updateNodes_value_bound (vista : Vista) (r : Nat) (nodes : List Nat) (weights : Array Nat)
    (size : weights.size=vista.nodes.size) (distinct : nodes.Nodup)
    (atLevel : ∀ i∈nodes,i∈levelNodes vista r) (M : Nat)
    (bounded : ∀ i : Nat,(weights[i]?.getD 0) ≤ M) (index : Nat) :
    (updateNodes vista r nodes weights)[index]?.getD 0 ≤ M*(vista.nodes.size+1) := by
  by_cases present : index∈nodes
  · rw [updateNodes_entry vista r nodes weights size distinct atLevel index present]
    have summands:=bounded_map_sum (children vista index (r+1)) (fun i=>weights[i]?.getD 0) M
      (fun i _=>bounded i)
    have count:=children_length_le_size vista index (r+1)
    have scaled:=Nat.mul_le_mul_right M count
    nlinarith only [summands,scaled,Nat.zero_le M]
  · rw [updateNodes_unchanged vista r nodes weights index present]
    have old:=bounded index
    nlinarith only [old,Nat.zero_le (M*vista.nodes.size)]
theorem propagateLevel_value_bound (vista : Vista) (weights : Array Nat) (r M : Nat)
    (size : weights.size=vista.nodes.size) (bounded : ∀ i : Nat,(weights[i]?.getD 0) ≤ M) (index : Nat) :
    (propagateLevel vista weights r)[index]?.getD 0 ≤ M*(vista.nodes.size+1) :=
  updateNodes_value_bound vista r (levelNodes vista r) weights size (levelNodes_nodup vista r)
    (fun _ member=>member) M bounded index
theorem propagateDown_value_bound (vista : Vista) (weights : Array Nat) (rounds M : Nat)
    (size : weights.size=vista.nodes.size) (bounded : ∀ i : Nat,(weights[i]?.getD 0) ≤ M) (index : Nat) :
    (propagateDown vista rounds weights)[index]?.getD 0 ≤ M*(vista.nodes.size+1)^rounds := by
  induction rounds generalizing weights M with
  | zero=>simpa [propagateDown] using bounded index
  | succ rounds ih=>
    rw [propagateDown_succ]
    have next:=ih (propagateLevel vista weights rounds) (M*(vista.nodes.size+1))
      ((propagateLevel_size vista rounds weights).trans size)
      (propagateLevel_value_bound vista weights rounds M size bounded)
    convert next using 1
    ring
theorem propagateDown_size_bound (vista : Vista) (weights : Array Nat) (rounds M : Nat)
    (size : weights.size=vista.nodes.size) (bounded : ∀ i : Nat,(weights[i]?.getD 0) ≤ M) (index : Nat) :
    ((propagateDown vista rounds weights)[index]?.getD 0).size ≤
      M.size+rounds*(vista.nodes.size+1).size := by
  have value:=propagateDown_value_bound vista weights rounds M size bounded index
  have positive : 0<(vista.nodes.size+1)^rounds := pow_pos (by omega) _
  have power : (vista.nodes.size+1)^rounds ≤ (2^(vista.nodes.size+1).size)^rounds :=
    Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_size_self (vista.nodes.size+1))) _
  have high : M*(vista.nodes.size+1)^rounds < 2^(M.size+rounds*(vista.nodes.size+1).size) := by
    calc
      _ < 2^M.size*(vista.nodes.size+1)^rounds := Nat.mul_lt_mul_of_pos_right (Nat.lt_size_self M) positive
      _ ≤ 2^M.size*(2^(vista.nodes.size+1).size)^rounds := Nat.mul_le_mul_left _ power
      _ = _ := by rw [←pow_mul,←pow_add];congr 1;ring
  exact Nat.size_le.mpr (value.trans_lt high)
end Counting.Executable
end


