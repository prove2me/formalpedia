-- Prove2me | Definitions.hex_c9.hex_92.Def_ADDN_P01_02
-- name    : ADDN_P01_02
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:03:43.936461+00:00
-- url     : https://prove2.me/theorems/c99201a2-80dc-5897-8ce7-541b230c9d5a
-- title:
--   ADDN library part P01-2
-- statement:
--   Part 2 of segment `P01` of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagRedReference`, `Counting.StackDagRedBounds`, `Counting.StackDagClean`, `Counting.StackEncodingListReadHeader`, `Counting.StackRoutineBoundedLoop`, `Counting.StackFrameSkip`, `Counting.Credit`, `Counting.MinimumRatio`, `Counting.CreditLoss`, `Counting.CoreCertificate`, `Counting.FlatLevel`, `Counting.FlatHistory`, `Counting.CoreHistory`, `Counting.CreditHistory`, `Counting.CreditConsequences`, `Counting.CoreCompleteness`, `Counting.ShortAudit`, `Counting.Vista`, `Counting.HistoryPrefix`, `Counting.CoreTiming`, `Counting.TailExposure`, `Counting.SupportBound`, `Counting.ForwardFibers`, `Counting.ShortAuditView`, `Counting.ShortAuditFlow`, `Counting.ShortAuditCompleteness`, `Counting.AllLeaders`, `Counting.TimingProtocolLocal`, `Counting.DagSemanticsVisibility` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ADDN_P01_01`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_4f.hex_31.Def_ADDN_P01_01

section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def redReferenceCheck : Routine 26:=
  sequence (incrementRoutine 25 20 22 26) (sequence prepareParent sourceLevelLookup)
def redCondition (values : List Executable.Node) (current targetLevel sourceIndex : Nat) : Bool:=
  sourceIndex<current && (values[sourceIndex]?.getD default).level+1==targetLevel
def selectedRed (values : List Executable.Node) (current sourceIndex : Nat)
    (inside : current<values.length) : Fin values.length:=
  ⟨min (sourceIndex+1) current-1,by omega⟩
theorem selectedRed_condition (values : List Executable.Node) (current targetLevel sourceIndex : Nat)
    (inside : current<values.length) :
    (decide (sourceIndex+1≤current) &&
      decide (values[selectedRed values current sourceIndex inside].level+1=targetLevel))=
      redCondition values current targetLevel sourceIndex := by
  by_cases before : sourceIndex<current
  · have fits : sourceIndex+1≤current:=by omega
    have bounded : sourceIndex<values.length:=by omega
    have selected : selectedRed values current sourceIndex inside=⟨sourceIndex,bounded⟩:=by
      apply Fin.ext
      simp [selectedRed,Nat.min_eq_left fits]
    apply Bool.eq_iff_iff.mpr
    simp [selected,redCondition,fits,before,bounded]
  · have bad : ¬sourceIndex+1≤current:=by omega
    simp [redCondition,bad,before]
def redReferenceStore (store : Store 26) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current targetLevel sourceIndex : Nat)
    (inside : current<values.length) : Store 26:=
  Function.update (lookupStore (prepareParentStore (Function.update store 22 (sourceIndex+1).bits)
    accepted tail (sourceIndex+1)) values[selectedRed values current sourceIndex inside]) 1
    ((accepted && redCondition values current targetLevel sourceIndex)::tail)
theorem redReferenceCheck_executes (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 28,r∈({18,19,20,26}:Finset (Fin 28)) → store r=[])
    (values : List Executable.Node) (current targetLevel sourceIndex : Nat)
    (inside : current<values.length) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (level : store 21=targetLevel.bits) (reference : store 22=sourceIndex.bits)
    (budget : (store 25).length=current) :
    ∃ time ≤ 4*sourceIndex.size+9+100*(current+2*(sourceIndex+1).size+2)^3+
      (2*current+3)*2029*((store 17).length+1)^3+6*(store 17).length+7*current+
      6*(Encoding.node.encode values[selectedRed values current sourceIndex inside]).length+72+
      16*values[selectedRed values current sourceIndex inside].level.size+6*targetLevel.size,
      Executes redReferenceCheck store time
        (redReferenceStore store accepted tail values current targetLevel sourceIndex inside) := by
  obtain ⟨incrementTime,incrementBound,incrementedRun⟩:=increment_natural 25 20 22 26
    (by decide) (by decide) (by decide) store
    (extraWork 20 (by decide)) (extraWork 26 (by decide)) sourceIndex reference
  let incremented:=Function.update store 22 (sourceIndex+1).bits
  have preparedWork (r : Fin 28) (member : r∈({0,2,3,4,5,6,7,18,20,26}:Finset (Fin 28))) : incremented r=[] := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp [incremented,work,extraWork]
  obtain ⟨prepareTime,prepareBound,preparedRun⟩:=prepareParent_executes incremented accepted tail
    (by simp [incremented,status]) (sourceIndex+1) (by simp [incremented]) preparedWork
  have incrementedBudget : (incremented 25).length=current:=by simp [incremented,budget]
  rw [incrementedBudget] at prepareBound
  let prepared:=prepareParentStore incremented accepted tail (sourceIndex+1)
  let selected:=selectedRed values current sourceIndex inside
  let ok:=decide (sourceIndex+1≤current)
  have preparedStatus : prepared 1=(accepted && ok)::tail:=by
    simp [prepared,prepareParentStore,incremented,budget,ok]
  have preparedEmpty (r : Fin 28) (small : r.val<17) (ne : r≠1) : prepared r=[] := by
    have ne18 : r≠18:=by intro eq;subst r;norm_num at small
    have ne22 : r≠22:=by intro eq;subst r;norm_num at small
    have ne25 : r≠25:=by intro eq;subst r;norm_num at small
    simp [prepared,prepareParentStore,incremented,ne,ne18,ne22,ne25,work r small ne]
  have preparedOutput : prepared 19=[]:=by
    simp [prepared,prepareParentStore,incremented,extraWork 19 (by decide)]
  have preparedSource : prepared 17=Encoding.sequence Encoding.node values++suffix:=by
    simp [prepared,prepareParentStore,incremented,source]
  have preparedIndex : (prepared 18).length=selected.val:=by
    simp [prepared,prepareParentStore,incremented,selected,selectedRed,budget]
  obtain ⟨lookupTime,lookupBound,lookupRun⟩:=sourceLevelLookup_get prepared (accepted && ok) tail
    preparedStatus preparedEmpty preparedOutput values selected suffix preparedSource preparedIndex targetLevel
    (by simp [prepared,prepareParentStore,incremented,level])
  have acceptance : ((accepted && ok) && decide (values[selected].level+1=targetLevel))=
      (accepted && redCondition values current targetLevel sourceIndex) := by
    rw [Bool.and_assoc]
    exact congrArg (accepted && ·) (selectedRed_condition values current targetLevel sourceIndex inside)
  rw [acceptance] at lookupRun
  have lengthBound : (prepared 18).length≤current:=by rw [preparedIndex];dsimp [selected,selectedRed];omega
  have sourceSame : prepared 17=store 17:=by simp [prepared,prepareParentStore,incremented]
  rw [sourceSame] at lookupBound
  refine ⟨incrementTime+1+(prepareTime+1+lookupTime),?_,incrementedRun.sequence (preparedRun.sequence lookupRun)⟩
  have mon : (2*(prepared 18).length+3)*2029*((store 17).length+1)^3≤
      (2*current+3)*2029*((store 17).length+1)^3 := by gcongr
  dsimp only [selected] at lookupBound
  omega
end Counting.StackMachine.DagValidation
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option maxRecDepth 4096
private theorem red_cost_polynomial (L i p pnext d e h : Nat)
    (index : i≤L) (successorSize : pnext≤p+1) (selectedCode : e≤L) (selectedLevel : h≤L) :
    4*p+9+100*(i+2*pnext+2)^3+(2*i+3)*2029*(L+1)^3+6*L+7*i+6*e+72+16*h+6*d≤
      20000*(L+p+d+1)^4 := by
  let S:=L+p+d+1
  have conversion : i+2*pnext+2≤4*S:=by dsimp [S];omega
  have factor : 2*i+3≤3*S:=by dsimp [S];omega
  have base : L+1≤S:=by dsimp [S];omega
  have preparation : 100*(i+2*pnext+2)^3≤6400*S^3 := by
    calc
      _ ≤ 100*(4*S)^3:=by gcongr
      _ = _:=by ring
  have scanning : (2*i+3)*2029*(L+1)^3≤6087*S^4 := by
    calc
      _ ≤ (3*S)*2029*S^3:=by gcongr
      _ = _:=by ring
  have linear : 4*p+9+6*L+7*i+6*e+72+16*h+6*d≤81*S:=by dsimp [S];omega
  have positive : 1≤S:=by dsimp [S];omega
  have cube : S^3≤S^4:=Nat.pow_le_pow_right positive (by decide)
  have single : S≤S^4:=Nat.le_self_pow (by decide) _
  dsimp only [S] at preparation scanning linear cube single
  omega
theorem redReferenceCheck_polynomial (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 28,r∈({18,19,20,26}:Finset (Fin 28)) → store r=[])
    (values : List Executable.Node) (current targetLevel sourceIndex : Nat)
    (inside : current<values.length) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (level : store 21=targetLevel.bits) (reference : store 22=sourceIndex.bits)
    (budget : (store 25).length=current) :
    ∃ time ≤ 20000*((store 17).length+sourceIndex.size+targetLevel.size+1)^4,
      Executes redReferenceCheck store time
        (redReferenceStore store accepted tail values current targetLevel sourceIndex inside) := by
  obtain ⟨time,bounded,executed⟩:=redReferenceCheck_executes store accepted tail status work extraWork
    values current targetLevel sourceIndex inside suffix source level reference budget
  have count:=node_sequence_count_le values
  have indexBound : current≤(store 17).length:=by rw [source,List.length_append];omega
  let selected:=selectedRed values current sourceIndex inside
  have selectedLength : (Encoding.node.encode values[selected]).length≤(store 17).length := by
    have member:=node_sequence_member_le values values[selected] (List.getElem_mem selected.isLt)
    rw [source,List.length_append]
    omega
  have selectedLevel : values[selected].level.size≤(store 17).length:=by
    have fields:=node_metadata_size_le values[selected]
    omega
  have successorSize : (sourceIndex+1).size≤ sourceIndex.size+1 := by
    have length:=increment_length_le sourceIndex.bits
    simpa only [Machine.increment_bits,Encoding.bits_length] using length
  have finalBound:=red_cost_polynomial (store 17).length current sourceIndex.size (sourceIndex+1).size
    targetLevel.size (Encoding.node.encode values[selected]).length values[selected].level.size
    indexBound successorSize selectedLength selectedLevel
  exact ⟨time,bounded.trans finalBound,executed⟩
theorem redCondition_vista (vista : Executable.Vista) (current sourceIndex : Nat) :
    redCondition vista.nodes.toList current (vista.node current).level sourceIndex=
      (sourceIndex<current && (vista.node sourceIndex).level+1==(vista.node current).level) := by
  simp [redCondition,Executable.Vista.node]
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
theorem clear_selected_executes {registers : Nat} (selected : List (Fin (registers+2)))
    (store : Store registers) (bound : Nat)
    (bounded : ∀ r∈selected,(store r).length≤bound) :
    ∃ time ≤ selected.length*(bound+2),
      Executes (clearRegisters selected) store time (clearedStore selected store) := by
  induction selected generalizing store with
  | nil=>exact ⟨0,by simp,skip_executes store⟩
  | cons r rest ih=>
    have nextBound (j : Fin (registers+2)) (inside : j∈rest) :
        ((Function.update store r []) j).length≤bound := by
      by_cases same : j=r
      · subst j;simp
      · simpa only [Function.update_of_ne same] using bounded j (by simp [inside])
    obtain ⟨time,timeBound,tail⟩:=ih (Function.update store r []) nextBound
    have result : clearedStore rest (Function.update store r [])=clearedStore (r::rest) store := by
      funext j
      by_cases same : j=r <;> by_cases inside : j∈rest <;>
        simp [clearedStore,same,inside]
    rw [result] at tail
    refine ⟨_,?_,(clear_executes r store).sequence tail⟩
    have headBound:=bounded r (by simp)
    simp only [List.length_cons]
    nlinarith
theorem nodeSuffix_length_le (node : Executable.Node) :
    (nodeSuffix node).length≤(Encoding.node.encode node).length := by
  change (Encoding.natural.encode node.degree++
    (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming).length≤
    (Encoding.natural.encode node.level++(Encoding.optionalNatural.encode node.parent++
      ([node.leader]++(Encoding.natural.encode node.degree++
        (Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming)))).length
  simp only [List.length_append,List.length_cons,List.length_nil]
  omega
def redCleanupRegisters : List (Fin 28):=[0,2,3,18,19,22]
def redReferenceClean : Routine 26:=sequence redReferenceCheck (clearRegisters redCleanupRegisters)
def redCleanStore (store : Store 26) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current targetLevel sourceIndex : Nat) : Store 26:=
  Function.update (Function.update (Function.update store 22 []) 25 []) 1
    ((accepted && redCondition values current targetLevel sourceIndex)::tail)
theorem redReferenceClean_executes (store : Store 26) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 28,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 28,r∈({18,19,20,26}:Finset (Fin 28)) → store r=[])
    (values : List Executable.Node) (current targetLevel sourceIndex : Nat)
    (inside : current<values.length) (suffix : List Bool)
    (source : store 17=Encoding.sequence Encoding.node values++suffix)
    (level : store 21=targetLevel.bits) (reference : store 22=sourceIndex.bits)
    (budget : (store 25).length=current) :
    ∃ time ≤ 20020*((store 17).length+sourceIndex.size+targetLevel.size+1)^4,
      Executes redReferenceClean store time (redCleanStore store accepted tail values current targetLevel sourceIndex) := by
  obtain ⟨time,bounded,executed⟩:=redReferenceCheck_polynomial store accepted tail status work extraWork
    values current targetLevel sourceIndex inside suffix source level reference budget
  let result:=redReferenceStore store accepted tail values current targetLevel sourceIndex inside
  let selected:=selectedRed values current sourceIndex inside
  have count:=node_sequence_count_le values
  have indexBound : current≤(store 17).length:=by rw [source,List.length_append];omega
  have selectedLength : (Encoding.node.encode values[selected]).length≤(store 17).length := by
    have member:=node_sequence_member_le values values[selected] (List.getElem_mem selected.isLt)
    rw [source,List.length_append]
    omega
  have metadata:=node_metadata_size_le values[selected]
  have rest:=nodeSuffix_length_le values[selected]
  have successorSize : (sourceIndex+1).size ≤ sourceIndex.size+1 := by
    have length:=increment_length_le sourceIndex.bits
    simpa only [Machine.increment_bits,Encoding.bits_length] using length
  have registerBound (r : Fin 28) (member : r∈redCleanupRegisters) :
      (result r).length≤(store 17).length+sourceIndex.size+1 := by
    simp only [redCleanupRegisters,List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl
    · change values[selected].level.bits.length≤_
      rw [Encoding.bits_length]
      omega
    · change (parentCode values[selected]).bits.length≤_
      rw [Encoding.bits_length]
      omega
    · change 1≤_
      omega
    · change (List.replicate (min (sourceIndex+1) (store 25).length-1) true).length≤_
      rw [List.length_replicate,budget]
      omega
    · change (nodeSuffix values[selected]).length≤_
      omega
    · change (sourceIndex+1).bits.length≤_
      rw [Encoding.bits_length]
      omega
  obtain ⟨cleanupTime,cleanupBound,cleanupRun⟩:=clear_selected_executes redCleanupRegisters result
    ((store 17).length+sourceIndex.size+1) registerBound
  have restored : clearedStore redCleanupRegisters result=redCleanStore store accepted tail values current targetLevel sourceIndex := by
    funext r
    fin_cases r <;> simp [clearedStore,redCleanupRegisters,result,redReferenceStore,redCleanStore,
      lookupStore,prepareParentStore,work,extraWork]
  rw [restored] at cleanupRun
  have growth:=Nat.le_self_pow (by decide : 4≠0)
    ((store 17).length+sourceIndex.size+targetLevel.size+1)
  change cleanupTime≤6*((store 17).length+sourceIndex.size+1+2) at cleanupBound
  exact ⟨time+1+cleanupTime,by omega,executed.sequence cleanupRun⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
def readListHeader (extra : Nat) (w : FullListWorkspace extra) : Routine (extra+15) :=
  sequence (listHeaderRoutine extra w)
    (sequence (ofProgram (combineFlagsProgram (extra+15) (w 1))) (clear (w 3)))
def readListHeaderStore (extra : Nat) (w : FullListWorkspace extra) (store : Store (extra+15))
    (accepted : Bool) (tail : List Bool) : Store (extra+15) :=
  fun r=>if r=w 0 then unframeSuffix (store (w 0))
    else if r=w 1 then (accepted && listHeaderAccepted (store (w 0)))::tail
    else if r=w 4 then List.replicate (listCount (store (w 0))) true else store r
theorem readListHeader_executes (extra : Nat) (w : FullListWorkspace extra) (store : Store (extra+15))
    (accepted : Bool) (tail : List Bool) (statusEq : store (w 1)=accepted::tail)
    (empty : ∀ i : Fin 17,i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17)) → store (w i)=[]) :
    ∃ time ≤ 1820*((store (w 0)).length+1)^3,
      Executes (readListHeader extra w) store time (readListHeaderStore extra w store accepted tail) := by
  have ne (i j : Fin 17) (h : i≠j) : w i≠w j:=fun equal=>h (w.injective equal)
  obtain ⟨headerTime,headerBound,headerRun⟩:=listHeader_executes extra w store empty
  let parsed:=listHeaderStore extra w store
  have nextStatus : parsed (w 1)=listHeaderAccepted (store (w 0))::accepted::tail := by
    simp [parsed,listHeaderStore,w.injective.eq_iff,statusEq]
  have combined:=combineFlags_executes (extra+15) (w 1) parsed accepted
    (listHeaderAccepted (store (w 0))) tail nextStatus
  let joined:=Function.update parsed (w 1) ((accepted && listHeaderAccepted (store (w 0)))::tail)
  have nextHeader : joined (w 3)=Encoding.frame (unframePayload (store (w 0))) := by
    simp [joined,parsed,listHeaderStore,w.injective.eq_iff]
  have clearing:=clear_executes (w 3) joined
  rw [nextHeader] at clearing
  have composed:=headerRun.sequence (combined.sequence clearing)
  have result : Function.update joined (w 3) []=readListHeaderStore extra w store accepted tail := by
    funext r
    by_cases r0 : r=w 0
    · subst r;simp [joined,parsed,listHeaderStore,readListHeaderStore,w.injective.eq_iff]
    · by_cases r1 : r=w 1
      · subst r;simp [joined,readListHeaderStore,w.injective.eq_iff]
      · by_cases r3 : r=w 3
        · subst r;simp [readListHeaderStore,w.injective.eq_iff,empty 3 (by decide)]
        · by_cases r4 : r=w 4
          · subst r;simp [joined,parsed,listHeaderStore,readListHeaderStore,w.injective.eq_iff]
          · simp [joined,parsed,listHeaderStore,readListHeaderStore,r0,r1,r3,r4]
  rw [result] at composed
  refine ⟨_,?_,composed⟩
  have headerLength:=unframe_payload_length (store (w 0))
  have linear : (store (w 0)).length+1≤((store (w 0)).length+1)^3:=Nat.le_self_pow (by decide) _
  rw [Encoding.frame_length]
  omega
theorem listHeader_natural {α : Type} (codec : Encoding.Codec α)
    (positive : ∀ value,0<(codec.encode value).length) (values : List α) (suffix : List Bool) :
    unframeSuffix ((Encoding.list codec).encode values++suffix)=Encoding.sequence codec values++suffix ∧
    listCount ((Encoding.list codec).encode values++suffix)=values.length ∧
    listHeaderAccepted ((Encoding.list codec).encode values++suffix)=true := by
  let input:=(Encoding.list codec).encode values++suffix
  have parsed : Encoding.unframe input=some (values.length.bits,Encoding.sequence codec values++suffix) := by
    change Encoding.unframe ((Encoding.frame values.length.bits++Encoding.sequence codec values)++suffix)=_
    rw [List.append_assoc,Encoding.unframe_frame]
  have sequenceBound : ∀ xs : List α,xs.length≤(Encoding.sequence codec xs).length := by
    intro xs
    induction xs with
    | nil=>rfl
    | cons value values ih=>
      have first:=positive value
      simp only [List.length_cons,Encoding.sequence,List.length_append]
      omega
  have countBound:=sequenceBound values
  have count : listCount input=values.length := by
    simp only [listCount,unframePayload,unframeSuffix,parsed,Option.map_some,Option.getD_some]
    rw [countRun_natural _ _ _ (by omega),Nat.zero_add,Nat.min_eq_right]
    simpa only [List.length_append] using countBound.trans (Nat.le_add_right _ _)
  have accepted : listHeaderAccepted input=true := by
    simp only [listHeaderAccepted,unframePayload,parsed,count,Option.map_some,Option.getD_some,Option.isSome_some]
    simp [Encoding.natural]
  refine ⟨?_,count,accepted⟩
  change unframeSuffix input=_
  simp only [unframeSuffix,parsed,Option.map_some,Option.getD_some]
theorem readListHeader_canonical (extra : Nat) (w : FullListWorkspace extra) (store : Store (extra+15))
    (accepted : Bool) (tail : List Bool) (statusEq : store (w 1)=accepted::tail)
    (empty : ∀ i : Fin 17,i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17)) → store (w i)=[])
    {α : Type} (codec : Encoding.Codec α) (positive : ∀ value,0<(codec.encode value).length)
    (values : List α) (suffix : List Bool) (encoded : store (w 0)=(Encoding.list codec).encode values++suffix) :
    ∃ time ≤ 1820*((store (w 0)).length+1)^3,
      Executes (readListHeader extra w) store time
        (Function.update (Function.update store (w 0) (Encoding.sequence codec values++suffix))
          (w 4) (List.replicate values.length true)) := by
  obtain ⟨time,bounded,executed⟩:=readListHeader_executes extra w store accepted tail statusEq empty
  obtain ⟨rest,count,header⟩:=listHeader_natural codec positive values suffix
  have result : readListHeaderStore extra w store accepted tail=
      Function.update (Function.update store (w 0) (Encoding.sequence codec values++suffix))
        (w 4) (List.replicate values.length true) := by
    funext r
    by_cases r0 : r=w 0
    · subst r;simp [readListHeaderStore,w.injective.eq_iff,encoded,rest]
    · by_cases r1 : r=w 1
      · subst r;simp [readListHeaderStore,w.injective.eq_iff,encoded,header,statusEq]
      · by_cases r4 : r=w 4
        · subst r;simp [readListHeaderStore,w.injective.eq_iff,encoded,count]
        · simp [readListHeaderStore,r0,r1,r4]
  rw [result] at executed
  exact ⟨time,bounded,executed⟩
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.Routine
theorem forEach_bounded {registers : Nat} (counter : Fin (registers+2)) (routine : Routine registers)
    (body : Store registers → Store registers) (invariant : Store registers → Prop) (bodyBound : Nat)
    (executes : ∀ store, invariant store → ∃ time ≤ bodyBound, Executes routine store time (body store))
    (preservesCounter : ∀ store, invariant store → body store counter = store counter)
    (consumeInvariant : ∀ store, invariant store → invariant (consume counter store))
    (bodyInvariant : ∀ store, invariant store → invariant (body store))
    (count : Nat) (store : Store registers) (valid : invariant store) (length : (store counter).length = count) :
    ∃ transitions ≤ count*(bodyBound+2)+1,
      Executes (forEach counter routine) store transitions ((iteration counter body)^[count] store) := by
  induction count generalizing store with
  | zero =>
      have empty : store counter = [] := List.length_eq_zero_iff.mp length
      obtain ⟨ran,halted⟩ := repeat_empty counter routine store empty
      exact ⟨1,by simp,⟨1,store⟩,ran,halted,rfl⟩
  | succ count ih =>
      cases contents : store counter with
      | nil => simp only [contents,List.length_nil] at length; omega
      | cons bit rest =>
          have consumedValid := consumeInvariant store valid
          obtain ⟨bodyTime,bodyBounded,middle,bodyRun,bodyHalt,bodyStore⟩ := executes (consume counter store) consumedValid
          have nextLength : ((iteration counter body store) counter).length = count := by
            change (body (consume counter store) counter).length = count
            rw [preservesCounter _ consumedValid]
            simp only [consume,Function.update_self,contents,List.tail_cons]
            simp only [contents,List.length_cons] at length
            omega
          obtain ⟨tailTime,tailBounded,finish,tailRun,tailHalt,tailStore⟩ :=
            ih (iteration counter body store) (bodyInvariant _ consumedValid) nextLength
          have firstRun := repeat_iteration counter routine store bit rest contents bodyTime middle
            (by simpa only [consume,contents,List.tail_cons] using bodyRun) bodyHalt
          have changed : middle.store = iteration counter body store := bodyStore
          refine ⟨bodyTime+2+tailTime,?_,finish,?_,tailHalt,?_⟩
          · nlinarith
          · rw [Machine.run_add,firstRun,Option.bind_some,changed,tailRun]
          · rw [Function.iterate_succ_apply]
            exact tailStore
end Counting.StackMachine.Routine
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.FieldAccess
def skipRest : List Bool → List Bool
  | false::rest => rest
  | true::_::rest => skipRest rest
  | _ => []
def skipCost : List Bool → Nat
  | false::_ => 1
  | true::_::rest => 2+skipCost rest
  | [true] => 2
  | [] => 1
theorem skipRest_frame (payload suffix : List Bool) :
    skipRest (Encoding.frame payload++suffix)=suffix := by
  induction payload with
  | nil => rfl
  | cons bit rest ih => simpa only [Encoding.frame,List.cons_append,skipRest] using ih
theorem skipCost_frame (payload suffix : List Bool) :
    skipCost (Encoding.frame payload++suffix)=2*payload.length+1 := by
  induction payload with
  | nil => rfl
  | cons bit rest ih =>
      simp only [Encoding.frame,List.cons_append,skipCost,ih,List.length_cons]
      omega
theorem skipRest_length (input : List Bool) : (skipRest input).length ≤ input.length := by
  induction input using skipRest.induct with
  | case1 rest => simp [skipRest]
  | case2 bit rest ih => simp only [skipRest,List.length_cons]; omega
  | case3 input first second => simp [skipRest.eq_3 input first second]
theorem skipCost_le (input : List Bool) : skipCost input ≤ input.length+1 := by
  induction input using skipCost.induct with
  | case1 rest => simp [skipCost]
  | case2 bit rest ih => simp only [skipCost,List.length_cons]; omega
  | case3 => simp [skipCost]
  | case4 => simp [skipCost]
theorem skipCost_amortized (input : List Bool) :
    skipCost input+(skipRest input).length ≤ input.length+1 := by
  induction input using skipCost.induct with
  | case1 rest => simp only [skipCost,skipRest,List.length_cons]; omega
  | case2 bit rest ih => simp only [skipCost,skipRest,List.length_cons]; omega
  | case3 => simp [skipCost,skipRest]
  | case4 => simp [skipCost,skipRest]
def skipProgram (extra : Nat) (source : Fin (extra+2)) : Program where
  extraRegisters := extra
  states := 2
  code control := match control.val with
    | 0 => .pop source 2 2 1
    | 1 => .pop source 2 0 0
    | _ => .halt
def skipConfig (extra : Nat) (source : Fin (extra+2))
    (control : Control (skipProgram extra source))
    (base : Fin (extra+2) → List Bool) (input : List Bool) : Config (skipProgram extra source) :=
  ⟨control,fun r => if r=source then input else base r⟩
theorem skip_pair (extra : Nat) (source : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (bit : Bool) (rest : List Bool) :
    Machine.run (step (skipProgram extra source)) 2 (skipConfig extra source 0 base (true::bit::rest))=
      some (skipConfig extra source 0 base rest) := by
  cases bit <;> simp [Machine.run,step,skipProgram,skipConfig]
  all_goals
    try refine ⟨rfl, ?_⟩
    funext r
    by_cases h : r=source <;> simp [h]
theorem skip_run (extra : Nat) (source : Fin (extra+2))
    (base : Fin (extra+2) → List Bool) (input : List Bool) :
    Machine.run (step (skipProgram extra source)) (skipCost input) (skipConfig extra source 0 base input)=
      some (skipConfig extra source 2 base (skipRest input)) := by
  induction input using skipCost.induct with
  | case1 rest =>
      simp [skipCost,skipRest,Machine.run,step,skipProgram,skipConfig]
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases h : r=source <;> simp [h]
  | case2 bit rest ih => rw [skipCost,Machine.run_add,skip_pair,Option.bind_some,ih]; rfl
  | case3 =>
      simp [skipCost,skipRest,Machine.run,step,skipProgram,skipConfig]
      try refine ⟨rfl, ?_⟩
      funext r
      by_cases h : r=source <;> simp [h]
  | case4 => simp [skipCost,skipRest,Machine.run,step,skipProgram,skipConfig] <;> (try first | exact ⟨rfl, rfl⟩ | rfl)
theorem skip_executes (extra : Nat) (source : Fin (extra+2)) (store : Fin (extra+2) → List Bool) :
    Routine.Executes (Routine.ofProgram (skipProgram extra source)) store (skipCost (store source))
      (Function.update store source (skipRest (store source))) := by
  have start : skipConfig extra source 0 store (store source)=(⟨0,store⟩:Config (skipProgram extra source)) := by
    apply congrArg (Config.mk _)
    funext r
    by_cases h : r=source <;> simp_all
  refine ⟨skipConfig extra source 2 store (skipRest (store source)),?_,rfl,?_⟩
  · rw [←start]
    exact skip_run extra source store (store source)
  · funext r
    by_cases h : r=source
    · subst r; simp [skipConfig]
    · simp [skipConfig,h]
end Counting.StackMachine.FieldAccess
end
section
namespace Counting
def credit (actual candidate : ℕ) : ℕ := min (actual - 1) candidate
theorem credit_le_candidate (actual candidate : ℕ) :
    credit actual candidate ≤ candidate := min_le_right _ _
theorem credit_add_one_le_actual {actual candidate : ℕ} (h : 0 < actual) :
    credit actual candidate + 1 ≤ actual := by
  have := min_le_left (actual - 1) candidate
  unfold credit
  omega
theorem sum_credit_add_card_le {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (hpos : ∀ i ∈ s, 0 < a i) :
    (∑ i ∈ s, credit (a i) (b i)) + s.card ≤ ∑ i ∈ s, a i := by
  calc
    (∑ i ∈ s, credit (a i) (b i)) + s.card =
        ∑ i ∈ s, (credit (a i) (b i) + 1) := by
          simp [Finset.sum_add_distrib]
    _ ≤ ∑ i ∈ s, a i := Finset.sum_le_sum fun i hi =>
      credit_add_one_le_actual (hpos i hi)
theorem credit_under_refinement {ι : Type*} (s : Finset ι) (a b : ι → ℕ)
    (A B : ℕ) (hne : s.Nonempty) (hpos : ∀ i ∈ s, 0 < a i)
    (hactual : ∑ i ∈ s, a i ≤ A) (hcandidate : ∑ i ∈ s, b i = B) :
    ∑ i ∈ s, credit (a i) (b i) ≤ credit A B := by
  have hc := sum_credit_add_card_le s a b hpos
  have hn := Finset.card_pos.mpr hne
  have hb : (∑ i ∈ s, credit (a i) (b i)) ≤ B := by
    rw [← hcandidate]
    exact Finset.sum_le_sum fun i _ => credit_le_candidate (a i) (b i)
  change (∑ i ∈ s, credit (a i) (b i)) ≤ min (A - 1) B
  exact le_min (by omega) hb
theorem credit_refinement_rigidity {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (a b : ι → ℕ) (A B : ℕ)
    (hpos : ∀ i ∈ s, 0 < a i)
    (hactual : ∑ i ∈ s, a i ≤ A) (hcandidate : ∑ i ∈ s, b i = B)
    (heq : ∑ i ∈ s, credit (a i) (b i) = credit A B)
    (j : ι) (hj : j ∈ s) (hsaturated : a j ≤ b j) :
    s = {j} ∧ a j = A ∧ b j = B := by
  have hstrict : (∑ i ∈ s, credit (a i) (b i)) < B := by
    rw [← hcandidate]
    apply Finset.sum_lt_sum (fun i _ => credit_le_candidate (a i) (b i))
    refine ⟨j, hj, ?_⟩
    have := credit_add_one_le_actual (candidate := b j) (hpos j hj)
    omega
  have hparent : credit A B = A - 1 := by
    unfold credit at *
    omega
  have hbound := sum_credit_add_card_le s a b hpos
  have hcardpos := Finset.card_pos.mpr (show s.Nonempty from ⟨j, hj⟩)
  have hApos : 0 < A := by
    have := Finset.single_le_sum (f := a) (fun i _ => Nat.zero_le (a i)) hj
    have := hpos j hj
    omega
  have hcard : s.card = 1 := by omega
  obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hcard
  have hji : j = i := by simpa [hi] using hj
  have hsingleton : s = {j} := by simpa [hji] using hi
  have ha : a j = A := by
    simp only [hsingleton, Finset.sum_singleton, Finset.card_singleton] at hactual hbound heq
    omega
  have hb : b j = B := by simpa [hsingleton] using hcandidate
  exact ⟨hsingleton, ha, hb⟩
theorem fiber_eq_of_refinement_card_eq {Agent : Type*} [DecidableEq Agent]
    (child parent : Finset Agent) (hrefines : child ⊆ parent)
    (hcard : child.card = parent.card) : child = parent :=
  Finset.eq_of_subset_of_card_le hrefines hcard.ge
theorem total_credit_mono {Parent : Type*} (parents : Finset Parent)
    (oldCredit newCredit : Parent → ℕ)
    (h : ∀ p ∈ parents, newCredit p ≤ oldCredit p) :
    ∑ p ∈ parents, newCredit p ≤ ∑ p ∈ parents, oldCredit p :=
  Finset.sum_le_sum h
theorem total_credit_eq_forces_local_eq {Parent : Type*}
    (parents : Finset Parent) (oldCredit newCredit : Parent → ℕ)
    (h : ∀ p ∈ parents, newCredit p ≤ oldCredit p)
    (heq : ∑ p ∈ parents, newCredit p = ∑ p ∈ parents, oldCredit p) :
    ∀ p ∈ parents, newCredit p = oldCredit p := by
  intro p hp
  by_contra hne
  have hlt : newCredit p < oldCredit p := lt_of_le_of_ne (h p hp) hne
  have := Finset.sum_lt_sum h ⟨p, hp, hlt⟩
  omega
theorem credit_preservation_saturated_parent_unique
    {Node Parent : Type*} [Fintype Node] [DecidableEq Node] [DecidableEq Parent]
    (parent : Node → Parent) (visible : Finset Node) (previous : Finset Parent)
    (actual candidate : Node → ℕ) (oldActual oldCandidate : Parent → ℕ)
    (hpos : ∀ i, 0 < actual i)
    (hmaps : ∀ i ∈ visible, parent i ∈ previous)
    (hchildren : ∀ u ∈ previous, (visible.filter (fun i => parent i = u)).Nonempty)
    (hpartition : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => parent i = u), actual i = oldActual u)
    (hbackward : ∀ u ∈ previous,
      ∑ i ∈ visible.filter (fun i => parent i = u), candidate i = oldCandidate u)
    (hpreserved : (∑ i ∈ visible, credit (actual i) (candidate i)) =
      ∑ u ∈ previous, credit (oldActual u) (oldCandidate u))
    (j : Node) (hj : j ∈ visible) (hsaturated : actual j ≤ candidate j) :
    (∀ i, parent i = parent j → i = j) ∧
      actual j = oldActual (parent j) ∧ candidate j = oldCandidate (parent j) := by
  let childCredit := fun u =>
    ∑ i ∈ visible.filter (fun i => parent i = u), credit (actual i) (candidate i)
  have hbound : ∀ u, (∑ i ∈ visible.filter (fun i => parent i = u), actual i) ≤ oldActual u := by
    intro u
    rw [← hpartition u]
    apply Finset.sum_le_sum_of_subset
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  have hmono : ∀ u ∈ previous, childCredit u ≤ credit (oldActual u) (oldCandidate u) := by
    intro u hu
    exact credit_under_refinement _ actual candidate _ _ (hchildren u hu)
      (fun i _ => hpos i) (hbound u) (hbackward u hu)
  have hsum : (∑ u ∈ previous, childCredit u) =
      ∑ u ∈ previous, credit (oldActual u) (oldCandidate u) := by
    rw [← hpreserved]
    exact Finset.sum_fiberwise_of_maps_to hmaps _
  have hlocal := total_credit_eq_forces_local_eq previous
    (fun u => credit (oldActual u) (oldCandidate u)) childCredit hmono hsum
    (parent j) (hmaps j hj)
  obtain ⟨_, ha, hb⟩ := credit_refinement_rigidity
    (visible.filter (fun i => parent i = parent j)) actual candidate _ _
    (fun i _ => hpos i) (hbound (parent j)) (hbackward (parent j) (hmaps j hj))
    hlocal j (Finset.mem_filter.mpr ⟨hj, rfl⟩) hsaturated
  refine ⟨?_, ha, hb⟩
  intro i hiparent
  by_contra hij
  have hjall : j ∈ Finset.univ.filter (fun k => parent k = parent j) := by simp
  have hiall : i ∈ Finset.univ.filter (fun k => parent k = parent j) := by simp [hiparent]
  have hstrict := Finset.single_lt_sum hij hjall hiall (hpos i)
    (fun k _ _ => Nat.zero_le (actual k))
  rw [hpartition, ← ha] at hstrict
  exact (lt_irrefl _) hstrict
end Counting
end
section
namespace Counting.MinimumRatio
variable {Node Parent K : Type*} [Fintype Node] [Field K] [LinearOrder K]
  [IsStrictOrderedRing K]
theorem closed_nonempty_eq_univ {Node : Type*} [Fintype Node] [DecidableEq Node]
    (r : Node → Node → Prop) (s : Finset Node) (hne : s.Nonempty)
    (hclosed : ∀ i ∈ s, ∀ j, r i j → j ∈ s)
    (connected : ∀ i j, Relation.ReflTransGen r i j) : s = Finset.univ := by
  obtain ⟨i, hi⟩ := hne
  apply Finset.eq_univ_of_forall
  intro j
  have hp := connected i j
  induction hp with
  | refl => exact hi
  | tail _ edge ih => exact hclosed _ ih _ edge
theorem minimum_nodes_closed [DecidableEq Node] [DecidableEq Parent]
    (parent : Node → Parent) (visible : Finset Node)
    (actual candidate degree : Node → K) (weight : Parent → Node → K) (alpha : K)
    (hactualpos : ∀ i, 0 < actual i)
    (hweight : ∀ u i, 0 ≤ weight u i)
    (hmin : ∀ i ∈ visible, alpha * candidate i ≤ actual i)
    (actualFlow : ∀ u,
      (∑ i, if parent i = u then degree i * actual i else 0) =
      ∑ i, weight u i * actual i)
    (candidateFlow : ∀ u ∈ visible.image parent,
      (∑ i ∈ visible, if parent i = u then degree i * candidate i else 0) =
      ∑ i ∈ visible, weight u i * candidate i)
    (parentClosed : ∀ i,
      parent i ∈ (visible.filter (fun j => actual j = alpha * candidate j)).image parent →
      i ∈ visible.filter (fun j => actual j = alpha * candidate j)) :
    ∀ i ∈ visible.filter (fun j => actual j = alpha * candidate j),
      ∀ j, 0 < weight (parent i) j →
      j ∈ visible.filter (fun k => actual k = alpha * candidate k) := by
  classical
  intro i hi j hij
  let u := parent i
  have hu : u ∈ (visible.filter (fun k => actual k = alpha * candidate k)).image parent :=
    Finset.mem_image.mpr ⟨i, hi, rfl⟩
  have childrenMin : ∀ k, parent k = u →
      k ∈ visible ∧ actual k = alpha * candidate k := by
    intro k hk
    exact Finset.mem_filter.mp (parentClosed k (hk ▸ hu))
  have hrestrict : (∑ k, if parent k = u then degree k * actual k else 0) =
      ∑ k ∈ visible, if parent k = u then degree k * actual k else 0 := by
    symm
    apply Finset.sum_subset (Finset.subset_univ visible)
    intro k _ hk
    have hp : parent k ≠ u := fun h => hk (childrenMin k h).1
    simp [hp]
  have hbalance : (∑ k, weight u k * actual k) =
      alpha * ∑ k ∈ visible, weight u k * candidate k := by
    calc
      (∑ k, weight u k * actual k) =
          ∑ k, if parent k = u then degree k * actual k else 0 := (actualFlow u).symm
      _ = ∑ k ∈ visible, if parent k = u then degree k * actual k else 0 := hrestrict
      _ = alpha * (∑ k ∈ visible, if parent k = u then degree k * candidate k else 0) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro k _
        by_cases hp : parent k = u
        · simp only [hp, ite_true, (childrenMin k hp).2]
          ring
        · simp [hp]
      _ = alpha * ∑ k ∈ visible, weight u k * candidate k := by
        rw [candidateFlow u (Finset.mem_image.mpr ⟨i, (Finset.mem_filter.mp hi).1, rfl⟩)]
  let lower := fun k => if k ∈ visible then alpha * (weight u k * candidate k) else 0
  have hle : ∀ k ∈ Finset.univ, lower k ≤ weight u k * actual k := by
    intro k _
    dsimp [lower]
    by_cases hk : k ∈ visible
    · simp only [hk, ite_true]
      calc
        alpha * (weight u k * candidate k) = weight u k * (alpha * candidate k) := by ring
        _ ≤ weight u k * actual k := mul_le_mul_of_nonneg_left (hmin k hk) (hweight u k)
    · simp only [hk, ite_false]
      exact mul_nonneg (hweight u k) (le_of_lt (hactualpos k))
  have hsum : (∑ k, lower k) = ∑ k, weight u k * actual k := by
    rw [hbalance, Finset.mul_sum]
    simp [lower]
  have hterm : lower j = weight u j * actual j := by
    by_contra hne
    have hstrict := Finset.sum_lt_sum hle
      ⟨j, Finset.mem_univ j, lt_of_le_of_ne (hle j (Finset.mem_univ j)) hne⟩
    rw [hsum] at hstrict
    exact (lt_irrefl _) hstrict
  have hjvisible : j ∈ visible := by
    by_contra hj
    have hpositive := mul_pos hij (hactualpos j)
    simp only [lower, hj, ite_false] at hterm
    change 0 = weight (parent i) j * actual j at hterm
    linarith
  apply Finset.mem_filter.mpr
  refine ⟨hjvisible, ?_⟩
  simp only [lower, hjvisible, ite_true] at hterm
  apply (mul_left_cancel₀ (ne_of_gt hij))
  change weight u j * actual j = weight u j * (alpha * candidate j)
  calc
    weight u j * actual j = alpha * (weight u j * candidate j) := hterm.symm
    _ = weight u j * (alpha * candidate j) := by ring
theorem minimum_ratio_closure [DecidableEq Node] [DecidableEq Parent]
    (parent : Node → Parent) (visible : Finset Node)
    (actual candidate degree : Node → K) (weight : Parent → Node → K) (alpha : K)
    (hactualpos : ∀ i, 0 < actual i)
    (hweight : ∀ u i, 0 ≤ weight u i)
    (hmin : ∀ i ∈ visible, alpha * candidate i ≤ actual i)
    (actualFlow : ∀ u,
      (∑ i, if parent i = u then degree i * actual i else 0) =
      ∑ i, weight u i * actual i)
    (candidateFlow : ∀ u ∈ visible.image parent,
      (∑ i ∈ visible, if parent i = u then degree i * candidate i else 0) =
      ∑ i ∈ visible, weight u i * candidate i)
    (parentClosed : ∀ i,
      parent i ∈ (visible.filter (fun j => actual j = alpha * candidate j)).image parent →
      i ∈ visible.filter (fun j => actual j = alpha * candidate j))
    (hne : (visible.filter (fun j => actual j = alpha * candidate j)).Nonempty)
    (connected : ∀ i j,
      Relation.ReflTransGen (fun p q => 0 < weight (parent p) q) i j) :
    visible = Finset.univ ∧ ∀ i, actual i = alpha * candidate i := by
  have hc := minimum_nodes_closed parent visible actual candidate degree weight alpha
    hactualpos hweight hmin actualFlow candidateFlow parentClosed
  have hfull := closed_nonempty_eq_univ (fun p q => 0 < weight (parent p) q)
    (visible.filter (fun j => actual j = alpha * candidate j)) hne hc connected
  have hall : ∀ i, i ∈ visible ∧ actual i = alpha * candidate i := by
    intro i
    exact Finset.mem_filter.mp (hfull ▸ Finset.mem_univ i)
  exact ⟨Finset.eq_univ_of_forall (fun i => (hall i).1), fun i => (hall i).2⟩
end Counting.MinimumRatio
end
section
namespace Counting
theorem exists_actual_le_candidate {Node : Type*} (s : Finset Node)
    (actual candidate : Node → ℕ) (hne : s.Nonempty)
    (hsum : (∑ i ∈ s, actual i) ≤ ∑ i ∈ s, candidate i) :
    ∃ i ∈ s, actual i ≤ candidate i := by
  by_contra h
  push Not at h
  have hstrict := Finset.sum_lt_sum_of_nonempty hne h
  omega
theorem credit_preserved_identifies_population
    {Node Parent : Type*} [Fintype Node] [DecidableEq Node] [DecidableEq Parent]
    (parent : Node → Parent) (visible : Finset Node) (previous : Finset Parent)
    (actual candidate degree : Node → ℕ) (weight : Parent → Node → ℕ)
    (oldActual oldCandidate : Parent → ℕ) (leaders : Finset Node) (ell : ℕ)
    (hactualpos : ∀ i, 0 < actual i)
    (hcandidatepos : ∀ i ∈ visible, 0 < candidate i)
    (hmaps : ∀ i ∈ visible, parent i ∈ previous)
    (hchildren : ∀ u ∈ previous, (visible.filter (fun i => parent i = u)).Nonempty)
    (hpartition : ∀ u, ∑ i ∈ Finset.univ.filter (fun i => parent i = u), actual i = oldActual u)
    (hbackward : ∀ u ∈ previous,
      ∑ i ∈ visible.filter (fun i => parent i = u), candidate i = oldCandidate u)
    (actualFlow : ∀ u,
      (∑ i, if parent i = u then degree i * actual i else 0) =
      ∑ i, weight u i * actual i)
    (candidateFlow : ∀ u ∈ previous,
      (∑ i ∈ visible, if parent i = u then degree i * candidate i else 0) =
      ∑ i ∈ visible, weight u i * candidate i)
    (connected : ∀ i j,
      Relation.ReflTransGen (fun p q => 0 < weight (parent p) q) i j)
    (hactualLeaders : ∑ i ∈ leaders, actual i = ell)
    (hcandidateLeaders : ∑ i ∈ visible ∩ leaders, candidate i = ell)
    (hell : 0 < ell)
    (hpreserved : (∑ i ∈ visible, credit (actual i) (candidate i)) =
      ∑ u ∈ previous, credit (oldActual u) (oldCandidate u)) :
    visible = Finset.univ ∧ actual = candidate := by
  have hleadersne : (visible ∩ leaders).Nonempty := by
    by_contra h
    have he : visible ∩ leaders = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he, Finset.sum_empty] at hcandidateLeaders
    omega
  have hleadersbound : (∑ i ∈ visible ∩ leaders, actual i) ≤
      ∑ i ∈ visible ∩ leaders, candidate i := by
    rw [hcandidateLeaders, ← hactualLeaders]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  obtain ⟨leader, hleader, hleaderle⟩ := exists_actual_le_candidate
    (visible ∩ leaders) actual candidate hleadersne hleadersbound
  have hleadervis := (Finset.mem_inter.mp hleader).1
  have hvisiblene : visible.Nonempty := ⟨leader, hleadervis⟩
  obtain ⟨minNode, hminNode, hminimum⟩ := Finset.exists_min_image visible
    (fun i => (actual i : ℚ) / candidate i) hvisiblene
  let alpha : ℚ := (actual minNode : ℚ) / candidate minNode
  have hmin : ∀ i ∈ visible, alpha * (candidate i : ℚ) ≤ actual i := by
    intro i hi
    exact (le_div_iff₀ (by exact_mod_cast hcandidatepos i hi)).mp (hminimum i hi)
  have hminimumEq : (actual minNode : ℚ) = alpha * (candidate minNode : ℚ) := by
    dsimp [alpha]
    rw [div_mul_cancel₀ _ (by exact_mod_cast Nat.ne_of_gt (hcandidatepos minNode hminNode))]
  have halpha : alpha ≤ 1 := by
    have hleaderRatio : (actual leader : ℚ) / candidate leader ≤ 1 := by
      apply (div_le_one (by exact_mod_cast hcandidatepos leader hleadervis)).mpr
      exact_mod_cast hleaderle
    exact le_trans (hminimum leader hleadervis) hleaderRatio
  have parentClosed : ∀ i,
      parent i ∈ (visible.filter (fun j => (actual j : ℚ) = alpha * candidate j)).image parent →
      i ∈ visible.filter (fun j => (actual j : ℚ) = alpha * candidate j) := by
    intro i hi
    obtain ⟨j, hj, hparent⟩ := Finset.mem_image.mp hi
    obtain ⟨hjvisible, hjratio⟩ := Finset.mem_filter.mp hj
    have hjle : actual j ≤ candidate j := by
      have hle : (actual j : ℚ) ≤ candidate j := by
        calc
          (actual j : ℚ) = alpha * candidate j := hjratio
          _ ≤ 1 * (candidate j : ℚ) := mul_le_mul_of_nonneg_right halpha (Nat.cast_nonneg _)
          _ = candidate j := one_mul _
      exact_mod_cast hle
    have hrigid := credit_preservation_saturated_parent_unique parent visible previous actual candidate
      oldActual oldCandidate hactualpos hmaps hchildren hpartition hbackward hpreserved j hjvisible hjle
    have hij := hrigid.1 i hparent.symm
    simpa only [hij] using hj
  have hactualFlowQ : ∀ u,
      (∑ i, if parent i = u then (degree i : ℚ) * actual i else 0) =
      ∑ i, (weight u i : ℚ) * actual i := by
    intro u
    exact_mod_cast actualFlow u
  have hcandidateFlowQ : ∀ u ∈ visible.image parent,
      (∑ i ∈ visible, if parent i = u then (degree i : ℚ) * candidate i else 0) =
      ∑ i ∈ visible, (weight u i : ℚ) * candidate i := by
    intro u hu
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hu
    exact_mod_cast candidateFlow (parent i) (hmaps i hi)
  have hconnectedQ : ∀ i j,
      Relation.ReflTransGen (fun p q => (0 : ℚ) < weight (parent p) q) i j := by
    simpa only [Nat.cast_pos] using connected
  obtain ⟨hfull, hratio⟩ := MinimumRatio.minimum_ratio_closure parent visible
    (fun i => (actual i : ℚ)) (fun i => (candidate i : ℚ)) (fun i => (degree i : ℚ))
    (fun u i => (weight u i : ℚ)) alpha (fun i => by exact_mod_cast hactualpos i)
    (fun _ _ => Nat.cast_nonneg _) hmin hactualFlowQ hcandidateFlowQ parentClosed
    ⟨minNode, Finset.mem_filter.mpr ⟨hminNode, hminimumEq⟩⟩ hconnectedQ
  have hcandidateLeadersAll : ∑ i ∈ leaders, candidate i = ell := by
    simpa only [hfull, Finset.univ_inter] using hcandidateLeaders
  have hleaderActualQ : (∑ i ∈ leaders, (actual i : ℚ)) = ell := by
    exact_mod_cast hactualLeaders
  have hleaderCandidateQ : (∑ i ∈ leaders, (candidate i : ℚ)) = ell := by
    exact_mod_cast hcandidateLeadersAll
  have hscale : alpha * (ell : ℚ) = ell := by
    calc
      alpha * (ell : ℚ) = alpha * (∑ i ∈ leaders, (candidate i : ℚ)) := by rw [hleaderCandidateQ]
      _ = ∑ i ∈ leaders, (actual i : ℚ) := by simp only [Finset.mul_sum, hratio]
      _ = ell := hleaderActualQ
  have halphaOne : alpha = 1 := by
    apply mul_right_cancel₀ (show (ell : ℚ) ≠ 0 by exact_mod_cast Nat.ne_of_gt hell)
    simpa only [one_mul] using hscale
  refine ⟨hfull, funext fun i => ?_⟩
  have heq := hratio i
  rw [halphaOne, one_mul] at heq
  exact_mod_cast heq
end Counting
end
section
namespace Counting.CoreCertificate
theorem card_lt_of_nonflat {Old New : Type*} [DecidableEq Old]
    (parent : New → Old) (old : Finset Old) (next : Finset New)
    (maps : ∀ i ∈ next, parent i ∈ old)
    (children : ∀ u ∈ old, (next.filter (fun i => parent i = u)).Nonempty)
    (nonflat : ¬ ∀ u ∈ old, (next.filter (fun i => parent i = u)).card = 1) :
    old.card < next.card := by
  classical
  have hcount : next.card = ∑ u ∈ old, (next.filter (fun i => parent i = u)).card :=
    Finset.card_eq_sum_card_fiberwise maps
  have hle : ∀ u ∈ old, 1 ≤ (next.filter (fun i => parent i = u)).card := by
    intro u hu
    exact Finset.card_pos.mpr (children u hu)
  push Not at nonflat
  obtain ⟨u, hu, hnotone⟩ := nonflat
  have hstrict := Finset.sum_lt_sum hle ⟨u, hu, by have := hle u hu; omega⟩
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, ← hcount] using hstrict
theorem suffix_credit_bound {Anchor Last : Type*} [DecidableEq Anchor]
    (ancestor : Last → Anchor) (anchor : Finset Anchor) (last : Finset Last)
    (actual candidate : Anchor → ℕ) (lastActual : Last → ℕ)
    (maps : ∀ i ∈ last, ancestor i ∈ anchor)
    (nonempty : ∀ u ∈ anchor, (last.filter (fun i => ancestor i = u)).Nonempty)
    (positive : ∀ i ∈ last, 0 < lastActual i)
    (refinement : ∀ u ∈ anchor,
      (∑ i ∈ last.filter (fun i => ancestor i = u), lastActual i) ≤ actual u)
    (audit : ∀ u ∈ anchor, (last.filter (fun i => ancestor i = u)).card ≤ candidate u) :
    last.card ≤ (∑ u ∈ anchor, credit (actual u) (candidate u)) + anchor.card := by
  have perNode : ∀ u ∈ anchor,
      (last.filter (fun i => ancestor i = u)).card ≤ credit (actual u) (candidate u) + 1 := by
    intro u hu
    have ha : (last.filter (fun i => ancestor i = u)).card ≤ actual u := by
      calc
        (last.filter (fun i => ancestor i = u)).card =
            ∑ _ ∈ last.filter (fun i => ancestor i = u), 1 := by simp
        _ ≤ ∑ i ∈ last.filter (fun i => ancestor i = u), lastActual i :=
          Finset.sum_le_sum fun i hi => positive i (Finset.mem_filter.mp hi).1
        _ ≤ actual u := refinement u hu
    have hb := audit u hu
    have hq := Finset.card_pos.mpr (nonempty u hu)
    unfold credit
    omega
  calc
    last.card = ∑ u ∈ anchor, (last.filter (fun i => ancestor i = u)).card :=
      Finset.card_eq_sum_card_fiberwise maps
    _ ≤ ∑ u ∈ anchor, (credit (actual u) (candidate u) + 1) := Finset.sum_le_sum perNode
    _ = (∑ u ∈ anchor, credit (actual u) (candidate u)) + anchor.card := by
      simp [Finset.sum_add_distrib]
theorem initial_credit_lt_candidate_total {Node : Type*} [DecidableEq Node]
    (visible leaders : Finset Node) (actual candidate : Node → ℕ) (ell : ℕ)
    (positive : ∀ i ∈ visible, 0 < actual i)
    (actualLeaders : ∑ i ∈ leaders, actual i = ell)
    (candidateLeaders : ∑ i ∈ visible ∩ leaders, candidate i = ell) (hell : 0 < ell) :
    (∑ i ∈ visible, credit (actual i) (candidate i)) < ∑ i ∈ visible, candidate i := by
  have hne : (visible ∩ leaders).Nonempty := by
    by_contra h
    have he : visible ∩ leaders = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [he, Finset.sum_empty] at candidateLeaders
    omega
  have hle : (∑ i ∈ visible ∩ leaders, actual i) ≤ ∑ i ∈ visible ∩ leaders, candidate i := by
    rw [candidateLeaders, ← actualLeaders]
    exact Finset.sum_le_sum_of_subset Finset.inter_subset_right
  obtain ⟨j, hj, hjle⟩ := exists_actual_le_candidate _ actual candidate hne hle
  have hjvisible := (Finset.mem_inter.mp hj).1
  apply Finset.sum_lt_sum (fun i _ => credit_le_candidate (actual i) (candidate i))
  refine ⟨j, hjvisible, ?_⟩
  have := credit_add_one_le_actual (candidate := candidate j) (positive j hjvisible)
  omega
structure AuditedCorePrefix (Node : ℕ → Type*) [∀ r, Fintype (Node r)]
    [∀ r, DecidableEq (Node r)] (m h n ell : ℕ) where
  anchor_positive : 1 ≤ h
  anchor_le_final : h ≤ m
  leader_positive : 0 < ell
  visible : ∀ r, Finset (Node r)
  leaders : ∀ r, Finset (Node r)
  parent : ∀ r, Node (r + 1) → Node r
  actual : ∀ r, Node r → ℕ
  candidate : ∀ r, Node r → ℕ
  degree : ∀ r, Node (r + 1) → ℕ
  weight : ∀ r, Node r → Node (r + 1) → ℕ
  actual_positive : ∀ r, r ≤ m → ∀ i, 0 < actual r i
  candidate_positive : ∀ r, r ≤ h → ∀ i ∈ visible r, 0 < candidate r i
  population : ∀ r, r ≤ m → (∑ i, actual r i) = n
  leader_actual : ∀ r, r ≤ h → (∑ i ∈ leaders r, actual r i) = ell
  leader_candidate : ∀ r, r ≤ h → (∑ i ∈ visible r ∩ leaders r, candidate r i) = ell
  parent_visible : ∀ r, r < m → ∀ i ∈ visible (r + 1), parent r i ∈ visible r
  children_nonempty : ∀ r, r < m → ∀ u ∈ visible r,
    ((visible (r + 1)).filter (fun i => parent r i = u)).Nonempty
  partition : ∀ r, r < h → ∀ u,
    (∑ i ∈ Finset.univ.filter (fun i => parent r i = u), actual (r + 1) i) = actual r u
  backward : ∀ r, r < h → ∀ u ∈ visible r,
    (∑ i ∈ (visible (r + 1)).filter (fun i => parent r i = u), candidate (r + 1) i) = candidate r u
  actual_flow : ∀ r, r < h → ∀ u,
    (∑ i, if parent r i = u then degree r i * actual (r + 1) i else 0) =
    ∑ i, weight r u i * actual (r + 1) i
  candidate_flow : ∀ r, r < h → ∀ u ∈ visible r,
    (∑ i ∈ visible (r + 1), if parent r i = u then degree r i * candidate (r + 1) i else 0) =
    ∑ i ∈ visible (r + 1), weight r u i * candidate (r + 1) i
  connected : ∀ r, r < h → ∀ i j,
    Relation.ReflTransGen (fun p q => 0 < weight r (parent r p) q) i j
  anchor_total : (∑ i ∈ visible h, candidate h i) = m
  suffix_nonflat : ∀ r, h ≤ r → r < m →
    ¬ ∀ u ∈ visible r, ((visible (r + 1)).filter (fun i => parent r i = u)).card = 1
  ancestor : Node m → Node h
  ancestor_visible : ∀ i ∈ visible m, ancestor i ∈ visible h
  descendants_nonempty : ∀ u ∈ visible h, ((visible m).filter (fun i => ancestor i = u)).Nonempty
  descendants_mass : ∀ u ∈ visible h,
    (∑ i ∈ (visible m).filter (fun i => ancestor i = u), actual m i) ≤ actual h u
  suffix_audit : ∀ u ∈ visible h,
    ((visible m).filter (fun i => ancestor i = u)).card ≤ candidate h u
namespace AuditedCorePrefix
variable {Node : ℕ → Type*} [∀ r, Fintype (Node r)] [∀ r, DecidableEq (Node r)]
  {m h n ell : ℕ} (C : AuditedCorePrefix Node m h n ell)
def potential (r : ℕ) : ℕ := ∑ i ∈ C.visible r, credit (C.actual r i) (C.candidate r i)
theorem candidate_total (r : ℕ) (hr : r ≤ h) :
    (∑ i ∈ C.visible r, C.candidate r i) = m := by
  have hp : ∀ t, t ≤ h → (∑ i ∈ C.visible t, C.candidate t i) =
      ∑ i ∈ C.visible 0, C.candidate 0 i := by
    intro t
    induction t with
    | zero => intro _; rfl
    | succ t ih =>
      intro ht
      have htlt : t < h := by omega
      have htm : t < m := lt_of_lt_of_le htlt C.anchor_le_final
      calc
        (∑ i ∈ C.visible (t + 1), C.candidate (t + 1) i) =
            ∑ u ∈ C.visible t, ∑ i ∈ (C.visible (t + 1)).filter (fun i => C.parent t i = u),
              C.candidate (t + 1) i := (Finset.sum_fiberwise_of_maps_to (C.parent_visible t htm) _).symm
        _ = ∑ u ∈ C.visible t, C.candidate t u :=
          Finset.sum_congr rfl (C.backward t htlt)
        _ = ∑ i ∈ C.visible 0, C.candidate 0 i := ih (by omega)
  exact (hp r hr).trans ((hp h le_rfl).symm.trans C.anchor_total)
theorem potential_mono (r : ℕ) (hr : r < h) : C.potential (r + 1) ≤ C.potential r := by
  have hrm : r < m := lt_of_lt_of_le hr C.anchor_le_final
  have hr1m : r + 1 ≤ m := by omega
  have hbound : ∀ u, (∑ i ∈ (C.visible (r + 1)).filter (fun i => C.parent r i = u),
      C.actual (r + 1) i) ≤ C.actual r u := by
    intro u
    rw [← C.partition r hr u]
    apply Finset.sum_le_sum_of_subset
    intro i hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, (Finset.mem_filter.mp hi).2⟩
  calc
    C.potential (r + 1) = ∑ u ∈ C.visible r,
        ∑ i ∈ (C.visible (r + 1)).filter (fun i => C.parent r i = u),
          credit (C.actual (r + 1) i) (C.candidate (r + 1) i) :=
      (Finset.sum_fiberwise_of_maps_to (C.parent_visible r hrm) _).symm
    _ ≤ C.potential r := Finset.sum_le_sum fun u hu =>
      credit_under_refinement _ (C.actual (r + 1)) (C.candidate (r + 1)) _ _
        (C.children_nonempty r hrm u hu) (fun i _ => C.actual_positive (r + 1) hr1m i)
        (hbound u) (C.backward r hr u hu)
theorem potential_eq_identifies_population (r : ℕ) (hr : r < h)
    (heq : C.potential (r + 1) = C.potential r) : m = n := by
  have hrm : r < m := lt_of_lt_of_le hr C.anchor_le_final
  have hr1m : r + 1 ≤ m := by omega
  have hr1h : r + 1 ≤ h := by omega
  obtain ⟨hfull, hvalues⟩ := credit_preserved_identifies_population
    (C.parent r) (C.visible (r + 1)) (C.visible r) (C.actual (r + 1)) (C.candidate (r + 1))
    (C.degree r) (C.weight r) (C.actual r) (C.candidate r) (C.leaders (r + 1)) ell
    (C.actual_positive (r + 1) hr1m) (C.candidate_positive (r + 1) hr1h)
    (C.parent_visible r hrm) (C.children_nonempty r hrm)
    (C.partition r hr) (C.backward r hr) (C.actual_flow r hr) (C.candidate_flow r hr)
    (C.connected r hr) (C.leader_actual (r + 1) hr1h) (C.leader_candidate (r + 1) hr1h)
    C.leader_positive heq
  calc
    m = ∑ i ∈ C.visible (r + 1), C.candidate (r + 1) i := (C.candidate_total (r + 1) hr1h).symm
    _ = ∑ i, C.actual (r + 1) i := by rw [hfull, ← hvalues]
    _ = n := C.population (r + 1) hr1m
theorem initial_credit_bound : C.potential 0 < m := by
  have := initial_credit_lt_candidate_total (C.visible 0) (C.leaders 0) (C.actual 0) (C.candidate 0) ell
    (fun i _ => C.actual_positive 0 (Nat.zero_le m) i)
    (C.leader_actual 0 (Nat.zero_le h)) (C.leader_candidate 0 (Nat.zero_le h)) C.leader_positive
  rwa [C.candidate_total 0 (Nat.zero_le h)] at this
theorem suffix_credit_bound : (C.visible m).card ≤ C.potential h + (C.visible h).card :=
  CoreCertificate.suffix_credit_bound C.ancestor (C.visible h) (C.visible m)
    (C.actual h) (C.candidate h) (C.actual m) C.ancestor_visible C.descendants_nonempty
    (fun i _ => C.actual_positive m le_rfl i) C.descendants_mass C.suffix_audit
theorem suffix_growth : (C.visible h).card + (m - h) ≤ (C.visible m).card := by
  have hgrowth : ∀ k, h + k ≤ m → (C.visible h).card + k ≤ (C.visible (h + k)).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprev := ih (by omega)
      have hstrict := card_lt_of_nonflat (C.parent (h + k)) (C.visible (h + k))
        (C.visible (h + k + 1)) (C.parent_visible (h + k) (by omega))
        (C.children_nonempty (h + k) (by omega))
        (C.suffix_nonflat (h + k) (by omega) (by omega))
      have heq : h + (k + 1) = h + k + 1 := by omega
      rw [heq]
      omega
  have hhm : h + (m - h) = m := Nat.add_sub_of_le C.anchor_le_final
  have hresult := hgrowth (m - h) (by omega)
  rwa [hhm] at hresult
include C in
theorem accepted_candidate_eq_population : m = n := by
  by_contra hfalse
  have hstrict : ∀ r, r < h → C.potential (r + 1) < C.potential r := by
    intro r hr
    have hle := C.potential_mono r hr
    have hne : C.potential (r + 1) ≠ C.potential r := fun heq =>
      hfalse (C.potential_eq_identifies_population r hr heq)
    exact lt_of_le_of_ne hle hne
  have hdrop : ∀ r, r ≤ h → C.potential r + r ≤ C.potential 0 := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hprior := ih (by omega)
      have hnext := hstrict r (by omega)
      omega
  have hupper := hdrop h le_rfl
  have hinitial := C.initial_credit_bound
  have hlower := C.suffix_credit_bound
  have hgrowth := C.suffix_growth
  have hanchor := C.anchor_le_final
  omega
end AuditedCorePrefix
end Counting.CoreCertificate
end
section
namespace Counting.FlatLevel
variable {ι K : Type*} [Fintype ι] [Field K] [LinearOrder K] [IsStrictOrderedRing K]
def Flow (weight : ι → ι → K) (degree vector : ι → K) : Prop :=
  ∀ i, ∑ j, weight i j * vector j = degree i * vector i
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem flow_sub (weight : ι → ι → K) (degree x z : ι → K) (c : K)
    (hx : Flow weight degree x) (hz : Flow weight degree z) :
    Flow weight degree (fun i => c * x i - z i) := by
  intro i
  calc
    ∑ j, weight i j * (c * x j - z j) =
        c * (∑ j, weight i j * x j) - ∑ j, weight i j * z j := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = degree i * (c * x i - z i) := by
      rw [hx i, hz i]
      ring
theorem zero_of_positive_edge (weight : ι → ι → K) (degree vector : ι → K)
    (hweight : ∀ i j, 0 ≤ weight i j) (hvector : ∀ i, 0 ≤ vector i)
    (hflow : Flow weight degree vector) {i j : ι}
    (hi : vector i = 0) (hij : 0 < weight i j) : vector j = 0 := by
  have hsum : ∑ k, weight i k * vector k = 0 := by
    rw [hflow i, hi, mul_zero]
  have hterm : weight i j * vector j = 0 := by
    exact (Finset.sum_eq_zero_iff_of_nonneg
      (fun k _ => mul_nonneg (hweight i k) (hvector k))).mp hsum j (Finset.mem_univ j)
  exact (mul_eq_zero.mp hterm).resolve_left (ne_of_gt hij)
theorem zero_of_reachable (weight : ι → ι → K) (degree vector : ι → K)
    (hweight : ∀ i j, 0 ≤ weight i j) (hvector : ∀ i, 0 ≤ vector i)
    (hflow : Flow weight degree vector) {i j : ι}
    (hi : vector i = 0)
    (hpath : Relation.ReflTransGen (fun p q => 0 < weight p q) i j) :
    vector j = 0 := by
  induction hpath with
  | refl => exact hi
  | tail _ hedge ih => exact zero_of_positive_edge weight degree vector hweight hvector hflow ih hedge
theorem flow_solution_proportional [Nonempty ι]
    (weight : ι → ι → K) (degree x z : ι → K)
    (hweight : ∀ i j, 0 ≤ weight i j) (hxpos : ∀ i, 0 < x i)
    (connected : ∀ i j, Relation.ReflTransGen (fun p q => 0 < weight p q) i j)
    (hx : Flow weight degree x) (hz : Flow weight degree z) :
    ∃ c : K, ∀ i, z i = c * x i := by
  classical
  obtain ⟨i, _, hmax⟩ := Finset.exists_max_image Finset.univ (fun j => z j / x j)
    Finset.univ_nonempty
  let c := z i / x i
  let vector := fun j => c * x j - z j
  have hvector : ∀ j, 0 ≤ vector j := by
    intro j
    have := (div_le_iff₀ (hxpos j)).mp (hmax j (Finset.mem_univ j))
    dsimp [vector, c]
    linarith
  have hzero : vector i = 0 := by
    dsimp [vector, c]
    rw [div_mul_cancel₀ _ (ne_of_gt (hxpos i)), sub_self]
  have hflow : Flow weight degree vector := flow_sub weight degree x z c hx hz
  refine ⟨c, fun j => ?_⟩
  have hzeroj := zero_of_reachable weight degree vector hweight hvector hflow hzero
    (connected i j)
  dsimp [vector] at hzeroj
  linarith
theorem flow_solution_unique_of_leader_total [Nonempty ι]
    (weight : ι → ι → K) (degree x z : ι → K) (leaders : Finset ι) (ell : K)
    (hweight : ∀ i j, 0 ≤ weight i j) (hxpos : ∀ i, 0 < x i)
    (connected : ∀ i j, Relation.ReflTransGen (fun p q => 0 < weight p q) i j)
    (hx : Flow weight degree x) (hz : Flow weight degree z)
    (hxleaders : ∑ i ∈ leaders, x i = ell)
    (hzleaders : ∑ i ∈ leaders, z i = ell) (hell : ell ≠ 0) : z = x := by
  obtain ⟨c, hc⟩ := flow_solution_proportional weight degree x z hweight hxpos connected hx hz
  have htotal : c * ell = ell := by
    calc
      c * ell = c * (∑ i ∈ leaders, x i) := by rw [hxleaders]
      _ = ∑ i ∈ leaders, z i := by simp only [Finset.mul_sum, hc]
      _ = ell := hzleaders
  have hc1 : c = 1 := by
    apply (mul_right_cancel₀ hell)
    simpa using htotal
  funext i
  simpa [hc1] using hc i
end Counting.FlatLevel
end
section
namespace Counting.FlatHistory
open DirectedCounting DirectedCounting.PaperHistory
open scoped BigOperators
variable {V : Type*} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool) (t : Nat)
def Flat : Prop := Function.Injective (parent G leader t)
theorem flat_iff_unique_child : Flat G leader t ↔
    ∀ p : Node G leader t, ∃! c : Node G leader (t + 1), parent G leader t c = p := by
  constructor
  · intro flat p
    obtain ⟨c, hc⟩ := forgetMultigraphHistoryClass_surjective G leader t p
    refine ⟨c, hc, ?_⟩
    intro d hd
    exact flat (hd.trans hc.symm)
  · intro unique i j hij
    obtain ⟨c, _, huniq⟩ := unique (parent G leader t i)
    exact (huniq i rfl).trans (huniq j hij.symm).symm
noncomputable def weight (i j : Node G leader (t + 1)) : Nat :=
  redMultiplicity G leader t (parent G leader t i) j
noncomputable def leaders : Finset (Node G leader (t + 1)) :=
  Finset.univ.filter (fun c ↦ label G leader (t + 1) c = true)
noncomputable def leaderCount : Nat := by
  classical
  exact (Finset.univ.filter (fun v ↦ leader v = true)).card
theorem positive_weight_of_arc {u v : V} (hedge : 0 < G (t + 1) u v) :
    0 < weight G leader t (classOf G leader (t + 1) u)
      (classOf G leader (t + 1) v) := by
  classical
  unfold weight
  rw [parent_classOf]
  have hu : u ∈ fiber G leader t (classOf G leader t u) := by simp
  have hv : v ∈ fiber G leader (t + 1) (classOf G leader (t + 1) v) := by simp
  rw [← incoming_eq_redMultiplicity G leader t _ _ hv]
  unfold weightedIncomingCount
  exact lt_of_lt_of_le hedge
    (Finset.single_le_sum (f := fun u ↦ G (t + 1) u v) (fun _ _ ↦ Nat.zero_le _) hu)
theorem weight_stronglyConnected
    (hsc : StronglyConnected (fun u v ↦ 0 < G (t + 1) u v)) :
    StronglyConnected (fun i j ↦ 0 < weight G leader t i j) := by
  intro i j
  have path := hsc i.out j.out
  have mapped : Relation.ReflTransGen (fun i j ↦ 0 < weight G leader t i j)
      (classOf G leader (t + 1) i.out) (classOf G leader (t + 1) j.out) := by
    exact Relation.ReflTransGen.lift (classOf G leader (t + 1))
      (fun _ _ hedge ↦ positive_weight_of_arc G leader t hedge) _ _ path
  simpa using mapped
theorem natural_flow (flat : Flat G leader t) (i : Node G leader (t + 1)) :
    (∑ j, weight G leader t i j * anonymity G leader (t + 1) j) =
      outdegreeLabel G leader t i * anonymity G leader (t + 1) i := by
  classical
  have hchildren : Finset.univ.filter
      (fun c : Node G leader (t + 1) ↦ parent G leader t c = parent G leader t i) = {i} := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact flat.eq_iff
  have h := flow_balance G leader t (parent G leader t i)
  simpa [weight, hchildren] using h
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
omit [LinearOrder K] [IsStrictOrderedRing K] in
theorem cast_flow (flat : Flat G leader t) :
    FlatLevel.Flow (fun i j ↦ (weight G leader t i j : K))
      (fun i ↦ (outdegreeLabel G leader t i : K))
      (fun i ↦ (anonymity G leader (t + 1) i : K)) := by
  intro i
  simpa only [Nat.cast_sum, Nat.cast_mul] using
    congrArg (fun n : Nat ↦ (n : K)) (natural_flow G leader t flat i)
theorem solutions_proportional [Nonempty V]
    (flat : Flat G leader t)
    (hsc : StronglyConnected (fun u v ↦ 0 < G (t + 1) u v))
    (z : Node G leader (t + 1) → K)
    (hz : FlatLevel.Flow (fun i j ↦ (weight G leader t i j : K))
      (fun i ↦ (outdegreeLabel G leader t i : K)) z) :
    ∃ c : K, ∀ i, z i = c * (anonymity G leader (t + 1) i : K) := by
  letI : Nonempty (Node G leader (t + 1)) :=
    ⟨classOf G leader (t + 1) (Classical.choice inferInstance)⟩
  have hconnected : ∀ i j, Relation.ReflTransGen
      (fun p q ↦ 0 < (weight G leader t p q : K)) i j := by
    intro i j
    have path := weight_stronglyConnected G leader t hsc i j
    induction path with
    | refl => exact .refl
    | tail _ hedge ih => exact ih.tail (by exact_mod_cast hedge)
  apply FlatLevel.flow_solution_proportional
      (fun i j ↦ (weight G leader t i j : K))
      (fun i ↦ (outdegreeLabel G leader t i : K))
      (fun i ↦ (anonymity G leader (t + 1) i : K)) z
  · intro i j; exact Nat.cast_nonneg _
  · intro i; exact_mod_cast anonymity_pos G leader (t + 1) i
  · exact hconnected
  · exact cast_flow G leader t flat
  · exact hz
theorem flat_level_anonymities_unique [Nonempty V]
    (flat : Flat G leader t)
    (hsc : StronglyConnected (fun u v ↦ 0 < G (t + 1) u v))
    (hleaders : 0 < leaderCount leader)
    (z : Node G leader (t + 1) → K)
    (hz : FlatLevel.Flow (fun i j ↦ (weight G leader t i j : K))
      (fun i ↦ (outdegreeLabel G leader t i : K)) z)
    (hzleaders : ∑ i ∈ leaders G leader t, z i = (leaderCount leader : K)) :
    z = (fun i ↦ (anonymity G leader (t + 1) i : K)) := by
  obtain ⟨c, hc⟩ := solutions_proportional G leader t flat hsc z hz
  have hactual : (∑ i ∈ leaders G leader t,
      (anonymity G leader (t + 1) i : K)) = (leaderCount leader : K) := by
    exact_mod_cast label_mass_eq G leader (t + 1) true
  have hcount : (leaderCount leader : K) ≠ 0 := by
    exact_mod_cast (Nat.ne_of_gt hleaders)
  have hmul : c * (leaderCount leader : K) = (leaderCount leader : K) := by
    calc
      c * (leaderCount leader : K) =
          c * ∑ i ∈ leaders G leader t, (anonymity G leader (t + 1) i : K) := by
        rw [hactual]
      _ = ∑ i ∈ leaders G leader t, z i := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun i _ ↦ (hc i).symm)
      _ = (leaderCount leader : K) := hzleaders
  have hc1 : c = 1 := (mul_right_cancel₀ hcount) (by simpa using hmul)
  funext i
  simpa [hc1] using hc i
theorem flat_level_unique_solution [Nonempty V]
    (flat : Flat G leader t)
    (hsc : StronglyConnected (fun u v ↦ 0 < G (t + 1) u v))
    (hleaders : 0 < leaderCount leader) :
    ∃! z : Node G leader (t + 1) → K,
      FlatLevel.Flow (fun i j ↦ (weight G leader t i j : K))
        (fun i ↦ (outdegreeLabel G leader t i : K)) z ∧
      (∑ i ∈ leaders G leader t, z i) = (leaderCount leader : K) := by
  refine ⟨(fun i ↦ (anonymity G leader (t + 1) i : K)), ⟨cast_flow G leader t flat, ?_⟩, ?_⟩
  · simpa only [leaders, leaderCount, Nat.cast_sum] using
      congrArg (fun n : Nat ↦ (n : K)) (label_mass_eq G leader (t + 1) true)
  · intro z hz
    exact flat_level_anonymities_unique G leader t flat hsc hleaders z hz.1 hz.2
end Counting.FlatHistory
end
section
namespace Counting.CoreHistory
open DirectedCounting DirectedCounting.PaperHistory
variable {V : Type*} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
noncomputable def ancestor (h m : ℕ) (c : Node G leader m) : Node G leader h :=
  classOf G leader h c.out
theorem ancestor_classOf (h m : ℕ) (hle : h ≤ m) (v : V) :
    ancestor G leader h m (classOf G leader m v) = classOf G leader h v := by
  apply (classOf_eq_iff G leader h _ _).mpr
  apply sameMultigraphHistory_of_le hle
  exact (classOf_eq_iff G leader m _ _).mp (classOf_out G leader m _)
@[simp] theorem ancestor_self (h : ℕ) (c : Node G leader h) :
    ancestor G leader h h c = c := classOf_out G leader h c
theorem ancestor_succ (h r : ℕ) (hle : h ≤ r) (c : Node G leader (r + 1)) :
    ancestor G leader h (r + 1) c = ancestor G leader h r (parent G leader r c) := by
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective c
  change ancestor G leader h (r + 1) (classOf G leader (r + 1) v) =
    ancestor G leader h r (parent G leader r (classOf G leader (r + 1) v))
  rw [parent_classOf, ancestor_classOf G leader h r hle,
    ancestor_classOf G leader h (r + 1) (by omega)]
theorem ancestor_visible_of_parent_visible (h m : ℕ) (hle : h ≤ m)
    (visible : ∀ r, Finset (Node G leader r))
    (parents : ∀ r, r < m → ∀ i ∈ visible (r + 1), parent G leader r i ∈ visible r) :
    ∀ i ∈ visible m, ancestor G leader h m i ∈ visible h := by
  have descend : ∀ r, h ≤ r → r ≤ m →
      ∀ i ∈ visible r, ancestor G leader h r i ∈ visible h := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      intro _ i hi
      simpa only [ancestor_self] using hi
    | succ r hr ih =>
      intro hrm i hi
      rw [ancestor_succ G leader h r hr]
      exact ih (by omega) _ (parents r (by omega) i hi)
  exact descend m hle le_rfl
theorem descendants_nonempty_of_children (h m : ℕ) (hle : h ≤ m)
    (visible : ∀ r, Finset (Node G leader r))
    (children : ∀ r, r < m → ∀ u ∈ visible r,
      ((visible (r + 1)).filter (fun i => parent G leader r i = u)).Nonempty) :
    ∀ u ∈ visible h, ((visible m).filter (fun i => ancestor G leader h m i = u)).Nonempty := by
  have extend : ∀ r, h ≤ r → r ≤ m → ∀ u ∈ visible h,
      ∃ i ∈ visible r, ancestor G leader h r i = u := by
    intro r hr
    induction r, hr using Nat.le_induction with
    | base =>
      intro _ u hu
      exact ⟨u, hu, ancestor_self G leader h u⟩
    | succ r hr ih =>
      intro hrm u hu
      obtain ⟨i, hi, hiancestor⟩ := ih (by omega) u hu
      obtain ⟨j, hj⟩ := children r (by omega) i hi
      obtain ⟨hjvisible, hjparent⟩ := Finset.mem_filter.mp hj
      refine ⟨j, hjvisible, ?_⟩
      rw [ancestor_succ G leader h r hr, hjparent, hiancestor]
  intro u hu
  obtain ⟨i, hi, ha⟩ := extend m hle le_rfl u hu
  exact ⟨i, Finset.mem_filter.mpr ⟨hi, ha⟩⟩
theorem descendants_mass_le (h m : ℕ) (hle : h ≤ m)
    (last : Finset (Node G leader m)) (u : Node G leader h) :
    (∑ i ∈ last.filter (fun i => ancestor G leader h m i = u), anonymity G leader m i) ≤
      anonymity G leader h u := by
  classical
  rw [sum_anonymity_eq_card_filter]
  apply Finset.card_le_card
  intro v hv
  have hselected := (Finset.mem_filter.mp hv).2
  have hancestor := (Finset.mem_filter.mp hselected).2
  rw [ancestor_classOf G leader h m hle] at hancestor
  exact (mem_fiber G leader h u v).mpr hancestor
structure Checks (m h : ℕ)
    (visible : ∀ r, Finset (Node G leader r))
    (candidate : ∀ r, Node G leader r → ℕ) where
  anchor_positive : 1 ≤ h
  anchor_le_final : h ≤ m
  leaders_positive : 0 < FlatHistory.leaderCount leader
  candidate_positive : ∀ r, r ≤ h → ∀ i ∈ visible r, 0 < candidate r i
  leader_candidate : ∀ r, r ≤ h →
    (∑ i ∈ visible r ∩ Finset.univ.filter (fun c => label G leader r c = true), candidate r i) =
      FlatHistory.leaderCount leader
  parent_visible : ∀ r, r < m → ∀ i ∈ visible (r + 1), parent G leader r i ∈ visible r
  children_nonempty : ∀ r, r < m → ∀ u ∈ visible r,
    ((visible (r + 1)).filter (fun i => parent G leader r i = u)).Nonempty
  backward : ∀ r, r < h → ∀ u ∈ visible r,
    (∑ i ∈ (visible (r + 1)).filter (fun i => parent G leader r i = u), candidate (r + 1) i) =
      candidate r u
  candidate_flow : ∀ r, r < h → ∀ u ∈ visible r,
    (∑ i ∈ visible (r + 1),
      if parent G leader r i = u then outdegreeLabel G leader r i * candidate (r + 1) i else 0) =
    ∑ i ∈ visible (r + 1), redMultiplicity G leader r u i * candidate (r + 1) i
  anchor_total : (∑ i ∈ visible h, candidate h i) = m
  suffix_nonflat : ∀ r, h ≤ r → r < m →
    ¬ ∀ u ∈ visible r, ((visible (r + 1)).filter (fun i => parent G leader r i = u)).card = 1
  suffix_audit : ∀ u ∈ visible h,
    ((visible m).filter (fun i => ancestor G leader h m i = u)).card ≤ candidate h u
namespace Checks
variable {G leader} {m h : ℕ}
  {visible : ∀ r, Finset (Node G leader r)} {candidate : ∀ r, Node G leader r → ℕ}
  (C : Checks G leader m h visible candidate)
noncomputable def toAuditedCore
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    CoreCertificate.AuditedCorePrefix (Node G leader) m h (Fintype.card V)
      (FlatHistory.leaderCount leader) where
  anchor_positive := C.anchor_positive
  anchor_le_final := C.anchor_le_final
  leader_positive := C.leaders_positive
  visible := visible
  leaders := fun r => Finset.univ.filter (fun c => label G leader r c = true)
  parent := parent G leader
  actual := anonymity G leader
  candidate := candidate
  degree := outdegreeLabel G leader
  weight := redMultiplicity G leader
  actual_positive := fun r _ => anonymity_pos G leader r
  candidate_positive := C.candidate_positive
  population := fun r _ => total_anonymity G leader r
  leader_actual := fun r _ => label_mass_eq G leader r true
  leader_candidate := C.leader_candidate
  parent_visible := C.parent_visible
  children_nonempty := C.children_nonempty
  partition := fun r _ u => (children_mass_eq_iff G leader r Finset.univ u).mpr
    (fun c _ => Finset.mem_univ c)
  backward := C.backward
  actual_flow := by
    intro r _ u
    simpa only [Finset.sum_filter] using (flow_balance G leader r u).symm
  candidate_flow := C.candidate_flow
  connected := fun r _ => FlatHistory.weight_stronglyConnected G leader r (connected (r + 1) (by omega))
  anchor_total := C.anchor_total
  suffix_nonflat := C.suffix_nonflat
  ancestor := ancestor G leader h m
  ancestor_visible := ancestor_visible_of_parent_visible G leader h m C.anchor_le_final visible C.parent_visible
  descendants_nonempty := descendants_nonempty_of_children G leader h m C.anchor_le_final visible C.children_nonempty
  descendants_mass := fun u _ => descendants_mass_le G leader h m C.anchor_le_final (visible m) u
  suffix_audit := C.suffix_audit
include C in
theorem accepted_candidate_eq_population
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    m = Fintype.card V :=
  (C.toAuditedCore connected).accepted_candidate_eq_population
end Checks
theorem candidate_positive_of_anchor (h : ℕ)
    (visible : ∀ r, Finset (Node G leader r)) (candidate : ∀ r, Node G leader r → ℕ)
    (anchor : ∀ i ∈ visible h, 0 < candidate h i)
    (children : ∀ r, r < h → ∀ u ∈ visible r,
      ((visible (r + 1)).filter (fun i => parent G leader r i = u)).Nonempty)
    (backward : ∀ r, r < h → ∀ u ∈ visible r,
      (∑ i ∈ (visible (r + 1)).filter (fun i => parent G leader r i = u), candidate (r + 1) i) =
        candidate r u) :
    ∀ r, r ≤ h → ∀ i ∈ visible r, 0 < candidate r i := by
  intro r hr
  apply Nat.decreasingInduction (motive := fun r _ => ∀ i ∈ visible r, 0 < candidate r i) ?_ anchor hr
  intro k hk ih u hu
  rw [← backward k hk u hu]
  exact Finset.sum_pos (fun i hi => ih i (Finset.mem_filter.mp hi).1) (children k hk u hu)
theorem leader_candidate_total_step (r : ℕ)
    (visible : ∀ r, Finset (Node G leader r)) (candidate : ∀ r, Node G leader r → ℕ)
    (maps : ∀ i ∈ visible (r + 1), parent G leader r i ∈ visible r)
    (backward : ∀ u ∈ visible r,
      (∑ i ∈ (visible (r + 1)).filter (fun i => parent G leader r i = u), candidate (r + 1) i) =
        candidate r u) :
    (∑ u ∈ visible r ∩ Finset.univ.filter (fun c => label G leader r c = true), candidate r u) =
    ∑ i ∈ visible (r + 1) ∩ Finset.univ.filter (fun c => label G leader (r + 1) c = true),
      candidate (r + 1) i := by
  let oldLeaders := visible r ∩ Finset.univ.filter (fun c => label G leader r c = true)
  let newLeaders := visible (r + 1) ∩ Finset.univ.filter (fun c => label G leader (r + 1) c = true)
  have leaderMaps : ∀ i ∈ newLeaders, parent G leader r i ∈ oldLeaders := by
    intro i hi
    obtain ⟨hivis, hil⟩ := Finset.mem_inter.mp hi
    refine Finset.mem_inter.mpr ⟨maps i hivis, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    rw [label_parent]
    exact (Finset.mem_filter.mp hil).2
  have sameChildren : ∀ u ∈ oldLeaders,
      newLeaders.filter (fun i => parent G leader r i = u) =
      (visible (r + 1)).filter (fun i => parent G leader r i = u) := by
    intro u hu
    have hul : label G leader r u = true := (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
    ext i
    constructor
    · intro hi
      exact Finset.mem_filter.mpr ⟨(Finset.mem_inter.mp (Finset.mem_filter.mp hi).1).1,
        (Finset.mem_filter.mp hi).2⟩
    · intro hi
      obtain ⟨hivis, hip⟩ := Finset.mem_filter.mp hi
      refine Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hivis, ?_⟩, hip⟩
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      rw [← label_parent, hip, hul]
  change (∑ u ∈ oldLeaders, candidate r u) = ∑ i ∈ newLeaders, candidate (r + 1) i
  calc
    (∑ u ∈ oldLeaders, candidate r u) = ∑ u ∈ oldLeaders,
        ∑ i ∈ newLeaders.filter (fun i => parent G leader r i = u), candidate (r + 1) i := by
      apply Finset.sum_congr rfl
      intro u hu
      rw [sameChildren u hu, backward u (Finset.mem_inter.mp hu).1]
    _ = ∑ i ∈ newLeaders, candidate (r + 1) i := Finset.sum_fiberwise_of_maps_to leaderMaps _
theorem leader_candidate_of_anchor (h ell : ℕ)
    (visible : ∀ r, Finset (Node G leader r)) (candidate : ∀ r, Node G leader r → ℕ)
    (anchor : (∑ i ∈ visible h ∩ Finset.univ.filter (fun c => label G leader h c = true),
      candidate h i) = ell)
    (maps : ∀ r, r < h → ∀ i ∈ visible (r + 1), parent G leader r i ∈ visible r)
    (backward : ∀ r, r < h → ∀ u ∈ visible r,
      (∑ i ∈ (visible (r + 1)).filter (fun i => parent G leader r i = u), candidate (r + 1) i) =
        candidate r u) :
    ∀ r, r ≤ h → (∑ i ∈ visible r ∩ Finset.univ.filter (fun c => label G leader r c = true),
      candidate r i) = ell := by
  intro r hr
  apply Nat.decreasingInduction (motive := fun r _ =>
    (∑ i ∈ visible r ∩ Finset.univ.filter (fun c => label G leader r c = true), candidate r i) = ell)
    ?_ anchor hr
  intro k hk ih
  exact (leader_candidate_total_step G leader k visible candidate (maps k hk) (backward k hk)).trans ih
structure PaperChecks (m h : ℕ)
    (visible : ∀ r, Finset (Node G leader r))
    (candidate : ∀ r, Node G leader r → ℕ) where
  anchor_positive : 1 ≤ h
  anchor_le_final : h ≤ m
  leaders_positive : 0 < FlatHistory.leaderCount leader
  anchor_candidate_positive : ∀ i ∈ visible h, 0 < candidate h i
  anchor_leader_candidate :
    (∑ i ∈ visible h ∩ Finset.univ.filter (fun c => label G leader h c = true), candidate h i) =
      FlatHistory.leaderCount leader
  parent_visible : ∀ r, r < m → ∀ i ∈ visible (r + 1), parent G leader r i ∈ visible r
  children_nonempty : ∀ r, r < m → ∀ u ∈ visible r,
    ((visible (r + 1)).filter (fun i => parent G leader r i = u)).Nonempty
  backward : ∀ r, r < h → ∀ u ∈ visible r,
    (∑ i ∈ (visible (r + 1)).filter (fun i => parent G leader r i = u), candidate (r + 1) i) =
      candidate r u
  candidate_flow : ∀ r, r < h → ∀ u ∈ visible r,
    (∑ i ∈ visible (r + 1),
      if parent G leader r i = u then outdegreeLabel G leader r i * candidate (r + 1) i else 0) =
    ∑ i ∈ visible (r + 1), redMultiplicity G leader r u i * candidate (r + 1) i
  anchor_total : (∑ i ∈ visible h, candidate h i) = m
  suffix_nonflat : ∀ r, h ≤ r → r < m →
    ¬ ∀ u ∈ visible r, ((visible (r + 1)).filter (fun i => parent G leader r i = u)).card = 1
  suffix_audit : ∀ u ∈ visible h,
    ((visible m).filter (fun i => ancestor G leader h m i = u)).card ≤ candidate h u
namespace PaperChecks
variable {G leader} {m h : ℕ}
  {visible : ∀ r, Finset (Node G leader r)} {candidate : ∀ r, Node G leader r → ℕ}
  (C : PaperChecks G leader m h visible candidate)
include C in
theorem toChecks : Checks G leader m h visible candidate where
  anchor_positive := C.anchor_positive
  anchor_le_final := C.anchor_le_final
  leaders_positive := C.leaders_positive
  candidate_positive := candidate_positive_of_anchor G leader h visible candidate C.anchor_candidate_positive
    (fun r hr => C.children_nonempty r (lt_of_lt_of_le hr C.anchor_le_final)) C.backward
  leader_candidate := leader_candidate_of_anchor G leader h (FlatHistory.leaderCount leader) visible candidate
    C.anchor_leader_candidate (fun r hr => C.parent_visible r (lt_of_lt_of_le hr C.anchor_le_final)) C.backward
  parent_visible := C.parent_visible
  children_nonempty := C.children_nonempty
  backward := C.backward
  candidate_flow := C.candidate_flow
  anchor_total := C.anchor_total
  suffix_nonflat := C.suffix_nonflat
  suffix_audit := C.suffix_audit
include C in
theorem accepted_candidate_eq_population
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    m = Fintype.card V := C.toChecks.accepted_candidate_eq_population connected
end PaperChecks
end Counting.CoreHistory
end
section
namespace Counting.CreditHistory
open DirectedCounting DirectedCounting.PaperHistory
variable {V : Type*} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
theorem credit_under_refinement (r : ℕ)
    (visible : Finset (Node G leader (r + 1)))
    (candidate : Node G leader (r + 1) → ℕ) (oldCandidate : Node G leader r → ℕ)
    (u : Node G leader r)
    (children : (visible.filter (fun i => parent G leader r i = u)).Nonempty)
    (backward : (∑ i ∈ visible.filter (fun i => parent G leader r i = u), candidate i) = oldCandidate u) :
    (∑ i ∈ visible.filter (fun i => parent G leader r i = u),
      credit (anonymity G leader (r + 1) i) (candidate i)) ≤
      credit (anonymity G leader r u) (oldCandidate u) :=
  Counting.credit_under_refinement _ (anonymity G leader (r + 1)) candidate _ _ children
    (fun i _ => anonymity_pos G leader (r + 1) i) (children_mass_le G leader r visible u) backward
theorem credit_refinement_rigidity (r : ℕ)
    (visible : Finset (Node G leader (r + 1)))
    (candidate : Node G leader (r + 1) → ℕ) (oldCandidate : Node G leader r → ℕ)
    (u : Node G leader r)
    (backward : (∑ i ∈ visible.filter (fun i => parent G leader r i = u), candidate i) = oldCandidate u)
    (preserved : (∑ i ∈ visible.filter (fun i => parent G leader r i = u),
      credit (anonymity G leader (r + 1) i) (candidate i)) =
      credit (anonymity G leader r u) (oldCandidate u))
    (j : Node G leader (r + 1)) (hj : j ∈ visible) (hparent : parent G leader r j = u)
    (saturated : anonymity G leader (r + 1) j ≤ candidate j) :
    visible.filter (fun i => parent G leader r i = u) = {j} ∧
      fiber G leader (r + 1) j = fiber G leader r u ∧ candidate j = oldCandidate u := by
  classical
  obtain ⟨hchild, hactual, hcandidate⟩ := Counting.credit_refinement_rigidity
    (visible.filter (fun i => parent G leader r i = u)) (anonymity G leader (r + 1)) candidate _ _
    (fun i _ => anonymity_pos G leader (r + 1) i) (children_mass_le G leader r visible u)
    backward preserved j (Finset.mem_filter.mpr ⟨hj, hparent⟩) saturated
  refine ⟨hchild, ?_, hcandidate⟩
  apply Finset.eq_of_subset_of_card_le
  · simpa only [hparent] using fiber_subset_parent G leader r j
  · exact hactual.ge
theorem parent_closed_of_equal_fiber_unions [DecidableEq V] (r : ℕ)
    (nodes : Finset (Node G leader (r + 1)))
    (equalFibers : ((nodes.image (parent G leader r)).biUnion (fiber G leader r)) =
      nodes.biUnion (fiber G leader (r + 1))) :
    ∀ i, parent G leader r i ∈ nodes.image (parent G leader r) → i ∈ nodes := by
  classical
  intro i hiparent
  have hout : i.out ∈ fiber G leader (r + 1) i := by simp
  have hin : i.out ∈ (nodes.image (parent G leader r)).biUnion (fiber G leader r) :=
    Finset.mem_biUnion.mpr ⟨parent G leader r i, hiparent, fiber_subset_parent G leader r i hout⟩
  rw [equalFibers] at hin
  obtain ⟨j, hj, hji⟩ := Finset.mem_biUnion.mp hin
  have hij : i = j := by simpa only [mem_fiber, classOf_out] using hji
  simpa only [hij] using hj
noncomputable def minimumNodes (r : ℕ) (visible : Finset (Node G leader (r + 1)))
    (candidate : Node G leader (r + 1) → ℕ) (alpha : ℚ) : Finset (Node G leader (r + 1)) :=
  visible.filter (fun i => (anonymity G leader (r + 1) i : ℚ) / candidate i = alpha)
theorem minimum_ratio_closure [DecidableEq V] (r : ℕ)
    (visible : Finset (Node G leader (r + 1)))
    (candidate : Node G leader (r + 1) → ℕ) (alpha : ℚ)
    (positive : ∀ i ∈ visible, 0 < candidate i)
    (minimum : ∀ i ∈ visible, alpha ≤ (anonymity G leader (r + 1) i : ℚ) / candidate i)
    (attained : (minimumNodes G leader r visible candidate alpha).Nonempty)
    (candidateFlow : ∀ u ∈ visible.image (parent G leader r),
      (∑ i ∈ visible, if parent G leader r i = u then outdegreeLabel G leader r i * candidate i else 0) =
      ∑ i ∈ visible, redMultiplicity G leader r u i * candidate i)
    (equalFibers :
      (((minimumNodes G leader r visible candidate alpha).image (parent G leader r)).biUnion
        (fiber G leader r)) =
      (minimumNodes G leader r visible candidate alpha).biUnion (fiber G leader (r + 1)))
    (connected : StronglyConnected (fun u v => 0 < G (r + 1) u v)) :
    visible = Finset.univ ∧
      ∀ i, (anonymity G leader (r + 1) i : ℚ) / candidate i = alpha := by
  have hnodes : minimumNodes G leader r visible candidate alpha =
      visible.filter (fun i => (anonymity G leader (r + 1) i : ℚ) = alpha * candidate i) := by
    ext i
    simp only [minimumNodes, Finset.mem_filter]
    by_cases hi : i ∈ visible
    · simp only [hi, true_and]
      exact div_eq_iff (by exact_mod_cast Nat.ne_of_gt (positive i hi))
    · simp only [hi, false_and]
  have hclosed := parent_closed_of_equal_fiber_unions G leader r _ equalFibers
  rw [hnodes] at hclosed attained
  have actualFlow : ∀ u,
      (∑ i, if parent G leader r i = u then
        (outdegreeLabel G leader r i : ℚ) * anonymity G leader (r + 1) i else 0) =
      ∑ i, (redMultiplicity G leader r u i : ℚ) * anonymity G leader (r + 1) i := by
    intro u
    have hn := (flow_balance G leader r u).symm
    rw [Finset.sum_filter] at hn
    exact_mod_cast hn
  have candidateFlowQ : ∀ u ∈ visible.image (parent G leader r),
      (∑ i ∈ visible, if parent G leader r i = u then
        (outdegreeLabel G leader r i : ℚ) * candidate i else 0) =
      ∑ i ∈ visible, (redMultiplicity G leader r u i : ℚ) * candidate i := by
    intro u hu
    exact_mod_cast candidateFlow u hu
  have connectedQ : ∀ i j, Relation.ReflTransGen
      (fun p q => (0 : ℚ) < redMultiplicity G leader r (parent G leader r p) q) i j := by
    simpa only [Nat.cast_pos, FlatHistory.weight, StronglyConnected] using
      FlatHistory.weight_stronglyConnected G leader r connected
  obtain ⟨hfull, hratio⟩ := MinimumRatio.minimum_ratio_closure (parent G leader r) visible
    (fun i => (anonymity G leader (r + 1) i : ℚ)) (fun i => (candidate i : ℚ))
    (fun i => (outdegreeLabel G leader r i : ℚ)) (fun u i => (redMultiplicity G leader r u i : ℚ))
    alpha (fun i => by exact_mod_cast anonymity_pos G leader (r + 1) i) (fun _ _ => Nat.cast_nonneg _)
    (fun i hi => (le_div_iff₀ (by exact_mod_cast positive i hi)).mp (minimum i hi))
    actualFlow candidateFlowQ hclosed attained connectedQ
  refine ⟨hfull, fun i => ?_⟩
  apply (div_eq_iff (show (candidate i : ℚ) ≠ 0 from by
    exact_mod_cast Nat.ne_of_gt (positive i (hfull ▸ Finset.mem_univ i)))).mpr
  exact hratio i
theorem credit_loss (r m : ℕ)
    (previous : Finset (Node G leader r)) (visible : Finset (Node G leader (r + 1)))
    (oldCandidate : Node G leader r → ℕ) (candidate : Node G leader (r + 1) → ℕ)
    (positive : ∀ i ∈ visible, 0 < candidate i)
    (parentVisible : ∀ i ∈ visible, parent G leader r i ∈ previous)
    (children : ∀ u ∈ previous, (visible.filter (fun i => parent G leader r i = u)).Nonempty)
    (backward : ∀ u ∈ previous,
      (∑ i ∈ visible.filter (fun i => parent G leader r i = u), candidate i) = oldCandidate u)
    (candidateFlow : ∀ u ∈ previous,
      (∑ i ∈ visible, if parent G leader r i = u then outdegreeLabel G leader r i * candidate i else 0) =
      ∑ i ∈ visible, redMultiplicity G leader r u i * candidate i)
    (leaderPositive : 0 < FlatHistory.leaderCount leader)
    (leaderCandidate :
      (∑ i ∈ visible ∩ Finset.univ.filter (fun c => label G leader (r + 1) c = true), candidate i) =
      FlatHistory.leaderCount leader)
    (candidateTotal : (∑ i ∈ visible, candidate i) = m)
    (connected : StronglyConnected (fun u v => 0 < G (r + 1) u v)) :
    (∑ i ∈ visible, credit (anonymity G leader (r + 1) i) (candidate i)) ≤
      (∑ u ∈ previous, credit (anonymity G leader r u) (oldCandidate u)) ∧
    ((∑ i ∈ visible, credit (anonymity G leader (r + 1) i) (candidate i)) =
      (∑ u ∈ previous, credit (anonymity G leader r u) (oldCandidate u)) →
      visible = Finset.univ ∧ candidate = anonymity G leader (r + 1) ∧ m = Fintype.card V) := by
  constructor
  · calc
      (∑ i ∈ visible, credit (anonymity G leader (r + 1) i) (candidate i)) =
          ∑ u ∈ previous, ∑ i ∈ visible.filter (fun i => parent G leader r i = u),
            credit (anonymity G leader (r + 1) i) (candidate i) :=
        (Finset.sum_fiberwise_of_maps_to parentVisible _).symm
      _ ≤ ∑ u ∈ previous, credit (anonymity G leader r u) (oldCandidate u) :=
        Finset.sum_le_sum fun u hu => credit_under_refinement G leader r visible candidate oldCandidate u
          (children u hu) (backward u hu)
  · intro heq
    have hpartition : ∀ u,
        (∑ i ∈ Finset.univ.filter (fun i => parent G leader r i = u), anonymity G leader (r + 1) i) =
          anonymity G leader r u := fun u =>
      (children_mass_eq_iff G leader r Finset.univ u).mpr (fun i _ => Finset.mem_univ i)
    have hflow : ∀ u,
        (∑ i, if parent G leader r i = u then outdegreeLabel G leader r i * anonymity G leader (r + 1) i else 0) =
          ∑ i, redMultiplicity G leader r u i * anonymity G leader (r + 1) i := by
      intro u
      simpa only [Finset.sum_filter] using (flow_balance G leader r u).symm
    obtain ⟨hfull, hvalues⟩ := Counting.credit_preserved_identifies_population (parent G leader r)
      visible previous (anonymity G leader (r + 1)) candidate (outdegreeLabel G leader r)
      (redMultiplicity G leader r) (anonymity G leader r) oldCandidate
      (Finset.univ.filter (fun c => label G leader (r + 1) c = true)) (FlatHistory.leaderCount leader)
      (anonymity_pos G leader (r + 1)) positive parentVisible children hpartition backward hflow candidateFlow
      (FlatHistory.weight_stronglyConnected G leader r connected) (label_mass_eq G leader (r + 1) true)
      leaderCandidate leaderPositive heq
    refine ⟨hfull, hvalues.symm, ?_⟩
    calc
      m = ∑ i ∈ visible, candidate i := candidateTotal.symm
      _ = ∑ i, anonymity G leader (r + 1) i := by rw [hfull, ← hvalues]
      _ = Fintype.card V := total_anonymity G leader (r + 1)
structure PrefixChecks (m h : ℕ)
    (visible : ∀ r, Finset (Node G leader r))
    (candidate : ∀ r, Node G leader r → ℕ) where
  leader_positive : 0 < FlatHistory.leaderCount leader
  anchor_candidate_positive : ∀ i ∈ visible h, 0 < candidate h i
  anchor_leader_candidate :
    (∑ i ∈ visible h ∩ Finset.univ.filter (fun c => label G leader h c = true), candidate h i) =
      FlatHistory.leaderCount leader
  anchor_total : (∑ i ∈ visible h, candidate h i) = m
  parent_visible : ∀ r, r < h → ∀ i ∈ visible (r + 1), parent G leader r i ∈ visible r
  children_nonempty : ∀ r, r < h → ∀ u ∈ visible r,
    ((visible (r + 1)).filter (fun i => parent G leader r i = u)).Nonempty
  backward : ∀ r, r < h → ∀ u ∈ visible r,
    (∑ i ∈ (visible (r + 1)).filter (fun i => parent G leader r i = u), candidate (r + 1) i) =
      candidate r u
  candidate_flow : ∀ r, r < h → ∀ u ∈ visible r,
    (∑ i ∈ visible (r + 1),
      if parent G leader r i = u then outdegreeLabel G leader r i * candidate (r + 1) i else 0) =
    ∑ i ∈ visible (r + 1), redMultiplicity G leader r u i * candidate (r + 1) i
namespace PrefixChecks
variable {G leader} {m h : ℕ}
  {visible : ∀ r, Finset (Node G leader r)} {candidate : ∀ r, Node G leader r → ℕ}
  (C : PrefixChecks G leader m h visible candidate)
include C in
theorem candidate_total (r : ℕ) (hr : r ≤ h) : (∑ i ∈ visible r, candidate r i) = m := by
  apply Nat.decreasingInduction (motive := fun r _ => (∑ i ∈ visible r, candidate r i) = m)
    ?_ C.anchor_total hr
  intro k hk ih
  calc
    (∑ u ∈ visible k, candidate k u) =
        ∑ u ∈ visible k, ∑ i ∈ (visible (k + 1)).filter (fun i => parent G leader k i = u),
          candidate (k + 1) i := by
      apply Finset.sum_congr rfl
      intro u hu
      exact (C.backward k hk u hu).symm
    _ = ∑ i ∈ visible (k + 1), candidate (k + 1) i :=
      Finset.sum_fiberwise_of_maps_to (C.parent_visible k hk) _
    _ = m := ih
include C in
theorem credit_loss (r : ℕ) (hr : r < h)
    (connected : StronglyConnected (fun u v => 0 < G (r + 1) u v)) :
    (∑ i ∈ visible (r + 1), credit (anonymity G leader (r + 1) i) (candidate (r + 1) i)) ≤
      (∑ u ∈ visible r, credit (anonymity G leader r u) (candidate r u)) ∧
    ((∑ i ∈ visible (r + 1), credit (anonymity G leader (r + 1) i) (candidate (r + 1) i)) =
      (∑ u ∈ visible r, credit (anonymity G leader r u) (candidate r u)) →
      visible (r + 1) = Finset.univ ∧ candidate (r + 1) = anonymity G leader (r + 1) ∧
        m = Fintype.card V) := by
  have hpositive := CoreHistory.candidate_positive_of_anchor G leader h visible candidate
    C.anchor_candidate_positive C.children_nonempty C.backward
  have hleaders := CoreHistory.leader_candidate_of_anchor G leader h (FlatHistory.leaderCount leader)
    visible candidate C.anchor_leader_candidate C.parent_visible C.backward
  exact CreditHistory.credit_loss G leader r m (visible r) (visible (r + 1))
    (candidate r) (candidate (r + 1)) (hpositive (r + 1) (by omega))
    (C.parent_visible r hr) (C.children_nonempty r hr) (C.backward r hr) (C.candidate_flow r hr)
    C.leader_positive (hleaders (r + 1) (by omega)) (C.candidate_total (r + 1) (by omega)) connected
end PrefixChecks
end Counting.CreditHistory
end
section
namespace Counting.CreditHistory.PrefixChecks
open DirectedCounting PaperHistory
variable {V : Type*} [Fintype V]
variable {G : Nat → V → V → Nat} {leader : V → Bool} {m h : Nat}
variable {visible : ∀ r, Finset (Node G leader r)}
variable {candidate : ∀ r, Node G leader r → Nat}
variable (C : PrefixChecks G leader m h visible candidate)
include C in
theorem candidate_leader_total (r : Nat) (hr : r ≤ h) :
    (∑ i ∈ visible r ∩ Finset.univ.filter (fun c => label G leader r c = true),
      candidate r i) = FlatHistory.leaderCount leader :=
  CoreHistory.leader_candidate_of_anchor G leader h (FlatHistory.leaderCount leader)
    visible candidate C.anchor_leader_candidate C.parent_visible C.backward r hr
include C in
theorem initial_credit_bound :
    (∑ i ∈ visible 0, credit (anonymity G leader 0 i) (candidate 0 i)) ≤ m - 1 := by
  have strict := CoreCertificate.initial_credit_lt_candidate_total
    (visible 0) (Finset.univ.filter (fun c => label G leader 0 c = true))
    (anonymity G leader 0) (candidate 0) (FlatHistory.leaderCount leader)
    (fun i _ => anonymity_pos G leader 0 i) (label_mass_eq G leader 0 true)
    (C.candidate_leader_total 0 (Nat.zero_le h)) C.leader_positive
  rw [C.candidate_total 0 (Nat.zero_le h)] at strict
  omega
end Counting.CreditHistory.PrefixChecks
namespace Counting.CoreHistory.PaperChecks
open DirectedCounting PaperHistory
variable {V : Type*} [Fintype V]
variable {G : Nat → V → V → Nat} {leader : V → Bool} {m h : Nat}
variable {visible : ∀ r, Finset (Node G leader r)}
variable {candidate : ∀ r, Node G leader r → Nat}
theorem suffix_credit_bound (C : PaperChecks G leader m h visible candidate) :
    (visible m).card ≤
      (∑ i ∈ visible h, credit (anonymity G leader h i) (candidate h i)) + (visible h).card := by
  exact CoreCertificate.suffix_credit_bound (ancestor G leader h m) (visible h) (visible m)
    (anonymity G leader h) (candidate h) (anonymity G leader m)
    (ancestor_visible_of_parent_visible G leader h m C.anchor_le_final visible C.parent_visible)
    (descendants_nonempty_of_children G leader h m C.anchor_le_final visible C.children_nonempty)
    (fun i _ => anonymity_pos G leader m i)
    (fun u _ => descendants_mass_le G leader h m C.anchor_le_final (visible m) u) C.suffix_audit
end Counting.CoreHistory.PaperChecks
end
section
namespace Counting.CoreCompleteness
open DirectedCounting DirectedCounting.PaperHistory
variable {V : Type*} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
theorem flat_iff_child_card_one (r : ℕ) :
    FlatHistory.Flat G leader r ↔ ∀ u : Node G leader r,
      (Finset.univ.filter (fun i => parent G leader r i = u)).card = 1 := by
  rw [FlatHistory.flat_iff_unique_child]
  constructor
  · intro h u
    exact (Fintype.existsUnique_iff_card_one _).mp (h u)
  · intro h u
    exact (Fintype.existsUnique_iff_card_one _).mpr (h u)
theorem children_nonempty (r : ℕ) (u : Node G leader r) :
    (Finset.univ.filter (fun i => parent G leader r i = u)).Nonempty := by
  obtain ⟨i, hi⟩ := forgetMultigraphHistoryClass_surjective G leader r u
  exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
theorem card_level_le_population (r : ℕ) :
    Fintype.card (Node G leader r) ≤ Fintype.card V := by
  apply Fintype.card_le_of_surjective (classOf G leader r)
  intro c
  exact ⟨c.out, classOf_out G leader r c⟩
theorem card_strict_of_nonflat (r : ℕ) (nonflat : ¬ FlatHistory.Flat G leader r) :
    Fintype.card (Node G leader r) < Fintype.card (Node G leader (r + 1)) := by
  have h := CoreCertificate.card_lt_of_nonflat (parent G leader r) Finset.univ Finset.univ
    (fun i _ => Finset.mem_univ _) (fun u _ => children_nonempty G leader r u) ?_
  · simpa using h
  · intro hflat
    exact nonflat ((flat_iff_child_card_one G leader r).mpr (fun u => hflat u (Finset.mem_univ u)))
theorem exists_flat_step [Nonempty V] :
    ∃ r, r < Fintype.card V ∧ FlatHistory.Flat G leader r := by
  classical
  by_contra h
  push Not at h
  have hzero : 0 < Fintype.card (Node G leader 0) := by
    exact Fintype.card_pos_iff.mpr ⟨classOf G leader 0 (Classical.choice inferInstance)⟩
  have growth : ∀ r, r ≤ Fintype.card V →
      Fintype.card (Node G leader 0) + r ≤ Fintype.card (Node G leader r) := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hp := ih (by omega)
      have hs := card_strict_of_nonflat G leader r (h r (by omega))
      omega
  have lower := growth (Fintype.card V) le_rfl
  have upper := card_level_le_population G leader (Fintype.card V)
  omega
theorem exists_last_flat_anchor [Nonempty V] :
    ∃ h, 1 ≤ h ∧ h ≤ Fintype.card V ∧ FlatHistory.Flat G leader (h - 1) ∧
      ∀ r, h ≤ r → r < Fintype.card V → ¬ FlatHistory.Flat G leader r := by
  classical
  let steps := (Finset.range (Fintype.card V)).filter (FlatHistory.Flat G leader)
  have hsteps : steps.Nonempty := by
    obtain ⟨r, hr, hf⟩ := exists_flat_step G leader
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hf⟩⟩
  let k := steps.max' hsteps
  have hk : k ∈ steps := Finset.max'_mem _ _
  obtain ⟨hkrange, hkflat⟩ := Finset.mem_filter.mp hk
  have hklt := Finset.mem_range.mp hkrange
  refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hkflat
  · intro r hr hrlt hrflat
    have hrsteps : r ∈ steps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, hrflat⟩
    have hrle : r ≤ k := Finset.le_max' steps r hrsteps
    omega
theorem descendant_count_le_anonymity (h m : ℕ) (hle : h ≤ m)
    (last : Finset (Node G leader m)) (u : Node G leader h) :
    (last.filter (fun i => CoreHistory.ancestor G leader h m i = u)).card ≤ anonymity G leader h u := by
  calc
    (last.filter (fun i => CoreHistory.ancestor G leader h m i = u)).card =
        ∑ _ ∈ last.filter (fun i => CoreHistory.ancestor G leader h m i = u), 1 := by simp
    _ ≤ ∑ i ∈ last.filter (fun i => CoreHistory.ancestor G leader h m i = u),
        anonymity G leader m i := Finset.sum_le_sum fun i _ => anonymity_pos G leader m i
    _ ≤ anonymity G leader h u := CoreHistory.descendants_mass_le G leader h m hle last u
theorem exists_true_candidate_checks
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (visible : ∀ r, Finset (Node G leader r))
    (exhaustive : ∀ r, r ≤ Fintype.card V → visible r = Finset.univ) :
    ∃ h, FlatHistory.Flat G leader (h - 1) ∧
      Nonempty (CoreHistory.Checks G leader (Fintype.card V) h visible (anonymity G leader)) := by
  classical
  have hvpos : 0 < Fintype.card V := lt_of_lt_of_le positiveLeaders (Finset.card_le_univ _)
  letI : Nonempty V := Fintype.card_pos_iff.mp hvpos
  obtain ⟨h, hhpos, hhle, hflat, hlast⟩ := exists_last_flat_anchor G leader
  refine ⟨h, hflat, ⟨?_⟩⟩
  exact {
    anchor_positive := hhpos
    anchor_le_final := hhle
    leaders_positive := positiveLeaders
    candidate_positive := fun r hr i _ => anonymity_pos G leader r i
    leader_candidate := by
      intro r hr
      rw [exhaustive r (by omega), Finset.univ_inter]
      exact label_mass_eq G leader r true
    parent_visible := by
      intro r hr i _
      rw [exhaustive r (by omega)]
      exact Finset.mem_univ _
    children_nonempty := by
      intro r hr u _
      rw [exhaustive (r + 1) (by omega)]
      exact children_nonempty G leader r u
    backward := by
      intro r hr u _
      rw [exhaustive (r + 1) (by omega)]
      exact (children_mass_eq_iff G leader r Finset.univ u).mpr (fun i _ => Finset.mem_univ i)
    candidate_flow := by
      intro r hr u _
      rw [exhaustive (r + 1) (by omega)]
      simpa only [Finset.sum_filter] using (flow_balance G leader r u).symm
    anchor_total := by
      rw [exhaustive h hhle]
      exact total_anonymity G leader h
    suffix_nonflat := by
      intro r hr hrlt hflatcounts
      apply hlast r hr hrlt
      apply (flat_iff_child_card_one G leader r).mpr
      intro u
      have hu : u ∈ visible r := by rw [exhaustive r (by omega)]; exact Finset.mem_univ u
      have hc := hflatcounts u hu
      rwa [exhaustive (r + 1) (by omega)] at hc
    suffix_audit := fun u _ => descendant_count_le_anonymity G leader h (Fintype.card V) hhle _ u
  }
theorem exists_true_candidate_with_unique_anchor
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (visible : ∀ r, Finset (Node G leader r))
    (exhaustive : ∀ r, r ≤ Fintype.card V → visible r = Finset.univ) :
    ∃ r, r < Fintype.card V ∧
      Nonempty (CoreHistory.Checks G leader (Fintype.card V) (r + 1) visible (anonymity G leader)) ∧
      ∃! z : Node G leader (r + 1) → ℚ,
        FlatLevel.Flow (fun i j => (FlatHistory.weight G leader r i j : ℚ))
          (fun i => (outdegreeLabel G leader r i : ℚ)) z ∧
        (∑ i ∈ FlatHistory.leaders G leader r, z i) = (FlatHistory.leaderCount leader : ℚ) := by
  have hvpos : 0 < Fintype.card V := lt_of_lt_of_le positiveLeaders (Finset.card_le_univ _)
  letI : Nonempty V := Fintype.card_pos_iff.mp hvpos
  obtain ⟨h, hflat, ⟨C⟩⟩ := exists_true_candidate_checks G leader positiveLeaders visible exhaustive
  cases h with
  | zero => have := C.anchor_positive; omega
  | succ r =>
    have hr : r < Fintype.card V := by have := C.anchor_le_final; omega
    have hflat' : FlatHistory.Flat G leader r := by simpa only [Nat.add_sub_cancel] using hflat
    exact ⟨r, hr, ⟨C⟩, FlatHistory.flat_level_unique_solution G leader r hflat'
      (connected (r + 1) (by omega)) positiveLeaders⟩
theorem certificate_exists_iff_population
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (visible : ∀ r, Finset (Node G leader r))
    (exhaustive : ∀ r, r ≤ Fintype.card V → visible r = Finset.univ) (m : ℕ) :
    (∃ (h : ℕ) (candidate : ∀ r, Node G leader r → ℕ),
      Nonempty (CoreHistory.Checks G leader m h visible candidate)) ↔ m = Fintype.card V := by
  constructor
  · rintro ⟨h, candidate, ⟨C⟩⟩
    exact C.accepted_candidate_eq_population connected
  · intro hm
    subst m
    obtain ⟨h, _, hchecks⟩ := exists_true_candidate_checks G leader positiveLeaders visible exhaustive
    exact ⟨h, anonymity G leader, hchecks⟩
end Counting.CoreCompleteness
end
section
namespace Counting.ShortAudit
open DirectedCounting PaperHistory
variable {V : Type*} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
structure Checks (m h : ℕ) (visible : ∀ r, Finset (Node G leader r))
    (candidate : ∀ r, Node G leader r → ℕ)
    extends CreditHistory.PrefixChecks G leader m h visible candidate where
  anchor_positive : 1 ≤ h
  anchor_le_final : h ≤ m - 1
  all_parent_visible : ∀ r, r < m - 1 → ∀ i ∈ visible (r + 1),
    parent G leader r i ∈ visible r
  all_children_nonempty : ∀ r, r < m - 1 → ∀ u ∈ visible r,
    ((visible (r + 1)).filter (fun i => parent G leader r i = u)).Nonempty
  suffix_nonflat : ∀ r, h ≤ r → r < m - 1 →
    ¬ ∀ u ∈ visible r, ((visible (r + 1)).filter (fun i => parent G leader r i = u)).card = 1
  suffix_audit : ∀ u ∈ visible h,
    ((visible (m - 1)).filter (fun i => CoreHistory.ancestor G leader h (m - 1) i = u)).card ≤
      candidate h u
namespace Checks
variable {G leader} {m h : ℕ} {visible : ∀ r, Finset (Node G leader r)}
  {candidate : ∀ r, Node G leader r → ℕ} (C : Checks G leader m h visible candidate)
noncomputable def potential (_C : Checks G leader m h visible candidate) (r : ℕ) : ℕ :=
  ∑ i ∈ visible r, credit (anonymity G leader r i) (candidate r i)
noncomputable def descendants (_C : Checks G leader m h visible candidate)
    (u : Node G leader h) : Finset (Node G leader (m - 1)) :=
  (visible (m - 1)).filter (fun i => CoreHistory.ancestor G leader h (m - 1) i = u)
include C
theorem suffix_growth : (visible h).card + (m - 1 - h) ≤ (visible (m - 1)).card := by
  have growth : ∀ k, h + k ≤ m - 1 → (visible h).card + k ≤ (visible (h + k)).card := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hprior := ih (by omega)
      have hnext := CoreCertificate.card_lt_of_nonflat (parent G leader (h + k))
        (visible (h + k)) (visible (h + k + 1))
        (C.all_parent_visible (h + k) (by omega)) (C.all_children_nonempty (h + k) (by omega))
        (C.suffix_nonflat (h + k) (by omega) (by omega))
      have heq : h + (k + 1) = h + k + 1 := by omega
      rw [heq]
      omega
  have heq : h + (m - 1 - h) = m - 1 := Nat.add_sub_of_le C.anchor_le_final
  have result := growth (m - 1 - h) (by omega)
  rwa [heq] at result
theorem suffix_credit_bound : (visible (m - 1)).card ≤
    C.potential h + (visible h).card := by
  exact CoreCertificate.suffix_credit_bound (CoreHistory.ancestor G leader h (m - 1))
    (visible h) (visible (m - 1)) (anonymity G leader h) (candidate h)
    (anonymity G leader (m - 1))
    (CoreHistory.ancestor_visible_of_parent_visible G leader h (m - 1) C.anchor_le_final visible C.all_parent_visible)
    (CoreHistory.descendants_nonempty_of_children G leader h (m - 1) C.anchor_le_final visible C.all_children_nonempty)
    (fun i _ => anonymity_pos G leader (m - 1) i)
    (fun u _ => CoreHistory.descendants_mass_le G leader h (m - 1) C.anchor_le_final (visible (m - 1)) u)
    C.suffix_audit
theorem false_potential_bound (wrong : m ≠ Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    C.potential h + h ≤ m - 1 := by
  have strict : ∀ r, r < h → C.potential (r + 1) < C.potential r := by
    intro r hr
    obtain ⟨hle, heq⟩ := C.toPrefixChecks.credit_loss r hr (connected (r + 1) (by omega))
    exact lt_of_le_of_ne hle (fun eq => wrong (heq eq).2.2)
  have drop : ∀ r, r ≤ h → C.potential r + r ≤ C.potential 0 := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hp := ih (by omega)
      have hs := strict r (by omega)
      omega
  exact (drop h le_rfl).trans C.toPrefixChecks.initial_credit_bound
theorem false_credit_tight (wrong : m ≠ Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    C.potential h = m - 1 - h ∧
      (visible (m - 1)).card = C.potential h + (visible h).card := by
  have hupper := C.false_potential_bound wrong connected
  have hlower := C.suffix_credit_bound
  have hgrowth := C.suffix_growth
  have hanchor := C.anchor_le_final
  omega
theorem descendant_count_le_actual (u : Node G leader h) :
    (C.descendants u).card ≤ anonymity G leader h u :=
  CoreCompleteness.descendant_count_le_anonymity G leader h (m - 1) C.anchor_le_final _ u
theorem false_anchor_actual_eq_descendants (wrong : m ≠ Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    ∀ u ∈ visible h, anonymity G leader h u = (C.descendants u).card := by
  have maps := CoreHistory.ancestor_visible_of_parent_visible G leader h (m - 1)
    C.anchor_le_final visible C.all_parent_visible
  have hsum : (visible (m - 1)).card = ∑ u ∈ visible h, (C.descendants u).card :=
    Finset.card_eq_sum_card_fiberwise maps
  have bounds : ∀ u ∈ visible h,
      (C.descendants u).card ≤ credit (anonymity G leader h u) (candidate h u) + 1 := by
    intro u hu
    have ha := C.descendant_count_le_actual u
    have hb := C.suffix_audit u hu
    unfold credit
    change (C.descendants u).card ≤ candidate h u at hb
    omega
  have equalSum : (∑ u ∈ visible h, (C.descendants u).card) =
      ∑ u ∈ visible h, (credit (anonymity G leader h u) (candidate h u) + 1) := by
    rw [← hsum, (C.false_credit_tight wrong connected).2]
    simp only [potential, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one]
  have each := total_credit_eq_forces_local_eq (visible h)
    (fun u => credit (anonymity G leader h u) (candidate h u) + 1)
    (fun u => (C.descendants u).card) bounds equalSum
  intro u hu
  have heq := each u hu
  have ha := C.descendant_count_le_actual u
  have hb := C.suffix_audit u hu
  have hpos := anonymity_pos G leader h u
  change (C.descendants u).card ≤ candidate h u at hb
  unfold credit at heq
  omega
theorem false_final_singleton (wrong : m ≠ Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    ∀ i ∈ visible (m - 1), anonymity G leader (m - 1) i = 1 := by
  intro i hi
  let u := CoreHistory.ancestor G leader h (m - 1) i
  have hu := CoreHistory.ancestor_visible_of_parent_visible G leader h (m - 1)
    C.anchor_le_final visible C.all_parent_visible i hi
  have actual := C.false_anchor_actual_eq_descendants wrong connected u hu
  have hmass := CoreHistory.descendants_mass_le G leader h (m - 1) C.anchor_le_final (visible (m - 1)) u
  change (∑ j ∈ C.descendants u, anonymity G leader (m - 1) j) ≤ anonymity G leader h u at hmass
  rw [actual] at hmass
  have hsum : (∑ j ∈ C.descendants u, 1) =
      ∑ j ∈ C.descendants u, anonymity G leader (m - 1) j := by
    apply Nat.le_antisymm
    · exact Finset.sum_le_sum (fun j _ => anonymity_pos G leader (m - 1) j)
    · simpa using hmass
  exact (total_credit_eq_forces_local_eq (C.descendants u) (anonymity G leader (m - 1))
    (fun _ => 1) (fun j _ => anonymity_pos G leader (m - 1) j) hsum i
    (Finset.mem_filter.mpr ⟨hi, rfl⟩)).symm
end Checks
end Counting.ShortAudit
end
section
namespace Counting
open DirectedCounting PaperHistory
noncomputable def causalSupport {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (r d : Nat) (observer : V) : Finset V := by
  classical
  exact Finset.univ.filter
    (fun source => TemporalReach (fun t u v => 0 < G t u v) r source d observer)
noncomputable def visibleNodes {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat)
    (observer : V) : Finset (Node G leader r) := by
  classical
  exact (causalSupport G r d observer).image (classOf G leader r)
theorem visible_iff_fiber_meets_support {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat)
    (observer : V) (node : Node G leader r) :
    node ∈ visibleNodes G leader r d observer ↔
      ∃ v ∈ fiber G leader r node, v ∈ causalSupport G r d observer := by
  classical
  simp only [visibleNodes, Finset.mem_image, mem_fiber]
  aesop
theorem visible_iff_sees {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat)
    (observer source : V) :
    classOf G leader r source ∈ visibleNodes G leader r d observer ↔
      Sees (history G leader r source) d (history G leader (r + d) observer) := by
  classical
  rw [sees_iff_causal_support]
  simp only [visibleNodes, Finset.mem_image, causalSupport, Finset.mem_filter,
    Finset.mem_univ, true_and, classOf_eq_iff]
  constructor
  · rintro ⟨v, hv, hs⟩
    exact ⟨v, ((history_eq_iff_sameMultigraphHistory G leader r v source).mpr hs).symm, hv⟩
  · rintro ⟨v, hs, hv⟩
    exact ⟨v, hv, (history_eq_iff_sameMultigraphHistory G leader r v source).mp hs.symm⟩
theorem vista_level_exhaustive {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool)
    (hsc : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (r d : Nat) (hd : Fintype.card V - 1 ≤ d) (observer : V) :
    visibleNodes G leader r d observer = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro node
  have hs := exhaustive_after_delay G leader hsc r d hd node.out observer
  have hm := (visible_iff_sees G leader r d observer node.out).mpr hs
  simpa using hm
theorem vista_mass_le {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat) (observer : V) :
    (∑ node ∈ visibleNodes G leader r d observer, anonymity G leader r node) ≤
      Fintype.card V :=
  visible_mass_le G leader r _
end Counting
end
section
namespace Counting.HistoryPrefix
open DirectedCounting PaperHistory
theorem temporalReach_stays {V : Type} (edge : Nat → V → V → Prop)
    (r h : Nat) (source : V) : TemporalReach edge r source h source := by
  induction h with
  | zero => exact .zero
  | succ h ih => exact .stay ih
theorem temporalReach_prepend_stays {V : Type} (edge : Nat → V → V → Prop)
    (r h d : Nat) (source target : V)
    (path : TemporalReach edge (r + h) source d target) :
    TemporalReach edge r source (h + d) target := by
  induction path with
  | zero => simpa using temporalReach_stays edge r h source
  | stay _ ih => simpa [Nat.add_assoc] using TemporalReach.stay ih
  | send _ hedge ih =>
      exact TemporalReach.send ih (by simpa [Nat.add_assoc] using hedge)
theorem visible_ancestor {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r h d : Nat)
    (observer : V) (node : Node G leader (r + h))
    (visible : node ∈ visibleNodes G leader (r + h) d observer) :
    CoreHistory.ancestor G leader r (r + h) node ∈
      visibleNodes G leader r (h + d) observer := by
  classical
  obtain ⟨source, hsource, hclass⟩ := Finset.mem_image.mp visible
  apply Finset.mem_image.mpr
  refine ⟨source, ?_, ?_⟩
  · have hp : TemporalReach (fun t u v ↦ 0 < G t u v) (r + h) source d observer := by
      simpa only [causalSupport, Finset.mem_filter, Finset.mem_univ, true_and] using hsource
    have hextended := temporalReach_prepend_stays _ r h d source observer hp
    simpa only [causalSupport, Finset.mem_filter, Finset.mem_univ, true_and] using hextended
  · rw [← hclass, CoreHistory.ancestor_classOf G leader r (r + h) (by omega)]
theorem visible_parent {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat)
    (observer : V) (node : Node G leader (r + 1))
    (visible : node ∈ visibleNodes G leader (r + 1) d observer) :
    parent G leader r node ∈ visibleNodes G leader r (d + 1) observer := by
  have h := visible_ancestor G leader r 1 d observer node visible
  have heq : CoreHistory.ancestor G leader r (r + 1) node = parent G leader r node := by
    obtain ⟨source, rfl⟩ := Quotient.mk_surjective node
    exact CoreHistory.ancestor_classOf G leader r (r + 1) (by omega) source
  simpa only [heq, Nat.add_comm 1 d] using h
theorem exhaustive_prefix {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r h d : Nat)
    (observer : V)
    (exhaustive : visibleNodes G leader (r + h) d observer = Finset.univ) :
    visibleNodes G leader r (h + d) observer = Finset.univ := by
  classical
  apply Finset.eq_univ_of_forall
  intro node
  have hlater : classOf G leader (r + h) node.out ∈
      visibleNodes G leader (r + h) d observer := by
    rw [exhaustive]
    exact Finset.mem_univ _
  have hearlier := visible_ancestor G leader r h d observer _ hlater
  rw [CoreHistory.ancestor_classOf G leader r (r + h) (by omega), classOf_out] at hearlier
  exact hearlier
theorem visible_parent_at_round {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (round r : Nat)
    (observer : V) (before : r < round) (node : Node G leader (r + 1))
    (visible : node ∈ visibleNodes G leader (r + 1) (round - (r + 1)) observer) :
    parent G leader r node ∈ visibleNodes G leader r (round - r) observer := by
  have h := visible_parent G leader r (round - (r + 1)) observer node visible
  have heq : round - (r + 1) + 1 = round - r := by omega
  simpa only [heq] using h
theorem exhaustive_prefix_at_round {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (round s r : Nat)
    (observer : V) (earlier : s ≤ r) (within : r ≤ round)
    (exhaustive : visibleNodes G leader r (round - r) observer = Finset.univ) :
    visibleNodes G leader s (round - s) observer = Finset.univ := by
  obtain ⟨distance, rfl⟩ := Nat.exists_eq_add_of_le earlier
  have h := exhaustive_prefix G leader s distance (round - (s + distance)) observer exhaustive
  have heq : distance + (round - (s + distance)) = round - s := by omega
  simpa only [heq] using h
theorem visible_child_after_delay {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v ↦ 0 < G t u v))
    (r d : Nat) (observer : V) (parentNode : Node G leader r)
    (delay : Fintype.card V - 1 ≤ d) :
    ∃ child ∈ visibleNodes G leader (r + 1) d observer,
      parent G leader r child = parentNode := by
  obtain ⟨child, hparent⟩ := forgetMultigraphHistoryClass_surjective G leader r parentNode
  refine ⟨child, ?_, hparent⟩
  rw [vista_level_exhaustive G leader connected (r + 1) d delay observer]
  exact Finset.mem_univ child
end Counting.HistoryPrefix
end
section
namespace Counting.CoreTiming
open DirectedCounting PaperHistory
variable {V : Type} [Fintype V]
variable (G : Nat → V → V → Nat) (leader : V → Bool)
noncomputable def levelsAt (round : Nat) (observer : V) :
    ∀ r, Finset (Node G leader r) :=
  fun r => visibleNodes G leader r (round - r) observer
theorem core_prefix_exhaustive
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (observer : V) (r : Nat) (hr : r ≤ Fintype.card V) :
    levelsAt G leader (2 * Fintype.card V - 1) observer r = Finset.univ := by
  apply vista_level_exhaustive G leader connected
  omega
theorem true_candidate_at_core_round
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (observer : V) :
    ∃ r, r < Fintype.card V ∧
      Nonempty (CoreHistory.Checks G leader (Fintype.card V) (r + 1)
        (levelsAt G leader (2 * Fintype.card V - 1) observer) (anonymity G leader)) ∧
      ∃! z : Node G leader (r + 1) → ℚ,
        FlatLevel.Flow (fun i j => (FlatHistory.weight G leader r i j : ℚ))
          (fun i => (outdegreeLabel G leader r i : ℚ)) z ∧
        (∑ i ∈ FlatHistory.leaders G leader r, z i) = (FlatHistory.leaderCount leader : ℚ) :=
  CoreCompleteness.exists_true_candidate_with_unique_anchor G leader positiveLeaders connected
    _ (fun r hr => core_prefix_exhaustive G leader connected observer r hr)
theorem false_candidate_has_no_certificate
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (observer : V) (round m h : Nat) (wrong : m ≠ Fintype.card V)
    (candidate : ∀ r, Node G leader r → Nat) :
    IsEmpty (CoreHistory.Checks G leader m h (levelsAt G leader round observer) candidate) :=
  ⟨fun checks => wrong (checks.accepted_candidate_eq_population connected)⟩
end Counting.CoreTiming
end
section
namespace Counting
open DirectedCounting PaperHistory
theorem temporalReach_first_iff {V : Type} (G : Nat → V → V → Prop)
    (r : Nat) (source target : V) (d : Nat) :
    TemporalReach G r source (d + 1) target ↔
      TemporalReach G (r + 1) source d target ∨
        ∃ next, G (r + 1) source next ∧
          TemporalReach G (r + 1) next d target := by
  induction d generalizing target with
  | zero =>
      constructor
      · intro h
        cases h with
        | stay h => cases h; exact Or.inl TemporalReach.zero
        | send h e => cases h; exact Or.inr ⟨_, e, TemporalReach.zero⟩
      · rintro (h | ⟨next, e, h⟩)
        · cases h; exact TemporalReach.stay TemporalReach.zero
        · cases h; exact TemporalReach.send TemporalReach.zero e
  | succ d ih =>
      rw [temporalReach_succ_iff]
      simp only [ih, temporalReach_succ_iff]
      have heq : r + (d + 1) + 1 = r + 1 + d + 1 := by omega
      rw [heq]
      aesop
@[simp] theorem causalSupport_zero {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (r : Nat) (x : V) :
    causalSupport G r 0 x = {x} := by
  classical
  ext y
  simp only [causalSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · intro h; cases h; rfl
  · rintro rfl; exact TemporalReach.zero
theorem mem_causalSupport_succ {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (r d : Nat) (x y : V) :
    y ∈ causalSupport G r (d + 1) x ↔
      y ∈ causalSupport G (r + 1) d x ∨
        ∃ z ∈ causalSupport G (r + 1) d x, 0 < G (r + 1) y z := by
  classical
  simp only [causalSupport, Finset.mem_filter, Finset.mem_univ, true_and,
    temporalReach_first_iff]
  aesop
theorem causalSupport_backward_subset {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (r d : Nat) (x : V) :
    causalSupport G (r + 1) d x ⊆ causalSupport G r (d + 1) x := by
  intro y hy
  exact (mem_causalSupport_succ G r d x y).mpr (Or.inl hy)
theorem observer_mem_causalSupport {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (r d : Nat) (x : V) :
    x ∈ causalSupport G r d x := by
  classical
  induction d generalizing r with
  | zero => simp
  | succ d ih => exact causalSupport_backward_subset G r d x (ih (r + 1))
theorem causalSupport_strict_expansion {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (r d : Nat) (x : V)
    (hsc : StronglyConnected (fun u v => 0 < G (r + 1) u v))
    (hproper : causalSupport G (r + 1) d x ≠ Finset.univ) :
    (causalSupport G (r + 1) d x).card < (causalSupport G r (d + 1) x).card := by
  classical
  have hmissing : ∃ y, y ∉ causalSupport G (r + 1) d x := by
    by_contra h
    push Not at h
    exact hproper (Finset.eq_univ_of_forall h)
  obtain ⟨u, v, hu, hv, huv⟩ := exists_edge_leaving hsc
    (Q := {y | y ∉ causalSupport G (r + 1) d x}) hmissing
    ⟨x, by simpa using observer_mem_causalSupport G (r + 1) d x⟩
  have hv' : v ∈ causalSupport G (r + 1) d x := by simpa using hv
  have hu' : u ∈ causalSupport G r (d + 1) x :=
    (mem_causalSupport_succ G r d x u).mpr (Or.inr ⟨v, hv', huv⟩)
  apply Finset.card_lt_card
  refine Finset.ssubset_iff_subset_ne.mpr ⟨causalSupport_backward_subset G r d x, ?_⟩
  intro heq
  exact hu (heq.symm ▸ hu')
theorem causalSupport_card_lower_bound {V : Type} [Fintype V]
    (G : Nat → V → V → Nat)
    (hsc : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (r d : Nat) (x : V) :
    min (Fintype.card V) (d + 1) ≤ (causalSupport G r d x).card := by
  classical
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
      have hi := ih (r + 1)
      by_cases hfull : causalSupport G (r + 1) d x = Finset.univ
      · have hn := Finset.card_le_card (causalSupport_backward_subset G r d x)
        rw [hfull, Finset.card_univ] at hn
        exact (min_le_left _ _).trans hn
      · have hg := causalSupport_strict_expansion G r d x
          (hsc (r + 1) (by omega)) hfull
        omega
theorem tail_exposure {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool)
    (hsc : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (r d : Nat) (x : V) :
    min (Fintype.card V) (d + 1) ≤
      ∑ node ∈ visibleNodes G leader r d x, anonymity G leader r node := by
  classical
  rw [sum_anonymity_eq_card_filter]
  apply (causalSupport_card_lower_bound G hsc r d x).trans
  apply Finset.card_le_card
  intro y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
end Counting
end
section
namespace Counting.SupportBound
open DirectedCounting PaperHistory
open scoped BigOperators
theorem predecessor_card_le_inDegree {V : Type} [Fintype V]
    (edge : V → V → Nat) (target : V) :
    (Finset.univ.filter (fun source ↦ 0 < edge source target)).card ≤
      ∑ source, edge source target := by
  classical
  rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  apply Finset.sum_le_sum
  intro source _
  split_ifs <;> omega
theorem backward_card_le {V : Type} [Fintype V] [DecidableEq V]
    (edge : V → V → Nat) (selected : Finset V) (D : Nat)
    (degreeBound : ∀ target ∈ selected, (∑ source, edge source target) ≤ D) :
    (selected.biUnion (fun target ↦
      insert target (Finset.univ.filter (fun source ↦ 0 < edge source target)))).card ≤
        (1 + D) * selected.card := by
  have bound := Finset.card_biUnion_le_card_mul selected
    (fun target ↦ insert target (Finset.univ.filter (fun source ↦ 0 < edge source target)))
    (1 + D) (by
      intro target ht
      exact (Finset.card_insert_le _ _).trans (by
        have hpred := predecessor_card_le_inDegree edge target
        have hdegree := degreeBound target ht
        omega))
  simpa [Nat.mul_comm] using bound
theorem causalSupport_step_card_le {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (r d : Nat) (observer : V) (D : Nat)
    (degreeBound : ∀ target ∈ causalSupport G (r + 1) d observer,
      (∑ source, G (r + 1) source target) ≤ D) :
    (causalSupport G r (d + 1) observer).card ≤
      (1 + D) * (causalSupport G (r + 1) d observer).card := by
  classical
  have heq : causalSupport G r (d + 1) observer =
      (causalSupport G (r + 1) d observer).biUnion (fun target ↦
        insert target (Finset.univ.filter (fun source ↦ 0 < G (r + 1) source target))) := by
    ext source
    simp only [mem_causalSupport_succ, Finset.mem_biUnion, Finset.mem_insert,
      Finset.mem_filter, Finset.mem_univ, true_and]
    aesop
  rw [heq]
  exact backward_card_le _ _ D degreeBound
theorem causalSupport_card_le_pow {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (r d : Nat) (observer : V) (D : Nat)
    (degreeBound : ∀ k e, r < k → k + e = r + d →
      ∀ target ∈ causalSupport G k e observer,
        (∑ source, G k source target) ≤ D) :
    (causalSupport G r d observer).card ≤ (1 + D) ^ d := by
  induction d generalizing r with
  | zero => simp
  | succ d ih =>
      have hstep := causalSupport_step_card_le G r d observer D
        (degreeBound (r + 1) d (by omega) (by omega))
      have hnext := ih (r + 1) (by
        intro k e hk heq
        exact degreeBound k e (by omega) (by omega))
      exact hstep.trans (by
        simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul_left (1 + D) hnext)
theorem incoming_source_visible {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat)
    (observer source target : V)
    (selected : target ∈ causalSupport G (r + 1) d observer)
    (arc : 0 < G (r + 1) source target) :
    classOf G leader r source ∈ visibleNodes G leader r (d + 1) observer := by
  classical
  apply Finset.mem_image.mpr
  exact ⟨source, (mem_causalSupport_succ G r d observer source).mpr
    (Or.inr ⟨target, selected, arc⟩), rfl⟩
theorem inDegree_eq_visible_red_sum {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat)
    (observer target : V) (selected : target ∈ causalSupport G (r + 1) d observer) :
    (∑ source, G (r + 1) source target) =
      ∑ node ∈ visibleNodes G leader r (d + 1) observer,
        redMultiplicity G leader r node (classOf G leader (r + 1) target) := by
  classical
  symm
  calc
    _ = ∑ node ∈ visibleNodes G leader r (d + 1) observer,
        ∑ source ∈ fiber G leader r node, G (r + 1) source target := by
      apply Finset.sum_congr rfl
      intro node _
      exact (incoming_eq_redMultiplicity G leader r node
        (classOf G leader (r + 1) target) (by simp)).symm
    _ = ∑ source ∈ Finset.univ.filter
        (fun source ↦ classOf G leader r source ∈ visibleNodes G leader r (d + 1) observer),
        G (r + 1) source target := by
      exact Finset.sum_fiberwise_eq_sum_filter Finset.univ _ (classOf G leader r) _
    _ = _ := by
      apply Finset.sum_subset (Finset.filter_subset _ _)
      intro source _ hnot
      by_contra hnonzero
      have hvisible := incoming_source_visible G leader r d observer source target
        selected (Nat.pos_of_ne_zero hnonzero)
      exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvisible⟩)
theorem inDegree_le_visible_bounds {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (r d : Nat)
    (observer target : V) (nu M : Nat)
    (selected : target ∈ causalSupport G (r + 1) d observer)
    (nodes : (visibleNodes G leader r (d + 1) observer).card ≤ nu)
    (labels : ∀ old ∈ visibleNodes G leader r (d + 1) observer,
      ∀ new ∈ visibleNodes G leader (r + 1) d observer,
        redMultiplicity G leader r old new ≤ M) :
    (∑ source, G (r + 1) source target) ≤ nu * M := by
  classical
  rw [inDegree_eq_visible_red_sum G leader r d observer target selected]
  have hnew : classOf G leader (r + 1) target ∈
      visibleNodes G leader (r + 1) d observer := Finset.mem_image.mpr ⟨target, selected, rfl⟩
  calc
    _ ≤ ∑ _node ∈ visibleNodes G leader r (d + 1) observer, M :=
      Finset.sum_le_sum (fun old hold ↦ labels old hold _ hnew)
    _ = (visibleNodes G leader r (d + 1) observer).card * M := by simp
    _ ≤ nu * M := Nat.mul_le_mul_right M nodes
theorem initial_support_card_le_pow {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t : Nat)
    (observer : V) (nu M : Nat)
    (nodes : ∀ r, r < t → (visibleNodes G leader r (t - r) observer).card ≤ nu)
    (labels : ∀ r, r < t → ∀ old ∈ visibleNodes G leader r (t - r) observer,
      ∀ new ∈ visibleNodes G leader (r + 1) (t - (r + 1)) observer,
        redMultiplicity G leader r old new ≤ M) :
    (causalSupport G 0 t observer).card ≤ (1 + nu * M) ^ t := by
  apply causalSupport_card_le_pow G 0 t observer (nu * M)
  intro k e hk heq target selected
  obtain ⟨r, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hr : r < t := by omega
  have he : t - (r + 1) = e := by omega
  have heprev : t - r = e + 1 := by omega
  exact inDegree_le_visible_bounds G leader r e observer target nu M selected
    (by simpa only [heprev] using nodes r hr)
    (by simpa only [he, heprev] using labels r hr)
theorem support_card_le_pow {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t r : Nat)
    (observer : V) (nu M : Nat) (within : r ≤ t)
    (nodes : ∀ k, k < t → (visibleNodes G leader k (t - k) observer).card ≤ nu)
    (labels : ∀ k, k < t → ∀ old ∈ visibleNodes G leader k (t - k) observer,
      ∀ new ∈ visibleNodes G leader (k + 1) (t - (k + 1)) observer,
        redMultiplicity G leader k old new ≤ M) :
    (causalSupport G r (t - r) observer).card ≤ (1 + nu * M) ^ (t - r) := by
  apply causalSupport_card_le_pow G r (t - r) observer (nu * M)
  intro k e hk heq target selected
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hj : j < t := by omega
  have he : t - (j + 1) = e := by omega
  have heprev : t - j = e + 1 := by omega
  exact inDegree_le_visible_bounds G leader j e observer target nu M selected
    (by simpa only [heprev] using nodes j hj)
    (by simpa only [he, heprev] using labels j hj)
theorem all_supports_card_le_initial_bound {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t r : Nat)
    (observer : V) (nu M : Nat) (within : r ≤ t)
    (nodes : ∀ k, k < t → (visibleNodes G leader k (t - k) observer).card ≤ nu)
    (labels : ∀ k, k < t → ∀ old ∈ visibleNodes G leader k (t - k) observer,
      ∀ new ∈ visibleNodes G leader (k + 1) (t - (k + 1)) observer,
        redMultiplicity G leader k old new ≤ M) :
    (causalSupport G r (t - r) observer).card ≤ (1 + nu * M) ^ t := by
  exact (support_card_le_pow G leader t r observer nu M within nodes labels).trans
    (Nat.pow_le_pow_right (by omega) (Nat.sub_le t r))
noncomputable def vistaNodeCount {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t : Nat) (observer : V) : Nat :=
  ∑ r ∈ Finset.range (t + 1), (visibleNodes G leader r (t - r) observer).card
theorem visible_card_le_vistaNodeCount {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t r : Nat)
    (observer : V) (within : r ≤ t) :
    (visibleNodes G leader r (t - r) observer).card ≤ vistaNodeCount G leader t observer := by
  unfold vistaNodeCount
  exact Finset.single_le_sum (s := Finset.range (t + 1)) (a := r)
    (f := fun k ↦ (visibleNodes G leader k (t - k) observer).card)
    (fun _ _ ↦ Nat.zero_le _)
    (Finset.mem_range.mpr (by omega))
theorem initial_support_bound_of_vista_labels {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t : Nat)
    (observer : V) (M : Nat)
    (labels : ∀ r, r < t → ∀ old ∈ visibleNodes G leader r (t - r) observer,
      ∀ new ∈ visibleNodes G leader (r + 1) (t - (r + 1)) observer,
        redMultiplicity G leader r old new ≤ M) :
    (causalSupport G 0 t observer).card ≤
      (1 + vistaNodeCount G leader t observer * M) ^ t := by
  exact initial_support_card_le_pow G leader t observer _ M
    (fun r hr ↦ visible_card_le_vistaNodeCount G leader t r observer (by omega)) labels
end Counting.SupportBound
end
section
namespace Counting.ForwardFibers
open DirectedCounting DirectedCounting.PaperHistory
variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
noncomputable def insideNodes (S : Finset V) (r : ℕ) : Finset (Node G leader r) := by
  classical
  exact Finset.univ.filter (fun c => fiber G leader r c ⊆ S)
noncomputable def insideAgents (S : Finset V) (r : ℕ) : Finset V :=
  (insideNodes G leader S r).biUnion (fiber G leader r)
noncomputable def nonleaderInside (S : Finset V) (r : ℕ) : Finset (Node G leader r) := by
  classical
  exact Finset.univ.filter (fun c => label G leader r c = false ∧ fiber G leader r c ⊆ S)
theorem mem_insideNodes (S : Finset V) (r : ℕ) (c : Node G leader r) :
    c ∈ insideNodes G leader S r ↔ fiber G leader r c ⊆ S := by
  simp [insideNodes]
theorem mem_nonleaderInside (S : Finset V) (r : ℕ) (c : Node G leader r) :
    c ∈ nonleaderInside G leader S r ↔ label G leader r c = false ∧ fiber G leader r c ⊆ S := by
  simp [nonleaderInside]
theorem mem_insideAgents_iff (S : Finset V) (r : ℕ) (v : V) :
    v ∈ insideAgents G leader S r ↔ fiber G leader r (classOf G leader r v) ⊆ S := by
  constructor
  · intro hv
    obtain ⟨c, hc, hvc⟩ := Finset.mem_biUnion.mp hv
    have heq := (mem_fiber G leader r c v).mp hvc
    simpa only [heq] using (mem_insideNodes G leader S r c).mp hc
  · intro hsubset
    exact Finset.mem_biUnion.mpr ⟨classOf G leader r v,
      (mem_insideNodes G leader S r _).mpr hsubset, by simp⟩
theorem insideAgents_subset (S : Finset V) (r : ℕ) : insideAgents G leader S r ⊆ S := by
  intro v hv
  exact (mem_insideAgents_iff G leader S r v).mp hv (by simp)
omit [DecidableEq V] in
theorem leader_fiber_inside (S : Finset V)
    (allLeaders : ∀ v, leader v = true → v ∈ S) (r : ℕ) (v : V) (hv : leader v = true) :
    fiber G leader r (classOf G leader r v) ⊆ S := by
  intro w hw
  have hvfiber : v ∈ fiber G leader r (classOf G leader r v) := by simp
  have heq : leader w = leader v :=
    input_eq_of_mem_fiber G leader r (classOf G leader r v) hw hvfiber
  exact allLeaders w (heq.trans hv)
theorem nonleaderInside_zero (S : Finset V) (proper : S ≠ Finset.univ)
    (allLeaders : ∀ v, leader v = true → v ∈ S) : nonleaderInside G leader S 0 = ∅ := by
  classical
  have hmissing : ∃ v, v ∉ S := by
    by_contra h
    push Not at h
    exact proper (Finset.eq_univ_of_forall h)
  obtain ⟨v, hv⟩ := hmissing
  have hvfalse : leader v = false := Bool.eq_false_of_not_eq_true (fun hl => hv (allLeaders v hl))
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro c hc
  obtain ⟨hcfalse, hcinside⟩ := (mem_nonleaderInside G leader S 0 c).mp hc
  have hclass : classOf G leader 0 v = c := by
    calc
      classOf G leader 0 v = classOf G leader 0 c.out := by
        apply (classOf_eq_iff G leader 0 v c.out).mpr
        change leader v = leader c.out
        exact hvfalse.trans hcfalse.symm
      _ = c := classOf_out G leader 0 c
  exact hv (hcinside ((mem_fiber G leader 0 c v).mpr hclass))
theorem nonleaderInside_card_bound (S : Finset V)
    (allLeaders : ∀ v, leader v = true → v ∈ S) (r : ℕ) :
    (nonleaderInside G leader S r).card ≤ S.card - FlatHistory.leaderCount leader := by
  classical
  have hleaderSet : S.filter (fun v => leader v = true) = Finset.univ.filter (fun v => leader v = true) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun h => h.2, fun h => ⟨allLeaders v h, h⟩⟩
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun v => leader v = true)
  simp only [Bool.not_eq_true] at hsplit
  rw [hleaderSet] at hsplit
  change FlatHistory.leaderCount leader + (S.filter (fun v => leader v = false)).card = S.card at hsplit
  have hcount : (nonleaderInside G leader S r).card ≤
      (S.filter (fun v => leader v = false)).card := by
    calc
      (nonleaderInside G leader S r).card = ∑ _ ∈ nonleaderInside G leader S r, 1 := by simp
      _ ≤ ∑ c ∈ nonleaderInside G leader S r, anonymity G leader r c :=
        Finset.sum_le_sum (fun c _ => anonymity_pos G leader r c)
      _ = (Finset.univ.filter (fun v => classOf G leader r v ∈ nonleaderInside G leader S r)).card :=
        sum_anonymity_eq_card_filter G leader r _
      _ ≤ (S.filter (fun v => leader v = false)).card := by
        apply Finset.card_le_card
        intro v hv
        obtain ⟨hlabel, hinside⟩ := (mem_nonleaderInside G leader S r _).mp (Finset.mem_filter.mp hv).2
        exact Finset.mem_filter.mpr ⟨hinside (by simp), by simpa only [label_classOf] using hlabel⟩
  omega
def NoEscape (S : Finset V) (r : ℕ) : Prop :=
  ∀ c : Node G leader r, fiber G leader r c ⊆ S →
    ∀ a ∈ fiber G leader r c, ∀ b, b ∉ S → G (r + 1) a b = 0
theorem exists_new_nonleader_fiber (S : Finset V) (proper : S ≠ Finset.univ)
    (allLeaders : ∀ v, leader v = true → v ∈ S)
    (positiveLeaders : 0 < FlatHistory.leaderCount leader) (r : ℕ)
    (connected : StronglyConnected (fun u v => 0 < G (r + 1) u v)) (noEscape : NoEscape G leader S r) :
    ∃ c ∈ nonleaderInside G leader S (r + 1), parent G leader r c ∉ nonleaderInside G leader S r := by
  classical
  let T := insideAgents G leader S r
  have hTnonempty : T.Nonempty := by
    obtain ⟨v, hv⟩ := Finset.card_pos.mp positiveLeaders
    have hl := (Finset.mem_filter.mp hv).2
    exact ⟨v, (mem_insideAgents_iff G leader S r v).mpr (leader_fiber_inside G leader S allLeaders r v hl)⟩
  have hTproper : ∃ v, v ∉ T := by
    by_contra h
    push Not at h
    apply proper
    apply Finset.eq_univ_of_forall
    intro v
    exact insideAgents_subset G leader S r (h v)
  obtain ⟨a, b, ha, hb, hab⟩ := exists_edge_leaving connected
    (Q := (T : Set V)) hTnonempty hTproper
  let A := fiber G leader r (classOf G leader r a)
  have hAinside : A ⊆ S := (mem_insideAgents_iff G leader S r a).mp ha
  have haA : a ∈ A := by simp [A]
  have hreceived : 0 < weightedIncomingCount (G (r + 1)) A b := by
    exact lt_of_lt_of_le hab
      (Finset.single_le_sum (f := fun v => G (r + 1) v b) (fun _ _ => Nat.zero_le _) haA)
  have hnewInside : fiber G leader (r + 1) (classOf G leader (r + 1) b) ⊆ S := by
    intro x hx
    by_contra hxS
    have hzero : weightedIncomingCount (G (r + 1)) A x = 0 := by
      unfold weightedIncomingCount
      apply Finset.sum_eq_zero
      intro v hv
      exact noEscape (classOf G leader r a) hAinside v hv x hxS
    have heq : weightedIncomingCount (G (r + 1)) A x = weightedIncomingCount (G (r + 1)) A b := by
      change weightedIncomingCount (G (r + 1)) (fiber G leader r (classOf G leader r a)) x =
        weightedIncomingCount (G (r + 1)) (fiber G leader r (classOf G leader r a)) b
      rw [incoming_eq_redMultiplicity G leader r _ _ hx,
        incoming_eq_redMultiplicity G leader r _ _ (show b ∈ fiber G leader (r + 1) (classOf G leader (r + 1) b) by simp)]
    omega
  have hbfalse : leader b = false := by
    apply Bool.eq_false_of_not_eq_true
    intro hleader
    exact hb ((mem_insideAgents_iff G leader S r b).mpr (leader_fiber_inside G leader S allLeaders r b hleader))
  refine ⟨classOf G leader (r + 1) b, ?_, ?_⟩
  · apply (mem_nonleaderInside G leader S (r + 1) _).mpr
    exact ⟨by simpa only [label_classOf] using hbfalse, hnewInside⟩
  · intro hparent
    rw [parent_classOf] at hparent
    have hsubset := ((mem_nonleaderInside G leader S r _).mp hparent).2
    exact hb ((mem_insideAgents_iff G leader S r b).mpr hsubset)
theorem nonleaderInside_subset_parent_image (S : Finset V) (r : ℕ) :
    nonleaderInside G leader S r ⊆
      (nonleaderInside G leader S (r + 1)).image (parent G leader r) := by
  intro u hu
  obtain ⟨hlabel, hinside⟩ := (mem_nonleaderInside G leader S r u).mp hu
  obtain ⟨c, hc⟩ := forgetMultigraphHistoryClass_surjective G leader r u
  change parent G leader r c = u at hc
  refine Finset.mem_image.mpr ⟨c, ?_, hc⟩
  apply (mem_nonleaderInside G leader S (r + 1) c).mpr
  constructor
  · rw [← label_parent, hc]
    exact hlabel
  · have hsubset := fiber_subset_parent G leader r c
    rw [hc] at hsubset
    exact hsubset.trans hinside
theorem nonleaderInside_strict_growth (S : Finset V) (proper : S ≠ Finset.univ)
    (allLeaders : ∀ v, leader v = true → v ∈ S)
    (positiveLeaders : 0 < FlatHistory.leaderCount leader) (r : ℕ)
    (connected : StronglyConnected (fun u v => 0 < G (r + 1) u v)) (noEscape : NoEscape G leader S r) :
    (nonleaderInside G leader S r).card < (nonleaderInside G leader S (r + 1)).card := by
  obtain ⟨c, hc, hparent⟩ := exists_new_nonleader_fiber G leader S proper allLeaders positiveLeaders r connected noEscape
  have hstrict : nonleaderInside G leader S r ⊂
      (nonleaderInside G leader S (r + 1)).image (parent G leader r) := by
    apply Finset.ssubset_iff_subset_ne.mpr
    refine ⟨nonleaderInside_subset_parent_image G leader S r, ?_⟩
    intro heq
    apply hparent
    rw [heq]
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  exact lt_of_lt_of_le (Finset.card_lt_card hstrict) (Finset.card_image_le)
theorem fibers_inside_proper_subset (S : Finset V) (h ell : ℕ)
    (proper : S ≠ Finset.univ) (allLeaders : ∀ v, leader v = true → v ∈ S)
    (leaderCount : FlatHistory.leaderCount leader = ell) (positiveLeaders : 0 < ell)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (noEscape : ∀ r, r < h → NoEscape G leader S r) : h ≤ S.card - ell := by
  have hpositive : 0 < FlatHistory.leaderCount leader := by omega
  have growth : ∀ r, r ≤ h →
      (nonleaderInside G leader S 0).card + r ≤ (nonleaderInside G leader S r).card := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hprior := ih (by omega)
      have hnext := nonleaderInside_strict_growth G leader S proper allLeaders hpositive r
        (connected (r + 1) (by omega)) (noEscape r (by omega))
      omega
  have lower := growth h le_rfl
  rw [nonleaderInside_zero G leader S proper allLeaders, Finset.card_empty, zero_add] at lower
  have upper := nonleaderInside_card_bound G leader S allLeaders h
  rw [leaderCount] at upper
  exact lower.trans upper
end Counting.ForwardFibers
end
section
namespace Counting.ShortAudit
open DirectedCounting PaperHistory
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
noncomputable def agents (r : ℕ) (nodes : Finset (Node G leader r)) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => classOf G leader r v ∈ nodes)
@[simp] theorem mem_agents (r : ℕ) (nodes : Finset (Node G leader r)) (v : V) :
    v ∈ agents G leader r nodes ↔ classOf G leader r v ∈ nodes := by
  classical
  simp [agents]
theorem agents_card (r : ℕ) (nodes : Finset (Node G leader r)) :
    (agents G leader r nodes).card = ∑ i ∈ nodes, anonymity G leader r i :=
  (sum_anonymity_eq_card_filter G leader r nodes).symm
theorem agents_refine (r s : ℕ) (hrs : r ≤ s) (visible : ∀ r, Finset (Node G leader r))
    (parents : ∀ k, k < s → ∀ i ∈ visible (k + 1), parent G leader k i ∈ visible k) :
    agents G leader s (visible s) ⊆ agents G leader r (visible r) := by
  intro v hv
  have ha := CoreHistory.ancestor_visible_of_parent_visible G leader r s hrs visible parents
    (classOf G leader s v) ((mem_agents G leader s _ v).mp hv)
  rw [CoreHistory.ancestor_classOf G leader r s hrs] at ha
  exact (mem_agents G leader r _ v).mpr ha
theorem red_predecessor_visible (r d : ℕ) (observer : V)
    (p : Node G leader r) (c : Node G leader (r + 1))
    (hc : c ∈ visibleNodes G leader (r + 1) d observer)
    (red : 0 < redMultiplicity G leader r p c) :
    p ∈ visibleNodes G leader r (d + 1) observer := by
  classical
  obtain ⟨v, hvfiber, hvselected⟩ := (visible_iff_fiber_meets_support G leader (r + 1) d observer c).mp hc
  have hsum : 0 < ∑ a ∈ fiber G leader r p, G (r + 1) a v := by
    change 0 < weightedIncomingCount (G (r + 1)) (fiber G leader r p) v
    rwa [incoming_eq_redMultiplicity G leader r p c hvfiber]
  obtain ⟨a, ha, harc⟩ := Finset.sum_pos_iff.mp hsum
  have hvisible := SupportBound.incoming_source_visible G leader r d observer a v hvselected harc
  simpa only [(mem_fiber G leader r p a).mp ha] using hvisible
theorem red_predecessor_visible_at_round (round r : ℕ) (before : r < round) (observer : V)
    (p : Node G leader r) (c : Node G leader (r + 1))
    (hc : c ∈ CoreTiming.levelsAt G leader round observer (r + 1))
    (red : 0 < redMultiplicity G leader r p c) :
    p ∈ CoreTiming.levelsAt G leader round observer r := by
  have hv := red_predecessor_visible G leader r (round - (r + 1)) observer p c hc red
  have heq : round - (r + 1) + 1 = round - r := by omega
  simpa only [CoreTiming.levelsAt, heq] using hv
theorem agents_strict_refinement (round r : ℕ) (before : r < round) (observer : V)
    (connected : StronglyConnected (fun u v => 0 < G (r + 1) u v))
    (proper : agents G leader r (CoreTiming.levelsAt G leader round observer r) ≠ Finset.univ) :
    agents G leader (r + 1) (CoreTiming.levelsAt G leader round observer (r + 1)) ≠
      agents G leader r (CoreTiming.levelsAt G leader round observer r) := by
  classical
  let S := agents G leader r (CoreTiming.levelsAt G leader round observer r)
  have hmissing : ∃ a, a ∉ S := by
    by_contra hn
    push Not at hn
    exact proper (Finset.eq_univ_of_forall hn)
  have hobserver : observer ∈ S := by
    apply (mem_agents G leader r _ observer).mpr
    exact Finset.mem_image.mpr ⟨observer, observer_mem_causalSupport G r (round - r) observer, rfl⟩
  obtain ⟨a, b, ha, hb, hab⟩ := exists_edge_leaving connected
    (Q := {v | v ∉ S}) hmissing ⟨observer, by simpa using hobserver⟩
  have hbS : b ∈ S := by simpa using hb
  intro heq
  have hbnext : classOf G leader (r + 1) b ∈ CoreTiming.levelsAt G leader round observer (r + 1) := by
    apply (mem_agents G leader (r + 1) _ b).mp
    rw [heq]
    exact hbS
  have hred : 0 < redMultiplicity G leader r (classOf G leader r a) (classOf G leader (r + 1) b) := by
    rw [← incoming_eq_redMultiplicity G leader r _ _ (show b ∈ fiber G leader (r + 1) (classOf G leader (r + 1) b) by simp)]
    exact lt_of_lt_of_le hab (Finset.single_le_sum (f := fun v => G (r + 1) v b)
      (fun _ _ => Nat.zero_le _) (show a ∈ fiber G leader r (classOf G leader r a) by simp))
  exact ha ((mem_agents G leader r _ a).mpr
    (red_predecessor_visible_at_round G leader round r before observer _ _ hbnext hred))
namespace Checks
variable {G leader} {m h : ℕ} {candidate : ∀ r, Node G leader r → ℕ}
  {observer : V}
  (C : Checks G leader m h (CoreTiming.levelsAt G leader (2 * m - 2) observer) candidate)
include C
theorem false_anchor_rigidity (small : m < Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    (∀ u ∈ CoreTiming.levelsAt G leader (2 * m - 2) observer h,
      anonymity G leader h u = candidate h u) ∧
    (agents G leader h (CoreTiming.levelsAt G leader (2 * m - 2) observer h)).card = m ∧
    agents G leader (m - 1) (CoreTiming.levelsAt G leader (2 * m - 2) observer (m - 1)) =
      agents G leader h (CoreTiming.levelsAt G leader (2 * m - 2) observer h) := by
  classical
  let visible := CoreTiming.levelsAt G leader (2 * m - 2) observer
  have wrong : m ≠ Fintype.card V := Nat.ne_of_lt small
  have singleton := C.false_final_singleton wrong connected
  have anchorEq := C.false_anchor_actual_eq_descendants wrong connected
  have maps := CoreHistory.ancestor_visible_of_parent_visible G leader h (m - 1)
    C.anchor_le_final visible C.all_parent_visible
  have hcount : (visible (m - 1)).card = ∑ u ∈ visible h, (C.descendants u).card :=
    Finset.card_eq_sum_card_fiberwise maps
  have anchorMass : (∑ u ∈ visible h, anonymity G leader h u) = (visible (m - 1)).card := by
    rw [hcount]
    exact Finset.sum_congr rfl anchorEq
  have finalMass : (∑ i ∈ visible (m - 1), anonymity G leader (m - 1) i) = (visible (m - 1)).card := by
    calc
      _ = ∑ _ ∈ visible (m - 1), 1 := Finset.sum_congr rfl singleton
      _ = _ := by simp
  have smallEach : ∀ u ∈ visible h, anonymity G leader h u ≤ candidate h u := by
    intro u hu
    rw [anchorEq u hu]
    exact C.suffix_audit u hu
  have finalBound : (visible (m - 1)).card ≤ m := by
    rw [← anchorMass, ← C.anchor_total]
    exact Finset.sum_le_sum smallEach
  have hexposure := tail_exposure G leader connected (m - 1) ((2 * m - 2) - (m - 1)) observer
  have hpos := C.anchor_positive
  have hfinal := C.anchor_le_final
  have htime : (2 * m - 2) - (m - 1) + 1 = m := by omega
  rw [htime, Nat.min_eq_right (Nat.le_of_lt small)] at hexposure
  change m ≤ ∑ i ∈ visible (m - 1), anonymity G leader (m - 1) i at hexposure
  rw [finalMass] at hexposure
  have countEq : (visible (m - 1)).card = m := Nat.le_antisymm finalBound hexposure
  have massEq : (∑ u ∈ visible h, anonymity G leader h u) = m := anchorMass.trans countEq
  refine ⟨total_credit_eq_forces_local_eq (visible h) (candidate h) (anonymity G leader h)
    smallEach (massEq.trans C.anchor_total.symm), ?_, ?_⟩
  · exact (agents_card G leader h _).trans massEq
  · apply Finset.eq_of_subset_of_card_le (agents_refine G leader h (m - 1) C.anchor_le_final visible C.all_parent_visible)
    rw [agents_card, agents_card, anchorMass, finalMass]
theorem false_anchor_is_final (small : m < Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) : h = m - 1 := by
  classical
  obtain ⟨_, hcard, heq⟩ := C.false_anchor_rigidity small connected
  have hle := C.anchor_le_final
  by_contra hne
  have hlt : h < m - 1 := lt_of_le_of_ne hle hne
  let visible := CoreTiming.levelsAt G leader (2 * m - 2) observer
  have subset1 := agents_refine G leader h (h + 1) (by omega) visible
    (fun r hr => C.all_parent_visible r (by omega))
  have subset2 := agents_refine G leader (h + 1) (m - 1) (by omega) visible C.all_parent_visible
  have same : agents G leader (h + 1) (visible (h + 1)) = agents G leader h (visible h) := by
    apply Finset.Subset.antisymm subset1
    rw [← heq]
    exact subset2
  have proper : agents G leader h (visible h) ≠ Finset.univ := by
    intro hall
    have := congrArg Finset.card hall
    rw [hcard, Finset.card_univ] at this
    omega
  exact agents_strict_refinement G leader (2 * m - 2) h (by omega) observer
    (connected (h + 1) (by omega)) proper same
end Checks
end Counting.ShortAudit
end
section
namespace Counting.ShortAudit
open DirectedCounting PaperHistory
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
noncomputable def restrictedMass (S : Finset V) (r : ℕ) (c : Node G leader r) : ℕ :=
  (S.filter (fun v => classOf G leader r v = c)).card
theorem restrictedMass_eq_anonymity (S : Finset V) (r : ℕ) (c : Node G leader r)
    (inside : fiber G leader r c ⊆ S) :
    restrictedMass G leader S r c = anonymity G leader r c := by
  unfold restrictedMass anonymity
  congr 1
  ext v
  simp only [Finset.mem_filter, mem_fiber]
  exact ⟨fun hv => hv.2, fun hv => ⟨inside ((mem_fiber G leader r c v).mpr hv), hv⟩⟩
theorem restrictedMass_partition (S : Finset V) (r : ℕ)
    (nodes : Finset (Node G leader (r + 1)))
    (represented : ∀ v ∈ S, classOf G leader (r + 1) v ∈ nodes) (u : Node G leader r) :
    (∑ c ∈ nodes.filter (fun c => parent G leader r c = u), restrictedMass G leader S (r + 1) c) =
      restrictedMass G leader S r u := by
  classical
  rw [show (∑ c ∈ nodes.filter (fun c => parent G leader r c = u), restrictedMass G leader S (r + 1) c) =
      (S.filter (fun v => classOf G leader (r + 1) v ∈ nodes.filter (fun c => parent G leader r c = u))).card from
    Finset.sum_card_fiberwise_eq_card_filter S _ (classOf G leader (r + 1))]
  congr 1
  ext v
  simp only [Finset.mem_filter, parent_classOf]
  exact ⟨fun hv => ⟨hv.1, hv.2.2⟩, fun hv => ⟨hv.1, represented v hv.1, hv.2⟩⟩
theorem restricted_incoming_sum (S : Finset V) (r : ℕ)
    (nodes : Finset (Node G leader (r + 1)))
    (represented : ∀ v ∈ S, classOf G leader (r + 1) v ∈ nodes) (u : Node G leader r) :
    (∑ c ∈ nodes, redMultiplicity G leader r u c * restrictedMass G leader S (r + 1) c) =
      weightedEdgeCount (G (r + 1)) (fiber G leader r u) S := by
  calc
    _ = ∑ c ∈ nodes, ∑ v ∈ S.filter (fun v => classOf G leader (r + 1) v = c),
        weightedIncomingCount (G (r + 1)) (fiber G leader r u) v := by
      apply Finset.sum_congr rfl
      intro c _
      symm
      calc
        _ = ∑ _v ∈ S.filter (fun v => classOf G leader (r + 1) v = c), redMultiplicity G leader r u c := by
          apply Finset.sum_congr rfl
          intro v hv
          exact incoming_eq_redMultiplicity G leader r u c ((mem_fiber G leader (r + 1) c v).mpr (Finset.mem_filter.mp hv).2)
        _ = _ := by simp [restrictedMass, Nat.mul_comm]
    _ = _ := Finset.sum_fiberwise_of_maps_to represented _
theorem no_arc_of_edge_count_eq (edge : V → V → ℕ) (A S : Finset V)
    (equal : weightedEdgeCount edge A Finset.univ = weightedEdgeCount edge A S) :
    ∀ a ∈ A, ∀ b, b ∉ S → edge a b = 0 := by
  classical
  have sums : (∑ b : V, if b ∈ S then weightedIncomingCount edge A b else 0) =
      ∑ b : V, weightedIncomingCount edge A b := by
    rw [← Finset.sum_filter]
    simpa only [weightedEdgeCount, Finset.filter_mem_eq_inter, Finset.univ_inter] using equal.symm
  have each := total_credit_eq_forces_local_eq Finset.univ (weightedIncomingCount edge A)
    (fun b => if b ∈ S then weightedIncomingCount edge A b else 0)
    (fun b _ => by split <;> omega) sums
  intro a ha b hb
  have hzero := each b (Finset.mem_univ b)
  simp only [if_neg hb] at hzero
  have hle := Finset.single_le_sum (f := fun a => edge a b) (fun _ _ => Nat.zero_le _) ha
  change edge a b ≤ weightedIncomingCount edge A b at hle
  omega
theorem noEscape_of_restricted_flow (S : Finset V) (r : ℕ)
    (old : Finset (Node G leader r)) (next : Finset (Node G leader (r + 1)))
    (candidate : Node G leader (r + 1) → ℕ)
    (oldRepresented : ∀ v ∈ S, classOf G leader r v ∈ old)
    (newRepresented : ∀ v ∈ S, classOf G leader (r + 1) v ∈ next)
    (values : ∀ c ∈ next, candidate c = restrictedMass G leader S (r + 1) c)
    (flow : ∀ u ∈ old,
      (∑ c ∈ next, if parent G leader r c = u then outdegreeLabel G leader r c * candidate c else 0) =
      ∑ c ∈ next, redMultiplicity G leader r u c * candidate c) :
    ForwardFibers.NoEscape G leader S r := by
  classical
  intro u hu
  have huvis : u ∈ old := by
    have := oldRepresented u.out (hu (by simp))
    simpa using this
  have allChildren : ∀ c, parent G leader r c = u → c ∈ next := by
    intro c hc
    have hsubset : fiber G leader (r + 1) c ⊆ S := by
      have hp := fiber_subset_parent G leader r c
      rw [hc] at hp
      exact hp.trans hu
    simpa using newRepresented c.out (hsubset (by simp))
  have childset : next.filter (fun c => parent G leader r c = u) =
      Finset.univ.filter (fun c => parent G leader r c = u) := by
    ext c
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hc => hc.2, fun hc => ⟨allChildren c hc, hc⟩⟩
  have outgoing : (∑ c ∈ next, if parent G leader r c = u then outdegreeLabel G leader r c * candidate c else 0) =
      weightedEdgeCount (G (r + 1)) (fiber G leader r u) Finset.univ := by
    rw [← Finset.sum_filter]
    calc
      _ = ∑ c ∈ next.filter (fun c => parent G leader r c = u),
          outdegreeLabel G leader r c * anonymity G leader (r + 1) c := by
        apply Finset.sum_congr rfl
        intro c hc
        obtain ⟨hcn, hcp⟩ := Finset.mem_filter.mp hc
        rw [values c hcn, restrictedMass_eq_anonymity G leader S (r + 1) c]
        have hp := fiber_subset_parent G leader r c
        rw [hcp] at hp
        exact hp.trans hu
      _ = ∑ c : Node G leader (r + 1), redMultiplicity G leader r u c * anonymity G leader (r + 1) c := by
        rw [childset]
        exact (flow_balance G leader r u).symm
      _ = _ := by
        calc
          _ = ∑ c : Node G leader (r + 1),
              weightedEdgeCount (G (r + 1)) (fiber G leader r u) (fiber G leader (r + 1) c) :=
            Finset.sum_congr rfl (fun c _ => (flow_incoming G leader r u c).symm)
          _ = _ := by
            rw [← weightedEdgeCount_biUnion _ _ _ _ (fibers_pairwiseDisjoint G leader (r + 1) _), all_fibers_union]
  have incoming : (∑ c ∈ next, redMultiplicity G leader r u c * candidate c) =
      weightedEdgeCount (G (r + 1)) (fiber G leader r u) S := by
    calc
      _ = ∑ c ∈ next, redMultiplicity G leader r u c * restrictedMass G leader S (r + 1) c :=
        Finset.sum_congr rfl (fun c hc => congrArg (fun n => redMultiplicity G leader r u c * n) (values c hc))
      _ = _ := restricted_incoming_sum G leader S r next newRepresented u
  exact no_arc_of_edge_count_eq (G (r + 1)) (fiber G leader r u) S
    (outgoing.symm.trans ((flow u huvis).trans incoming))
namespace Checks
variable {G leader} {m h : ℕ} {candidate : ∀ r, Node G leader r → ℕ} {observer : V}
  (C : Checks G leader m h (CoreTiming.levelsAt G leader (2 * m - 2) observer) candidate)
include C
theorem false_candidate_intersections (small : m < Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    ∀ r, r ≤ h → ∀ c ∈ CoreTiming.levelsAt G leader (2 * m - 2) observer r,
      candidate r c = restrictedMass G leader
        (agents G leader h (CoreTiming.levelsAt G leader (2 * m - 2) observer h)) r c := by
  classical
  let visible := CoreTiming.levelsAt G leader (2 * m - 2) observer
  let S := agents G leader h (visible h)
  have anchor := (C.false_anchor_rigidity small connected).1
  have represented : ∀ r, r ≤ h → ∀ v ∈ S, classOf G leader r v ∈ visible r := by
    intro r hr v hv
    have hsub := agents_refine G leader r h hr visible C.parent_visible
    exact (mem_agents G leader r _ v).mp (hsub hv)
  have base : ∀ c ∈ visible h, candidate h c = restrictedMass G leader S h c := by
    intro c hc
    rw [← anchor c hc]
    symm
    apply restrictedMass_eq_anonymity
    intro v hv
    apply (mem_agents G leader h _ v).mpr
    simpa only [(mem_fiber G leader h c v).mp hv] using hc
  intro r hr
  apply Nat.decreasingInduction (motive := fun r _ => ∀ c ∈ visible r,
    candidate r c = restrictedMass G leader S r c) ?_ base hr
  intro k hk ih c hc
  rw [← C.backward k hk c hc]
  calc
    _ = ∑ d ∈ (visible (k + 1)).filter (fun d => parent G leader k d = c),
        restrictedMass G leader S (k + 1) d :=
      Finset.sum_congr rfl (fun d hd => ih d (Finset.mem_filter.mp hd).1)
    _ = _ := restrictedMass_partition G leader S k (visible (k + 1)) (represented (k + 1) (by omega)) c
theorem false_represented_contains_leaders (small : m < Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    ∀ v, leader v = true → v ∈ agents G leader h (CoreTiming.levelsAt G leader (2 * m - 2) observer h) := by
  classical
  let visible := CoreTiming.levelsAt G leader (2 * m - 2) observer
  let S := agents G leader h (visible h)
  have vals := (C.false_anchor_rigidity small connected).1
  have leaderMass : (∑ c ∈ visible h ∩ Finset.univ.filter (fun c => label G leader h c = true),
      anonymity G leader h c) = FlatHistory.leaderCount leader := by
    rw [← C.anchor_leader_candidate]
    exact Finset.sum_congr rfl (fun c hc => vals c (Finset.mem_inter.mp hc).1)
  rw [sum_anonymity_eq_card_filter] at leaderMass
  have leaderSet : Finset.univ.filter (fun v => classOf G leader h v ∈
      visible h ∩ Finset.univ.filter (fun c => label G leader h c = true)) = S.filter (fun v => leader v = true) := by
    ext v
    simp [S, agents, label_classOf]
  rw [leaderSet] at leaderMass
  have equality : S.filter (fun v => leader v = true) = Finset.univ.filter (fun v => leader v = true) := by
    apply Finset.eq_of_subset_of_card_le
    · intro v hv
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hv).2⟩
    · exact leaderMass.ge
  intro v hv
  have hm : v ∈ S.filter (fun v => leader v = true) := by rw [equality]; simp [hv]
  exact (Finset.mem_filter.mp hm).1
theorem false_noEscape (small : m < Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) :
    ∀ r, r < m - 1 → ForwardFibers.NoEscape G leader
      (agents G leader h (CoreTiming.levelsAt G leader (2 * m - 2) observer h)) r := by
  classical
  let visible := CoreTiming.levelsAt G leader (2 * m - 2) observer
  have final := C.false_anchor_is_final small connected
  have represented : ∀ r, r ≤ h → ∀ v ∈ agents G leader h (visible h), classOf G leader r v ∈ visible r := by
    intro r hr v hv
    exact (mem_agents G leader r _ v).mp ((agents_refine G leader r h hr visible C.parent_visible) hv)
  intro r hr
  exact noEscape_of_restricted_flow G leader _ r (visible r) (visible (r + 1)) (candidate (r + 1))
    (represented r (by omega)) (represented (r + 1) (by omega))
    (C.false_candidate_intersections small connected (r + 1) (by omega)) (C.candidate_flow r (by omega))
theorem false_candidate_impossible (small : m < Fintype.card V)
    (leaders : 2 ≤ FlatHistory.leaderCount leader)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v)) : False := by
  classical
  let S := agents G leader h (CoreTiming.levelsAt G leader (2 * m - 2) observer h)
  have card := (C.false_anchor_rigidity small connected).2.1
  have proper : S ≠ Finset.univ := by
    intro eq
    have := congrArg Finset.card eq
    rw [Finset.card_univ] at this
    change S.card = m at card
    omega
  have bound := ForwardFibers.fibers_inside_proper_subset G leader S (m - 1) (FlatHistory.leaderCount leader)
    proper (C.false_represented_contains_leaders small connected) rfl (by omega) connected
    (C.false_noEscape small connected)
  change S.card = m at card
  have hpos := C.anchor_positive
  have hle := C.anchor_le_final
  omega
end Checks
end Counting.ShortAudit
end
section
namespace Counting.ShortAudit
open DirectedCounting PaperHistory
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
theorem initial_card_at_least_two
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (nonleaders : FlatHistory.leaderCount leader < Fintype.card V) :
    2 ≤ Fintype.card (Node G leader 0) := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp positiveLeaders
  have haleader : leader a = true := (Finset.mem_filter.mp ha).2
  have missing : ∃ b, leader b = false := by
    by_contra hn
    push Not at hn
    have hall : Finset.univ.filter (fun v => leader v = true) = (Finset.univ : Finset V) := by
      ext v
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact Bool.eq_true_of_not_eq_false (hn v)
    have heq := congrArg Finset.card hall
    change FlatHistory.leaderCount leader = Fintype.card V at heq
    omega
  obtain ⟨b, hbleader⟩ := missing
  have hne : classOf G leader 0 a ≠ classOf G leader 0 b := by
    intro heq
    have labels := congrArg (label G leader 0) heq
    simp only [label_classOf, haleader, hbleader, Bool.true_eq_false] at labels
  exact Fintype.one_lt_card_iff.mpr ⟨_, _, hne⟩
theorem exists_short_flat_step
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (nonleaders : FlatHistory.leaderCount leader < Fintype.card V) :
    ∃ r, r < Fintype.card V - 1 ∧ FlatHistory.Flat G leader r := by
  classical
  by_contra hn
  push Not at hn
  have initial := initial_card_at_least_two G leader positiveLeaders nonleaders
  have growth : ∀ r, r ≤ Fintype.card V - 1 →
      Fintype.card (Node G leader 0) + r ≤ Fintype.card (Node G leader r) := by
    intro r
    induction r with
    | zero => intro _; omega
    | succ r ih =>
      intro hr
      have hp := ih (by omega)
      have hs := CoreCompleteness.card_strict_of_nonflat G leader r (hn r (by omega))
      omega
  have lower := growth (Fintype.card V - 1) le_rfl
  have upper := CoreCompleteness.card_level_le_population G leader (Fintype.card V - 1)
  have positive : 0 < Fintype.card V := lt_trans positiveLeaders nonleaders
  omega
theorem exists_last_short_flat_anchor
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (nonleaders : FlatHistory.leaderCount leader < Fintype.card V) :
    ∃ h, 1 ≤ h ∧ h ≤ Fintype.card V - 1 ∧ FlatHistory.Flat G leader (h - 1) ∧
      ∀ r, h ≤ r → r < Fintype.card V - 1 → ¬ FlatHistory.Flat G leader r := by
  classical
  let steps := (Finset.range (Fintype.card V - 1)).filter (FlatHistory.Flat G leader)
  have hsteps : steps.Nonempty := by
    obtain ⟨r, hr, hf⟩ := exists_short_flat_step G leader positiveLeaders nonleaders
    exact ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr, hf⟩⟩
  let k := steps.max' hsteps
  have hk : k ∈ steps := Finset.max'_mem _ _
  obtain ⟨hkrange, hkflat⟩ := Finset.mem_filter.mp hk
  have hklt := Finset.mem_range.mp hkrange
  refine ⟨k + 1, by omega, by omega, ?_, ?_⟩
  · simpa only [Nat.add_sub_cancel] using hkflat
  · intro r hr hrlt hrflat
    have hrsteps : r ∈ steps := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrlt, hrflat⟩
    have hrle : r ≤ k := Finset.le_max' steps r hrsteps
    omega
theorem exists_true_short_checks
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (nonleaders : FlatHistory.leaderCount leader < Fintype.card V)
    (visible : ∀ r, Finset (Node G leader r))
    (exhaustive : ∀ r, r ≤ Fintype.card V - 1 → visible r = Finset.univ) :
    ∃ h, FlatHistory.Flat G leader (h - 1) ∧
      Nonempty (Checks G leader (Fintype.card V) h visible (anonymity G leader)) := by
  classical
  obtain ⟨h, hhpos, hhle, hflat, hlast⟩ := exists_last_short_flat_anchor G leader positiveLeaders nonleaders
  refine ⟨h, hflat, ⟨?_⟩⟩
  exact {
    leader_positive := positiveLeaders
    anchor_positive := hhpos
    anchor_le_final := hhle
    anchor_candidate_positive := fun i _ => anonymity_pos G leader h i
    anchor_leader_candidate := by
      rw [exhaustive h hhle, Finset.univ_inter]
      exact label_mass_eq G leader h true
    anchor_total := by
      rw [exhaustive h hhle]
      exact total_anonymity G leader h
    parent_visible := by
      intro r hr i _
      rw [exhaustive r (by omega)]
      exact Finset.mem_univ _
    all_parent_visible := by
      intro r hr i _
      rw [exhaustive r (by omega)]
      exact Finset.mem_univ _
    children_nonempty := by
      intro r hr u _
      rw [exhaustive (r + 1) (by omega)]
      exact CoreCompleteness.children_nonempty G leader r u
    all_children_nonempty := by
      intro r hr u _
      rw [exhaustive (r + 1) (by omega)]
      exact CoreCompleteness.children_nonempty G leader r u
    backward := by
      intro r hr u _
      rw [exhaustive (r + 1) (by omega)]
      exact (children_mass_eq_iff G leader r Finset.univ u).mpr (fun i _ => Finset.mem_univ i)
    candidate_flow := by
      intro r hr u _
      rw [exhaustive (r + 1) (by omega)]
      simpa only [Finset.sum_filter] using (flow_balance G leader r u).symm
    suffix_nonflat := by
      intro r hr hrlt hflatcounts
      apply hlast r hr hrlt
      apply (CoreCompleteness.flat_iff_child_card_one G leader r).mpr
      intro u
      have hu : u ∈ visible r := by rw [exhaustive r (by omega)]; exact Finset.mem_univ u
      have hc := hflatcounts u hu
      rwa [exhaustive (r + 1) (by omega)] at hc
    suffix_audit := fun u _ => CoreCompleteness.descendant_count_le_anonymity G leader h
      (Fintype.card V - 1) hhle _ u
  }
theorem short_prefix_exhaustive
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (observer : V) (r : ℕ) (hr : r ≤ Fintype.card V - 1) :
    CoreTiming.levelsAt G leader (2 * Fintype.card V - 2) observer r = Finset.univ := by
  have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨observer⟩
  apply vista_level_exhaustive G leader connected
  omega
theorem true_candidate_at_short_round
    (positiveLeaders : 0 < FlatHistory.leaderCount leader)
    (nonleaders : FlatHistory.leaderCount leader < Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (observer : V) :
    (∀ k, k ≤ Fintype.card V - 1 →
      (CoreTiming.levelsAt G leader (2 * Fintype.card V - 2) observer k).card ≤ Fintype.card V) ∧
    ∃ r, r < Fintype.card V - 1 ∧ FlatHistory.Flat G leader r ∧
      Nonempty (Checks G leader (Fintype.card V) (r + 1)
        (CoreTiming.levelsAt G leader (2 * Fintype.card V - 2) observer) (anonymity G leader)) ∧
      ∃! z : Node G leader (r + 1) → ℚ,
        FlatLevel.Flow (fun i j => (FlatHistory.weight G leader r i j : ℚ))
          (fun i => (outdegreeLabel G leader r i : ℚ)) z ∧
        (∑ i ∈ FlatHistory.leaders G leader r, z i) = (FlatHistory.leaderCount leader : ℚ) := by
  letI : Nonempty V := ⟨observer⟩
  constructor
  · intro k hk
    rw [short_prefix_exhaustive G leader connected observer k hk, Finset.card_univ]
    exact CoreCompleteness.card_level_le_population G leader k
  · obtain ⟨h, hflat, ⟨C⟩⟩ := exists_true_short_checks G leader positiveLeaders nonleaders _
      (short_prefix_exhaustive G leader connected observer)
    cases h with
    | zero => have := C.anchor_positive; omega
    | succ r =>
      have hr : r < Fintype.card V - 1 := by have := C.anchor_le_final; omega
      have hflat' : FlatHistory.Flat G leader r := by simpa only [Nat.add_sub_cancel] using hflat
      exact ⟨r, hr, hflat', ⟨C⟩, FlatHistory.flat_level_unique_solution G leader r hflat'
        (connected (r + 1) (by omega)) positiveLeaders⟩
theorem false_candidate_has_no_short_certificate
    (leaders : 2 ≤ FlatHistory.leaderCount leader)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (observer : V) (m h : ℕ) (small : m < Fintype.card V)
    (candidate : ∀ r, Node G leader r → ℕ) :
    IsEmpty (Checks G leader m h (CoreTiming.levelsAt G leader (2 * m - 2) observer) candidate) :=
  ⟨fun C => C.false_candidate_impossible small leaders connected⟩
theorem short_audit
    (leaders : 2 ≤ FlatHistory.leaderCount leader)
    (nonleaders : FlatHistory.leaderCount leader < Fintype.card V)
    (connected : ∀ t, 0 < t → StronglyConnected (fun u v => 0 < G t u v))
    (observer : V) :
    (∀ m, FlatHistory.leaderCount leader < m → m < Fintype.card V →
      ∀ h candidate,
        IsEmpty (Checks G leader m h (CoreTiming.levelsAt G leader (2 * m - 2) observer) candidate)) ∧
    ∃ r, r < Fintype.card V - 1 ∧ FlatHistory.Flat G leader r ∧
      Nonempty (Checks G leader (Fintype.card V) (r + 1)
        (CoreTiming.levelsAt G leader (2 * Fintype.card V - 2) observer) (anonymity G leader)) := by
  constructor
  · intro m _ small h candidate
    exact false_candidate_has_no_short_certificate G leader leaders connected observer m h small candidate
  · obtain ⟨_, r, hr, flat, checks, _⟩ := true_candidate_at_short_round G leader (by omega)
      nonleaders connected observer
    exact ⟨r, hr, flat, checks⟩
end Counting.ShortAudit
end
section
namespace Counting
open DirectedCounting
theorem flooding_after_remaining {V : Type} [Fintype V]
    (edge : Nat → V → V → Prop) (informed : Nat → Finset V)
    (hsc : ∀ t, StronglyConnected (edge t))
    (initial : (informed 0).Nonempty)
    (mono : ∀ t, informed t ⊆ informed (t + 1))
    (deliver : ∀ t ⦃u v⦄, u ∈ informed t → edge t u v → v ∈ informed (t + 1))
    (d : Nat) (budget : Fintype.card V ≤ (informed 0).card + d) :
    informed d = Finset.univ := by
  classical
  by_contra hlast
  have proper : ∀ t, t ≤ d → informed t ≠ Finset.univ := by
    intro t ht heq
    have hs := informed_mono_trans informed mono ht
    have hu : Finset.univ ⊆ informed d := by simpa [heq] using hs
    exact hlast (Finset.Subset.antisymm (Finset.subset_univ _) hu)
  have nonempty : ∀ t, (informed t).Nonempty :=
    fun t => initial.mono (informed_mono_trans informed mono (Nat.zero_le t))
  have grows : ∀ t, t ≤ d → (informed 0).card + t ≤ (informed t).card := by
    intro t ht
    induction t with
    | zero => simp
    | succ t ih =>
        have htd : t ≤ d := by omega
        have hstep := informed_card_strictly_grows edge informed hsc mono deliver
          (nonempty t) (proper t htd)
        have hi := ih htd
        omega
  have hlarge := grows d le_rfl
  have hcard : (informed d).card = Fintype.card V :=
    Nat.le_antisymm (Finset.card_le_univ _) (by omega)
  exact hlast (Finset.eq_univ_of_card _ hcard)
noncomputable def nonleaderInformed {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (t : Nat) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => ∃ source, leader source = false ∧
    TemporalReach (fun r u v => 0 < G r u v) 0 source t x)
@[simp] theorem nonleaderInformed_zero {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) :
    nonleaderInformed G leader 0 = Finset.univ.filter (fun x => leader x = false) := by
  classical
  ext x
  simp only [nonleaderInformed, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨s, hs, hp⟩
    cases hp
    exact hs
  · intro hx
    exact ⟨x, hx, TemporalReach.zero⟩
theorem nonleader_card_add_leader_card {V : Type} [Fintype V]
    (leader : V → Bool) :
    (Finset.univ.filter (fun x => leader x = false)).card + leaderCount leader =
      Fintype.card V := by
  classical
  have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
    (p := fun x => leader x = false)
  simpa [leaderCount] using h
theorem nonleader_visible_by_leader_count {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (valid : Admissible ell G leader) (larger : ell < Fintype.card V) (observer : V) :
    Sees (r := 0) false ell (history G leader (0 + ell) observer) := by
  classical
  let informed := nonleaderInformed G leader
  let edge := fun t u v => 0 < G (t + 1) u v
  have count0 : (informed 0).card + ell = Fintype.card V := by
    simpa [informed, ← valid.leaders] using nonleader_card_add_leader_card leader
  have initial : (informed 0).Nonempty := Finset.card_pos.mp (by omega)
  have mono : ∀ t, informed t ⊆ informed (t + 1) := by
    intro t x hx
    simp only [informed, nonleaderInformed, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    obtain ⟨s, hs, hp⟩ := hx
    exact ⟨s, hs, TemporalReach.stay hp⟩
  have deliver : ∀ t ⦃u v⦄, u ∈ informed t → edge t u v → v ∈ informed (t + 1) := by
    intro t u v hu huv
    simp only [informed, nonleaderInformed, Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
    obtain ⟨s, hs, hp⟩ := hu
    exact ⟨s, hs, TemporalReach.send hp (by simpa [edge] using huv)⟩
  have all := flooding_after_remaining edge informed
    (fun t => valid.connected (t + 1) (by omega)) initial mono deliver ell (by omega)
  have seen : observer ∈ informed ell := by rw [all]; exact Finset.mem_univ observer
  simp only [informed, nonleaderInformed, Finset.mem_filter, Finset.mem_univ, true_and] at seen
  obtain ⟨s, hs, hp⟩ := seen
  exact (sees_iff_causal_support G leader 0 ell observer false).mpr ⟨s, hs.symm, hp⟩
theorem all_leaders_test_iff {V : Type} [Fintype V]
    (G : Nat → V → V → Nat) (leader : V → Bool) (ell : Nat)
    (valid : Admissible ell G leader) (observer : V) :
    (¬ Sees (r := 0) false ell (history G leader (0 + ell) observer)) ↔ Fintype.card V = ell := by
  classical
  constructor
  · intro hn
    have hle := valid.leaderCount_le_card
    by_contra he
    exact hn (nonleader_visible_by_leader_count G leader ell valid (by omega) observer)
  · intro he hseen
    obtain ⟨s, hs, _⟩ := (sees_iff_causal_support G leader 0 ell observer false).mp hseen
    have hc := nonleader_card_add_leader_card leader
    have hz : (Finset.univ.filter (fun x => leader x = false)).card = 0 := by
      rw [valid.leaders] at hc
      omega
    have hm : s ∈ Finset.univ.filter (fun x => leader x = false) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hs.symm
    rw [Finset.card_eq_zero.mp hz] at hm
    exact Finset.notMem_empty s hm
end Counting
end
section
namespace Counting.TimingProtocolLocal
open DirectedCounting PaperHistory
noncomputable instance historyDecidableEq (r : ℕ) : DecidableEq (FullHistory r) := Classical.decEq _
noncomputable def occurrences (r : ℕ) : (d : ℕ) → FullHistory (r + d) → Finset (FullHistory r)
  | 0, h => by classical exact {h}
  | d + 1, h => by
      classical
      exact occurrences r d h.1 ∪ h.2.2.toFinset.biUnion (occurrences r d)
theorem mem_occurrences (r d : ℕ) (H : FullHistory (r + d)) (h : FullHistory r) :
    h ∈ occurrences r d H ↔ Sees h d H := by
  classical
  induction d with
  | zero => simp [occurrences, Sees]
  | succ d ih => simp [occurrences, Sees, ih]
noncomputable def levels (t : ℕ) (H : FullHistory t) (r : ℕ) : Finset (FullHistory r) := by
  classical
  exact if hr : r ≤ t then occurrences r (t - r)
    (cast (congrArg FullHistory (Nat.add_sub_of_le hr).symm) H) else ∅
def blackAncestor (r : ℕ) : (d : ℕ) → FullHistory (r + d) → FullHistory r
  | 0, H => H
  | d + 1, H => blackAncestor r d H.1
def defaultHistory : (r : ℕ) → FullHistory r
  | 0 => false
  | r + 1 => (defaultHistory r, 0, 0)
def ancestor (r t : ℕ) (H : FullHistory t) : FullHistory r :=
  if hr : r ≤ t then blackAncestor r (t - r)
    (cast (congrArg FullHistory (Nat.add_sub_of_le hr).symm) H) else defaultHistory r
def input (r : ℕ) (H : FullHistory r) : Bool := ancestor 0 r H
def parent (r : ℕ) (H : FullHistory (r + 1)) : FullHistory r := H.1
def degree (r : ℕ) (H : FullHistory (r + 1)) : ℕ := H.2.1
noncomputable def red (r : ℕ) (old : FullHistory r) (new : FullHistory (r + 1)) : ℕ := by
  classical
  exact new.2.2.count old
structure Certificate (ell m final anchor : ℕ)
    (visible : ∀ r, Finset (FullHistory r))
    (candidate : ∀ r, FullHistory r → ℕ) where
  leader_positive : 0 < ell
  anchor_positive : 1 ≤ anchor
  anchor_le_final : anchor ≤ final
  anchor_candidate_positive : ∀ i ∈ visible anchor, 0 < candidate anchor i
  anchor_leader_candidate :
    (∑ i ∈ (visible anchor).filter (fun c => input anchor c = true), candidate anchor i) = ell
  anchor_total : (∑ i ∈ visible anchor, candidate anchor i) = m
  parent_visible : ∀ r, r < final → ∀ i ∈ visible (r + 1), parent r i ∈ visible r
  children_nonempty : ∀ r, r < final → ∀ u ∈ visible r,
    ((visible (r + 1)).filter (fun i => parent r i = u)).Nonempty
  backward : ∀ r, r < anchor → ∀ u ∈ visible r,
    (∑ i ∈ (visible (r + 1)).filter (fun i => parent r i = u), candidate (r + 1) i) = candidate r u
  candidate_flow : ∀ r, r < anchor → ∀ u ∈ visible r,
    (∑ i ∈ visible (r + 1), if parent r i = u then degree r i * candidate (r + 1) i else 0) =
      ∑ i ∈ visible (r + 1), red r u i * candidate (r + 1) i
  suffix_nonflat : ∀ r, anchor ≤ r → r < final →
    ¬ ∀ u ∈ visible r, ((visible (r + 1)).filter (fun i => parent r i = u)).card = 1
  suffix_audit : ∀ u ∈ visible anchor,
    ((visible final).filter (fun i => ancestor anchor final i = u)).card ≤ candidate anchor u
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
noncomputable def nodeHistory (r : ℕ) (c : Node G leader r) : FullHistory r := history G leader r c.out
@[simp] theorem nodeHistory_classOf (r : ℕ) (v : V) :
    nodeHistory G leader r (classOf G leader r v) = history G leader r v := by
  apply (history_eq_iff_sameMultigraphHistory G leader r _ _).mpr
  exact (classOf_eq_iff G leader r _ _).mp (classOf_out G leader r _)
theorem nodeHistory_injective (r : ℕ) : Function.Injective (nodeHistory G leader r) := by
  intro c d heq
  have same := (history_eq_iff_sameMultigraphHistory G leader r c.out d.out).mp heq
  simpa only [classOf_out] using (classOf_eq_iff G leader r c.out d.out).mpr same
theorem cast_history (a b : ℕ) (heq : a = b) (v : V) :
    cast (congrArg FullHistory heq) (history G leader a v) = history G leader b v := by
  cases heq
  rfl
theorem blackAncestor_history (r d : ℕ) (v : V) :
    blackAncestor r d (history G leader (r + d) v) = history G leader r v := by
  induction d with
  | zero => rfl
  | succ d ih => exact ih
@[simp] theorem nodeHistory_input (r : ℕ) (c : Node G leader r) :
    input r (nodeHistory G leader r c) = label G leader r c := by
  unfold input ancestor nodeHistory
  rw [dif_pos (Nat.zero_le r), cast_history G leader r (0 + (r - 0)) (by omega) c.out,
    blackAncestor_history]
  rfl
@[simp] theorem nodeHistory_parent (r : ℕ) (c : Node G leader (r + 1)) :
    parent r (nodeHistory G leader (r + 1) c) = nodeHistory G leader r (PaperHistory.parent G leader r c) := by
  obtain ⟨v, rfl⟩ := Quotient.mk_surjective c
  change parent r (nodeHistory G leader (r + 1) (classOf G leader (r + 1) v)) =
    nodeHistory G leader r (PaperHistory.parent G leader r (classOf G leader (r + 1) v))
  simp only [nodeHistory_classOf, parent_classOf]
  rfl
@[simp] theorem nodeHistory_degree (r : ℕ) (c : Node G leader (r + 1)) :
    degree r (nodeHistory G leader (r + 1) c) = outdegreeLabel G leader r c := rfl
@[simp] theorem nodeHistory_red (r : ℕ) (p : Node G leader r) (c : Node G leader (r + 1)) :
    red r (nodeHistory G leader r p) (nodeHistory G leader (r + 1) c) = redMultiplicity G leader r p c := by
  classical
  change (incoming (G (r + 1)) (history G leader r) c.out).count (nodeHistory G leader r p) = _
  rw [count_incoming]
  unfold redMultiplicity weightedIncomingCount fiber
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro v _
  have heq : history G leader r v = nodeHistory G leader r p ↔ classOf G leader r v = p := by
    rw [← nodeHistory_classOf]
    exact (nodeHistory_injective G leader r).eq_iff
  simp only [heq]
@[simp] theorem nodeHistory_ancestor (r t : ℕ) (hrt : r ≤ t) (c : Node G leader t) :
    ancestor r t (nodeHistory G leader t c) =
      nodeHistory G leader r (CoreHistory.ancestor G leader r t c) := by
  unfold ancestor nodeHistory
  rw [dif_pos hrt, cast_history G leader t (r + (t - r)) (Nat.add_sub_of_le hrt).symm c.out,
    blackAncestor_history]
  exact (nodeHistory_classOf G leader r c.out).symm
theorem levels_eq_image (t r : ℕ) (hrt : r ≤ t) (observer : V) :
    levels t (history G leader t observer) r =
      (CoreTiming.levelsAt G leader t observer r).image (nodeHistory G leader r) := by
  classical
  unfold levels
  rw [dif_pos hrt, cast_history G leader t (r + (t - r)) (Nat.add_sub_of_le hrt).symm observer]
  ext H
  rw [mem_occurrences, sees_iff_causal_support]
  simp only [CoreTiming.levelsAt, visibleNodes, Finset.mem_image, causalSupport,
    Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, heq, hv⟩
    exact ⟨classOf G leader r v, ⟨v, hv, rfl⟩, (nodeHistory_classOf G leader r v).trans heq.symm⟩
  · rintro ⟨c, ⟨v, hv, hvc⟩, hc⟩
    subst c
    exact ⟨v, hc.symm.trans (nodeHistory_classOf G leader r v), hv⟩
end Counting.TimingProtocolLocal
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Executable
open Counting.TimingProtocolLocal
theorem occurrences_cast_eq (r a b : Nat) (equal : a = b)
    (H : Counting.FullHistory (r + a)) :
    occurrences r b (cast (congrArg (fun d => Counting.FullHistory (r + d)) equal) H) =
      occurrences r a H := by
  subst b
  rfl
theorem levels_add (r d : Nat) (H : Counting.FullHistory (r + d)) :
    levels (r + d) H r = occurrences r d H := by
  unfold levels
  rw [dif_pos (Nat.le_add_right r d)]
  exact occurrences_cast_eq r d (r + d - r) (Nat.add_sub_cancel_left r d).symm H
@[simp] theorem levels_self (depth : Nat) (H : Counting.FullHistory depth) :
    levels depth H depth = {H} := by
  classical
  exact (levels_add depth 0 H).trans rfl
theorem levels_succ_of_le (depth r : Nat) (H : Counting.FullHistory (depth + 1)) (le : r ≤ depth) :
    levels (depth + 1) H r = levels depth H.1 r ∪
      H.2.2.toFinset.biUnion (fun h => levels depth h r) := by
  classical
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  change levels (r + (d + 1)) H r = _
  rw [levels_add]
  simp only [occurrences, levels_add]
theorem levels_above (depth r : Nat) (H : Counting.FullHistory depth) (above : depth < r) :
    levels depth H r = ∅ := by
  simp only [levels, dif_neg (Nat.not_le_of_gt above)]
theorem levels_parent_subset (depth r : Nat) (H : Counting.FullHistory (depth + 1)) :
    levels depth H.1 r ⊆ levels (depth + 1) H r := by
  by_cases le : r ≤ depth
  · rw [levels_succ_of_le depth r H le]
    exact Finset.subset_union_left
  · rw [levels_above depth r H.1 (Nat.lt_of_not_ge le)]
    exact Finset.empty_subset _
theorem levels_message_subset (depth r : Nat) (H : Counting.FullHistory (depth + 1))
    (message : Counting.FullHistory depth) (member : message ∈ H.2.2) :
    levels depth message r ⊆ levels (depth + 1) H r := by
  classical
  by_cases le : r ≤ depth
  · rw [levels_succ_of_le depth r H le]
    intro h hh
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
      ⟨message, Multiset.mem_toFinset.mpr member, hh⟩)
  · rw [levels_above depth r message (Nat.lt_of_not_ge le)]
    exact Finset.empty_subset _
theorem mem_bundleMessages {α : Type} (value : Nat → α) (bundles : List (Nat × Nat)) (x : α) :
    x ∈ bundleMessages value bundles ↔ ∃ edge ∈ bundles, 0 < edge.2 ∧ value edge.1 = x := by
  induction bundles with
  | nil => simp
  | cons edge rest ih =>
      simp only [bundleMessages_cons, Multiset.mem_add, Multiset.mem_replicate, ih,
        List.mem_cons, exists_eq_or_imp]
      simp only [Nat.pos_iff_ne_zero, eq_comm (a := x)]
noncomputable def decodedLevel (vista : Vista) (depth : Nat) : Finset (Counting.FullHistory depth) := by
  classical
  exact (levelNodes vista depth).toFinset.image (decodeNode vista depth)
theorem mem_decodedLevel (vista : Vista) (depth : Nat) (H : Counting.FullHistory depth) :
    H ∈ decodedLevel vista depth ↔ ∃ i, i < vista.nodes.size ∧
      (vista.node i).level = depth ∧ decodeNode vista depth i = H := by
  classical
  simp only [decodedLevel, Finset.mem_image, List.mem_toFinset, levelNodes,
    List.mem_filter, List.mem_range, beq_iff_eq]
  aesop
end Counting.Executable
end


