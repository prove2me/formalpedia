-- Prove2me | Definitions.hex_c3.hex_5f.Def_ADDN_P02_01
-- name    : ADDN_P02_01
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T13:14:35.935056+00:00
-- url     : https://prove2.me/theorems/c35f8811-7802-5bfa-b6ac-7210f31d5039
-- title:
--   ADDN library part P02-1
-- statement:
--   Part 1 of segment `P02` of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagRedItem`, `Counting.StackDagReferenceItem`, `Counting.StackDagReferenceEdges`, `Counting.StackDagReferencePrefix`, `Counting.StackDagInitial`, `Counting.StackEncodingIncomingOrder`, `Counting.StackEncodingIncomingItem`, `Counting.StackEncodingIncomingScan` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ADDN_P01_02`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_c9.hex_92.Def_ADDN_P01_02

section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def redItemPairRoles : Fin 5 ↪ Fin 32:=⟨![28,22,31,4,1],by decide⟩
def redItemCheckRoles : Fin 28 ↪ Fin 32 where
  toFun r:=⟨r.val,by have:=r.isLt;omega⟩
  inj':=by intro a b equal;apply Fin.ext;exact congrArg (fun r:Fin 32=>r.val) equal
def redItem : Routine 30:=
  sequence (pairRoutine 27 redItemPairRoles)
    (sequence (ofProgram (combineFlagsProgram 30 1))
      (sequence (clear 31)
        (sequence (ofProgram (ListPrograms.copyProgram 29 29 25 4))
          (mapRegisters redItemCheckRoles redReferenceClean))))
def redItemStore (store : Store 30) (accepted : Bool) (tail : List Bool)
    (values : List Executable.Node) (current targetLevel : Nat) (edge : Nat×Nat)
    (suffix : List Bool) : Store 30:=
  Function.update (Function.update store 28 suffix) 1
    ((accepted && redCondition values current targetLevel edge.1)::tail)
theorem redItem_executes (store : Store 30) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 32,r.val<17 → r≠1 → store r=[])
    (extraWork : ∀ r : Fin 32,r∈({18,19,20,22,25,26,31}:Finset (Fin 32)) → store r=[])
    (values : List Executable.Node) (current targetLevel : Nat) (inside : current<values.length)
    (sourceSuffix : List Bool) (source : store 17=Encoding.sequence Encoding.node values++sourceSuffix)
    (level : store 21=targetLevel.bits) (budget : (store 29).length=current)
    (edge : Nat×Nat) (suffix : List Bool)
    (input : store 28=(Encoding.product Encoding.natural Encoding.natural).encode edge++suffix) :
    ∃ time ≤ 20100*((store 17).length+(store 28).length+targetLevel.size+1)^4,
      Executes redItem store time (redItemStore store accepted tail values current targetLevel edge suffix) := by
  obtain ⟨pairTime,pairBound,pairRun⟩:=pair_executes 27 redItemPairRoles redItemPairRoles.injective
    store (work 4 (by decide) (by decide))
  rw [pair_result_spec 27 redItemPairRoles redItemPairRoles.injective] at pairRun
  have parsed : parsePair (store 28)=⟨edge.1.bits,edge.2.bits,suffix,true⟩:=by
    rw [input]
    exact parsePair_frames _ _ _
  let parsedStore:=Function.update (Function.update (Function.update (Function.update store 28 suffix)
    22 edge.1.bits) 31 edge.2.bits) 1 (true::accepted::tail)
  have parsedEq : pairExpected 27 redItemPairRoles store=parsedStore := by
    funext r
    fin_cases r <;> simp [pairExpected,redItemPairRoles,parsed,parsedStore,status,extraWork,work]
  rw [parsedEq] at pairRun
  have combined:=combineFlags_executes 30 1 parsedStore accepted true tail (by simp [parsedStore])
  let joined:=Function.update parsedStore 1 (accepted::tail)
  have clearing:=clear_executes (31:Fin 32) joined
  have countValue : joined 31=edge.2.bits:=by simp [joined,parsedStore]
  rw [countValue] at clearing
  let cleared:=Function.update joined 31 []
  have copied:=copy_executes 29 29 25 4 (by decide) (by decide) (by decide) cleared
    (by simp [cleared,joined,parsedStore,work])
  have budgetSource : cleared 29=store 29:=by simp [cleared,joined,parsedStore]
  have budgetEmpty : cleared 25=[]:=by simp [cleared,joined,parsedStore,extraWork]
  rw [budgetSource,budgetEmpty,List.append_nil] at copied
  let ready:=Function.update cleared 25 (store 29)
  let localStore : Store 26:=ready ∘ redItemCheckRoles
  have localStatus : localStore 1=accepted::tail:=by simp [localStore,ready,cleared,joined,parsedStore,redItemCheckRoles]
  have localWork (r : Fin 28) (small : r.val<17) (ne : r≠1) : localStore r=[] := by
    have movedSmall : (redItemCheckRoles r).val<17:=small
    have movedNe : redItemCheckRoles r≠1:=by
      intro eq;apply ne;apply Fin.ext;exact congrArg (fun r:Fin 32=>r.val) eq
    have ne22 : redItemCheckRoles r≠22:=by intro eq;rw [eq] at movedSmall;norm_num at movedSmall
    have ne25 : redItemCheckRoles r≠25:=by intro eq;rw [eq] at movedSmall;norm_num at movedSmall
    have ne28 : redItemCheckRoles r≠28:=by intro eq;rw [eq] at movedSmall;norm_num at movedSmall
    have ne31 : redItemCheckRoles r≠31:=by intro eq;rw [eq] at movedSmall;norm_num at movedSmall
    simp [localStore,ready,cleared,joined,parsedStore,movedNe,ne22,ne25,ne28,ne31,work _ movedSmall movedNe]
  have localExtra (r : Fin 28) (member : r∈({18,19,20,26}:Finset (Fin 28))) : localStore r=[] := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at member
    rcases member with rfl|rfl|rfl|rfl
    all_goals simp [localStore,ready,cleared,joined,parsedStore,redItemCheckRoles,extraWork]
  have localSource : localStore 17=Encoding.sequence Encoding.node values++sourceSuffix:=by
    simp [localStore,ready,cleared,joined,parsedStore,redItemCheckRoles,source]
  obtain ⟨checkTime,checkBound,checkRun⟩:=redReferenceClean_executes localStore accepted tail localStatus localWork
    localExtra values current targetLevel edge.1 inside sourceSuffix localSource
    (by simp [localStore,ready,cleared,joined,parsedStore,redItemCheckRoles,level])
    (by simp [localStore,ready,cleared,joined,parsedStore,redItemCheckRoles])
    (by simp [localStore,ready,cleared,joined,parsedStore,redItemCheckRoles,budget])
  have relocated : Executes (mapRegisters redItemCheckRoles redReferenceClean) ready checkTime
      (redItemStore store accepted tail values current targetLevel edge suffix) := by
    apply relocate_executes_frame redReferenceClean redItemCheckRoles ready
      (redItemStore store accepted tail values current targetLevel edge suffix) localStore
      (redCleanStore localStore accepted tail values current targetLevel edge.1) checkTime rfl _ _ checkRun
    · intro r
      fin_cases r <;> simp [redItemStore,redCleanStore,localStore,ready,cleared,joined,parsedStore,
        redItemCheckRoles,extraWork]
    · intro r outside
      have n1 : r≠1:=by intro eq;subst r;exact outside 1 rfl
      have n22 : r≠22:=by intro eq;subst r;exact outside 22 rfl
      have n25 : r≠25:=by intro eq;subst r;exact outside 25 rfl
      by_cases r31 : r=31
      · subst r;simp [redItemStore,ready,cleared,extraWork]
      · simp [redItemStore,ready,cleared,joined,parsedStore,n1,n22,n25,r31]
  have combinedRun : Executes (ofProgram (combineFlagsProgram 30 1)) parsedStore 3 joined:=by
    simpa only [Bool.and_true] using combined
  have composed:=pairRun.sequence (combinedRun.sequence (clearing.sequence (copied.sequence relocated)))
  have inputLength : edge.1.size+edge.2.size≤(store 28).length := by
    rw [input]
    simp only [Encoding.product,List.length_append,Encoding.natural_length]
    omega
  have count:=node_sequence_count_le values
  have currentBound : current≤(store 17).length:=by rw [source,List.length_append];omega
  have same : localStore 17=store 17:=by simp [localStore,ready,cleared,joined,parsedStore,redItemCheckRoles]
  rw [same] at checkBound
  have checkLimit : checkTime+(6*(store 28).length+edge.2.size+5*current+23) ≤
      20100*((store 17).length+(store 28).length+targetLevel.size+1)^4 := by
    have mono : checkTime≤20020*((store 17).length+(store 28).length+targetLevel.size+1)^4:=by
      apply checkBound.trans
      gcongr
      omega
    have growth:=Nat.le_self_pow (by decide : 4≠0)
      ((store 17).length+(store 28).length+targetLevel.size+1)
    omega
  change pairTime≤6*(store 28).length+13 at pairBound
  refine ⟨_,?_,composed⟩
  rw [Encoding.bits_length,budget]
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def referencePairRoles : Fin 5 ↪ Fin 35:=⟨![28,22,31,4,1],by decide⟩
def referenceCompareRoles : Fin 6 ↪ Fin 35:=⟨![22,26,1,2,3,4],by decide⟩
def referenceItem : Routine 33:=sequence (pairRoutine 30 referencePairRoles)
  (sequence (ofProgram (combineFlagsProgram 33 1))
    (sequence (distinctGuard 29 referenceCompareRoles) (sequence (clear 22) (clear 31))))
def referenceItemStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (target : Nat) (edge : Nat×Nat) (suffix : List Bool) : Store 33:=
  Function.update (Function.update store 28 suffix) 1 ((accepted && decide (edge.1≠target))::tail)
theorem referenceItem_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e22 : store 22=[]) (e31 : store 31=[])
    (target : Nat) (targetCode : store 26=target.bits)
    (edge : Nat×Nat) (suffix : List Bool)
    (input : store 28=(Encoding.product Encoding.natural Encoding.natural).encode edge++suffix) :
    ∃ time ≤ 50*((store 28).length+target.size+1),
      Executes referenceItem store time (referenceItemStore store accepted tail target edge suffix) := by
  obtain ⟨pairTime,pairBound,pairRun⟩:=pair_executes 30 referencePairRoles referencePairRoles.injective store e4
  rw [pair_result_spec 30 referencePairRoles referencePairRoles.injective] at pairRun
  have parsed : parsePair (store 28)=⟨edge.1.bits,edge.2.bits,suffix,true⟩:=by
    rw [input]
    exact parsePair_frames _ _ _
  let parsedStore:=Function.update (Function.update (Function.update (Function.update store 28 suffix)
    22 edge.1.bits) 31 edge.2.bits) 1 (true::accepted::tail)
  have parsedEq : pairExpected 30 referencePairRoles store=parsedStore:=by
    funext r
    fin_cases r <;> simp [pairExpected,referencePairRoles,parsed,parsedStore,status,e2,e3,e4,e22,e31]
  rw [parsedEq] at pairRun
  have combined:=combineFlags_executes 33 1 parsedStore accepted true tail (by simp [parsedStore])
  let joined:=Function.update parsedStore 1 (accepted::tail)
  have combinedRun : Executes (ofProgram (combineFlagsProgram 33 1)) parsedStore 3 joined:=by
    simpa only [Bool.and_true] using combined
  have compared:=distinctGuard_executes 29 referenceCompareRoles joined accepted tail
    (by simp [referenceCompareRoles,joined]) (by simp [referenceCompareRoles,joined,parsedStore,e2])
    (by simp [referenceCompareRoles,joined,parsedStore,e3]) (by simp [referenceCompareRoles,joined,parsedStore,e4])
  have predicate : (!decide (joined (referenceCompareRoles 0)=joined (referenceCompareRoles 1)))=decide (edge.1≠target):=by
    simp [referenceCompareRoles,joined,parsedStore,targetCode,Encoding.bits_injective.eq_iff]
  rw [predicate] at compared
  let checked:=Function.update joined 1 ((accepted && decide (edge.1≠target))::tail)
  have clearIndex:=clear_executes (22:Fin 35) checked
  have indexValue : checked 22=edge.1.bits:=by simp [checked,joined,parsedStore]
  rw [indexValue] at clearIndex
  let middle:=Function.update checked 22 []
  have clearCount:=clear_executes (31:Fin 35) middle
  have countValue : middle 31=edge.2.bits:=by simp [middle,checked,joined,parsedStore]
  rw [countValue] at clearCount
  have final : Function.update middle 31 []=referenceItemStore store accepted tail target edge suffix:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r22 : r=22 <;> by_cases r28 : r=28 <;> by_cases r31 : r=31 <;>
      simp [referenceItemStore,middle,checked,joined,parsedStore,r1,r22,r28,r31,e22,e31]
  rw [final] at clearCount
  have first : joined (referenceCompareRoles 0)=edge.1.bits:=by simp [referenceCompareRoles,joined,parsedStore]
  have second : joined (referenceCompareRoles 1)=target.bits:=by simp [referenceCompareRoles,joined,parsedStore,targetCode]
  have comparison:=Compare.preservingCost_le (joined (referenceCompareRoles 0)) (joined (referenceCompareRoles 1))
  rw [first,second,Encoding.bits_length,Encoding.bits_length] at comparison
  have inputLength : edge.1.size+edge.2.size≤(store 28).length:=by
    rw [input]
    simp only [Encoding.product,List.length_append,Encoding.natural_length]
    omega
  change pairTime≤6*(store 28).length+13 at pairBound
  refine ⟨_,?_,pairRun.sequence (combinedRun.sequence (compared.sequence (clearIndex.sequence clearCount)))⟩
  rw [first,second,Encoding.bits_length,Encoding.bits_length]
  omega
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def noIncomingReference (target : Nat) (edges : List (Nat×Nat)) : Bool:=
  edges.all (fun edge=>decide (edge.1≠target))
def referenceEdgesStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (target : Nat) (edges : List (Nat×Nat)) (suffix : List Bool) : Store 33:=
  Function.update (Function.update (Function.update store 30 []) 28 suffix) 1
    ((accepted && noIncomingReference target edges)::tail)
theorem referenceEdges_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (e2 : store 2=[]) (e3 : store 3=[]) (e4 : store 4=[]) (e22 : store 22=[]) (e31 : store 31=[])
    (target : Nat) (targetCode : store 26=target.bits)
    (edges : List (Nat×Nat)) (suffix : List Bool)
    (input : store 28=Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix)
    (bits : List Bool) (counter : store 30=bits) (countEq : bits.length=edges.length) :
    ∃ time ≤ edges.length*(50*((store 28).length+target.size+1)+2)+1,
      Executes (forEach 30 referenceItem) store time (referenceEdgesStore store accepted tail target edges suffix) := by
  induction edges generalizing store accepted bits with
  | nil=>
    have emptyBits : bits=[]:=List.length_eq_zero_iff.mp countEq
    have empty : store 30=[]:=counter.trans emptyBits
    have source : store 28=suffix:=by simpa only [Encoding.sequence,List.nil_append] using input
    obtain ⟨ran,halted⟩:=repeat_empty (30:Fin 35) referenceItem store empty
    have same : referenceEdgesStore store accepted tail target [] suffix=store:=by
      funext r
      by_cases r1 : r=1 <;> by_cases r28 : r=28 <;> by_cases r30 : r=30 <;>
        simp [referenceEdgesStore,noIncomingReference,r1,r28,r30,status,empty,source]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,same.symm⟩
  | cons edge edges ih=>
    cases bits with
    | nil=>simp at countEq
    | cons bit bits=>
      let consumed:=Function.update store 30 bits
      let remaining:=Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix
      have headInput : consumed 28=(Encoding.product Encoding.natural Encoding.natural).encode edge++remaining:=by
        simpa only [consumed,Function.update_of_ne (by decide : (28:Fin 35)≠30),Encoding.sequence,List.append_assoc] using input
      obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalt,bodyStore⟩:=referenceItem_executes consumed accepted tail
        (by simp [consumed,status]) (by simp [consumed,e2]) (by simp [consumed,e3]) (by simp [consumed,e4])
        (by simp [consumed,e22]) (by simp [consumed,e31]) target (by simp [consumed,targetCode]) edge remaining headInput
      let middle:=referenceItemStore consumed accepted tail target edge remaining
      let nextAccepted:=accepted && decide (edge.1≠target)
      obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalt,tailStore⟩:=ih middle nextAccepted
        (by simp [middle,referenceItemStore,nextAccepted])
        (by simp [middle,referenceItemStore,consumed,e2]) (by simp [middle,referenceItemStore,consumed,e3])
        (by simp [middle,referenceItemStore,consumed,e4]) (by simp [middle,referenceItemStore,consumed,e22])
        (by simp [middle,referenceItemStore,consumed,e31])
        (by simp [middle,referenceItemStore,consumed,targetCode]) (by simp [middle,referenceItemStore,remaining])
        bits (by simp [middle,referenceItemStore,consumed]) (by simpa using countEq)
      have firstRun:=repeat_iteration (30:Fin 35) referenceItem store bit bits counter bodyTime finishBody bodyRun bodyHalt
      have final : referenceEdgesStore middle nextAccepted tail target edges suffix=
          referenceEdgesStore store accepted tail target (edge::edges) suffix:=by
        funext r
        by_cases r1 : r=1 <;> by_cases r28 : r=28 <;> by_cases r30 : r=30 <;>
          simp [referenceEdgesStore,noIncomingReference,middle,referenceItemStore,consumed,nextAccepted,
            r1,r28,r30,Bool.and_assoc,decide_not]
      refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalt,tailStore.trans final⟩
      · have inputSame : consumed 28=store 28:=by simp [consumed]
        rw [inputSame] at bodyBound
        have remainingLength : (middle 28).length≤(store 28).length:=by
          rw [input]
          simp only [middle,referenceItemStore,Function.update_of_ne (by decide : (28:Fin 35)≠1),Function.update_self]
          simp only [remaining,Encoding.sequence,List.length_append]
          omega
        have tailLimit : tailTime≤edges.length*(50*((store 28).length+target.size+1)+2)+1:=by
          apply tailBound.trans;gcongr
        simp only [List.length_cons]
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
def referenceHeaderRoles : FullListWorkspace 18:=⟨![28,1,0,2,30,3,8,9,4,10,11,5,6,7,12,13,14],by decide⟩
def referenceIncoming : Routine 33:=sequence (readListHeader 18 referenceHeaderRoles) (forEach 30 referenceItem)
def referencePrefixStore (store : Store 33) (accepted : Bool) (tail : List Bool)
    (target : Nat) (edges : List (Nat×Nat)) (suffix : List Bool) : Store 33:=
  Function.update (Function.update store 28 suffix) 1 ((accepted && noIncomingReference target edges)::tail)
theorem referenceIncoming_executes (store : Store 33) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 35,r.val<17 → r≠1 → store r=[])
    (e22 : store 22=[]) (e30 : store 30=[]) (e31 : store 31=[])
    (target : Nat) (targetCode : store 26=target.bits)
    (edges : List (Nat×Nat)) (suffix : List Bool)
    (input : store 28=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges++suffix) :
    ∃ time ≤ 2000*((store 28).length+target.size+1)^3,
      Executes referenceIncoming store time (referencePrefixStore store accepted tail target edges suffix) := by
  let codec:=Encoding.product Encoding.natural Encoding.natural
  have positive (edge : Nat×Nat) : 0<(codec.encode edge).length:=by simp [codec,Encoding.product,Encoding.natural_length]
  have headerWork (i : Fin 17) (member : i∈({2,3,4,5,8,11,12,13,14,15,16}:Finset (Fin 17))) :
      store (referenceHeaderRoles i)=[]:=by
    fin_cases i
    all_goals simp only [Finset.mem_insert,Finset.mem_singleton] at member
    all_goals first | contradiction | simp [referenceHeaderRoles,work,e30]
  obtain ⟨headerTime,headerBound,headerRun⟩:=readListHeader_canonical 18 referenceHeaderRoles store accepted tail
    status headerWork codec positive edges suffix input
  let ready:=Function.update (Function.update store 28 (Encoding.sequence codec edges++suffix)) 30 (List.replicate edges.length true)
  obtain ⟨loopTime,loopBound,loopRun⟩:=referenceEdges_executes ready accepted tail
    (by simp [ready,status]) (by simp [ready,work]) (by simp [ready,work]) (by simp [ready,work])
    (by simp [ready,e22]) (by simp [ready,e31]) target (by simp [ready,targetCode]) edges suffix
    (by simp [ready,codec]) (List.replicate edges.length true) (by simp [ready]) (by simp)
  have final : referenceEdgesStore ready accepted tail target edges suffix=referencePrefixStore store accepted tail target edges suffix:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r28 : r=28 <;> by_cases r30 : r=30 <;>
      simp [referenceEdgesStore,referencePrefixStore,ready,r1,r28,r30,e30]
  rw [final] at loopRun
  have shorter : (ready 28).length≤(store 28).length:=by
    rw [input]
    change (Encoding.sequence codec edges++suffix).length≤
      ((Encoding.natural.encode edges.length++Encoding.sequence codec edges)++suffix).length
    simp only [List.length_append]
    omega
  have countBound : edges.length≤(store 28).length:=by
    have count:=VerifiedParser.sequence_count_le positive edges
    rw [input]
    change edges.length≤((Encoding.natural.encode edges.length++Encoding.sequence codec edges)++suffix).length
    simp only [List.length_append]
    omega
  let S:=(store 28).length+target.size+1
  have spos : 1≤S:=by dsimp only [S];omega
  have countS : edges.length≤S:=by dsimp only [S];omega
  have inputS : (ready 28).length+target.size+1≤S:=by dsimp only [S];omega
  have loopLimit : loopTime≤50*S^2+2*S+1:=by
    have bounded : loopTime≤S*(50*S+2)+1:=loopBound.trans (by gcongr)
    nlinarith
  change headerTime≤1820*((store 28).length+1)^3 at headerBound
  have headerLimit : headerTime≤1820*S^3:=by apply headerBound.trans;gcongr;dsimp only [S];omega
  have square : S^2≤S^3:=Nat.pow_le_pow_right spos (by decide)
  have linear : S≤S^3:=Nat.le_self_pow (by decide) _
  have one : 1≤S^3:=Nat.one_le_pow _ _ spos
  exact ⟨headerTime+1+loopTime,by change _≤2000*S^3;omega,headerRun.sequence loopRun⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def initialLevelRoles : Fin 6 ↪ Fin 8:=⟨![0,4,3,5,6,7],by decide⟩
def initialParentRoles : Fin 6 ↪ Fin 8:=⟨![1,4,3,5,6,7],by decide⟩
def initialSuffixRoles : Fin 6 ↪ Fin 8:=⟨![2,4,3,5,6,7],by decide⟩
def initialCheckRoutine : Routine 6:=
  sequence (equalityGuard 2 initialLevelRoles)
    (sequence (equalityGuard 2 initialParentRoles)
      (sequence (prepend 4 [false,false])
        (sequence (equalityGuard 2 initialSuffixRoles) (clear 4))))
def initialCheck (store : Store 6) : Bool:=
  decide (store 0=[]) && decide (store 1=[]) && decide (store 2=[false,false])
def initialCost (store : Store 6) : Nat:=
  (Compare.preservingCost (store 0) []+4)+1+
    ((Compare.preservingCost (store 1) []+4)+1+(4+1+
      ((Compare.preservingCost (store 2) [false,false]+4)+1+3)))
theorem initialCheck_executes (store : Store 6) (accepted : Bool) (tail : List Bool)
    (status : store 3=accepted::tail) (work : ∀ r : Fin 8,4≤r.val → store r=[]) :
    Executes initialCheckRoutine store (initialCost store)
      (Function.update store 3 ((accepted && initialCheck store)::tail)) := by
  have level:=equalityGuard_executes 2 initialLevelRoles store accepted tail status
    (work 5 (by decide)) (work 6 (by decide)) (work 7 (by decide))
  change Executes (equalityGuard 2 initialLevelRoles) store
    (Compare.preservingCost (store 0) (store 4)+4)
    (Function.update store 3 ((accepted && decide (store 0=store 4))::tail)) at level
  rw [work 4 (by decide)] at level
  let first:=Function.update store 3 ((accepted && decide (store 0=[]))::tail)
  have parent:=equalityGuard_executes 2 initialParentRoles first (accepted && decide (store 0=[])) tail
    (by simp [first,initialParentRoles])
    (by simp [first,initialParentRoles,work]) (by simp [first,initialParentRoles,work])
    (by simp [first,initialParentRoles,work])
  let second:=Function.update store 3 (((accepted && decide (store 0=[])) && decide (store 1=[]))::tail)
  have parentRun : Executes (equalityGuard 2 initialParentRoles) first (Compare.preservingCost (store 1) []+4) second := by
    simpa [first,second,initialParentRoles,work 4 (by decide)] using parent
  have pushing:=prepend_executes (4:Fin 8) [false,false] second
  have secondEmpty : second 4=[]:=by simp [second,work]
  rw [secondEmpty,List.append_nil] at pushing
  let constant:=Function.update second 4 [false,false]
  have suffix:=equalityGuard_executes 2 initialSuffixRoles constant
    ((accepted && decide (store 0=[])) && decide (store 1=[])) tail
    (by simp [constant,second,initialSuffixRoles])
    (by simp [constant,second,initialSuffixRoles,work])
    (by simp [constant,second,initialSuffixRoles,work])
    (by simp [constant,second,initialSuffixRoles,work])
  let checked:=Function.update constant 3
    ((((accepted && decide (store 0=[])) && decide (store 1=[])) && decide (store 2=[false,false]))::tail)
  have suffixRun : Executes (equalityGuard 2 initialSuffixRoles) constant
      (Compare.preservingCost (store 2) [false,false]+4) checked := by
    simpa [constant,second,checked,initialSuffixRoles] using suffix
  have clearing:=clear_executes (4:Fin 8) checked
  have constantValue : checked 4=[false,false]:=by simp [checked,constant]
  rw [constantValue] at clearing
  have final : Function.update checked 4 []=Function.update store 3 ((accepted && initialCheck store)::tail) := by
    funext r
    fin_cases r <;> simp [checked,constant,second,initialCheck,Bool.and_assoc,work 4 (by decide)]
  rw [final] at clearing
  exact level.sequence (parentRun.sequence (pushing.sequence (suffixRun.sequence clearing)))
theorem initialCost_le (store : Store 6) :
    initialCost store≤100*((store 0).length+(store 1).length+(store 2).length+1) := by
  have a:=Compare.preservingCost_le (store 0) []
  have b:=Compare.preservingCost_le (store 1) []
  have c:=Compare.preservingCost_le (store 2) [false,false]
  simp only [List.length_nil,List.length_cons] at a b c
  unfold initialCost
  omega
theorem nodeSuffix_empty_iff (node : Executable.Node) :
    nodeSuffix node=[false,false] ↔ node.degree=0 ∧ node.incoming=[] := by
  let codec:=Encoding.product Encoding.natural (Encoding.list (Encoding.product Encoding.natural Encoding.natural))
  change codec.encode (node.degree,node.incoming)=codec.encode (0,[]) ↔ _
  rw [codec.injective.eq_iff]
  simp
theorem parentCode_zero_iff (node : Executable.Node) : parentCode node=0 ↔ node.parent=none := by
  cases reference:node.parent <;> simp [parentCode,reference]
theorem initialCheck_typed (node : Executable.Node) :
    initialCheck ![node.level.bits,(parentCode node).bits,nodeSuffix node,[],[],[],[],[]]=true ↔
      node.level=0 ∧ node.parent=none ∧ node.degree=0 ∧ node.incoming=[] := by
  change ((decide (node.level.bits=[]) && decide ((parentCode node).bits=[]) &&
    decide (nodeSuffix node=[false,false]))=true) ↔ _
  have zero (n : Nat) : n.bits=[] ↔ n=0 := by
    change n.bits=Nat.bits 0 ↔ n=0
    exact Encoding.bits_injective.eq_iff
  simp only [Bool.and_eq_true,decide_eq_true_eq,zero,parentCode_zero_iff,nodeSuffix_empty_iff]
  tauto
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def dropFlag (extra : Nat) (flag : Fin (extra+2)) : Routine extra :=
  branchRoutine flag (skip extra) (skip extra)
theorem dropFlag_executes (extra : Nat) (flag : Fin (extra+2)) (store : Store extra)
    (bit : Bool) (tail : List Bool) (status : store flag=bit::tail) :
    Executes (dropFlag extra flag) store 1 (Function.update store flag tail) := by
  have body:=skip_executes (Function.update store flag tail)
  cases bit with
  | false => exact branch_executes_false flag _ _ store _ tail 0 status body
  | true => exact branch_executes_true flag _ _ store _ tail 0 status body
def orderFlag (extra : Nat) (first status : Fin (extra+2)) : Routine extra :=
  branchRoutine first (sequence (dropFlag extra status) (pushBit status true)) (negateFlag extra status)
theorem orderFlag_executes (extra : Nat) (first status : Fin (extra+2)) (distinct : first≠status)
    (store : Store extra) (isFirst compared : Bool) (firstTail tail : List Bool)
    (firstValue : store first=isFirst::firstTail) (statusValue : store status=compared::tail) :
    ∃ time ≤ 4, Executes (orderFlag extra first status) store time
      (Function.update (Function.update store first firstTail) status ((isFirst || !compared)::tail)) := by
  let popped:=Function.update store first firstTail
  have statusPopped : popped status=compared::tail := by simpa [popped,Ne.symm distinct] using statusValue
  cases isFirst with
  | false =>
    have body:=negateFlag_executes extra status popped compared tail statusPopped
    exact ⟨3,by omega,branch_executes_false first _ _ store _ firstTail 2 firstValue body⟩
  | true =>
    have dropped:=dropFlag_executes extra status popped compared tail statusPopped
    have pushed:=pushBit_executes status true (Function.update popped status tail)
    simp only [Function.update_self,Function.update_idem] at pushed
    have body:=dropped.sequence pushed
    exact ⟨4,le_rfl,branch_executes_true first _ _ store _ firstTail 3 firstValue body⟩
def incomingOrderRoles (extra : Nat) (w : Fin 7 ↪ Fin (extra+7)) : Fin 6 ↪ Fin (extra+7) :=
  ⟨fun i=>w ⟨i.val,by omega⟩,fun a b h=>Fin.ext (congrArg (fun i : Fin 7=>i.val) (w.injective h))⟩
def incomingOrder (extra : Nat) (w : Fin 7 ↪ Fin (extra+7)) : Routine (extra+5) :=
  sequence (Binary.preservingComparison (extra+1) (incomingOrderRoles extra w))
    (sequence (orderFlag (extra+5) (w 6) (w 2))
      (sequence (ofProgram (combineFlagsProgram (extra+5) (w 2))) (pushBit (w 6) false)))
theorem incomingOrder_executes (extra : Nat) (w : Fin 7 ↪ Fin (extra+7))
    (store : Store (extra+5)) (accepted first : Bool) (tail firstTail : List Bool)
    (status : store (w 2)=accepted::tail) (firstStatus : store (w 6)=first::firstTail)
    (a : store (w 3)=[]) (b : store (w 4)=[]) (c : store (w 5)=[]) :
    ∃ time ≤ 7*((store (w 0)).length+(store (w 1)).length)+20,
      Executes (incomingOrder extra w) store time
        (Function.update (Function.update store (w 2)
          ((accepted && (first || !Binary.compareBits true (store (w 0)) (store (w 1))))::tail))
          (w 6) (false::firstTail)) := by
  have ne (i j : Fin 7) (h : i≠j) : w i≠w j := fun eq=>h (w.injective eq)
  let cmp:=Binary.compareBits true (store (w 0)) (store (w 1))
  let s1:=Function.update store (w 2) (cmp::store (w 2))
  have r1 : Executes (Binary.preservingComparison (extra+1) (incomingOrderRoles extra w)) store
      (Binary.preservingCompareCost (store (w 0)) (store (w 1))) s1 := by
    exact Binary.preservingComparison_executes (extra+1) (incomingOrderRoles extra w) store a b c
  obtain ⟨t2,b2,r2⟩:=orderFlag_executes (extra+5) (w 6) (w 2) (ne 6 2 (by decide))
    s1 first cmp firstTail (store (w 2))
    (by simpa [s1,w.injective.eq_iff] using firstStatus) (by simp [s1])
  let s2:=Function.update (Function.update s1 (w 6) firstTail) (w 2) ((first || !cmp)::store (w 2))
  have r3:=combineFlags_executes (extra+5) (w 2) s2 accepted (first || !cmp) tail (by simp [s2,status])
  let s3:=Function.update s2 (w 2) ((accepted && (first || !cmp))::tail)
  have r4:=pushBit_executes (w 6) false s3
  have final : Function.update s3 (w 6) (false::s3 (w 6))=
      Function.update (Function.update store (w 2) ((accepted && (first || !cmp))::tail))
        (w 6) (false::firstTail) := by
    funext r
    by_cases h : r=w 6
    · subst r; simp [s3,s2,w.injective.eq_iff]
    · by_cases j : r=w 2 <;> simp [s3,s2,s1,h,j]
  rw [final] at r4
  have composed:=r1.sequence (r2.sequence (r3.sequence r4))
  refine ⟨_,?_,composed⟩
  have bound:=Binary.preservingCompareCost_le (store (w 0)) (store (w 1))
  omega
end Counting.StackMachine.EncodingPrograms
end
section
namespace Counting.StackMachine.EncodingPrograms
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
abbrev IncomingWorkspace (extra : Nat) := Fin 10 ↪ Fin (extra+10)
def incomingPairRoles (extra : Nat) (w : IncomingWorkspace extra) : Fin 5 → Fin (extra+10) :=
  fun i=>w (![0,2,3,4,1] i)
def incomingCanonicalRoles (extra : Nat) (w : IncomingWorkspace extra) : Fin 4 ↪ Fin (extra+10) :=
  ⟨fun i=>w (![2,1,5,4] i),fun a b h=>by
    have equal:=w.injective h; fin_cases a <;> fin_cases b <;> simp_all⟩
def incomingBoundRoles (extra : Nat) (w : IncomingWorkspace extra) : Fin 6 ↪ Fin (extra+10) :=
  ⟨fun i=>w (![8,2,1,5,6,4] i),fun a b h=>by
    have equal:=w.injective h; fin_cases a <;> fin_cases b <;> simp_all⟩
def incomingPreviousRoles (extra : Nat) (w : IncomingWorkspace extra) : Fin 7 ↪ Fin (extra+10) :=
  ⟨fun i=>w (![2,7,1,5,6,4,9] i),fun a b h=>by
    have equal:=w.injective h; fin_cases a <;> fin_cases b <;> simp_all⟩
def incomingItem (extra : Nat) (w : IncomingWorkspace extra) : Routine (extra+8) :=
  sequence (pairRoutine (extra+5) (incomingPairRoles extra w))
    (sequence (ofProgram (combineFlagsProgram (extra+8) (w 1)))
      (sequence (canonicalGuard (extra+6) (incomingCanonicalRoles extra w))
        (sequence (positiveGuard (extra+8) (w 3) (w 1))
          (sequence (strictGuard (extra+4) (incomingBoundRoles extra w))
            (sequence (incomingOrder (extra+3) (incomingPreviousRoles extra w))
              (sequence (clear (w 7))
                (sequence (ofProgram (ListPrograms.copyProgram (extra+7) (w 2) (w 7) (w 4)))
                  (clear (w 2)))))))))
def incomingItemStore (extra : Nat) (w : IncomingWorkspace extra) (store : Store (extra+8))
    (accepted first : Bool) (tail firstTail : List Bool) : Store (extra+8) :=
  let parsed:=parsePair (store (w 0))
  Function.update (Function.update (Function.update (Function.update store
    (w 0) parsed.suffix) (w 1)
      ((accepted && incomingPayloadCheck (store (w 8)) (store (w 7)) first parsed)::tail))
    (w 7) parsed.first) (w 9) (false::firstTail)
theorem incomingItem_executes (extra : Nat) (w : IncomingWorkspace extra)
    (store : Store (extra+8)) (accepted first : Bool) (tail firstTail : List Bool)
    (status : store (w 1)=accepted::tail) (firstStatus : store (w 9)=first::firstTail)
    (empty : ∀ i∈({2,3,4,5,6}:Finset (Fin 10)),store (w i)=[]) :
    ∃ time ≤ 100*((store (w 0)).length+(store (w 7)).length+(store (w 8)).length+1),
      Executes (incomingItem extra w) store time (incomingItemStore extra w store accepted first tail firstTail) := by
  have ne (i j : Fin 10) (h : i≠j) : w i≠w j := fun eq=>h (w.injective eq)
  have e (i : Fin 10) (h : i∈({2,3,4,5,6}:Finset (Fin 10))) := empty i h
  let parsed:=parsePair (store (w 0))
  let s1:=Function.update (Function.update (Function.update (Function.update store
    (w 0) parsed.suffix) (w 2) parsed.first) (w 3) parsed.second) (w 1) (parsed.accepted::store (w 1))
  have pairInjective : Function.Injective (incomingPairRoles extra w) := by
    intro a b h
    have equal:=w.injective h
    fin_cases a <;> fin_cases b <;> simp_all [incomingPairRoles]
  obtain ⟨t1,b1,r1⟩:=pair_executes_spec (extra+5) (incomingPairRoles extra w) pairInjective store (e 4 (by decide))
  have result1 : pairExpected (extra+5) (incomingPairRoles extra w) store=s1 := by
    funext r
    by_cases a : r=w 0
    · subst r; simp [pairExpected,incomingPairRoles,s1,parsed,w.injective.eq_iff]
    · by_cases b : r=w 2
      · subst r; simp [pairExpected,incomingPairRoles,s1,parsed,w.injective.eq_iff,e 2 (by decide)]
      · by_cases c : r=w 3
        · subst r; simp [pairExpected,incomingPairRoles,s1,parsed,w.injective.eq_iff,e 3 (by decide)]
        · by_cases d : r=w 4
          · subst r; simp [pairExpected,incomingPairRoles,s1,w.injective.eq_iff,e 4 (by decide)]
          · by_cases f : r=w 1
            · subst r; simp [pairExpected,incomingPairRoles,s1,parsed,w.injective.eq_iff]
            · simp [pairExpected,incomingPairRoles,s1,a,b,c,d,f]
  rw [result1] at r1
  let s2:=Function.update s1 (w 1) ((accepted && parsed.accepted)::tail)
  have r2 : Executes (ofProgram (combineFlagsProgram (extra+8) (w 1))) s1 3 s2 :=
    combineFlags_executes (extra+8) (w 1) s1 accepted parsed.accepted tail (by simp [s1,status])
  let s3:=Function.update s2 (w 1) (((accepted && parsed.accepted) && canonicalPayload parsed.first)::tail)
  have r3 : Executes (canonicalGuard (extra+6) (incomingCanonicalRoles extra w)) s2
      (6*parsed.first.length+9) s3 := by
    have executed:=canonicalGuard_executes (extra+6) (incomingCanonicalRoles extra w) s2
      (accepted && parsed.accepted) tail (by simp [incomingCanonicalRoles,s2])
      (by simp [incomingCanonicalRoles,s2,s1,w.injective.eq_iff,e 5 (by decide)])
      (by simp [incomingCanonicalRoles,s2,s1,w.injective.eq_iff,e 4 (by decide)])
    simpa [incomingCanonicalRoles,s2,s1,w.injective.eq_iff,s3] using executed
  let s4:=Function.update (Function.update s3 (w 3) []) (w 1)
    ((((accepted && parsed.accepted) && canonicalPayload parsed.first) && lastPayloadBit false parsed.second)::tail)
  have r4 : Executes (positiveGuard (extra+8) (w 3) (w 1)) s3 (parsed.second.length+9) s4 := by
    have executed:=positiveGuard_executes (extra+8) (w 3) (w 1) (ne 3 1 (by decide)) s3
      ((accepted && parsed.accepted) && canonicalPayload parsed.first) tail (by simp [s3])
    simpa [s3,s2,s1,w.injective.eq_iff,s4] using executed
  let beforeBound:=((accepted && parsed.accepted) && canonicalPayload parsed.first) && lastPayloadBit false parsed.second
  let s5:=Function.update s4 (w 1)
    ((beforeBound && !Binary.compareBits true (store (w 8)) parsed.first)::tail)
  have r5 : Executes (strictGuard (extra+4) (incomingBoundRoles extra w)) s4
      (Binary.preservingCompareCost (store (w 8)) parsed.first+7) s5 := by
    have executed:=strictGuard_executes (extra+4) (incomingBoundRoles extra w) s4 beforeBound tail
      (by simp [incomingBoundRoles,s4,beforeBound])
      (by simp [incomingBoundRoles,s4,s3,s2,s1,w.injective.eq_iff,e 5 (by decide)])
      (by simp [incomingBoundRoles,s4,s3,s2,s1,w.injective.eq_iff,e 6 (by decide)])
      (by simp [incomingBoundRoles,s4,s3,s2,s1,w.injective.eq_iff,e 4 (by decide)])
    simpa [incomingBoundRoles,s4,s3,s2,s1,w.injective.eq_iff,s5] using executed
  let beforeOrder:=beforeBound && !Binary.compareBits true (store (w 8)) parsed.first
  obtain ⟨t6,b6,r6⟩:=incomingOrder_executes (extra+3) (incomingPreviousRoles extra w) s5 beforeOrder first tail firstTail
    (by simp [incomingPreviousRoles,s5,beforeOrder])
    (by simpa [incomingPreviousRoles,s5,s4,s3,s2,s1,w.injective.eq_iff] using firstStatus)
    (by simp [incomingPreviousRoles,s5,s4,s3,s2,s1,w.injective.eq_iff,e 5 (by decide)])
    (by simp [incomingPreviousRoles,s5,s4,s3,s2,s1,w.injective.eq_iff,e 6 (by decide)])
    (by simp [incomingPreviousRoles,s5,s4,s3,s2,s1,w.injective.eq_iff,e 4 (by decide)])
  let acceptedNext:=beforeOrder && (first || !Binary.compareBits true parsed.first (store (w 7)))
  let s6:=Function.update (Function.update s5 (w 1) (acceptedNext::tail)) (w 9) (false::firstTail)
  have r6' : Executes (incomingOrder (extra+3) (incomingPreviousRoles extra w)) s5 t6 s6 := by
    simpa [incomingPreviousRoles,s5,s4,s3,s2,s1,w.injective.eq_iff,s6,acceptedNext] using r6
  have bound6 : t6≤7*(parsed.first.length+(store (w 7)).length)+20 := by
    simpa [incomingPreviousRoles,s5,s4,s3,s2,s1,w.injective.eq_iff] using b6
  let s7:=Function.update s6 (w 7) []
  have r7 : Executes (clear (w 7)) s6 ((store (w 7)).length+1) s7 := by
    simpa [s6,s5,s4,s3,s2,s1,w.injective.eq_iff,s7] using clear_executes (w 7) s6
  let s8:=Function.update s7 (w 7) parsed.first
  have r8 : Executes (ofProgram (ListPrograms.copyProgram (extra+7) (w 2) (w 7) (w 4)))
      s7 (5*parsed.first.length+2) s8 := by
    have executed:=copy_executes (extra+7) (w 2) (w 7) (w 4) (ne 2 7 (by decide))
      (ne 2 4 (by decide)) (ne 7 4 (by decide)) s7
      (by simp [s7,s6,s5,s4,s3,s2,s1,w.injective.eq_iff,e 4 (by decide)])
    simpa [ListPrograms.copyProgram,s8,s7,s6,s5,s4,s3,s2,s1,w.injective.eq_iff] using executed
  have r9:=clear_executes (w 2) s8
  have current : s8 (w 2)=parsed.first := by simp [s8,s7,s6,s5,s4,s3,s2,s1,w.injective.eq_iff]
  rw [current] at r9
  have final : Function.update s8 (w 2) []=incomingItemStore extra w store accepted first tail firstTail := by
    funext r
    by_cases a : r=w 2
    · subst r; simp [incomingItemStore,w.injective.eq_iff,e 2 (by decide)]
    · by_cases b : r=w 3
      · subst r; simp [s8,s7,s6,s5,s4,incomingItemStore,w.injective.eq_iff,e 3 (by decide)]
      · by_cases c : r=w 7 <;> by_cases d : r=w 9 <;> by_cases f : r=w 1 <;>
          simp [s8,s7,s6,s5,s4,s3,s2,s1,incomingItemStore,parsed,acceptedNext,beforeOrder,beforeBound,
            incomingPayloadCheck,Bool.and_assoc,a,b,c,d,f,w.injective.eq_iff]
  rw [final] at r9
  have composed:=r1.sequence (r2.sequence (r3.sequence (r4.sequence (r5.sequence (r6'.sequence (r7.sequence (r8.sequence r9)))))))
  refine ⟨_,?_,composed⟩
  have parsedBound:=parsePair_length_bound (store (w 0))
  have compareBound:=Binary.preservingCompareCost_le (store (w 8)) parsed.first
  change parsed.first.length+parsed.second.length+parsed.suffix.length≤(store (w 0)).length at parsedBound
  change t1≤6*(store (w 0)).length+13 at b1
  omega
end Counting.StackMachine.EncodingPrograms
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.EncodingPrograms
structure IncomingScanResult where
  suffix : List Bool
  previous : List Bool
  first : Bool
  accepted : Bool
  deriving Repr,DecidableEq
def scanIncoming (bound : List Bool) : Nat → List Bool → List Bool → Bool → Bool → IncomingScanResult
  | 0,input,previous,first,accepted => ⟨input,previous,first,accepted⟩
  | count+1,input,previous,first,accepted =>
      let parsed:=parsePair input
      scanIncoming bound count parsed.suffix parsed.first false
        (accepted && incomingPayloadCheck bound previous first parsed)
def incomingPrevious (previous : List Bool) (first : Bool) : Option Nat :=
  if first then none else some (Encoding.value previous)
theorem incoming_parsePair_accepted (input : List Bool) (accepted : (parsePair input).accepted=true) :
    Encoding.frame (parsePair input).first++Encoding.frame (parsePair input).second++(parsePair input).suffix=input := by
  cases h1 : Encoding.unframe input with
  | none => simp [parsePair,h1] at accepted
  | some pair =>
      rcases pair with ⟨first,rest⟩
      cases h2 : Encoding.unframe rest with
      | none => simp [parsePair,h1,h2] at accepted
      | some pair =>
          rcases pair with ⟨second,suffix⟩
          have a:=Machine.unframe_sound input first rest h1
          have b:=Machine.unframe_sound rest second suffix h2
          simpa [parsePair,h1,h2,List.append_assoc,b] using a.symm
theorem scanIncoming_status (bound : List Bool) (count : Nat) (input previous : List Bool) (first accepted : Bool) :
    (scanIncoming bound count input previous first accepted).accepted=true → accepted=true := by
  induction count generalizing input previous first accepted with
  | zero => exact id
  | succ count ih =>
      intro result
      have h:=ih _ _ _ _ result
      have both : accepted=true ∧ incomingPayloadCheck bound previous first (parsePair input)=true := by
        simpa only [Bool.and_eq_true] using h
      exact both.1
theorem scanIncoming_suffix_le (bound : List Bool) (count : Nat) (input previous : List Bool) (first accepted : Bool) :
    (scanIncoming bound count input previous first accepted).suffix.length≤ input.length := by
  induction count generalizing input previous first accepted with
  | zero => exact le_rfl
  | succ count ih =>
      have h:=ih (parsePair input).suffix (parsePair input).first false
        (accepted && incomingPayloadCheck bound previous first (parsePair input))
      have parsed:=parsePair_length_bound input
      exact h.trans (by omega)
theorem scanIncoming_previous_le (bound : List Bool) (count : Nat) (input previous : List Bool) (first accepted : Bool) :
    (scanIncoming bound count input previous first accepted).previous.length≤ max previous.length input.length := by
  induction count generalizing input previous first accepted with
  | zero => exact Nat.le_max_left _ _
  | succ count ih =>
      have h:=ih (parsePair input).suffix (parsePair input).first false
        (accepted && incomingPayloadCheck bound previous first (parsePair input))
      have parsed:=parsePair_length_bound input
      exact h.trans (by omega)
theorem incomingPayloadCheck_frames (bound previous : List Bool) (first : Bool) (index count : Nat) (suffix : List Bool) :
    incomingPayloadCheck bound previous first
        (parsePair ((Encoding.product Encoding.natural Encoding.natural).encode (index,count)++suffix))=true ↔
      0<count ∧ index<Encoding.value bound ∧ ∀ p∈incomingPrevious previous first,p< index := by
  rw [show (Encoding.product Encoding.natural Encoding.natural).encode (index,count)=
    Encoding.frame index.bits++Encoding.frame count.bits from rfl]
  rw [parsePair_frames,incomingPayloadCheck_iff]
  simp only [Encoding.value_bits,true_and]
  cases first <;> simp [incomingPrevious]
theorem scanIncoming_sound (bound : List Bool) (count : Nat) (input previous : List Bool) (first accepted : Bool)
    (valid : (scanIncoming bound count input previous first accepted).accepted=true) :
    ∃ edges : List (Nat × Nat), edges.length=count ∧
      Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++
        (scanIncoming bound count input previous first accepted).suffix=input ∧
      incomingCheck (Encoding.value bound) (incomingPrevious previous first) edges=true := by
  induction count generalizing input previous first accepted with
  | zero => exact ⟨[],rfl,rfl,rfl⟩
  | succ count ih =>
      let parsed:=parsePair input
      have flags:=scanIncoming_status bound count parsed.suffix parsed.first false
        (accepted && incomingPayloadCheck bound previous first parsed) valid
      have both : accepted=true ∧ incomingPayloadCheck bound previous first parsed=true := by
        simpa only [Bool.and_eq_true] using flags
      have item : incomingPayloadCheck bound previous first parsed=true := both.2
      obtain ⟨framed,indexCanonical,countCanonical,positive,inside,ordered⟩:=
        (incomingPayloadCheck_iff bound previous first parsed).mp item
      obtain ⟨edges,length,split,checks⟩:=ih parsed.suffix parsed.first false _ valid
      let edge:Nat×Nat:=⟨Encoding.value parsed.first,Encoding.value parsed.second⟩
      have pairSplit:=incoming_parsePair_accepted input framed
      have code:(Encoding.product Encoding.natural Encoding.natural).encode edge=
          Encoding.frame parsed.first++Encoding.frame parsed.second := by
        simp only [Encoding.product,Encoding.natural,edge,←indexCanonical,←countCanonical]
      refine ⟨edge::edges,by simp [length],?_,?_⟩
      · simp only [Encoding.sequence,List.append_assoc]
        rw [code,List.append_assoc]
        change Encoding.frame parsed.first++(Encoding.frame parsed.second++
          (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++
          (scanIncoming bound count parsed.suffix parsed.first false
            (accepted && incomingPayloadCheck bound previous first parsed)).suffix))=input
        rw [split]
        simpa only [List.append_assoc] using pairSplit
      · rw [incomingCheck_cons]
        refine ⟨positive,inside,?_,checks⟩
        cases first with
        | false => simpa [incomingPrevious,edge] using ordered
        | true => simp [incomingPrevious]
theorem scanIncoming_complete (bound previous : List Bool) (first : Bool)
    (edges : List (Nat × Nat)) (suffix : List Bool)
    (valid : incomingCheck (Encoding.value bound) (incomingPrevious previous first) edges=true) :
    (scanIncoming bound edges.length
      (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix) previous first true).accepted=true := by
  induction edges generalizing previous first with
  | nil => rfl
  | cons edge edges ih =>
      rcases edge with ⟨index,count⟩
      obtain ⟨positive,inside,ordered,tail⟩:=(incomingCheck_cons _ _ _ _ _).mp valid
      have item:incomingPayloadCheck bound previous first
          (parsePair ((Encoding.product Encoding.natural Encoding.natural).encode (index,count)++
            (Encoding.sequence (Encoding.product Encoding.natural Encoding.natural) edges++suffix)))=true :=
        (incomingPayloadCheck_frames _ _ _ _ _ _).mpr ⟨positive,inside,ordered⟩
      have tail':incomingCheck (Encoding.value bound) (incomingPrevious index.bits false) edges=true := by
        simpa only [incomingPrevious,Bool.false_eq_true,↓reduceIte,Encoding.value_bits] using tail
      have rest:=ih index.bits false tail'
      simp only [Encoding.sequence,List.length_cons,scanIncoming,List.append_assoc,item,Bool.true_and]
      simpa only [Encoding.product,Encoding.natural,parsePair_frames] using rest
end Counting.StackMachine.EncodingPrograms
end


