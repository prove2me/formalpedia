-- Prove2me | Definitions.hex_56.hex_e6.Def_ADDN_A01_000
-- name    : ADDN_A01_000
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T15:34:04.031497+00:00
-- url     : https://prove2.me/theorems/56e664d4-482c-5ea0-8c0a-1d8e9c8eb9d4
-- title:
--   ADDN library part A01_000
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagSyntaxGate`, `Counting.StackDagValidator`, `Counting.StackAuditPrefixValidate`, `Counting.AuditPrefixSpec`, `Counting.StackAuditPrefixOpening`, `Counting.StackAuditPropagationInputRead`, `Counting.StackAuditPropagationZero`, `Counting.StackAuditPropagationInput`, `Counting.StackAuditPropagationRounds`, `Counting.StackAuditPrefixCountPositive`, `Counting.StackAuditPrefixCountClassify`, `Counting.StackAuditPrefixChildFlags`, `Counting.StackAuditPrefixParent`, `Counting.StackAuditPrefixChildSelect`, `Counting.StackAuditPrefixSave`, `Counting.StackAuditPrefixSaveConditional`, `Counting.StackNaturalCallRelocate`, `Counting.TimingProtocolTransport` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_P02_03`, `Definitions.Def_ADDN_P03_01`, `Definitions.Def_ADDN_Q01_02`, `Definitions.Def_ADDN_Q01_03`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ca.hex_be.Def_ADDN_P02_03
import Definitions.hex_3f.hex_37.Def_ADDN_P03_01
import Definitions.hex_21.hex_c2.Def_ADDN_Q01_02
import Definitions.hex_f1.hex_41.Def_ADDN_Q01_03

section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def syntaxRoles : Fin 17 ↪ Fin 37 where
  toFun r:=⟨r.val,by omega⟩
  inj':=by intro a b same;apply Fin.ext;exact congrArg (fun r:Fin 37=>r.val) same
def syntaxGate : Routine 35:=mapRegisters syntaxRoles (isolate DagParser.vista.recognition)
def validatorStart (input : List Bool) : Store 35:=Function.update (validatorStore input []) 0 input
theorem syntaxGate_executes (input : List Bool) :
    ∃ time ≤ 70500*(input.length+1)^4,
      Executes syntaxGate (validatorStart input) time
        (validatorStore input [(Encoding.vista.decodeExact input).isSome]):=by
  obtain ⟨time,bound,ran⟩:=isolate_executes DagParser.vista.recognition
    (fun input=>[(Encoding.vista.decodeExact input).isSome]) (Complexity.polynomial 3910 4)
    DagParser.vista_serialization_computes input
  have moved : Executes syntaxGate (validatorStart input) time
      (validatorStore input [(Encoding.vista.decodeExact input).isSome]):=by
    apply relocate_executes_frame (isolate DagParser.vista.recognition) syntaxRoles (validatorStart input)
      (validatorStore input [(Encoding.vista.decodeExact input).isSome])
      (inputStore 15 input) (outputStore 15 [(Encoding.vista.decodeExact input).isSome]) time _ _ _ ran
    · funext r;fin_cases r <;> simp [validatorStart,validatorStore,inputStore,syntaxRoles]
    · intro r;fin_cases r <;> simp [validatorStore,outputStore,syntaxRoles]
    · intro r outside
      have n0 : r≠0:=by intro same;subst r;exact outside 0 rfl
      have n1 : r≠1:=by intro same;subst r;exact outside 1 rfl
      simp [validatorStart,validatorStore,n0,n1]
  have linear:=Nat.le_self_pow (by decide : 4≠0) (input.length+1)
  change time≤18*(3910*(input.length+1)^4+input.length+3) at bound
  exact ⟨time,by omega,moved⟩
def semanticOnValid : Routine 35:=sequence (pushBit 1 true) semanticRoutine
theorem semanticOnValid_executes (vista : Executable.Vista) :
    ∃ time ≤ 224000010*((Encoding.vista.encode vista).length+1)^6,
      Executes semanticOnValid (validatorStore (Encoding.vista.encode vista) []) time
        (validatorStore (Encoding.vista.encode vista) [vista.valid]):=by
  have starting:=pushBit_executes (1:Fin 37) true (validatorStore (Encoding.vista.encode vista) [])
  have initial : Function.update (validatorStore (Encoding.vista.encode vista) []) 1
      (true::validatorStore (Encoding.vista.encode vista) [] 1)=validatorStore (Encoding.vista.encode vista) [true]:=by
    funext r
    by_cases same : r=1 <;> simp [validatorStore,same]
  rw [initial] at starting
  obtain ⟨time,bound,ran⟩:=semanticRoutine_executes vista true []
  simp only [Bool.true_and] at ran
  have one : 1≤((Encoding.vista.encode vista).length+1)^6:=Nat.one_le_pow _ _ (by omega)
  exact ⟨1+1+time,by omega,starting.sequence ran⟩
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.DagValidation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def validWord (input : List Bool) : Bool:=
  ((Encoding.vista.decodeExact input).map Executable.Vista.valid).getD false
def validationRoutine : Routine 35:=sequence (ofProgram (ListPrograms.copyProgram 34 0 35 36))
  (sequence syntaxGate (sequence (branchRoutine 1 semanticOnValid (pushBit 1 false)) (clear 35)))
def validationProgram : Program:=validationRoutine.program
theorem validatorStore_update_flags (input before after : List Bool) :
    Function.update (validatorStore input before) 1 after=validatorStore input after:=by
  funext r
  by_cases same : r=1 <;> simp [validatorStore,same]
theorem validationBranch_executes (input : List Bool) :
    ∃ time ≤ 224000020*(input.length+1)^6,
      Executes (branchRoutine 1 semanticOnValid (pushBit 1 false))
        (validatorStore input [(Encoding.vista.decodeExact input).isSome]) time (validatorStore input [validWord input]):=by
  cases decoded:Encoding.vista.decodeExact input with
  | none=>
    have pushing:=pushBit_executes (1:Fin 37) false (validatorStore input [])
    have empty : validatorStore input [] 1=[]:=by simp [validatorStore]
    rw [empty,validatorStore_update_flags] at pushing
    have branch:=branch_executes_false (1:Fin 37) semanticOnValid (pushBit 1 false)
      (validatorStore input [false]) (validatorStore input [false]) [] 1 (by simp [validatorStore])
      (by simpa only [validatorStore_update_flags] using pushing)
    refine ⟨2,by have:=Nat.one_le_pow 6 (input.length+1) (by omega);omega,?_⟩
    simpa only [decoded,Option.isSome_none,validWord,Option.map_none,Option.getD_none] using branch
  | some vista=>
    have encoded : Encoding.vista.encode vista=input:=(Encoding.Codec.decodeExact_iff _ input vista).mp decoded
    obtain ⟨time,bound,ran⟩:=semanticOnValid_executes vista
    rw [encoded] at bound ran
    have branch:=branch_executes_true (1:Fin 37) semanticOnValid (pushBit 1 false)
      (validatorStore input [true]) (validatorStore input [vista.valid]) [] time (by simp [validatorStore])
      (by simpa only [validatorStore_update_flags] using ran)
    refine ⟨1+time,by have:=Nat.one_le_pow 6 (input.length+1) (by omega);omega,?_⟩
    simpa only [decoded,Option.isSome_some,validWord,Option.map_some,Option.getD_some] using branch
theorem validation_executes (input : List Bool) :
    ∃ time ≤ 225000000*(input.length+1)^6,
      Executes validationRoutine (inputStore 35 input) time (outputStore 35 [validWord input]):=by
  have copying:=copy_executes 34 0 35 36 (by decide) (by decide) (by decide) (inputStore 35 input)
    (by simp [inputStore])
  have initialSource : inputStore 35 input 0=input:=by simp [inputStore]
  have initialTarget : inputStore 35 input 35=[]:=by simp [inputStore]
  rw [initialSource,initialTarget,List.append_nil] at copying
  have start : Function.update (inputStore 35 input) 35 input=validatorStart input:=by
    funext r
    by_cases r0 : r=0 <;> by_cases r35 : r=35 <;> simp [validatorStart,validatorStore,inputStore,r0,r35]
  rw [start] at copying
  obtain ⟨syntaxTime,syntaxBound,syntaxRun⟩:=syntaxGate_executes input
  obtain ⟨branchTime,branchBound,branchRun⟩:=validationBranch_executes input
  have clearing:=clear_executes (35:Fin 37) (validatorStore input [validWord input])
  have backup : validatorStore input [validWord input] 35=input:=by simp [validatorStore]
  rw [backup] at clearing
  have final : Function.update (validatorStore input [validWord input]) 35 []=outputStore 35 [validWord input]:=by
    funext r
    by_cases r1 : r=1 <;> by_cases r35 : r=35 <;> simp [validatorStore,outputStore,r1,r35]
  rw [final] at clearing
  have fourth : (input.length+1)^4≤(input.length+1)^6:=Nat.pow_le_pow_right (by omega) (by decide)
  have linear:=Nat.le_self_pow (by decide : 6≠0) (input.length+1)
  exact ⟨5*input.length+2+1+(syntaxTime+1+(branchTime+1+(input.length+1))),by omega,
    copying.sequence (syntaxRun.sequence (branchRun.sequence clearing))⟩
theorem validation_computes : ComputesIn validationProgram (fun input=>[validWord input])
    (Complexity.polynomial 225000000 6):=by
  intro input
  obtain ⟨time,bound,finish,ran,halted,result⟩:=validation_executes input
  refine ⟨time,finish,bound,⟨ran,halted⟩,?_⟩
  rw [result]
  simp [outputStore]
theorem validation_computesCleanIn : Complexity.ComputesCleanIn (Compiler.compile validationProgram)
    (fun input=>[validWord input]) (Complexity.polynomial (20*(225000040)^2) 14):=by
  exact Compiler.computesCleanIn_polynomial 225000000 6 validation_computes
@[simp] theorem validWord_encoded (vista : Executable.Vista) : validWord (Encoding.vista.encode vista)=vista.valid:=by
  have decoded : Encoding.vista.decodeExact (Encoding.vista.encode vista)=some vista:=
    (Encoding.Codec.decodeExact_iff _ _ vista).mpr rfl
  simp only [validWord,decoded,Option.map_some,Option.getD_some]
theorem validWord_true_iff (input : List Bool) : validWord input=true ↔
    ∃ vista,Encoding.vista.encode vista=input ∧ vista.valid=true:=by
  cases decoded:Encoding.vista.decodeExact input with
  | none=>
    simp only [validWord,decoded,Option.map_none,Option.getD_none,Bool.false_eq_true,false_iff,not_exists,not_and]
    intro vista encoded
    have someDecode:=(Encoding.Codec.decodeExact_iff _ _ vista).mpr encoded
    rw [decoded] at someDecode
    contradiction
  | some vista=>
    have encoded:=(Encoding.Codec.decodeExact_iff _ _ vista).mp decoded
    simp only [validWord,decoded,Option.map_some,Option.getD_some]
    constructor
    · intro valid;exact ⟨vista,encoded,valid⟩
    · rintro ⟨other,otherEncoded,valid⟩
      have same : other=vista:=Encoding.vista.injective (otherEncoded.trans encoded.symm)
      simpa only [same] using valid
end Counting.StackMachine.DagValidation
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def validatorRoles : Fin 37 ↪ Fin 52 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 52=>r.val) equal)⟩
abbrev validateStored : Routine 50 := sequence (ofProgram (ListPrograms.copyProgram 49 40 0 51))
  (relocate DagValidation.validationRoutine validatorRoles)
theorem validateStored_executes (vista : Executable.Vista) (leaders candidate last : List Bool) :
    ∃ time ≤ 226000000*((Encoding.vista.encode vista).length+1)^6,
      Executes validateStored (inputFile [] leaders candidate last (Encoding.vista.encode vista)) time
        (Function.update (inputFile [] leaders candidate last (Encoding.vista.encode vista)) 1 [vista.valid]) := by
  let code:=Encoding.vista.encode vista
  let store:=inputFile [] leaders candidate last code
  have a:=copy_executes 49 (40:Fin 52) 0 51 (by decide) (by decide) (by decide) store rfl
  have source : store 40=code := rfl
  have target : store 0=[] := rfl
  rw [source,target,List.append_nil] at a
  let copied:=Function.update store 0 code
  obtain ⟨time,bound,run⟩:=DagValidation.validation_executes code
  rw [DagValidation.validWord_encoded] at run
  have projected : copied ∘ validatorRoles=inputStore 35 code := by
    funext r;fin_cases r <;> simp [copied,store,inputFile,validatorRoles,inputStore]
  let result:=Function.update store 1 [vista.valid]
  have b : Executes (relocate DagValidation.validationRoutine validatorRoles) copied time result := by
    apply relocate_executes_frame DagValidation.validationRoutine validatorRoles copied result
      (inputStore 35 code) (outputStore 35 [vista.valid]) time projected _ _ run
    · intro r;fin_cases r <;> simp [result,store,inputFile,validatorRoles,outputStore]
    · intro r outside
      have n0 : r≠0 := by intro equal;subst r;exact outside 0 rfl
      have n1 : r≠1 := by intro equal;subst r;exact outside 1 rfl
      simp [result,copied,n0,n1]
  refine ⟨_,?_,a.sequence b⟩
  have linear : code.length+1 ≤ (code.length+1)^6 := Nat.le_self_pow (by decide) _
  change 5*code.length+2+1+time ≤ 226000000*(code.length+1)^6
  omega
abbrev prepareValidated : Routine 50 := sequence readInput validateStored
theorem prepareValidated_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time ≤ 227000000*((inputWord vista leaders candidate last).length+1)^6,
      Executes prepareValidated (inputStore 50 (inputWord vista leaders candidate last)) time
        (Function.update (inputFile [] leaders.bits candidate.bits last.bits (Encoding.vista.encode vista))
          1 [vista.valid]) := by
  obtain ⟨inputTime,inputBound,a⟩:=readInput_executes vista leaders candidate last
  obtain ⟨validationTime,validationBound,b⟩:=validateStored_executes vista leaders.bits candidate.bits last.bits
  refine ⟨_,?_,a.sequence b⟩
  have codeLength : (Encoding.vista.encode vista).length ≤ (inputWord vista leaders candidate last).length := by
    rw [inputWord_length]
    omega
  let L:=(inputWord vista leaders candidate last).length+1
  have positive : 1 ≤ L := by dsimp only [L];omega
  have inputRaised : inputTime ≤ 100*L^6 := inputBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by decide)))
  have validationRaised : validationTime ≤ 226000000*L^6 := validationBound.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by dsimp only [L];omega) 6))
  have one : 1 ≤ L^6 := Nat.one_le_pow _ _ positive
  change inputTime+1+validationTime ≤ 227000000*L^6
  omega
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPrefix
open Executable
def childrenPresent (vista : Vista) (level : Nat) : Bool :=
  (List.range vista.nodes.size).all (fun parent=>
    if (vista.node parent).level=level then
      decide (0<countRange vista .child (level+1) (parent+1) 0 vista.nodes.size) else true)
def countFlat (vista : Vista) (level : Nat) : Bool :=
  decide (0<level) && decide (0<countRange vista .level (level-1) 0 0 vista.nodes.size) &&
    (List.range vista.nodes.size).all (fun parent=>
      if (vista.node parent).level=level-1 then
        decide (countRange vista .child level (parent+1) 0 vista.nodes.size=1) else true)
theorem childrenPresent_eq (vista : Vista) (level : Nat) :
    childrenPresent vista level=
      (levelNodes vista level).all (fun i=>!(children vista i (level+1)).isEmpty) := by
  simp only [childrenPresent,levelNodes,List.all_filter]
  apply congrArg (fun predicate : Nat→Bool=>(List.range vista.nodes.size).all predicate)
  funext parent
  rw [countRange_full_children]
  by_cases selected : (vista.node parent).level=level
  · apply Bool.eq_iff_iff.mpr
    simp [selected,Nat.pos_iff_ne_zero]
  · simp [selected]
theorem countFlat_eq (vista : Vista) (level : Nat) : countFlat vista level=flat vista level := by
  simp only [countFlat,countRange_full_level,flat]
  have nonempty : decide (0<(levelNodes vista (level-1)).length)=
      !(levelNodes vista (level-1)).isEmpty := by
    apply Bool.eq_iff_iff.mpr
    simp [Nat.pos_iff_ne_zero]
  rw [nonempty]
  congr 1
  simp only [levelNodes,List.all_filter]
  apply congrArg (fun predicate : Nat→Bool=>(List.range vista.nodes.size).all predicate)
  funext parent
  rw [countRange_full_children]
  by_cases selected : (vista.node parent).level=level-1 <;>
    apply Bool.eq_iff_iff.mpr <;> simp [selected]
def openingAccepted (vista : Vista) (leaders candidate last : Nat) : Bool :=
  vista.valid && decide (0<leaders) && decide (leaders≤ candidate) &&
    decide (0<last) && decide (last≤(vista.node vista.bottom).level)
def countsPrefix? (vista : Vista) (candidate last : Nat) : Option Nat := do
  if countRange vista .leader 0 0 0 vista.nodes.size=0 then none else do
    if !(List.range (last+1)).all (fun level=>
        countRange vista .level level 0 0 vista.nodes.size≤ candidate) then none else do
      if !(List.range last).all (childrenPresent vista) then none else
        ((List.range (last+1)).reverse).find? (countFlat vista)
theorem auditPrefix_eq_counts (vista : Vista) (leaders candidate last : Nat) :
    auditPrefix? vista leaders candidate last=
      if openingAccepted vista leaders candidate last then countsPrefix? vista candidate last else none := by
  have first : (!vista.valid || leaders==0 || candidate<leaders || last==0 ||
      (vista.node vista.bottom).level<last)=!openingAccepted vista leaders candidate last := by
    apply Bool.eq_iff_iff.mpr
    simp [openingAccepted]
  have leader : (countRange vista .leader 0 0 0 vista.nodes.size=0) ↔
      (!(levelNodes vista 0).any (fun i=>(vista.node i).leader))=true := by
    have positive:=countRange_leader_positive vista 0 0
    cases seen:(levelNodes vista 0).any (fun i=>(vista.node i).leader) with
    | false=>
      have zero : countRange vista .leader 0 0 0 vista.nodes.size=0 := by
        rw [seen] at positive
        simp only [Bool.false_eq_true,iff_false] at positive
        omega
      simp [zero]
    | true=>
      have nonzero : countRange vista .leader 0 0 0 vista.nodes.size≠0 := Nat.ne_of_gt (positive.mpr seen)
      simp [nonzero]
  have flatPred : countFlat vista=flat vista := funext (countFlat_eq vista)
  have childPred : childrenPresent vista=fun r=>(levelNodes vista r).all
      (fun i=>!(children vista i (r+1)).isEmpty) := funext (childrenPresent_eq vista)
  simp only [auditPrefix?,first,countsPrefix?,countRange_full_level,flatPred,childPred,leader]
  cases openingAccepted vista leaders candidate last <;> rfl
theorem openingAccepted_bounds (vista : Vista) (leaders candidate last : Nat)
    (accepted : openingAccepted vista leaders candidate last=true) :
    vista.valid=true ∧ 0<leaders ∧ leaders≤ candidate ∧ 0<last ∧
      last≤(vista.node vista.bottom).level ∧ last+1≤ vista.nodes.size := by
  simp only [openingAccepted,Bool.and_eq_true,decide_eq_true_eq] at accepted
  obtain ⟨⟨⟨⟨valid,positive⟩,candidateBound⟩,lastPositive⟩,depth⟩:=accepted
  have bounded:=RealizabilityVerifier.valid_depth_lt_size vista valid
  exact ⟨valid,positive,candidateBound,lastPositive,depth,by omega⟩
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
def openingFile (vista : Executable.Vista) (leaders candidate last : Nat) (accepted : Bool) : Store 50 :=
  Function.update (tableFile (inputFile [] leaders.bits candidate.bits last.bits (Encoding.vista.encode vista)) vista)
    1 [accepted]
abbrev validDepthBranch : Routine 50 := sequence (pushBit 1 true) checkDepth
abbrev guardedDepth : Routine 50 := branchRoutine 1 validDepthBranch (pushBit 1 false)
abbrev opening : Routine 50 := sequence prepareValidated
  (sequence labelGuards (sequence prepareTable guardedDepth))
theorem opening_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time ≤ 230000000*((inputWord vista leaders candidate last).length+1)^6,
      Executes opening (inputStore 50 (inputWord vista leaders candidate last)) time
        (openingFile vista leaders candidate last (openingAccepted vista leaders candidate last)) := by
  let raw:=inputFile [] leaders.bits candidate.bits last.bits (Encoding.vista.encode vista)
  let validated:=Function.update raw 1 [vista.valid]
  obtain ⟨validateTime,validateBound,a⟩:=prepareValidated_executes vista leaders candidate last
  change Executes prepareValidated _ validateTime validated at a
  obtain ⟨labelTime,labelBound,b⟩:=labelGuards_executes validated leaders candidate last
    (by simp [validated,raw,inputFile]) (by simp [validated,raw,inputFile])
    (by simp [validated,raw,inputFile]) (by simp [validated,raw,inputFile])
    (by simp [validated,raw,inputFile]) (by simp [validated,raw,inputFile])
    vista.valid [] (by simp [validated])
  let accepted:=((vista.valid && decide (0<leaders)) && decide (leaders≤ candidate)) && decide (0<last)
  let checked:=Function.update raw 1 [accepted]
  have bResult : Function.update validated 1 [accepted]=checked := by simp [validated,checked]
  rw [bResult] at b
  obtain ⟨tableTime,tableBound,c⟩:=prepareTable_executes checked vista
    (by simp [checked,raw,inputFile]) accepted [] (by simp [checked])
    (by simp [checked,raw,inputFile]) (by simp [checked,raw,inputFile]) (by
      intro i member;fin_cases i <;> simp_all [checked,raw,inputFile,tableHeaderRoles])
  let prepared:=openingFile vista leaders candidate last accepted
  have cResult : tableFile checked vista=prepared := by
    funext r
    by_cases a:r=1 <;> by_cases b:r=17 <;> by_cases c:r=20 <;>
      simp [tableFile,checked,prepared,openingFile,raw,a,b,c]
  rw [cResult] at c
  let L:=(inputWord vista leaders candidate last).length+1
  have length:=inputWord_length vista leaders candidate last
  have positive : 1≤ L := by dsimp only [L];omega
  have linear : L≤ L^6 := Nat.le_self_pow (by decide) _
  have one : 1≤ L^6 := Nat.one_le_pow _ _ positive
  have tableLimit : tableTime≤2000*L^6 := tableBound.trans
    (Nat.mul_le_mul_left 2000 ((Nat.pow_le_pow_left (by dsimp only [L];omega) 3).trans
      (Nat.pow_le_pow_right positive (by decide))))
  have labels : labelTime≤50*L^6 := by
    have labelLength : leaders.size+candidate.size≤ L := by dsimp only [L];omega
    omega
  change validateTime≤227000000*L^6 at validateBound
  cases acceptedEq:accepted with
  | false=>
    have outcome : openingAccepted vista leaders candidate last=false := by
      change (accepted && decide (last≤(vista.node vista.bottom).level))=false
      rw [acceptedEq];rfl
    have flag : prepared 1=[false] := by simp [prepared,openingFile,acceptedEq]
    have push:=pushBit_executes (1:Fin 52) false (Function.update prepared 1 [])
    have restored : Function.update (Function.update prepared 1 []) 1
        (false::Function.update prepared 1 [] 1)=prepared := by
      simp only [Function.update_self,Function.update_idem]
      rw [←flag,Function.update_eq_self]
    rw [restored] at push
    have d:=branch_executes_false (1:Fin 52) validDepthBranch (pushBit 1 false) prepared prepared [] 1 flag push
    have final : prepared=openingFile vista leaders candidate last (openingAccepted vista leaders candidate last) := by
      simp [prepared,acceptedEq,outcome]
    refine ⟨validateTime+1+(labelTime+1+(tableTime+1+(1+1))),?_,?_⟩
    · change validateTime+1+(labelTime+1+(tableTime+1+(1+1)))≤230000000*L^6
      omega
    · simpa only [final] using a.sequence (b.sequence (c.sequence d))
  | true=>
    have valid:vista.valid=true := by
      dsimp only [accepted] at acceptedEq
      simp only [Bool.and_eq_true,decide_eq_true_eq] at acceptedEq
      exact acceptedEq.1.1.1
    have flag : prepared 1=[true] := by simp [prepared,openingFile,acceptedEq]
    have push:=pushBit_executes (1:Fin 52) true (Function.update prepared 1 [])
    have restored : Function.update (Function.update prepared 1 []) 1
        (true::Function.update prepared 1 [] 1)=prepared := by
      simp only [Function.update_self,Function.update_idem]
      rw [←flag,Function.update_eq_self]
    rw [restored] at push
    obtain ⟨depthTime,depthBound,read⟩:=checkDepth_executes prepared vista valid true [] flag
      (by intro r small different;fin_cases r <;> simp_all [prepared,openingFile,tableFile,inputFile])
      (by simp [prepared,openingFile,tableFile,inputFile])
      (by simp [prepared,openingFile,tableFile,inputFile])
      (by simp [prepared,openingFile,tableFile,inputFile])
      (Encoding.natural.encode vista.bottom) (by simp [prepared,openingFile,tableFile])
      (by simp [prepared,openingFile,tableFile]) last (by simp [prepared,openingFile,tableFile,inputFile])
    have final : Function.update prepared 1 [true && decide (last≤(vista.node vista.bottom).level)]=
        openingFile vista leaders candidate last (openingAccepted vista leaders candidate last) := by
      have outcome : openingAccepted vista leaders candidate last=decide (last≤(vista.node vista.bottom).level) := by
        change (accepted && decide (last≤(vista.node vista.bottom).level))=_
        rw [acceptedEq];rfl
      simp [prepared,openingFile,outcome]
    rw [final] at read
    have d:=branch_executes_true (1:Fin 52) validDepthBranch (pushBit 1 false) prepared _ []
      (1+1+depthTime) flag (push.sequence read)
    have tableSize : (prepared 17).length≤(Encoding.vista.encode vista).length := by
      change (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom).length≤
        (Encoding.natural.encode vista.nodes.size++Encoding.sequence Encoding.node vista.nodes.toList++
          Encoding.natural.encode vista.bottom).length
      simp only [List.length_append]
      omega
    have depthLimit : depthTime≤10000*L^6 := depthBound.trans
      (Nat.mul_le_mul_left 10000 ((Nat.pow_le_pow_left (by dsimp only [L];omega) 4).trans
        (Nat.pow_le_pow_right positive (by decide))))
    refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
    change validateTime+1+(labelTime+1+(tableTime+1+(1+(1+1+depthTime))))≤230000000*L^6
    omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def propagationInputCodec : Encoding.Codec (Nat×Executable.Vista×Array Nat) :=
  Encoding.product Encoding.natural
    (Encoding.product (Encoding.framed Encoding.vista) (Encoding.array Encoding.natural))
def propagationInputWord (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) : List Bool :=
  propagationInputCodec.encode (anchor,vista,values)
def propagationInputFile (input anchor code values header : List Bool) : Store 42 :=
  fun r=>if r=0 then input else if r=42 then anchor else if r=34 then code
    else if r=36 then values else if r=2 then header else []
abbrev readPropagationInput : Routine 42 := sequence (ofProgram (unframeProgram 41 0 42 43))
  (sequence (ofProgram (unframeProgram 41 0 34 43))
    (sequence (ofProgram (unframeProgram 41 0 2 43))
      (sequence (clear 2) (move 41 0 36 43))))
theorem readPropagationInput_executes (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) :
    ∃ time ≤ 100*((propagationInputWord anchor vista values).length+1)^2,
      Executes readPropagationInput
        (propagationInputFile (propagationInputWord anchor vista values) [] [] [] []) time
        (propagationInputFile [] anchor.bits (Encoding.vista.encode vista)
          (Encoding.sequence Encoding.natural values.toList) []) := by
  let code:=Encoding.vista.encode vista
  let payload:=Encoding.sequence Encoding.natural values.toList
  let arrayWord:=(Encoding.array Encoding.natural).encode values
  let initial:=propagationInputFile (propagationInputWord anchor vista values) [] [] [] []
  let first:=propagationInputFile (Encoding.frame code++arrayWord) anchor.bits [] [] []
  have a:=unframe_canonical_executes 41 (0:Fin 44) 42 43 (by decide) (by decide) (by decide)
    initial anchor.bits (Encoding.frame code++arrayWord) rfl rfl
  have aResult : Function.update (Function.update initial 0 (Encoding.frame code++arrayWord)) 42
      (anchor.bits++initial 42)=first := by
    funext r;fin_cases r <;> simp [initial,first,propagationInputFile]
  rw [aResult] at a
  let second:=propagationInputFile arrayWord anchor.bits code [] []
  have b:=unframe_canonical_executes 41 (0:Fin 44) 34 43 (by decide) (by decide) (by decide)
    first code arrayWord rfl rfl
  have bResult : Function.update (Function.update first 0 arrayWord) 34 (code++first 34)=second := by
    funext r;fin_cases r <;> simp [first,second,propagationInputFile]
  rw [bResult] at b
  let third:=propagationInputFile payload anchor.bits code [] values.size.bits
  have c:=unframe_canonical_executes 41 (0:Fin 44) 2 43 (by decide) (by decide) (by decide)
    second values.size.bits payload (by
      simp only [second,propagationInputFile,ite_true]
      simp only [arrayWord,Encoding.array,Encoding.transport,Encoding.list,
        Encoding.natural,Array.length_toList,payload]) rfl
  have cResult : Function.update (Function.update second 0 payload) 2 (values.size.bits++second 2)=third := by
    funext r;fin_cases r <;> simp [second,third,propagationInputFile]
  rw [cResult] at c
  let cleared:=propagationInputFile payload anchor.bits code [] []
  have d:=clear_executes (2:Fin 44) third
  have dResult : Function.update third 2 []=cleared := by
    funext r;fin_cases r <;> simp [third,cleared,propagationInputFile]
  rw [dResult] at d
  change Executes _ third (values.size.bits.length+1) cleared at d
  have e:=move_executes 41 (0:Fin 44) 36 43 (by decide) (by decide) (by decide) cleared rfl
  have eResult : Function.update (Function.update cleared 36 (cleared 0++cleared 36)) 0 []=
      propagationInputFile [] anchor.bits code payload [] := by
    funext r;fin_cases r <;> simp [cleared,propagationInputFile]
  rw [eResult] at e
  change Executes _ cleared (6*payload.length+4) _ at e
  have inputLength : (propagationInputWord anchor vista values).length=
      2*anchor.size+1+(2*code.length+1)+(2*values.size.size+1)+payload.length := by
    simp only [propagationInputWord,propagationInputCodec,Encoding.product,Encoding.framed,
      List.length_append,Encoding.natural_length,Encoding.frame_length,
      Encoding.array,Encoding.transport,Encoding.list,Array.length_toList,code,payload]
    omega
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  simp only [Encoding.bits_length]
  have linear : (propagationInputWord anchor vista values).length+1 ≤
      ((propagationInputWord anchor vista values).length+1)^2 := Nat.le_self_pow (by decide) _
  omega
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
private theorem zero_sequence (n : Nat) :
    Encoding.sequence Encoding.natural (List.replicate n 0)=List.replicate n false := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.replicate_succ,Encoding.sequence,ih]
    rfl
theorem zero_array_word (n : Nat) :
    (Encoding.array Encoding.natural).encode (Array.replicate n 0)=
      Encoding.natural.encode n++List.replicate n false := by
  simp only [Encoding.array,Encoding.transport,Array.toList_replicate,Encoding.list,List.length_replicate,zero_sequence]
abbrev zeroArray : Routine 4 := sequence (ofProgram (ListPrograms.copyProgram 3 0 2 4))
  (sequence (repeatBit 2 5 false)
    (sequence (ofProgram (ListPrograms.copyProgram 3 0 2 4))
      (sequence (ofProgram (Unary.toBinaryProgram 3 2 3 4))
        (sequence (frameRoutine 3 3 5 4) (move 3 5 1 4)))))
theorem zeroArray_executes (store : Store 4) (n : Nat)
    (source : store 0=List.replicate n true)
    (empty : ∀ i : Fin 6,i≠0 → store i=[]) :
    ∃ time ≤ 80*(n+1)^2,
      Executes zeroArray store time
        (Function.update store 1 ((Encoding.array Encoding.natural).encode (Array.replicate n 0))) := by
  have a := copy_executes 3 (0:Fin 6) 2 4 (by decide) (by decide) (by decide) store (empty _ (by decide))
  rw [source,empty 2 (by decide),List.append_nil,List.length_replicate] at a
  let copied := Function.update store 2 (List.replicate n true)
  have b := repeatBit_executes (2:Fin 6) 5 false (by decide) copied
  have input : copied 2=List.replicate n true := by simp [copied]
  rw [input,List.length_replicate] at b
  let zeros := Function.update store 5 (List.replicate n false)
  have bs : Function.update (Function.update copied 2 []) 5
      (List.replicate n false++copied 5)=zeros := by
    have restored : Function.update copied 2 []=store := by
      simp only [copied,Function.update_idem]
      rw [←empty 2 (by decide),Function.update_eq_self]
    rw [restored]
    simp [copied,zeros,empty]
  rw [bs] at b
  have c := copy_executes 3 (0:Fin 6) 2 4 (by decide) (by decide) (by decide) zeros (by simp [zeros,empty])
  have zerosSource : zeros 0=List.replicate n true := by simp [zeros,source]
  have zerosTarget : zeros 2=[] := by simp [zeros,empty]
  rw [zerosSource,zerosTarget,List.append_nil,List.length_replicate] at c
  let counted := Function.update zeros 2 (List.replicate n true)
  obtain ⟨binaryTime,binaryBound,d⟩ := toBinary_executes 3 (2:Fin 6) 3 4
    (by decide) (by decide) (by decide) counted 0 (by simp [counted,zeros,empty]) (by simp [counted,zeros,empty])
  have countAt : counted 2=List.replicate n true := by simp [counted]
  rw [countAt,List.length_replicate,Nat.zero_add] at d binaryBound
  let binary := Function.update zeros 3 n.bits
  have ds : Function.update (Function.update counted 2 []) 3 n.bits=binary := by
    have restored : Function.update counted 2 []=zeros := by
      simp only [counted,Function.update_idem]
      rw [←zerosTarget,Function.update_eq_self]
    rw [restored]
  rw [ds] at d
  have e := frame_executes_updates 3 (3:Fin 6) 5 4 (by decide) (by decide) (by decide) binary (by simp [binary,zeros,empty])
  let word := (Encoding.array Encoding.natural).encode (Array.replicate n 0)
  let framed := Function.update store 5 word
  have es : Function.update (Function.update binary 3 []) 5 (Encoding.frame (binary 3)++binary 5)=framed := by
    have restored : Function.update binary 3 []=zeros := by
      simp only [binary,Function.update_idem]
      have z3 : zeros 3=[] := by simp [zeros,empty]
      rw [←z3,Function.update_eq_self]
    rw [restored]
    simp [binary,zeros,framed,word,zero_array_word,Encoding.natural]
  rw [es] at e
  change Executes _ _ (5*n.bits.length+4) _ at e
  have f := move_executes 3 (5:Fin 6) 1 4 (by decide) (by decide) (by decide) framed (by simp [framed,empty])
  have fs : Function.update (Function.update framed 1 (framed 5++framed 1)) 5 []=
      Function.update store 1 word := by
    funext r
    by_cases r1 : r=1 <;> by_cases r5 : r=5 <;> simp [framed,r1,r5,empty]
  rw [fs] at f
  change Executes _ _ (6*word.length+4) _ at f
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence f))))⟩
  have outputLength : word.length=2*n.size+1+n := by
    simp only [word,zero_array_word,List.length_append,Encoding.natural_length,List.length_replicate]
  have bitsBound : n.size ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self
  simp only [Encoding.bits_length]
  rw [outputLength]
  nlinarith
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
def propagationZeroRoles : Fin 6 ↪ Fin 44 := ⟨![40,35,2,3,4,5],by decide⟩
abbrev allocatePropagationZeros : Routine 42 := relocate zeroArray propagationZeroRoles
theorem allocatePropagationZeros_executes (store : Store 42) (n : Nat)
    (source : store 40=List.replicate n true)
    (empty : ∀ i : Fin 6,i≠0 → store (propagationZeroRoles i)=[]) :
    ∃ time ≤ 80*(n+1)^2,
      Executes allocatePropagationZeros store time
        (Function.update store 35 ((Encoding.array Encoding.natural).encode (Array.replicate n 0))) := by
  let localStore:Store 4:=store ∘ propagationZeroRoles
  obtain ⟨time,bound,run⟩:=zeroArray_executes localStore n source empty
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame zeroArray propagationZeroRoles _ _ _ _ time rfl _ _ run
  · intro i;fin_cases i <;> simp [localStore,propagationZeroRoles]
  · intro r outside
    have different : r≠35 := by intro equal;subst r;exact outside 1 rfl
    simp [different]
def propagationHeaderRoles : FullListWorkspace 27 :=
  ⟨![17,1,2,3,40,4,5,6,7,8,9,10,11,12,13,14,15],by decide⟩
def propagationSetupFile (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) : Store 42 :=
  let parsed:=propagationInputFile [] anchor.bits (Encoding.vista.encode vista)
    (Encoding.sequence Encoding.natural values.toList) []
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update parsed 1 [true]) 17
      (Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom))
    40 (List.replicate vista.nodes.size true)) 30 anchor.bits) 32 (List.replicate vista.nodes.size true))
    35 ((Encoding.array Encoding.natural).encode (Array.replicate vista.nodes.size 0))
abbrev setupPropagationInput : Routine 42 := sequence (pushBit 1 true)
  (sequence (ofProgram (ListPrograms.copyProgram 41 34 17 43))
    (sequence (readListHeader 27 propagationHeaderRoles)
      (sequence (ofProgram (ListPrograms.copyProgram 41 42 30 43))
        (sequence (ofProgram (ListPrograms.copyProgram 41 40 32 43)) allocatePropagationZeros))))
theorem setupPropagationInput_executes (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) :
    ∃ time ≤ 4000*((Encoding.vista.encode vista).length+anchor.size+1)^3,
      Executes setupPropagationInput
        (propagationInputFile [] anchor.bits (Encoding.vista.encode vista)
          (Encoding.sequence Encoding.natural values.toList) []) time
        (propagationSetupFile anchor vista values) := by
  let parsed:=propagationInputFile [] anchor.bits (Encoding.vista.encode vista)
    (Encoding.sequence Encoding.natural values.toList) []
  let flagged:=Function.update parsed 1 [true]
  have a:=pushBit_executes (1:Fin 44) true parsed
  change Executes _ parsed 1 flagged at a
  have b:=copy_executes 41 (34:Fin 44) 17 43 (by decide) (by decide) (by decide) flagged
    (by simp [flagged,parsed,propagationInputFile])
  have source : flagged 34=Encoding.vista.encode vista := by simp [flagged,parsed,propagationInputFile]
  have target : flagged 17=[] := by simp [flagged,parsed,propagationInputFile]
  rw [source,target,List.append_nil] at b
  let copied:=Function.update flagged 17 (Encoding.vista.encode vista)
  obtain ⟨headerTime,headerBound,c⟩:=readListHeader_canonical 27 propagationHeaderRoles copied true []
    (by simp [copied,flagged,propagationHeaderRoles])
    (by intro i member;fin_cases i <;> simp_all [copied,flagged,parsed,propagationInputFile,propagationHeaderRoles])
    Encoding.node (by intro node;have positive:=Encoding.node_positive_length node;omega)
    vista.nodes.toList (Encoding.natural.encode vista.bottom)
    (by simp only [copied,propagationHeaderRoles,Function.Embedding.coeFn_mk,Matrix.cons_val_zero,
      Function.update_self];rfl)
  let table:=Encoding.sequence Encoding.node vista.nodes.toList++Encoding.natural.encode vista.bottom
  let counted:=Function.update (Function.update flagged 17 table) 40 (List.replicate vista.nodes.size true)
  have cResult : Function.update (Function.update copied (propagationHeaderRoles 0) table)
      (propagationHeaderRoles 4) (List.replicate vista.nodes.toList.length true)=counted := by
    simp [copied,counted,propagationHeaderRoles]
  rw [cResult] at c
  have d:=copy_executes 41 (42:Fin 44) 30 43 (by decide) (by decide) (by decide) counted
    (by simp [counted,flagged,parsed,propagationInputFile])
  have anchorSource : counted 42=anchor.bits := by simp [counted,flagged,parsed,propagationInputFile]
  have anchorTarget : counted 30=[] := by simp [counted,flagged,parsed,propagationInputFile]
  rw [anchorSource,anchorTarget,List.append_nil] at d
  let queried:=Function.update counted 30 anchor.bits
  have e:=copy_executes 41 (40:Fin 44) 32 43 (by decide) (by decide) (by decide) queried
    (by simp [queried,counted,flagged,parsed,propagationInputFile])
  have countSource : queried 40=List.replicate vista.nodes.size true := by simp [queried,counted]
  have countTarget : queried 32=[] := by simp [queried,counted,flagged,parsed,propagationInputFile]
  rw [countSource,countTarget,List.append_nil,List.length_replicate] at e
  let ready:=Function.update queried 32 (List.replicate vista.nodes.size true)
  obtain ⟨zeroTime,zeroBound,f⟩:=allocatePropagationZeros_executes ready vista.nodes.size
    (by simp [ready,queried,counted]) (by
      intro i different;fin_cases i <;>
        simp_all [ready,queried,counted,flagged,parsed,propagationInputFile,propagationZeroRoles])
  change Executes _ ready zeroTime (propagationSetupFile anchor vista values) at f
  have nodes:=Encoding.vista_nodes_le_length vista
  change headerTime ≤ 1820*((Encoding.vista.encode vista).length+1)^3 at headerBound
  have headerRaised:=headerBound.trans (Nat.mul_le_mul_left 1820
    (Nat.pow_le_pow_left (by omega : (Encoding.vista.encode vista).length+1 ≤
      (Encoding.vista.encode vista).length+anchor.size+1) 3))
  have zeroRaised:=zeroBound.trans (Nat.mul_le_mul_left 80
    ((Nat.pow_le_pow_left (by omega : vista.nodes.size+1 ≤
      (Encoding.vista.encode vista).length+anchor.size+1) 2).trans
        (Nat.pow_le_pow_right (by omega) (by decide : 2≤3))))
  have linear : (Encoding.vista.encode vista).length+anchor.size+1 ≤
      ((Encoding.vista.encode vista).length+anchor.size+1)^3 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence f))))⟩
  simp only [Encoding.bits_length]
  omega
abbrev preparePropagationInput : Routine 42 := sequence readPropagationInput setupPropagationInput
theorem preparePropagationInput_executes (anchor : Nat) (vista : Executable.Vista) (values : Array Nat) :
    ∃ time ≤ 5000*((propagationInputWord anchor vista values).length+1)^3,
      Executes preparePropagationInput
        (propagationInputFile (propagationInputWord anchor vista values) [] [] [] []) time
        (propagationSetupFile anchor vista values) := by
  obtain ⟨readTime,readBound,reading⟩:=readPropagationInput_executes anchor vista values
  obtain ⟨setupTime,setupBound,setup⟩:=setupPropagationInput_executes anchor vista values
  have inputSize : (Encoding.vista.encode vista).length+anchor.size+1 ≤
      (propagationInputWord anchor vista values).length+1 := by
    simp only [propagationInputWord,propagationInputCodec,Encoding.product,
      Encoding.framed,List.length_append,Encoding.natural_length,Encoding.frame_length]
    omega
  have setupRaised:=setupBound.trans (Nat.mul_le_mul_left 4000 (Nat.pow_le_pow_left inputSize 3))
  have readRaised:=readBound.trans (Nat.mul_le_mul_left 100
    (Nat.pow_le_pow_right (by omega) (by decide : 2≤3)))
  have positive : 1 ≤ ((propagationInputWord anchor vista values).length+1)^3 := Nat.one_le_pow _ _ (by omega)
  exact ⟨_,by omega,reading.sequence setup⟩
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPropagation
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
def propagationRoundRoles : CountWorkspace 33 :=
  ⟨![2,41,3,4,5,6,7,8,9,10,13],by decide⟩
abbrev preparePropagationRounds : Routine 42 := sequence (ofProgram (ListPrograms.copyProgram 41 42 0 43))
  (sequence (frameRoutine 41 0 2 43)
    (sequence (ofProgram (ListPrograms.copyProgram 41 40 13 43))
      (sequence (boundedCount 33 propagationRoundRoles) (sequence (clear 2) (clear 7)))))
theorem preparePropagationRounds_executes (store : Store 42) (anchor n : Nat)
    (anchorAt : store 42=anchor.bits) (countAt : store 40=List.replicate n true)
    (empty : ∀ i : Fin 44,i∈({0,2,3,4,5,6,7,8,9,10,13,41,43}:Finset (Fin 44)) → store i=[]) :
    ∃ time ≤ 1000*(n+anchor.size+1)^3,
      Executes preparePropagationRounds store time
        (Function.update store 41 (List.replicate (min anchor n) true)) := by
  have a:=copy_executes 41 (42:Fin 44) 0 43 (by decide) (by decide) (by decide) store
    (empty _ (by decide))
  rw [anchorAt,empty 0 (by decide),List.append_nil] at a
  let copied:=Function.update store 0 anchor.bits
  have b:=frame_executes_updates 41 (0:Fin 44) 2 43 (by decide) (by decide) (by decide) copied
    (by simp [copied,empty 43 (by decide)])
  let framed:=Function.update store 2 (Encoding.natural.encode anchor)
  have bResult : Function.update (Function.update copied 0 []) 2
      (Encoding.frame (copied 0)++copied 2)=framed := by
    funext r
    by_cases a:r=0 <;> by_cases b:r=2 <;> simp [copied,framed,a,b,empty 0 (by decide),empty 2 (by decide),Encoding.natural]
  rw [bResult] at b
  change Executes _ copied (5*anchor.bits.length+4) framed at b
  have c:=copy_executes 41 (40:Fin 44) 13 43 (by decide) (by decide) (by decide) framed
    (by simp [framed,empty 43 (by decide)])
  have source : framed 40=List.replicate n true := by simp [framed,countAt]
  have target : framed 13=[] := by simp [framed,empty 13 (by decide)]
  rw [source,target,List.append_nil,List.length_replicate] at c
  let ready:=Function.update framed 13 (List.replicate n true)
  obtain ⟨time,bound,d⟩:=boundedNatural_executes 33 propagationRoundRoles ready anchor
    (by simp [ready,framed,propagationRoundRoles])
    (by simp [ready,framed,propagationRoundRoles,empty 41 (by decide)])
    (by intro i member;fin_cases i <;> simp_all [ready,framed,propagationRoundRoles])
  let counted:=Function.update (Function.update framed 41 (List.replicate (min anchor n) true)) 7
    [decide (anchor≤ n)]
  have dResult : boundedNaturalResult 33 propagationRoundRoles ready anchor=counted := by
    funext r
    by_cases a:r=13 <;> by_cases b:r=41 <;> by_cases c:r=7 <;>
      simp [boundedNaturalResult,propagationRoundRoles,ready,framed,counted,a,b,c,
        empty 13 (by decide),empty 7 (by decide)]
  rw [dResult] at d
  have e:=clear_executes (2:Fin 44) counted
  let cleared:=Function.update (Function.update store 41 (List.replicate (min anchor n) true)) 7
    [decide (anchor≤ n)]
  have eResult : Function.update counted 2 []=cleared := by
    funext r
    by_cases a:r=2 <;> by_cases b:r=41 <;> by_cases c:r=7 <;>
      simp [counted,framed,cleared,a,b,c,empty 2 (by decide)]
  rw [eResult] at e
  change Executes _ counted ((Encoding.natural.encode anchor).length+1) cleared at e
  have f:=clear_executes (7:Fin 44) cleared
  have fResult : Function.update cleared 7 []=Function.update store 41 (List.replicate (min anchor n) true) := by
    funext r
    by_cases a:r=7 <;> by_cases b:r=41 <;> simp [cleared,a,b,empty 7 (by decide)]
  rw [fResult] at f
  change Executes _ cleared 2 _ at f
  change time ≤ 64*((List.replicate n true).length+(Encoding.natural.encode anchor).length+1)^3 at bound
  simp only [List.length_replicate,Encoding.natural_length] at bound
  have raised:=bound.trans (Nat.mul_le_mul_left 64 (Nat.pow_le_pow_left
    (by omega : n+(2*anchor.size+1)+1 ≤ 2*(n+anchor.size+1)) 3))
  have linear : n+anchor.size+1 ≤ (n+anchor.size+1)^3 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence f))))⟩
  simp only [Encoding.bits_length,Encoding.natural_length]
  nlinarith only [raised,linear,Nat.zero_le n,Nat.zero_le anchor.size]
theorem preparePropagationRounds_setup (anchor : Nat) (vista : Executable.Vista) (values : Array Nat)
    (fits : anchor ≤ vista.nodes.size) :
    ∃ time ≤ 1000*(vista.nodes.size+anchor.size+1)^3,
      Executes preparePropagationRounds (propagationSetupFile anchor vista values) time
        (Function.update (propagationSetupFile anchor vista values) 41 (List.replicate anchor true)) := by
  simpa only [Nat.min_eq_left fits] using
    preparePropagationRounds_executes (propagationSetupFile anchor vista values) anchor vista.nodes.size
      (by simp [propagationSetupFile,propagationInputFile])
      (by simp [propagationSetupFile]) (by
        intro r member;fin_cases r <;> simp_all [propagationSetupFile,propagationInputFile])
end Counting.StackMachine.AuditPropagation
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev countPositive (mode : HeaderMode) : Routine 34 := sequence (countAll mode)
  (sequence (DagValidation.emptyFlag 29 35)
    (sequence (negateFlag 34 35) (clear 29)))
theorem countPositive_executes (mode : HeaderMode) (vista : Executable.Vista)
    (store : Store 34) (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (level parent : Nat) (levelAt : store 30=level.bits) (parentAt : store 32=parent.bits) :
    ∃ time ≤ 20010*((store 17).length+level.size+parent.size+1)^5,
      Executes (countPositive mode) store time (Function.update store 35
        [decide (0<countRange vista mode level parent 0 vista.nodes.size)]) := by
  obtain ⟨time,bound,a⟩:=countAll_executes mode vista store accepted tail status work
    e18 e19 e28 e31 e33 e34 e35 suffix input nodeCount level parent levelAt parentAt
  rw [e29,List.append_nil] at a
  let amount:=countRange vista mode level parent 0 vista.nodes.size
  let counted:=Function.update store 29 (List.replicate amount true)
  have b:=DagValidation.emptyFlag_executes (29:Fin 36) 35 counted
  have tallyAt : counted 29=List.replicate amount true := by simp [counted]
  have flagAt : counted 35=[] := by simp [counted,e35]
  rw [tallyAt,flagAt] at b
  have empty : (List.replicate amount true=[]) ↔ amount=0 := by simp
  simp only [empty] at b
  let checked:=Function.update counted 35 [decide (amount=0)]
  have c:=negateFlag_executes 34 (35:Fin 36) checked (decide (amount=0)) [] (by simp [checked])
  have positive : (!decide (amount=0))=decide (0<amount) := by simp [Nat.pos_iff_ne_zero]
  rw [positive] at c
  let decided:=Function.update counted 35 [decide (0<amount)]
  have cResult : Function.update checked 35 [decide (0<amount)]=decided := by
    simp [checked,decided]
  rw [cResult] at c
  have d:=clear_executes (29:Fin 36) decided
  have sourceAt : (decided 29).length=amount := by simp [decided,counted]
  rw [sourceAt] at d
  have final : Function.update decided 29 []=Function.update store 35 [decide (0<amount)] := by
    funext r
    by_cases r29 : r=29
    · subst r;simp [e29]
    · by_cases r35 : r=35
      · subst r;simp [decided]
      · simp [decided,counted,r29,r35]
  rw [final] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  have emptyCost : DagValidation.emptyFlagCost (List.replicate amount true) ≤ 3 := by
    unfold DagValidation.emptyFlagCost
    split <;> omega
  have matched : amount ≤ vista.nodes.size := countRange_le vista mode level parent 0 vista.nodes.size
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  have nodeBound : vista.nodes.size ≤ (store 17).length := by
    rw [input,List.length_append]
    simp only [Array.length_toList] at nodes
    omega
  let S:=(store 17).length+level.size+parent.size+1
  have linear : S ≤ S^5 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^5 := Nat.one_le_pow _ _ (by dsimp only [S];omega)
  change time+1+(DagValidation.emptyFlagCost (List.replicate amount true)+1+(2+1+(amount+1))) ≤ 20010*S^5
  dsimp only [S] at linear one ⊢
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev classifyCount : Routine 34 := sequence (DagValidation.emptyFlag 29 31)
  (sequence (negateFlag 34 31)
    (sequence (ofProgram (ListPrograms.copyProgram 33 31 33 4))
      (sequence (discardBit 29)
        (sequence (DagValidation.emptyFlag 29 33)
          (sequence (ofProgram (combineFlagsProgram 34 33)) (clear 29))))))
theorem classifyCount_executes (store : Store 34) (amount : Nat)
    (tally : store 29=List.replicate amount true)
    (e4 : store 4=[]) (e31 : store 31=[]) (e33 : store 33=[]) :
    ∃ time ≤ amount+30,Executes classifyCount store time
      (Function.update (Function.update (Function.update store 29 []) 31 [decide (0<amount)])
        33 [decide (amount=1)]) := by
  have a:=DagValidation.emptyFlag_executes (29:Fin 36) 31 store
  rw [tally,e31] at a
  simp only [List.replicate_eq_nil_iff] at a
  let tested:=Function.update store 31 [decide (amount=0)]
  have b:=negateFlag_executes 34 (31:Fin 36) tested (decide (amount=0)) [] (by simp [tested])
  have positive : (!decide (amount=0))=decide (0<amount) := by simp [Nat.pos_iff_ne_zero]
  rw [positive] at b
  let marked:=Function.update store 31 [decide (0<amount)]
  have bResult : Function.update tested 31 [decide (0<amount)]=marked := by simp [tested,marked]
  rw [bResult] at b
  have c:=copy_executes 33 (31:Fin 36) 33 4 (by decide) (by decide) (by decide) marked
    (by simp [marked,e4])
  have marker : marked 31=[decide (0<amount)] := by simp [marked]
  have empty33 : marked 33=[] := by simp [marked,e33]
  rw [marker,empty33,List.append_nil] at c
  let copied:=Function.update marked 33 [decide (0<amount)]
  have d:=discardBit_executes (29:Fin 36) copied
  have beforeTail : copied 29=List.replicate amount true := by simp [copied,marked,tally]
  rw [beforeTail] at d
  let rest:=(List.replicate amount true).tail
  let shortened:=Function.update copied 29 rest
  have e:=DagValidation.emptyFlag_executes (29:Fin 36) 33 shortened
  have remaining : shortened 29=rest := by simp [shortened]
  have firstFlag : shortened 33=[decide (0<amount)] := by simp [shortened,copied]
  rw [remaining,firstFlag] at e
  let second:=Function.update shortened 33 [decide (rest=[]),decide (0<amount)]
  have f:=combineFlags_executes 34 (33:Fin 36) second (decide (0<amount)) (decide (rest=[])) []
    (by simp [second])
  have classification : (decide (0<amount) && decide (rest=[]))=decide (amount=1) := by
    cases amount with
    | zero=>simp [rest]
    | succ amount=>cases amount <;> simp [rest,List.replicate_succ]
  rw [classification] at f
  let classified:=Function.update shortened 33 [decide (amount=1)]
  have fResult : Function.update second 33 [decide (amount=1)]=classified := by simp [second,classified]
  rw [fResult] at f
  have g:=clear_executes (29:Fin 36) classified
  have restAt : classified 29=rest := by simp [classified,shortened]
  rw [restAt] at g
  have final : Function.update classified 29 []=
      Function.update (Function.update (Function.update store 29 []) 31 [decide (0<amount)])
        33 [decide (amount=1)] := by
    funext r
    by_cases a:r=29 <;> by_cases b:r=31 <;> by_cases c:r=33 <;>
      simp [classified,shortened,copied,marked,a,b,c]
  rw [final] at g
  have firstCost : DagValidation.emptyFlagCost (List.replicate amount true)≤3 := by
    unfold DagValidation.emptyFlagCost;split <;> omega
  have secondCost : DagValidation.emptyFlagCost rest≤3 := by
    unfold DagValidation.emptyFlagCost;split <;> omega
  have restLength : rest.length≤ amount := by
    dsimp only [rest]
    simp only [List.length_tail,List.length_replicate]
    omega
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence (f.sequence g)))))⟩
  simp only [List.length_cons,List.length_nil]
  omega
abbrev countClassify (mode : HeaderMode) : Routine 34 := sequence (countAll mode) classifyCount
theorem countClassify_executes (mode : HeaderMode) (vista : Executable.Vista)
    (store : Store 34) (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 36,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (level parent : Nat) (levelAt : store 30=level.bits) (parentAt : store 32=parent.bits) :
    ∃ time ≤ 21000*((store 17).length+level.size+parent.size+1)^5,
      Executes (countClassify mode) store time
        (Function.update (Function.update store 31
          [decide (0<countRange vista mode level parent 0 vista.nodes.size)])
          33 [decide (countRange vista mode level parent 0 vista.nodes.size=1)]) := by
  obtain ⟨countTime,countBound,a⟩:=countAll_executes mode vista store accepted tail status work
    e18 e19 e28 e31 e33 e34 e35 suffix input nodeCount level parent levelAt parentAt
  rw [e29,List.append_nil] at a
  let amount:=countRange vista mode level parent 0 vista.nodes.size
  let counted:=Function.update store 29 (List.replicate amount true)
  obtain ⟨classifyTime,classifyBound,b⟩:=classifyCount_executes counted amount (by simp [counted])
    (by simp [counted,work]) (by simp [counted,e31]) (by simp [counted,e33])
  have final : Function.update (Function.update (Function.update counted 29 []) 31 [decide (0<amount)])
      33 [decide (amount=1)]=Function.update (Function.update store 31 [decide (0<amount)])
      33 [decide (amount=1)] := by
    simp only [counted,Function.update_idem]
    rw [←e29,Function.update_eq_self]
  rw [final] at b
  have amountBound : amount≤ vista.nodes.size:=countRange_le vista mode level parent 0 vista.nodes.size
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  have countSize : vista.nodes.size≤(store 17).length := by
    rw [input,List.length_append];simp only [Array.length_toList] at nodes;omega
  let S:=(store 17).length+level.size+parent.size+1
  have linear : S≤ S^5:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^5:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  refine ⟨_,?_,a.sequence b⟩
  change countTime+1+classifyTime≤21000*S^5
  dsimp only [S] at linear one ⊢
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
abbrev mergeFlag (source target : Fin 52) : Routine 50 :=
  sequence (move 49 source target 4) (ofProgram (combineFlagsProgram 50 target))
theorem mergeFlag_executes (source target : Fin 52) (distinct : source≠target)
    (scratchSource : source≠4) (scratchTarget : target≠4) (store : Store 50)
    (e4 : store 4=[]) (selected accepted : Bool) (tail : List Bool)
    (sourceAt : store source=[selected]) (targetAt : store target=accepted::tail) :
    Executes (mergeFlag source target) store 14
      (Function.update (Function.update store source []) target ((accepted && selected)::tail)) := by
  have a:=move_executes 49 source target 4 distinct scratchSource scratchTarget store e4
  rw [sourceAt,targetAt] at a
  let moved:=Function.update (Function.update store target (selected::accepted::tail)) source []
  have b:=combineFlags_executes 50 target moved accepted selected tail
    (by simp [moved,Ne.symm distinct])
  have final : Function.update moved target ((accepted && selected)::tail)=
      Function.update (Function.update store source []) target ((accepted && selected)::tail) := by
    funext r
    by_cases a:r=source <;> by_cases b:r=target <;> simp_all [moved]
  rw [final] at b
  exact a.sequence b
def childClassifyRoles : Fin 36 ↪ Fin 52 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b same;exact Fin.ext (congrArg (fun r:Fin 52=>r.val) same)⟩
abbrev childFlags : Routine 50 := sequence (relocate (countClassify .child) childClassifyRoles)
  (sequence (mergeFlag 31 42) (mergeFlag 33 43))
def childFlagsResult (store : Store 50) (present unique : Bool) (tailExists tailUnique : List Bool)
    (amount : Nat) : Store 50 :=
  Function.update (Function.update store 42 ((present && decide (0<amount))::tailExists))
    43 ((unique && decide (amount=1))::tailUnique)
theorem childFlags_executes (store : Store 50) (vista : Executable.Vista)
    (accepted : Bool) (tail : List Bool) (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (input : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (level parent : Nat) (levelAt : store 30=level.bits) (parentAt : store 32=parent.bits)
    (present unique : Bool) (tailExists tailUnique : List Bool)
    (existsAt : store 42=present::tailExists) (uniqueAt : store 43=unique::tailUnique) :
    ∃ time ≤ 22000*((store 17).length+level.size+parent.size+1)^5,
      Executes childFlags store time
        (childFlagsResult store present unique tailExists tailUnique
          (countRange vista .child level parent 0 vista.nodes.size)) := by
  let localStore:Store 34:=store ∘ childClassifyRoles
  have localWork (r:Fin 36) (small:r.val<17) (different:r≠1) : localStore r=[] := by
    apply work (childClassifyRoles r) small
    intro same;apply different;exact Fin.ext (congrArg (fun r:Fin 52=>r.val) same)
  obtain ⟨time,bound,run⟩:=countClassify_executes .child vista localStore accepted tail status localWork
    e18 e19 e28 e29 e31 e33 e34 e35 suffix input nodeCount level parent levelAt parentAt
  let amount:=countRange vista .child level parent 0 vista.nodes.size
  let counted:=Function.update (Function.update store 31 [decide (0<amount)]) 33 [decide (amount=1)]
  have a:Executes (relocate (countClassify .child) childClassifyRoles) store time counted := by
    apply relocate_executes_frame (countClassify .child) childClassifyRoles store counted localStore _ time rfl _ _ run
    · intro r;fin_cases r <;> simp [counted,localStore,childClassifyRoles,amount]
    · intro r outside
      have n31:r≠31 := by intro same;subst r;exact outside 31 rfl
      have n33:r≠33 := by intro same;subst r;exact outside 33 rfl
      simp [counted,n31,n33]
  have b:=mergeFlag_executes 31 42 (by decide) (by decide) (by decide) counted
    (by simp [counted,work]) (decide (0<amount)) present tailExists
    (by simp [counted]) (by simp [counted,existsAt])
  let first:=Function.update (Function.update counted 31 []) 42 ((present && decide (0<amount))::tailExists)
  have c:=mergeFlag_executes 33 43 (by decide) (by decide) (by decide) first
    (by simp [first,counted,work]) (decide (amount=1)) unique tailUnique
    (by simp [first,counted]) (by simp [first,counted,uniqueAt])
  have final : Function.update (Function.update first 33 []) 43 ((unique && decide (amount=1))::tailUnique)=
      childFlagsResult store present unique tailExists tailUnique amount := by
    funext r
    by_cases a:r=31 <;> by_cases b:r=33 <;> by_cases c:r=42 <;> by_cases d:r=43 <;>
      simp [childFlagsResult,first,counted,a,b,c,d,e31,e33]
  rw [final] at c
  have tableSame : (localStore 17).length=(store 17).length := rfl
  rw [tableSame] at bound
  have positive : 1≤((store 17).length+level.size+parent.size+1)^5 := Nat.one_le_pow _ _ (by omega)
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def parentSelectRoles : Fin 32 ↪ Fin 52 :=
  ⟨fun r=>if r=30 then 41 else if r=31 then 35 else ⟨r.val,by omega⟩,by decide⟩
abbrev selectParent : Routine 50 := sequence (ofProgram (ListPrograms.copyProgram 49 36 18 4))
  (sequence (relocate AuditPropagation.selectedLevel parentSelectRoles) (clear 18))
theorem selectParent_executes (store : Store 50) (vista : Executable.Vista)
    (index : Fin vista.nodes.size) (level : Nat) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (indexAt : (store 36).length=index.val) (levelAt : store 41=level.bits) :
    ∃ time ≤ 9000*((store 17).length+level.size+1)^4,
      Executes selectParent store time (Function.update store 35
        (decide ((vista.node index.val).level=level)::store 35)) := by
  have a:=copy_executes 49 (36:Fin 52) 18 4 (by decide) (by decide) (by decide) store
    (work 4 (by decide) (by decide))
  rw [e18,List.append_nil] at a
  let copied:=Function.update store 18 (store 36)
  let localStore:Store 30:=copied ∘ parentSelectRoles
  let selected:Fin vista.nodes.toList.length:=⟨index.val,by simp⟩
  have localWork (r:Fin 32) (small:r.val<17) (different:r≠1) : localStore r=[] := by
    have n30:r≠30 := by intro same;subst r;norm_num at small
    have n31:r≠31 := by intro same;subst r;norm_num at small
    have n1:(⟨r.val,by omega⟩:Fin 52)≠1 := by
      intro equal;apply different;exact Fin.ext (congrArg (fun q:Fin 52=>q.val) equal)
    have n18:(⟨r.val,by omega⟩:Fin 52)≠18 := by
      intro equal;have:=congrArg (fun q:Fin 52=>q.val) equal;dsimp at this;omega
    simp only [localStore,Function.comp_apply,parentSelectRoles,Function.Embedding.coeFn_mk,
      if_neg n30,if_neg n31,copied,Function.update_of_ne n18]
    exact work _ small n1
  obtain ⟨time,bound,b⟩:=AuditPropagation.selectedLevel_executes localStore accepted tail
    (by simp [localStore,copied,parentSelectRoles,status]) localWork
    (by simp [localStore,copied,parentSelectRoles,e19]) vista.nodes.toList selected suffix
    (by simp [localStore,copied,parentSelectRoles,source])
    (by simpa [localStore,copied,parentSelectRoles,selected] using indexAt)
    level (by simp [localStore,copied,parentSelectRoles,levelAt])
  have nodeSame : vista.nodes.toList[selected]=vista.node index.val := by
    simp [selected,Executable.Vista.node]
  rw [nodeSame] at b
  let checked:=Function.update copied 35 (decide ((vista.node index.val).level=level)::store 35)
  have wide : Executes (relocate AuditPropagation.selectedLevel parentSelectRoles) copied time checked := by
    apply relocate_executes_frame AuditPropagation.selectedLevel parentSelectRoles copied checked localStore _ time rfl _ _ b
    · intro r;fin_cases r <;> simp [checked,localStore,copied,parentSelectRoles]
    · intro r outside
      have n35:r≠35 := by intro equal;subst r;exact outside 31 rfl
      simp [checked,n35]
  have c:=clear_executes (18:Fin 52) checked
  have indexLength : (checked 18).length=index.val := by simpa [checked,copied] using indexAt
  rw [indexLength] at c
  have final : Function.update checked 18 []=Function.update store 35
      (decide ((vista.node index.val).level=level)::store 35) := by
    funext r
    by_cases a:r=18 <;> by_cases b:r=35 <;> simp [checked,copied,a,b,e18]
  rw [final] at c
  have tableSame : (localStore 17).length=(store 17).length := by simp [localStore,copied,parentSelectRoles]
  rw [tableSame] at bound
  have nodes:=DagValidation.node_sequence_count_le vista.nodes.toList
  have countBound : vista.nodes.size≤(store 17).length := by
    rw [source,List.length_append];simp only [Array.length_toList] at nodes;omega
  let S:=(store 17).length+level.size+1
  have linear : S≤ S^4:=Nat.le_self_pow (by decide) _
  have one : 1≤ S^4:=Nat.one_le_pow _ _ (by dsimp only [S];omega)
  refine ⟨_,?_,a.sequence (wide.sequence c)⟩
  rw [indexAt]
  have:=index.isLt
  dsimp only [S] at linear one ⊢
  omega
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def childPredicates (vista : Executable.Vista) (level parent : Nat) : Bool×Bool :=
  if (vista.node parent).level=level then
    let amount:=countRange vista .child (level+1) (parent+1) 0 vista.nodes.size
    (decide (0<amount),decide (amount=1))
  else (true,true)
abbrev childSelected : Routine 50 := sequence selectParent
  (branchRoutine 35 childFlags (skip 50))
def childSelectedResult (store : Store 50) (present unique : Bool) (tailPresent tailUnique : List Bool)
    (predicates : Bool×Bool) : Store 50 :=
  Function.update (Function.update store 42 ((present && predicates.1)::tailPresent))
    43 ((unique && predicates.2)::tailUnique)
theorem childSelected_executes (store : Store 50) (vista : Executable.Vista)
    (index : Fin vista.nodes.size) (level : Nat) (accepted : Bool) (tail : List Bool)
    (status : store 1=accepted::tail)
    (work : ∀ r : Fin 52,r.val<17 → r≠1 → store r=[])
    (e18 : store 18=[]) (e19 : store 19=[]) (e28 : store 28=[]) (e29 : store 29=[])
    (e31 : store 31=[]) (e33 : store 33=[]) (e34 : store 34=[]) (e35 : store 35=[])
    (suffix : List Bool) (source : store 17=Encoding.sequence Encoding.node vista.nodes.toList++suffix)
    (nodeCount : store 20=List.replicate vista.nodes.size true)
    (indexAt : (store 36).length=index.val) (parentAt : store 32=(index.val+1).bits)
    (levelAt : store 41=level.bits) (childAt : store 30=(level+1).bits)
    (present unique : Bool) (tailPresent tailUnique : List Bool)
    (presentAt : store 42=present::tailPresent) (uniqueAt : store 43=unique::tailUnique) :
    ∃ time ≤ 40000*((store 17).length+level.size+(level+1).size+(index.val+1).size+1)^5,
      Executes childSelected store time
        (childSelectedResult store present unique tailPresent tailUnique (childPredicates vista level index.val)) := by
  obtain ⟨selectTime,selectBound,a⟩:=selectParent_executes store vista index level accepted tail status work
    e18 e19 suffix source indexAt levelAt
  rw [e35] at a
  let tested:=Function.update store 35 [decide ((vista.node index.val).level=level)]
  have restored : Function.update tested 35 []=store := by
    simp only [tested,Function.update_idem]
    rw [←e35,Function.update_eq_self]
  let S:=(store 17).length+level.size+(level+1).size+(index.val+1).size+1
  have positive : 1≤ S:=by dsimp only [S];omega
  have one : 1≤ S^5:=Nat.one_le_pow _ _ positive
  have selectLimit : selectTime≤9000*S^5:=selectBound.trans
    (Nat.mul_le_mul_left 9000 ((Nat.pow_le_pow_left (by dsimp only [S];omega) 4).trans
      (Nat.pow_le_pow_right positive (by decide))))
  by_cases same:(vista.node index.val).level=level
  · obtain ⟨childTime,childBound,b⟩:=childFlags_executes store vista accepted tail status work
      e18 e19 e28 e29 e31 e33 e34 e35 suffix source nodeCount (level+1) (index.val+1)
      childAt parentAt present unique tailPresent tailUnique presentAt uniqueAt
    have branch:=branch_executes_true (35:Fin 52) childFlags (skip 50) tested _ [] childTime
      (by simp [tested,same]) (by rw [restored];exact b)
    have childLimit : childTime≤22000*S^5:=childBound.trans
      (Nat.mul_le_mul_left 22000 (Nat.pow_le_pow_left (by dsimp only [S];omega) 5))
    refine ⟨selectTime+1+(1+childTime),by change selectTime+1+(1+childTime)≤40000*S^5;omega,?_⟩
    simpa only [childSelected,childSelectedResult,childPredicates,if_pos same,childFlagsResult] using
      a.sequence branch
  · have branch:=branch_executes_false (35:Fin 52) childFlags (skip 50) tested store [] 0
      (by simp [tested,same]) (by rw [restored];exact skip_executes store)
    have final : childSelectedResult store present unique tailPresent tailUnique
        (childPredicates vista level index.val)=store := by
      simp only [childPredicates,if_neg same,childSelectedResult,Bool.and_true]
      rw [←presentAt,Function.update_eq_self,←uniqueAt,Function.update_eq_self]
    refine ⟨selectTime+1+(1+0),by change selectTime+1+(1+0)≤40000*S^5;omega,?_⟩
    rw [final]
    exact a.sequence branch
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev saveAnchor : Routine 50 := sequence (clear 46)
  (sequence (ofProgram (ListPrograms.copyProgram 49 30 46 4))
    (DagValidation.incrementRoutine 49 0 46 4))
theorem saveAnchor_executes (store : Store 50) (level : Nat)
    (levelAt : store 30=level.bits) (e0 : store 0=[]) (e4 : store 4=[]) :
    ∃ time ≤ (store 46).length+9*level.size+15,
      Executes saveAnchor store time (Function.update store 46 (level+1).bits) := by
  have a:=clear_executes (46:Fin 52) store
  let cleared:=Function.update store 46 []
  have b:=copy_executes 49 (30:Fin 52) 46 4 (by decide) (by decide) (by decide) cleared
    (by simp [cleared,e4])
  have source : cleared 30=level.bits := by simp [cleared,levelAt]
  have target : cleared 46=[] := by simp [cleared]
  rw [source,target,List.append_nil] at b
  let copied:=Function.update store 46 level.bits
  have bResult : Function.update cleared 46 level.bits=copied := by simp [cleared,copied]
  rw [bResult] at b
  obtain ⟨time,bound,c⟩:=DagValidation.increment_natural 49 (0:Fin 52) 46 4
    (by decide) (by decide) (by decide) copied (by simp [copied,e0]) (by simp [copied,e4])
    level (by simp [copied])
  simp only [copied,Function.update_idem] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  simp only [Encoding.bits_length]
  omega
abbrev advanceLevel : Routine 50 := sequence (DagValidation.incrementRoutine 49 0 41 4)
  (DagValidation.incrementRoutine 49 0 30 4)
theorem advanceLevel_executes (store : Store 50) (level : Nat)
    (levelAt : store 41=level.bits) (childAt : store 30=(level+1).bits)
    (e0 : store 0=[]) (e4 : store 4=[]) :
    ∃ time ≤ 4*level.size+4*(level+1).size+15,
      Executes advanceLevel store time
        (Function.update (Function.update store 41 (level+1).bits) 30 (level+1+1).bits) := by
  obtain ⟨firstTime,firstBound,a⟩:=DagValidation.increment_natural 49 (0:Fin 52) 41 4
    (by decide) (by decide) (by decide) store e0 e4 level levelAt
  let advanced:=Function.update store 41 (level+1).bits
  obtain ⟨secondTime,secondBound,b⟩:=DagValidation.increment_natural 49 (0:Fin 52) 30 4
    (by decide) (by decide) (by decide) advanced (by simp [advanced,e0]) (by simp [advanced,e4])
    (level+1) (by simp [advanced,childAt])
  exact ⟨_,by omega,a.sequence b⟩
end Counting.StackMachine.AuditPrefix
end
section
namespace Counting.StackMachine.AuditPrefix
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
abbrev saveIfFlat : Routine 50 := branchRoutine 43 saveAnchor (skip 50)
theorem saveIfFlat_executes (store : Store 50) (level : Nat) (flat : Bool)
    (levelAt : store 30=level.bits) (e0 : store 0=[]) (e4 : store 4=[]) (flag : store 43=[flat]) :
    ∃ time ≤ (store 46).length+9*level.size+16,Executes saveIfFlat store time
      (Function.update (Function.update store 43 []) 46
        (if flat then (level+1).bits else store 46)) := by
  let consumed:=Function.update store 43 []
  cases flat with
  | false=>
    have branch:=branch_executes_false (43:Fin 52) saveAnchor (skip 50) store consumed [] 0 flag
      (skip_executes consumed)
    have final : Function.update consumed 46 (store 46)=consumed := by
      have same : consumed 46=store 46 := by simp [consumed]
      rw [←same,Function.update_eq_self]
    refine ⟨1,by omega,?_⟩
    change Executes saveIfFlat store 1 (Function.update consumed 46 (store 46))
    rw [final]
    exact branch
  | true=>
    obtain ⟨time,bound,run⟩:=saveAnchor_executes consumed level
      (by simp [consumed,levelAt]) (by simp [consumed,e0]) (by simp [consumed,e4])
    have branch:=branch_executes_true (43:Fin 52) saveAnchor (skip 50) store _ [] time flag run
    have same : (consumed 46).length=(store 46).length := by simp [consumed]
    rw [same] at bound
    exact ⟨1+time,by omega,branch⟩
end Counting.StackMachine.AuditPrefix
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.NaturalCall
open Routine
theorem callAt_executes {registers : Nat} (routine : Routine 11)
    (roles : Fin 13 ↪ Fin (registers+2)) (store : Fin (registers+2) → List Bool)
    (first second result : List Bool) (time : Nat)
    (restricted : store ∘ roles = file first second [] [] [] [] [])
    (executed : Executes routine (file first second [] [] [] [] []) time
      (file first second result [] [] [] [])) :
    Executes (relocate routine roles) store time (Function.update store (roles 2) result) := by
  have output : file first second result [] [] [] [] =
      Function.update (file first second [] [] [] [] []) 2 result := by
    funext r; fin_cases r <;> rfl
  rw [output,← restricted] at executed
  have relocated := relocate_executes routine roles store time
    (Function.update (store ∘ roles) 2 result) executed
  rw [relocatedStore_update,relocatedStore_original] at relocated
  exact relocated
end Counting.StackMachine.NaturalCall
end
section
namespace Counting.TimingProtocolLocal
open DirectedCounting PaperHistory
variable {V : Type} [Fintype V]
variable (G : ℕ → V → V → ℕ) (leader : V → Bool)
structure Concrete (m final anchor : ℕ) (visible : ∀ r, Finset (Node G leader r))
    (candidate : ∀ r, Node G leader r → ℕ)
    extends CreditHistory.PrefixChecks G leader m anchor visible candidate where
  anchor_positive : 1 ≤ anchor
  anchor_le_final : anchor ≤ final
  all_parent_visible : ∀ r, r < final → ∀ i ∈ visible (r + 1), PaperHistory.parent G leader r i ∈ visible r
  all_children_nonempty : ∀ r, r < final → ∀ u ∈ visible r,
    ((visible (r + 1)).filter (fun i => PaperHistory.parent G leader r i = u)).Nonempty
  suffix_nonflat : ∀ r, anchor ≤ r → r < final →
    ¬ ∀ u ∈ visible r, ((visible (r + 1)).filter (fun i => PaperHistory.parent G leader r i = u)).card = 1
  suffix_audit : ∀ u ∈ visible anchor,
    ((visible final).filter (fun i => CoreHistory.ancestor G leader anchor final i = u)).card ≤ candidate anchor u
theorem image_children (r : ℕ) (nodes : Finset (Node G leader (r + 1))) (u : Node G leader r) :
    (nodes.image (nodeHistory G leader (r + 1))).filter (fun H => parent r H = nodeHistory G leader r u) =
      (nodes.filter (fun c => PaperHistory.parent G leader r c = u)).image (nodeHistory G leader (r + 1)) := by
  rw [Finset.filter_image]
  congr 1
  ext c
  simp only [Finset.mem_filter, nodeHistory_parent, (nodeHistory_injective G leader r).eq_iff]
theorem image_descendants (r t : ℕ) (hrt : r ≤ t) (nodes : Finset (Node G leader t)) (u : Node G leader r) :
    (nodes.image (nodeHistory G leader t)).filter (fun H => ancestor r t H = nodeHistory G leader r u) =
      (nodes.filter (fun c => CoreHistory.ancestor G leader r t c = u)).image (nodeHistory G leader t) := by
  rw [Finset.filter_image]
  congr 1
  ext c
  simp only [Finset.mem_filter, nodeHistory_ancestor G leader r t hrt, (nodeHistory_injective G leader r).eq_iff]
theorem image_leaders (r : ℕ) (nodes : Finset (Node G leader r)) :
    (nodes.image (nodeHistory G leader r)).filter (fun H => input r H = true) =
      (nodes ∩ Finset.univ.filter (fun c => label G leader r c = true)).image (nodeHistory G leader r) := by
  rw [Finset.filter_image]
  congr 1
  ext c
  simp only [Finset.mem_filter, nodeHistory_input, Finset.mem_inter, Finset.mem_univ, true_and]
theorem sum_image_history {M : Type*} [AddCommMonoid M]
    (r : ℕ) (nodes : Finset (Node G leader r)) (f : FullHistory r → M) :
    (∑ H ∈ nodes.image (nodeHistory G leader r), f H) = ∑ c ∈ nodes, f (nodeHistory G leader r c) :=
  Finset.sum_image (fun _ _ _ _ heq => nodeHistory_injective G leader r heq)
namespace Certificate
variable {G leader} {ell m final anchor : ℕ}
  {visible : ∀ r, Finset (Node G leader r)} {localVisible : ∀ r, Finset (FullHistory r)}
  {candidate : ∀ r, FullHistory r → ℕ}
theorem toConcrete (C : Certificate ell m final anchor localVisible candidate)
    (count : FlatHistory.leaderCount leader = ell)
    (images : ∀ r, r ≤ final → localVisible r = (visible r).image (nodeHistory G leader r)) :
    Concrete G leader m final anchor visible (fun r c => candidate r (nodeHistory G leader r c)) := by
  have memImage : ∀ r, r ≤ final → ∀ c,
      nodeHistory G leader r c ∈ localVisible r ↔ c ∈ visible r := by
    intro r hr c
    rw [images r hr]
    exact Finset.mem_image.trans ⟨fun ⟨d, hd, heq⟩ => nodeHistory_injective G leader r heq ▸ hd,
      fun hc => ⟨c, hc, rfl⟩⟩
  have sumEq : ∀ r, r ≤ final → ∀ f : FullHistory r → ℕ,
      (∑ H ∈ localVisible r, f H) = ∑ c ∈ visible r, f (nodeHistory G leader r c) := by
    intro r hr f
    rw [images r hr, sum_image_history]
  have childImage : ∀ r, r < final → ∀ u,
      (localVisible (r + 1)).filter (fun H => parent r H = nodeHistory G leader r u) =
        ((visible (r + 1)).filter (fun c => PaperHistory.parent G leader r c = u)).image (nodeHistory G leader (r + 1)) := by
    intro r hr u
    rw [images (r + 1) (by omega), image_children]
  have anchorBound := C.anchor_le_final
  refine {
    leader_positive := count ▸ C.leader_positive
    anchor_positive := C.anchor_positive
    anchor_le_final := C.anchor_le_final
    anchor_candidate_positive := fun c hc => C.anchor_candidate_positive _ ((memImage anchor C.anchor_le_final c).mpr hc)
    anchor_leader_candidate := ?_
    anchor_total := ?_
    parent_visible := ?_
    all_parent_visible := ?_
    children_nonempty := ?_
    all_children_nonempty := ?_
    backward := ?_
    candidate_flow := ?_
    suffix_nonflat := ?_
    suffix_audit := ?_ }
  · have normalized := C.anchor_leader_candidate
    rw [images anchor C.anchor_le_final, image_leaders, sum_image_history] at normalized
    exact normalized.trans count.symm
  · simpa only [sumEq anchor C.anchor_le_final] using C.anchor_total
  · intro r hr c hc
    apply (memImage r (by omega) _).mp
    rw [← nodeHistory_parent]
    exact C.parent_visible r (by omega) _ ((memImage (r + 1) (by omega) c).mpr hc)
  · intro r hr u hu
    have child := C.children_nonempty r (by omega) _ ((memImage r (by omega) u).mpr hu)
    rw [childImage r (by omega) u] at child
    exact Finset.image_nonempty.mp child
  · intro r hr u hu
    have back := C.backward r hr _ ((memImage r (by omega) u).mpr hu)
    rwa [childImage r (by omega) u, sum_image_history] at back
  · intro r hr u hu
    have flow := C.candidate_flow r hr _ ((memImage r (by omega) u).mpr hu)
    rw [sumEq (r + 1) (by omega), sumEq (r + 1) (by omega)] at flow
    simpa only [nodeHistory_parent, nodeHistory_degree, nodeHistory_red,
      (nodeHistory_injective G leader r).eq_iff] using flow
  · intro r hr c hc
    apply (memImage r (by omega) _).mp
    rw [← nodeHistory_parent]
    exact C.parent_visible r hr _ ((memImage (r + 1) (by omega) c).mpr hc)
  · intro r hr u hu
    have child := C.children_nonempty r hr _ ((memImage r (by omega) u).mpr hu)
    rw [childImage r hr u] at child
    exact Finset.image_nonempty.mp child
  · intro r hr hrf flat
    apply C.suffix_nonflat r hr hrf
    intro H hH
    rw [images r (by omega)] at hH
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hH
    rw [childImage r hrf u, Finset.card_image_of_injective _ (nodeHistory_injective G leader (r + 1))]
    exact flat u hu
  · intro u hu
    have audit := C.suffix_audit _ ((memImage anchor C.anchor_le_final u).mpr hu)
    rw [images final le_rfl, image_descendants G leader anchor final C.anchor_le_final,
      Finset.card_image_of_injective _ (nodeHistory_injective G leader final)] at audit
    exact audit
end Certificate
namespace Concrete
variable {G leader} {m final anchor : ℕ}
  {visible : ∀ r, Finset (Node G leader r)} {candidate : ∀ r, Node G leader r → ℕ}
noncomputable def extendCandidate (candidate : ∀ r, Node G leader r → ℕ)
    (r : ℕ) (H : FullHistory r) : ℕ := by
  classical
  exact if realized : ∃ c, nodeHistory G leader r c = H then candidate r realized.choose else 0
@[simp] theorem extendCandidate_node (r : ℕ) (c : Node G leader r) :
    extendCandidate candidate r (nodeHistory G leader r c) = candidate r c := by
  classical
  unfold extendCandidate
  rw [dif_pos ⟨c, rfl⟩]
  congr 1
  exact nodeHistory_injective G leader r (Classical.choose_spec (show ∃ d, nodeHistory G leader r d = nodeHistory G leader r c from ⟨c, rfl⟩))
theorem toLocal (C : Concrete G leader m final anchor visible candidate)
    {ell : ℕ} (count : FlatHistory.leaderCount leader = ell)
    (localVisible : ∀ r, Finset (FullHistory r))
    (images : ∀ r, r ≤ final → localVisible r = (visible r).image (nodeHistory G leader r)) :
    Certificate ell m final anchor localVisible (extendCandidate candidate) := by
  have anchorBound := C.anchor_le_final
  have member : ∀ r, r ≤ final → ∀ c ∈ visible r, nodeHistory G leader r c ∈ localVisible r := by
    intro r hr c hc
    rw [images r hr]
    exact Finset.mem_image.mpr ⟨c, hc, rfl⟩
  have representative : ∀ r, r ≤ final → ∀ H ∈ localVisible r,
      ∃ c ∈ visible r, nodeHistory G leader r c = H := by
    intro r hr H hH
    rw [images r hr] at hH
    exact Finset.mem_image.mp hH
  have childImage : ∀ r, r < final → ∀ u,
      (localVisible (r + 1)).filter (fun H => parent r H = nodeHistory G leader r u) =
        ((visible (r + 1)).filter (fun c => PaperHistory.parent G leader r c = u)).image (nodeHistory G leader (r + 1)) := by
    intro r hr u
    rw [images (r + 1) (by omega), image_children]
  refine {
    leader_positive := count ▸ C.leader_positive
    anchor_positive := C.anchor_positive
    anchor_le_final := C.anchor_le_final
    anchor_candidate_positive := ?_
    anchor_leader_candidate := ?_
    anchor_total := ?_
    parent_visible := ?_
    children_nonempty := ?_
    backward := ?_
    candidate_flow := ?_
    suffix_nonflat := ?_
    suffix_audit := ?_ }
  · intro H hH
    obtain ⟨c, hc, rfl⟩ := representative anchor anchorBound H hH
    simpa only [extendCandidate_node] using C.anchor_candidate_positive c hc
  · rw [images anchor anchorBound, image_leaders, sum_image_history]
    simpa only [extendCandidate_node, count] using C.anchor_leader_candidate
  · rw [images anchor anchorBound, sum_image_history]
    simpa only [extendCandidate_node] using C.anchor_total
  · intro r hr H hH
    obtain ⟨c, hc, rfl⟩ := representative (r + 1) (by omega) H hH
    rw [nodeHistory_parent]
    exact member r (by omega) _ (C.all_parent_visible r hr c hc)
  · intro r hr H hH
    obtain ⟨c, hc, rfl⟩ := representative r (by omega) H hH
    rw [childImage r hr c]
    exact (C.all_children_nonempty r hr c hc).image _
  · intro r hr H hH
    obtain ⟨c, hc, rfl⟩ := representative r (by omega) H hH
    rw [childImage r (by omega) c, sum_image_history]
    simpa only [extendCandidate_node] using C.backward r hr c hc
  · intro r hr H hH
    obtain ⟨c, hc, rfl⟩ := representative r (by omega) H hH
    rw [images (r + 1) (by omega), sum_image_history, sum_image_history]
    simpa only [nodeHistory_parent, nodeHistory_degree, nodeHistory_red, extendCandidate_node,
      (nodeHistory_injective G leader r).eq_iff] using C.candidate_flow r hr c hc
  · intro r hr hrf flat
    apply C.suffix_nonflat r hr hrf
    intro c hc
    have one := flat _ (member r (by omega) c hc)
    rwa [childImage r hrf c, Finset.card_image_of_injective _ (nodeHistory_injective G leader (r + 1))] at one
  · intro H hH
    obtain ⟨c, hc, rfl⟩ := representative anchor anchorBound H hH
    rw [images final le_rfl, image_descendants G leader anchor final anchorBound,
      Finset.card_image_of_injective _ (nodeHistory_injective G leader final), extendCandidate_node]
    exact C.suffix_audit c hc
theorem toCore (C : Concrete G leader m m anchor visible candidate) :
    CoreHistory.PaperChecks G leader m anchor visible candidate where
  anchor_positive := C.anchor_positive
  anchor_le_final := C.anchor_le_final
  leaders_positive := C.leader_positive
  anchor_candidate_positive := C.anchor_candidate_positive
  anchor_leader_candidate := C.anchor_leader_candidate
  parent_visible := C.all_parent_visible
  children_nonempty := C.all_children_nonempty
  backward := C.backward
  candidate_flow := C.candidate_flow
  anchor_total := C.anchor_total
  suffix_nonflat := C.suffix_nonflat
  suffix_audit := C.suffix_audit
theorem toShort (C : Concrete G leader m (m - 1) anchor visible candidate) :
    ShortAudit.Checks G leader m anchor visible candidate where
  toPrefixChecks := C.toPrefixChecks
  anchor_positive := C.anchor_positive
  anchor_le_final := C.anchor_le_final
  all_parent_visible := C.all_parent_visible
  all_children_nonempty := C.all_children_nonempty
  suffix_nonflat := C.suffix_nonflat
  suffix_audit := C.suffix_audit
theorem ofCore (C : CoreHistory.Checks G leader m anchor visible candidate) :
    Concrete G leader m m anchor visible candidate where
  leader_positive := C.leaders_positive
  anchor_positive := C.anchor_positive
  anchor_le_final := C.anchor_le_final
  anchor_candidate_positive := C.candidate_positive anchor le_rfl
  anchor_leader_candidate := C.leader_candidate anchor le_rfl
  anchor_total := C.anchor_total
  parent_visible := fun r hr => C.parent_visible r (lt_of_lt_of_le hr C.anchor_le_final)
  children_nonempty := fun r hr => C.children_nonempty r (lt_of_lt_of_le hr C.anchor_le_final)
  all_parent_visible := C.parent_visible
  all_children_nonempty := C.children_nonempty
  backward := C.backward
  candidate_flow := C.candidate_flow
  suffix_nonflat := C.suffix_nonflat
  suffix_audit := C.suffix_audit
theorem ofShort (C : ShortAudit.Checks G leader m anchor visible candidate) :
    Concrete G leader m (m - 1) anchor visible candidate where
  toPrefixChecks := C.toPrefixChecks
  anchor_positive := C.anchor_positive
  anchor_le_final := C.anchor_le_final
  all_parent_visible := C.all_parent_visible
  all_children_nonempty := C.all_children_nonempty
  suffix_nonflat := C.suffix_nonflat
  suffix_audit := C.suffix_audit
end Concrete
end Counting.TimingProtocolLocal
end


