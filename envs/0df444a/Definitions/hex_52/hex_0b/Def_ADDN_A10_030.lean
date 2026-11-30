-- Prove2me | Definitions.hex_52.hex_0b.Def_ADDN_A10_030
-- name    : ADDN_A10_030
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:36:22.855847+00:00
-- url     : https://prove2.me/theorems/520baac1-4cdc-51a0-8241-125be1879c27
-- title:
--   ADDN library part A10_030
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackProtocolAuditOutput`, `Counting.StackProtocolAuditSelected`, `Counting.StackProtocolAuditComplete`, `Counting.StackProtocolAuditPolynomial`, `Counting.StackProtocolDecisionBank`, `Counting.StackProtocolDecisionTransfers`, `Counting.StackProtocolDecisionInput`, `Counting.StackProtocolDecisionOutput`, `Counting.StackProtocolDecisionControl`, `Counting.StackProtocolDecisionComplete`, `Counting.StackProtocolDecisionPolynomial`, `Counting.StackCoreAuditComplete`, `Counting.StackCoreAuditPolynomial`, `Counting.StackCoreAuditRefinement`, `Counting.StackCoreDecisionComplete`, `Counting.StackCoreDecisionPolynomial`, `Counting.StackProtocolAdvanceBank`, `Counting.StackProtocolAdvanceTransfers` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A09_017`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_b6.hex_dd.Def_ADDN_A09_017

section
namespace Counting.StackMachine.ProtocolAudit
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev emitCandidate : Routine 70 := sequence (prependSaved 3)
  (sequence (move 69 0 1 71) (pushBit 1 true))
theorem emitCandidate_executes (vista : Executable.Vista) (leaders round candidate last : Nat) :
    ∃ time≤ 30*(candidate.size+1),
      Executes emitCandidate (file [] [] (metadata vista leaders round candidate last)) time
        (file [] (outputWord (some candidate)) (metadata vista leaders round candidate last)) := by
  let saved:=metadata vista leaders round candidate last
  have a:=prependSaved_executes 3 (by decide) [] [] saved rfl rfl
  simp only [List.append_nil] at a
  have b:=move_executes 69 (0:Fin 72) 1 71 (by decide) (by decide) (by decide)
    (file (Encoding.natural.encode candidate) [] saved) (by simp [file,saved,metadata])
  have source:file (Encoding.natural.encode candidate) [] saved 0=Encoding.natural.encode candidate := by simp [file]
  have vacant:file (Encoding.natural.encode candidate) [] saved 1=[] := by simp [file]
  rw [source,vacant,List.append_nil] at b
  have middle : Function.update (Function.update (file (Encoding.natural.encode candidate) [] saved) 1
      (Encoding.natural.encode candidate)) 0 []=file [] (Encoding.natural.encode candidate) saved := by
    funext r;by_cases zero:r=0 <;> by_cases one:r=1 <;> simp [file,zero,one]
  rw [middle] at b
  have c:=pushBit_executes (1:Fin 72) true (file [] (Encoding.natural.encode candidate) saved)
  have target : Function.update (file [] (Encoding.natural.encode candidate) saved) 1
      (true::file [] (Encoding.natural.encode candidate) saved 1)=file [] (outputWord (some candidate)) saved := by
    funext r;by_cases one:r=1 <;> simp [file,one,outputWord,Encoding.optional]
  rw [target] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  change 10*candidate.bits.length+7+1+(6*(Encoding.natural.encode candidate).length+4+1+1)≤ _
  rw [Encoding.bits_length,Encoding.natural_length]
  omega
abbrev acceptAudit : Routine 70 := sequence (clear 1) emitCandidate
abbrev finishAudit : Routine 70 := branchRoutine 1 acceptAudit (pushBit 1 false)
theorem finishAudit_executes (vista : Executable.Vista) (leaders round candidate last : Nat)
    (result : Option Executable.AuditWitness) :
    ∃ time≤ (AuditComplete.witnessWord result).length+31*(candidate.size+1)+3,
      Executes finishAudit
        (file [] (AuditComplete.witnessWord result) (metadata vista leaders round candidate last)) time
        (file [] (outputWord (if result.isSome then some candidate else none))
          (metadata vista leaders round candidate last)) := by
  let saved:=metadata vista leaders round candidate last
  cases result with
  | none =>
    have a:=pushBit_executes (1:Fin 72) false (file [] [] saved)
    have target:Function.update (file [] [] saved) 1 (false::file [] [] saved 1)=file [] [false] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    rw [target] at a
    have popped:Function.update (file [] [false] saved) 1 []=file [] [] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    have run:=branch_executes_false (1:Fin 72) acceptAudit (pushBit 1 false)
      (file [] [false] saved) _ [] 1 (by simp [file]) (by rw [popped];exact a)
    exact ⟨2,by simp [AuditComplete.witnessWord],run⟩
  | some witness =>
    let payload:=Encoding.natural.encode witness.anchor++(Encoding.array Encoding.natural).encode witness.weights
    have a:=clear_executes (1:Fin 72) (file [] payload saved)
    have source:file [] payload saved 1=payload := by simp [file]
    rw [source] at a
    have emptied:Function.update (file [] payload saved) 1 []=file [] [] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    rw [emptied] at a
    obtain ⟨b,bbound,brun⟩:=emitCandidate_executes vista leaders round candidate last
    have cleared:=a.sequence brun
    have popped:Function.update (file [] (true::payload) saved) 1 payload=file [] payload saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    have run:=branch_executes_true (1:Fin 72) acceptAudit (pushBit 1 false)
      (file [] (true::payload) saved) _ payload _ (by simp [file]) (by rw [popped];exact cleared)
    refine ⟨_,?_,run⟩
    change 1+(payload.length+1+1+b)≤ (true::payload).length+31*(candidate.size+1)+3
    simp only [List.length_cons]
    omega
end Counting.StackMachine.ProtocolAudit
end
section
namespace Counting.StackMachine.ProtocolAudit
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev selected : Routine 70 := sequence prepareSelected (sequence auditCall finishAudit)
def selectedBudget (vista : Executable.Vista) (leaders candidate last : Nat) : Nat :=
  100*((AuditPrefix.inputWord vista leaders candidate last).length+1)+
    2*AuditComplete.completeBudget vista leaders candidate last+5
theorem selected_executes (vista : Executable.Vista) (leaders round candidate last : Nat) :
    ∃ time≤ selectedBudget vista leaders candidate last,
      Executes selected
        (file [] (selectedWord candidate last) (metadata vista leaders round 0 0)) time
        (file [] (outputWord (if (Executable.audit? vista leaders candidate last).isSome then some candidate else none))
          (metadata vista leaders round candidate last)) := by
  obtain ⟨a,abound,arun⟩:=prepareSelected_executes vista leaders round candidate last
  obtain ⟨b,bbound,brun⟩:=AuditComplete.complete_executes vista leaders candidate last
  have witnessLength:=AuditComplete.executed_output_length _ _ _ _ brun
  have lifted:=lift_executes _ (by decide) _ _ (metadata vista leaders round candidate last) _ brun
  obtain ⟨c,cbound,crun⟩:=finishAudit_executes vista leaders round candidate last
    (Executable.audit? vista leaders candidate last)
  have size:=AuditPrefix.inputWord_length vista leaders candidate last
  exact ⟨_,by dsimp only [selectedBudget];omega,arun.sequence (lifted.sequence crun)⟩
abbrev afterSchedule : Routine 70 := branchRoutine 1 selected (pushBit 1 false)
def afterScheduleBudget (vista : Executable.Vista) (leaders : Nat) (choice : Option (Nat×Nat)) : Nat :=
  match choice with
  | none=>2
  | some (candidate,last)=>selectedBudget vista leaders candidate last+1
theorem afterSchedule_executes (vista : Executable.Vista) (leaders round : Nat) (choice : Option (Nat×Nat)) :
    ∃ time output,time≤ afterScheduleBudget vista leaders choice ∧
      Executes afterSchedule
        (file [] (ProtocolSchedule.outputWord choice) (metadata vista leaders round 0 0)) time output ∧
      output 1=outputWord (choice.bind fun pair=>
        if (Executable.audit? vista leaders pair.1 pair.2).isSome then some pair.1 else none) := by
  let saved:=metadata vista leaders round 0 0
  cases choice with
  | none =>
    have a:=pushBit_executes (1:Fin 72) false (file [] [] saved)
    have target:Function.update (file [] [] saved) 1 (false::file [] [] saved 1)=file [] [false] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    rw [target] at a
    have popped:Function.update (file [] [false] saved) 1 []=file [] [] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    have run:=branch_executes_false (1:Fin 72) selected (pushBit 1 false)
      (file [] [false] saved) _ [] 1 (by simp [file]) (by rw [popped];exact a)
    exact ⟨2,file [] [false] saved,by rfl,run,by simp [file,outputWord,Encoding.optional]⟩
  | some pair =>
    rcases pair with ⟨candidate,last⟩
    obtain ⟨time,bounded,run⟩:=selected_executes vista leaders round candidate last
    have popped:Function.update (file [] (ProtocolSchedule.outputWord (some (candidate,last))) saved) 1
        (selectedWord candidate last)=file [] (selectedWord candidate last) saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    have branch:=branch_executes_true (1:Fin 72) selected (pushBit 1 false)
      (file [] (ProtocolSchedule.outputWord (some (candidate,last))) saved) _ (selectedWord candidate last) time rfl
      (by rw [popped];exact run)
    exact ⟨_,_,by dsimp only [afterScheduleBudget];omega,branch,by simp [file]⟩
end Counting.StackMachine.ProtocolAudit
end
section
namespace Counting.StackMachine.ProtocolAudit
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev completeRaw : Routine 70 := sequence prepareInput (sequence schedulerCall afterSchedule)
def rawBudget (vista : Executable.Vista) (leaders round : Nat) : Nat :=
  40*((inputWord vista leaders round).length+1)+4000*((ProtocolSchedule.inputWord leaders round).length+1)+
    afterScheduleBudget vista leaders (Executable.candidateAt leaders round)+2
theorem completeRaw_executes (vista : Executable.Vista) (leaders round : Nat) :
    ∃ time output,time≤ rawBudget vista leaders round ∧
      Executes completeRaw (inputStore 70 (inputWord vista leaders round)) time output ∧
      output 1=outputWord (answer vista leaders round) := by
  obtain ⟨a,abound,arun⟩:=prepareInput_executes vista leaders round
  obtain ⟨b,bbound,brun⟩:=ProtocolSchedule.complete_executes leaders round
  have lifted:=lift_executes _ (by decide) _ _ (metadata vista leaders round 0 0) _ brun
  obtain ⟨c,output,cbound,crun,result⟩:=afterSchedule_executes vista leaders round
    (Executable.candidateAt leaders round)
  exact ⟨_,output,by dsimp only [rawBudget];omega,arun.sequence (lifted.sequence crun),result⟩
abbrev complete : Routine 70 := isolate completeRaw
def completeBudget (vista : Executable.Vista) (leaders round : Nat) : Nat :=
  73*(rawBudget vista leaders round+(inputWord vista leaders round).length+3)
theorem complete_executes (vista : Executable.Vista) (leaders round : Nat) :
    ∃ time≤ completeBudget vista leaders round,
      Executes complete (inputStore 70 (inputWord vista leaders round)) time
        (outputStore 70 (outputWord (answer vista leaders round))) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista leaders round
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have rawHalt : ∃ time last,time≤ rawBudget vista leaders round ∧
      HaltsAt completeRaw.program (inputWord vista leaders round) time last ∧
      last.store 1=outputWord (answer vista leaders round) :=
    ⟨rawTime,finish,rawBound,⟨ran,halted⟩,by rw [stored];exact result⟩
  obtain ⟨time,bounded,run⟩:=isolate_halts completeRaw (inputWord vista leaders round)
    (outputWord (answer vista leaders round)) _ rawHalt
  exact ⟨time,bounded,run⟩
end Counting.StackMachine.ProtocolAudit
end
section
namespace Counting.StackMachine.ProtocolAudit
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem selected_input_bounded (vista : Executable.Vista) (leaders round candidate last : Nat)
    (chosen : Executable.candidateAt leaders round=some (candidate,last)) :
    (AuditPrefix.inputWord vista leaders candidate last).length+1≤
      4002*((inputWord vista leaders round).length+1) := by
  obtain ⟨time,bounded,run⟩:=ProtocolSchedule.complete_executes leaders round
  rw [chosen] at run
  have length:=AuditComplete.executed_output_length _ _ _ _ run
  change (true::selectedWord candidate last).length≤ (ProtocolSchedule.inputWord leaders round).length+time at length
  simp only [List.length_cons] at length
  have selected:=selectedWord_length candidate last
  have audit:=AuditPrefix.inputWord_length vista leaders candidate last
  have input:=inputWord_length vista leaders round
  have schedule:(ProtocolSchedule.inputWord leaders round).length=2*leaders.size+2*round.size+2 := by
    simp [ProtocolSchedule.inputWord,Encoding.natural_length];omega
  omega
theorem rawBudget_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders round : Nat),
      rawBudget vista leaders round≤ coefficient*((inputWord vista leaders round).length+1)^degree := by
  obtain ⟨coefficient,degree,polynomial⟩:=AuditComplete.completeCostBound_poly
  let factor:=500006+2*coefficient*4002^degree
  refine ⟨factor,degree+1,?_⟩
  intro vista leaders round
  let size:=(inputWord vista leaders round).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have raised:size≤ size^(degree+1):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+1):=Nat.one_le_pow _ _ positive
  have schedule:(ProtocolSchedule.inputWord leaders round).length+1≤ size := by
    simp only [size,inputWord,ProtocolSchedule.inputWord,List.length_append]
    omega
  cases chosen:Executable.candidateAt leaders round with
  | none =>
    simp only [rawBudget,chosen,afterScheduleBudget]
    change 40*size+4000*((ProtocolSchedule.inputWord leaders round).length+1)+2+2≤ factor*size^(degree+1)
    have factorLarge:500006≤ factor := by dsimp only [factor];omega
    have enlarge:=Nat.mul_le_mul_right (size^(degree+1)) factorLarge
    omega
  | some pair =>
    rcases pair with ⟨candidate,last⟩
    have inputLimit:=selected_input_bounded vista leaders round candidate last chosen
    have auditBound:AuditComplete.completeBudget vista leaders candidate last≤
        coefficient*(4002*size)^degree := by
      exact (AuditComplete.completeBudget_bounded vista leaders candidate last).trans
        ((polynomial _ (by omega)).trans (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_left inputLimit degree)))
    have powers:size^degree≤ size^(degree+1):=Nat.pow_le_pow_right positive (by omega)
    have auditRaised:2*AuditComplete.completeBudget vista leaders candidate last≤
        (2*coefficient*4002^degree)*size^(degree+1) := by
      calc
        _≤ 2*(coefficient*(4002*size)^degree):=Nat.mul_le_mul_left 2 auditBound
        _= (2*coefficient*4002^degree)*size^degree := by rw [mul_pow];ring
        _≤ (2*coefficient*4002^degree)*size^(degree+1):=Nat.mul_le_mul_left _ powers
    simp only [rawBudget,chosen,afterScheduleBudget,selectedBudget]
    change 40*size+4000*((ProtocolSchedule.inputWord leaders round).length+1)+
      (100*((AuditPrefix.inputWord vista leaders candidate last).length+1)+
        2*AuditComplete.completeBudget vista leaders candidate last+5+1)+2≤ factor*size^(degree+1)
    dsimp only [factor]
    rw [Nat.add_mul]
    change (AuditPrefix.inputWord vista leaders candidate last).length+1≤ 4002*size at inputLimit
    omega
theorem completeBudget_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders round : Nat),
      completeBudget vista leaders round≤ coefficient*((inputWord vista leaders round).length+1)^degree := by
  obtain ⟨coefficient,degree,polynomial⟩:=rawBudget_polynomial
  refine ⟨73*coefficient+292,degree+1,?_⟩
  intro vista leaders round
  let size:=(inputWord vista leaders round).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have raised:size≤ size^(degree+1):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+1):=Nat.one_le_pow _ _ positive
  have rawRaised:rawBudget vista leaders round≤ coefficient*size^(degree+1):=
    (polynomial vista leaders round).trans
      (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_right positive (by omega)))
  unfold completeBudget
  rw [Nat.add_mul,Nat.mul_assoc]
  dsimp only [size] at raised one rawRaised ⊢
  omega
theorem complete_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders round : Nat),
      ∃ time≤ coefficient*((inputWord vista leaders round).length+1)^degree,
        Executes complete (inputStore 70 (inputWord vista leaders round)) time
          (outputStore 70 (outputWord (answer vista leaders round))) := by
  obtain ⟨coefficient,degree,polynomial⟩:=rawBudget_polynomial
  refine ⟨73*coefficient+292,degree+1,?_⟩
  intro vista leaders round
  obtain ⟨time,bounded,run⟩:=complete_executes vista leaders round
  let size:=(inputWord vista leaders round).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have raised:size≤ size^(degree+1):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+1):=Nat.one_le_pow _ _ positive
  have rawRaised:rawBudget vista leaders round≤ coefficient*size^(degree+1):=
    (polynomial vista leaders round).trans
      (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_right positive (by omega)))
  refine ⟨time,bounded.trans ?_,run⟩
  unfold completeBudget
  rw [Nat.add_mul,Nat.mul_assoc]
  dsimp only [size] at raised one rawRaised ⊢
  omega
end Counting.StackMachine.ProtocolAudit
end
section
namespace Counting.StackMachine.ProtocolDecision
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def file (input output : List Bool) (saved : Fin 8 → List Bool) : Store 78 :=
  fun r=>if r=0 then input else if r=1 then output
    else if h:r.val<72 then [] else saved ⟨r.val-72,by omega⟩
def roles (extra : Nat) (fits : extra≤ 70) : Fin (extra+2) ↪ Fin 80 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 80=>r.val) equal)⟩
theorem lift_executes {extra : Nat} (routine : Routine extra) (fits : extra≤ 70)
    (input output : List Bool) (saved : Fin 8 → List Bool) (time : Nat)
    (run : Executes routine (inputStore extra input) time (outputStore extra output)) :
    Executes (relocate routine (roles extra fits)) (file input [] saved) time (file [] output saved) := by
  apply relocate_executes_frame routine (roles extra fits) _ _ _ _ time _ _ _ run
  · funext r
    have inside : (roles extra fits r).val<72 := by change r.val<72;omega
    have zero : roles extra fits r=0 ↔ r=0 := by
      have fixed : roles extra fits 0=0 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    have one : roles extra fits r=1 ↔ r=1 := by
      have fixed : roles extra fits 1=1 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    simp [file,inputStore,zero,one,inside]
  · intro r
    have inside : (roles extra fits r).val<72 := by change r.val<72;omega
    have zero : roles extra fits r=0 ↔ r=0 := by
      have fixed : roles extra fits 0=0 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    have one : roles extra fits r=1 ↔ r=1 := by
      have fixed : roles extra fits 1=1 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    simp [file,outputStore,zero,one,inside]
    intro zero one
    have equal := congrArg Fin.val (zero.symm.trans one)
    simp only [Fin.val_zero,Fin.val_one] at equal
    omega
  · intro r outside
    have r0 : r≠0 := by
      intro equal
      subst r
      exact outside 0 rfl
    have r1 : r≠1 := by
      intro equal
      subst r
      exact outside 1 rfl
    simp [file,r0,r1]
abbrev vistaCall : Routine 78 := relocate ProtocolVista.complete (roles 50 (by decide))
abbrev scheduledAuditCall : Routine 78 := relocate ProtocolAudit.complete (roles 70 (by decide))
end Counting.StackMachine.ProtocolDecision
end
section
namespace Counting.StackMachine.ProtocolDecision
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
def slot (i : Fin 8) : Fin 80 := ⟨72+i.val,by omega⟩
@[simp] theorem file_slot (input output : List Bool) (saved : Fin 8 → List Bool) (i : Fin 8) :
    file input output saved (slot i)=saved i := by
  have nonzero:slot i≠0 := by intro eq;have h:=congrArg Fin.val eq;change 72+i.val=0 at h;omega
  have nonone:slot i≠1 := by intro eq;have h:=congrArg Fin.val eq;change 72+i.val=1 at h;omega
  simp only [file,if_neg nonzero,if_neg nonone]
  simp [slot]
theorem file_update_slot (input output word : List Bool) (saved : Fin 8 → List Bool) (i : Fin 8) :
    Function.update (file input output saved) (slot i) word=
      file input output (Function.update saved i word) := by
  funext r
  by_cases inside:r.val<72
  · have unequal:r≠slot i := by intro eq;have:=congrArg Fin.val eq;simp only [slot] at this;omega
    simp [file,inside,unequal]
  · have nonzero:r≠0 := by intro eq;subst r;simp at inside
    have nonone:r≠1 := by intro eq;subst r;simp at inside
    have equivalent : r=slot i ↔ (⟨r.val-72,by omega⟩:Fin 8)=i := by
      constructor <;> intro eq <;> apply Fin.ext
      · have h:=congrArg Fin.val eq;change r.val=72+i.val at h;change r.val-72=i.val;omega
      · have h:=congrArg Fin.val eq;change r.val-72=i.val at h;change r.val=72+i.val;omega
    simp [file,inside,nonzero,nonone,Function.update_apply,equivalent]
abbrev readField (i : Fin 8) : Routine 78 := ofProgram (unframeProgram 77 0 (slot i) 79)
theorem readField_executes (i : Fin 8) (notScratch:i≠7) (word rest output : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (readField i) (file (Encoding.frame word++rest) output saved) (5*word.length+2)
      (file rest output (Function.update saved i word)) := by
  have sourceDifferent : (0:Fin 80)≠slot i := by intro eq;have h:=congrArg Fin.val eq;change 0=72+i.val at h;omega
  have targetDifferent : slot i≠79 := by
    intro eq;apply notScratch;apply Fin.ext;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have run:=unframe_canonical_executes 77 (0:Fin 80) (slot i) 79 sourceDifferent
    (by decide) targetDifferent (file (Encoding.frame word++rest) output saved) word rest
    (by simp [file]) (by simpa [file,slot] using scratch)
  rw [file_slot,vacant,List.append_nil] at run
  have consumed : Function.update (file (Encoding.frame word++rest) output saved) 0 rest=
      file rest output saved := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rw [consumed,file_update_slot] at run
  exact run
abbrev prependSaved (i : Fin 8) : Routine 78 :=
  sequence (ofProgram (ListPrograms.copyProgram 77 (slot i) 78 79)) (frameRoutine 77 78 0 79)
theorem prependSaved_executes (i : Fin 8) (fits:i.val<6) (input output : List Bool)
    (saved : Fin 8 → List Bool) (temporary:saved 6=[]) (scratch:saved 7=[]) :
    Executes (prependSaved i) (file input output saved) (10*(saved i).length+7)
      (file (Encoding.frame (saved i)++input) output saved) := by
  have different62:slot i≠78 := by intro eq;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have different63:slot i≠79 := by intro eq;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have a:=copy_executes 77 (slot i) 78 79 different62 different63 (by decide)
    (file input output saved) (by simpa [file] using scratch)
  rw [file_slot] at a
  have t:(file input output saved) 78=[] := by simpa [file] using temporary
  rw [t,List.append_nil] at a
  let copied:=Function.update (file input output saved) 78 (saved i)
  have b:=frame_executes_updates 77 (78:Fin 80) 0 79 (by decide) (by decide) (by decide)
    copied (by simp [copied,file,scratch])
  have target : Function.update (Function.update copied 78 []) 0
      (Encoding.frame (copied 78)++copied 0)=file (Encoding.frame (saved i)++input) output saved := by
    funext r
    by_cases zero:r=0 <;> by_cases temp:r=78 <;> simp [copied,file,zero,temp,temporary]
  rw [target] at b
  change Executes _ copied (5*(saved i).length+4) _ at b
  have combined:=a.sequence b
  convert combined using 1 <;> first | rfl | omega
abbrev copySaved (i : Fin 8) : Routine 78 := ofProgram (ListPrograms.copyProgram 77 (slot i) 0 79)
theorem copySaved_executes (i : Fin 8) (notScratch:i≠7) (input output : List Bool)
    (saved : Fin 8 → List Bool) (scratch:saved 7=[]) :
    Executes (copySaved i) (file input output saved) (5*(saved i).length+2)
      (file (saved i++input) output saved) := by
  have different0:slot i≠0 := by intro eq;have h:=congrArg Fin.val eq;change 72+i.val=0 at h;omega
  have different63:slot i≠79 := by
    intro eq;apply notScratch;apply Fin.ext;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have run:=copy_executes 77 (slot i) 0 79 different0 different63 (by decide)
    (file input output saved) (by simpa [file] using scratch)
  rw [file_slot] at run
  have inputAt:file input output saved 0=input := by simp [file]
  rw [inputAt] at run
  have target : Function.update (file input output saved) 0 (saved i++input)=
      file (saved i++input) output saved := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rwa [target] at run
abbrev moveOutput : Routine 78 := move 77 1 0 79
theorem moveOutput_executes (word : List Bool) (saved : Fin 8 → List Bool) (scratch:saved 7=[]) :
    Executes moveOutput (file [] word saved) (6*word.length+4) (file word [] saved) := by
  have run:=move_executes 77 (1:Fin 80) 0 79 (by decide) (by decide) (by decide)
    (file [] word saved) (by simpa [file] using scratch)
  have source:file [] word saved 1=word := by simp [file]
  have target:file [] word saved 0=[] := by simp [file]
  rw [source,target,List.append_nil] at run
  have final : Function.update (Function.update (file [] word saved) 0 word) 1 []=file word [] saved := by
    funext r;by_cases zero:r=0 <;> by_cases one:r=1 <;> simp [file,zero,one]
  rwa [final] at run
abbrev moveInputSaved (i : Fin 8) : Routine 78 := move 77 0 (slot i) 79
theorem moveInputSaved_executes (i : Fin 8) (notScratch:i≠7) (word output : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (moveInputSaved i) (file word output saved) (6*word.length+4)
      (file [] output (Function.update saved i word)) := by
  have different0:(0:Fin 80)≠slot i := by
    intro eq;have h:=congrArg Fin.val eq;change 0=72+i.val at h;omega
  have different63:slot i≠79 := by
    intro eq;apply notScratch;apply Fin.ext;have h:=congrArg Fin.val eq;change 72+i.val=79 at h;omega
  have run:=move_executes 77 (0:Fin 80) (slot i) 79 different0 (by decide) different63
    (file word output saved) (by simpa [file] using scratch)
  have source:file word output saved 0=word := by simp [file]
  rw [source,file_slot,vacant,List.append_nil,file_update_slot] at run
  have target : Function.update (file word output (Function.update saved i word)) 0 []=
      file [] output (Function.update saved i word) := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rwa [target] at run
abbrev saveOutput (i : Fin 8) : Routine 78 := ofProgram (ListPrograms.copyProgram 77 1 (slot i) 79)
theorem saveOutput_executes (i : Fin 8) (notScratch:i≠7) (word input : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (saveOutput i) (file input word saved) (5*word.length+2)
      (file input word (Function.update saved i word)) := by
  have different1:(1:Fin 80)≠slot i := by
    intro eq;have h:=congrArg Fin.val eq;change 1=72+i.val at h;omega
  have different63:slot i≠79 := by
    intro eq;apply notScratch;apply Fin.ext;have h:=congrArg Fin.val eq;change 72+i.val=79 at h;omega
  have run:=copy_executes 77 (1:Fin 80) (slot i) 79 different1 (by decide) different63
    (file input word saved) (by simpa [file] using scratch)
  have source:file input word saved 1=word := by simp [file]
  rwa [source,file_slot,vacant,List.append_nil,file_update_slot] at run
end Counting.StackMachine.ProtocolDecision
end
section
namespace Counting.StackMachine.ProtocolDecision
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def inputWord (vista : Executable.Vista) (leaders : Nat) : List Bool :=
  Encoding.natural.encode leaders++Encoding.vista.encode vista
def outputWord (result : Option Nat) : List Bool := ProtocolAudit.outputWord result
def metadata (vista : Executable.Vista) (leaders round : Nat) (flag : List Bool) : Fin 8 → List Bool :=
  ![leaders.bits,Encoding.vista.encode vista,round.bits,flag,[],[],[],[]]
abbrev prepareInput : Routine 78 := sequence (readField 0)
  (sequence (moveInputSaved 1) (copySaved 1))
theorem prepareInput_executes (vista : Executable.Vista) (leaders : Nat) :
    ∃ time≤ 20*((inputWord vista leaders).length+1),
      Executes prepareInput (inputStore 78 (inputWord vista leaders)) time
        (file (Encoding.vista.encode vista) [] (metadata vista leaders 0 [])) := by
  let code:=Encoding.vista.encode vista
  let zero : Fin 8 → List Bool:=fun _=>[]
  let one:=Function.update zero 0 leaders.bits
  let saved:=metadata vista leaders 0 []
  have a:=readField_executes 0 (by decide) leaders.bits code [] zero rfl rfl
  have b:=moveInputSaved_executes 1 (by decide) code [] one
    (by simp [one,zero]) (by simp [one,zero])
  have begin:file (Encoding.frame leaders.bits++code) [] zero=inputStore 78 (inputWord vista leaders) := by
    funext r;simp [file,inputStore,zero,inputWord,Encoding.natural,code]
  rw [begin] at a
  have final:Function.update one 1 code=saved := by
    funext r;fin_cases r <;> simp [one,zero,saved,metadata,code]
  rw [final] at b
  have c:=copySaved_executes 1 (by decide) [] [] saved rfl
  simp only [List.append_nil] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  change 5*leaders.bits.length+2+1+(6*code.length+4+1+(5*code.length+2))≤ _
  simp only [inputWord,List.length_append,Encoding.natural_length,Encoding.bits_length]
  dsimp only [code]
  omega
abbrev readSummary : Routine 78 := sequence moveOutput (sequence (readField 2) (moveInputSaved 3))
theorem readSummary_executes (vista : Executable.Vista) (leaders : Nat) :
    ∃ time≤ 20*((ProtocolVista.outputWord vista).length+1),
      Executes readSummary (file [] (ProtocolVista.outputWord vista) (metadata vista leaders 0 [])) time
        (file [] [] (metadata vista leaders (vista.node vista.bottom).level [ProtocolVista.allRootLeaders vista])) := by
  let round:=(vista.node vista.bottom).level
  let flag:=ProtocolVista.allRootLeaders vista
  let zero:=metadata vista leaders 0 []
  let one:=Function.update zero 2 round.bits
  have a:=moveOutput_executes (ProtocolVista.outputWord vista) zero rfl
  have b:=readField_executes 2 (by decide) round.bits [flag] [] zero rfl rfl
  have c:=moveInputSaved_executes 3 (by decide) [flag] [] one
    (by simp [one,zero,metadata]) (by simp [one,zero,metadata])
  have final:Function.update one 3 [flag]=metadata vista leaders round [flag] := by
    funext r;fin_cases r <;> simp [one,zero,metadata]
  rw [final] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  simp only [ProtocolVista.outputWord,List.length_append,Encoding.natural_length,Encoding.bits_length,List.length_singleton]
  dsimp only [round]
  omega
end Counting.StackMachine.ProtocolDecision
end
section
namespace Counting.StackMachine.ProtocolDecision
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
abbrev emitLeader : Routine 78 := sequence (prependSaved 0)
  (sequence (move 77 0 1 79) (pushBit 1 true))
theorem emitLeader_executes (vista : Executable.Vista) (leaders round : Nat) (flag : List Bool) :
    ∃ time≤ 30*(leaders.size+1),
      Executes emitLeader (file [] [] (metadata vista leaders round flag)) time
        (file [] (outputWord (some leaders)) (metadata vista leaders round flag)) := by
  let saved:=metadata vista leaders round flag
  have a:=prependSaved_executes 0 (by decide) [] [] saved rfl rfl
  simp only [List.append_nil] at a
  have b:=move_executes 77 (0:Fin 80) 1 79 (by decide) (by decide) (by decide)
    (file (Encoding.natural.encode leaders) [] saved) (by simp [file,saved,metadata])
  have source:file (Encoding.natural.encode leaders) [] saved 0=Encoding.natural.encode leaders := by simp [file]
  have vacant:file (Encoding.natural.encode leaders) [] saved 1=[] := by simp [file]
  rw [source,vacant,List.append_nil] at b
  have middle : Function.update (Function.update (file (Encoding.natural.encode leaders) [] saved) 1
      (Encoding.natural.encode leaders)) 0 []=file [] (Encoding.natural.encode leaders) saved := by
    funext r;by_cases zero:r=0 <;> by_cases one:r=1 <;> simp [file,zero,one]
  rw [middle] at b
  have c:=pushBit_executes (1:Fin 80) true (file [] (Encoding.natural.encode leaders) saved)
  have target : Function.update (file [] (Encoding.natural.encode leaders) saved) 1
      (true::file [] (Encoding.natural.encode leaders) saved 1)=file [] (outputWord (some leaders)) saved := by
    funext r;by_cases one:r=1 <;> simp [file,one,outputWord,ProtocolAudit.outputWord,Encoding.optional]
  rw [target] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  change 10*leaders.bits.length+7+1+(6*(Encoding.natural.encode leaders).length+4+1+1)≤ _
  rw [Encoding.bits_length,Encoding.natural_length]
  omega
abbrev normalInput : Routine 78 := sequence (copySaved 1)
  (sequence (prependSaved 2) (prependSaved 0))
theorem normalInput_executes (vista : Executable.Vista) (leaders round : Nat) (flag : List Bool) :
    ∃ time≤ 30*((ProtocolAudit.inputWord vista leaders round).length+1),
      Executes normalInput (file [] [] (metadata vista leaders round flag)) time
        (file (ProtocolAudit.inputWord vista leaders round) [] (metadata vista leaders round flag)) := by
  let saved:=metadata vista leaders round flag
  have a:=copySaved_executes 1 (by decide) [] [] saved rfl
  have b:=prependSaved_executes 2 (by decide) (saved 1) [] saved rfl rfl
  have c:=prependSaved_executes 0 (by decide) (Encoding.frame (saved 2)++saved 1) [] saved rfl rfl
  simp only [List.append_nil] at a
  have run:=a.sequence (b.sequence c)
  have word:Encoding.frame (saved 0)++(Encoding.frame (saved 2)++saved 1)=ProtocolAudit.inputWord vista leaders round := by
    simp [saved,metadata,ProtocolAudit.inputWord,Encoding.natural,List.append_assoc]
  rw [word] at run
  refine ⟨_,?_,run⟩
  change 5*(Encoding.vista.encode vista).length+2+1+(10*round.bits.length+7+1+(10*leaders.bits.length+7))≤ _
  rw [Encoding.bits_length,Encoding.bits_length]
  have length:=ProtocolAudit.inputWord_length vista leaders round
  omega
abbrev normal : Routine 78 := sequence normalInput scheduledAuditCall
def normalBudget (vista : Executable.Vista) (leaders round : Nat) : Nat :=
  30*((ProtocolAudit.inputWord vista leaders round).length+1)+ProtocolAudit.completeBudget vista leaders round+1
theorem normal_executes (vista : Executable.Vista) (leaders round : Nat) (flag : List Bool) :
    ∃ time≤ normalBudget vista leaders round,
      Executes normal (file [] [] (metadata vista leaders round flag)) time
        (file [] (outputWord (ProtocolAudit.answer vista leaders round)) (metadata vista leaders round flag)) := by
  obtain ⟨a,abound,arun⟩:=normalInput_executes vista leaders round flag
  obtain ⟨b,bbound,brun⟩:=ProtocolAudit.complete_executes vista leaders round
  have lifted:=lift_executes _ (by decide) _ _ (metadata vista leaders round flag) _ brun
  exact ⟨_,by dsimp only [normalBudget];omega,arun.sequence lifted⟩
end Counting.StackMachine.ProtocolDecision
end
section
namespace Counting.StackMachine.ProtocolDecision
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
def roundRoles : Fin 6 ↪ Fin 80 := ⟨![72,74,1,2,3,4],by decide⟩
abbrev compareRound : Routine 78 := Compare.preservingEquality 74 roundRoles
theorem compareRound_executes (vista : Executable.Vista) (leaders round : Nat) (flag : List Bool) :
    ∃ time≤ 6*(leaders.size+round.size)+11,
      Executes compareRound (file [] [] (metadata vista leaders round flag)) time
        (file [] [decide (leaders=round)] (metadata vista leaders round flag)) := by
  let saved:=metadata vista leaders round flag
  have run:=Compare.preservingEquality_executes 74 roundRoles (file [] [] saved) rfl rfl rfl
  change Executes _ _ (Compare.preservingCost leaders.bits round.bits)
    (Function.update (file [] [] saved) 1 [decide (leaders.bits=round.bits)]) at run
  simp only [Encoding.bits_injective.eq_iff] at run
  have target:Function.update (file [] [] saved) 1 [decide (leaders=round)]=
      file [] [decide (leaders=round)] saved := by
    funext r;by_cases one:r=1 <;> simp [file,one]
  rw [target] at run
  exact ⟨_,by simpa only [Encoding.bits_length] using Compare.preservingCost_le leaders.bits round.bits,run⟩
abbrev allLeaderBranch : Routine 78 := branchRoutine 75 emitLeader normal
theorem allLeaderBranch_executes (vista : Executable.Vista) (leaders round : Nat) (flag : Bool) :
    ∃ time output,time≤ normalBudget vista leaders round+30*(leaders.size+1)+1 ∧
      Executes allLeaderBranch (file [] [] (metadata vista leaders round [flag])) time output ∧
      output 1=outputWord (if flag then some leaders else ProtocolAudit.answer vista leaders round) := by
  have popped:Function.update (file [] [] (metadata vista leaders round [flag])) 75 []=
      file [] [] (metadata vista leaders round []) := by
    change Function.update (file [] [] (metadata vista leaders round [flag])) (slot 3) ([]:List Bool)=_
    rw [file_update_slot]
    congr 1
    funext r;fin_cases r <;> simp [metadata]
  cases flag with
  | false=>
    obtain ⟨time,bounded,run⟩:=normal_executes vista leaders round []
    have branch:=branch_executes_false (75:Fin 80) emitLeader normal
      (file [] [] (metadata vista leaders round [false])) _ [] time rfl
      (by rw [popped];exact run)
    exact ⟨_,_,by omega,branch,by simp [file]⟩
  | true=>
    obtain ⟨time,bounded,run⟩:=emitLeader_executes vista leaders round []
    have branch:=branch_executes_true (75:Fin 80) emitLeader normal
      (file [] [] (metadata vista leaders round [true])) _ [] time rfl
      (by rw [popped];exact run)
    exact ⟨_,_,by omega,branch,by simp [file]⟩
abbrev afterRound : Routine 78 := branchRoutine 1 allLeaderBranch normal
def decision (vista : Executable.Vista) (leaders round : Nat) (flag : Bool) : Option Nat :=
  if decide (leaders=round) && flag then some leaders else ProtocolAudit.answer vista leaders round
theorem afterRound_executes (vista : Executable.Vista) (leaders round : Nat) (flag : Bool) :
    ∃ time output,time≤ normalBudget vista leaders round+30*(leaders.size+1)+2 ∧
      Executes afterRound (file [] [decide (leaders=round)] (metadata vista leaders round [flag])) time output ∧
      output 1=outputWord (decision vista leaders round flag) := by
  have popped:Function.update (file [] [decide (leaders=round)] (metadata vista leaders round [flag])) 1 []=
      file [] [] (metadata vista leaders round [flag]) := by
    funext r;by_cases one:r=1 <;> simp [file,one]
  by_cases same:leaders=round
  · obtain ⟨time,output,bounded,run,result⟩:=allLeaderBranch_executes vista leaders round flag
    have branch:=branch_executes_true (1:Fin 80) allLeaderBranch normal
      (file [] [decide (leaders=round)] (metadata vista leaders round [flag])) output [] time
      (by simp [file,same]) (by rw [popped];exact run)
    exact ⟨_,output,by omega,branch,by simpa only [decision,same,decide_true,Bool.true_and] using result⟩
  · obtain ⟨time,bounded,run⟩:=normal_executes vista leaders round [flag]
    have branch:=branch_executes_false (1:Fin 80) allLeaderBranch normal
      (file [] [decide (leaders=round)] (metadata vista leaders round [flag])) _ [] time
      (by simp [file,same]) (by rw [popped];exact run)
    exact ⟨_,_,by omega,branch,by simp [file,decision,same]⟩
abbrev control : Routine 78 := sequence compareRound afterRound
theorem control_executes (vista : Executable.Vista) (leaders round : Nat) (flag : Bool) :
    ∃ time output,time≤ normalBudget vista leaders round+40*(leaders.size+round.size+1)+10 ∧
      Executes control (file [] [] (metadata vista leaders round [flag])) time output ∧
      output 1=outputWord (decision vista leaders round flag) := by
  obtain ⟨a,abound,arun⟩:=compareRound_executes vista leaders round [flag]
  obtain ⟨b,output,bbound,brun,result⟩:=afterRound_executes vista leaders round flag
  exact ⟨_,output,by omega,arun.sequence brun,result⟩
theorem decision_eq_scheduledPlan (vista : Executable.Vista) (leaders : Nat) :
    decision vista leaders (vista.node vista.bottom).level (ProtocolVista.allRootLeaders vista)=
      (Executable.scheduledPlan leaders vista).eval := by
  have guard:decide (leaders=(vista.node vista.bottom).level)=((vista.node vista.bottom).level==leaders) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,beq_iff_eq]
    exact eq_comm
  unfold decision
  rw [guard]
  dsimp only [ProtocolVista.allRootLeaders,Executable.scheduledPlan]
  split
  · rfl
  · unfold ProtocolAudit.answer
    cases Executable.candidateAt leaders (vista.node vista.bottom).level with
    | none=>rfl
    | some pair=>
      rcases pair with ⟨candidate,last⟩
      simp only [Option.bind_some,Executable.SolverPlan.eval_map]
      rfl
end Counting.StackMachine.ProtocolDecision
end
section
namespace Counting.StackMachine.ProtocolDecision
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
abbrev completeRaw : Routine 78 := sequence prepareInput (sequence vistaCall (sequence readSummary control))
def rawBudget (vista : Executable.Vista) (leaders : Nat) : Nat :=
  20*((inputWord vista leaders).length+1)+3000000*((Encoding.vista.encode vista).length+1)^5+
    20*((ProtocolVista.outputWord vista).length+1)+normalBudget vista leaders (vista.node vista.bottom).level+
    40*(leaders.size+(vista.node vista.bottom).level.size+1)+13
theorem completeRaw_executes (vista : Executable.Vista) (leaders : Nat) (valid : vista.valid=true) :
    ∃ time output,time≤ rawBudget vista leaders ∧
      Executes completeRaw (inputStore 78 (inputWord vista leaders)) time output ∧
      output 1=outputWord (Executable.scheduledPlan leaders vista).eval := by
  obtain ⟨a,abound,arun⟩:=prepareInput_executes vista leaders
  obtain ⟨b,bbound,brun⟩:=ProtocolVista.complete_executes vista valid
  have lifted:=lift_executes _ (by decide) _ _ (metadata vista leaders 0 []) _ brun
  obtain ⟨c,cbound,crun⟩:=readSummary_executes vista leaders
  obtain ⟨d,output,dbound,drun,result⟩:=control_executes vista leaders (vista.node vista.bottom).level
    (ProtocolVista.allRootLeaders vista)
  rw [decision_eq_scheduledPlan] at result
  exact ⟨_,output,by dsimp only [rawBudget];omega,arun.sequence (lifted.sequence (crun.sequence drun)),result⟩
abbrev complete : Routine 78 := isolate completeRaw
def completeBudget (vista : Executable.Vista) (leaders : Nat) : Nat :=
  81*(rawBudget vista leaders+(inputWord vista leaders).length+3)
theorem complete_executes (vista : Executable.Vista) (leaders : Nat) (valid : vista.valid=true) :
    ∃ time≤ completeBudget vista leaders,
      Executes complete (inputStore 78 (inputWord vista leaders)) time
        (outputStore 78 (outputWord (Executable.scheduledPlan leaders vista).eval)) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista leaders valid
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have rawHalt : ∃ time last,time≤ rawBudget vista leaders ∧
      HaltsAt completeRaw.program (inputWord vista leaders) time last ∧
      last.store 1=outputWord (Executable.scheduledPlan leaders vista).eval :=
    ⟨rawTime,finish,rawBound,⟨ran,halted⟩,by rw [stored];exact result⟩
  exact isolate_halts completeRaw (inputWord vista leaders)
    (outputWord (Executable.scheduledPlan leaders vista).eval) _ rawHalt
end Counting.StackMachine.ProtocolDecision
end
section
namespace Counting.StackMachine.ProtocolDecision
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
theorem rawBudget_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders : Nat),vista.valid=true →
      rawBudget vista leaders≤ coefficient*((inputWord vista leaders).length+1)^degree := by
  obtain ⟨coefficient,degree,polynomial⟩:=ProtocolAudit.completeBudget_polynomial
  refine ⟨coefficient*4^degree+4000000,degree+5,?_⟩
  intro vista leaders valid
  let round:=(vista.node vista.bottom).level
  let size:=(inputWord vista leaders).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have inputLength:(inputWord vista leaders).length=2*leaders.size+(Encoding.vista.encode vista).length+1 := by
    simp [inputWord,Encoding.natural_length];omega
  have nodeBound:=Encoding.nodeBits_le_vista vista vista.bottom (RealizabilityVerifier.bottom_inside vista valid)
  have depthBound:round.size≤ (Encoding.vista.encode vista).length := by
    unfold Encoding.nodeBits at nodeBound
    dsimp only [round]
    omega
  have vistaBound:(Encoding.vista.encode vista).length+1≤ size := by dsimp only [size];omega
  have summaryBound:(ProtocolVista.outputWord vista).length+1≤ 3*size := by
    simp only [ProtocolVista.outputWord,List.length_append,Encoding.natural_length,List.length_singleton]
    dsimp only [round,size] at depthBound ⊢
    omega
  have labels:leaders.size+round.size+1≤ 2*size := by dsimp only [size];omega
  have auditInput:(ProtocolAudit.inputWord vista leaders round).length+1≤ 4*size := by
    rw [ProtocolAudit.inputWord_length]
    dsimp only [size]
    omega
  have auditBound:ProtocolAudit.completeBudget vista leaders round≤
      coefficient*(4*size)^degree := (polynomial vista leaders round).trans
        (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_left auditInput degree))
  have auditRaised:ProtocolAudit.completeBudget vista leaders round≤
      (coefficient*4^degree)*size^(degree+5) := by
    calc
      _≤ coefficient*(4*size)^degree:=auditBound
      _= (coefficient*4^degree)*size^degree:=by rw [mul_pow];ring
      _≤ (coefficient*4^degree)*size^(degree+5):=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by omega))
  have vistaCost:3000000*((Encoding.vista.encode vista).length+1)^5≤ 3000000*size^(degree+5):=
    Nat.mul_le_mul_left 3000000 ((Nat.pow_le_pow_left vistaBound 5).trans
      (Nat.pow_le_pow_right positive (by omega)))
  have linear:size≤ size^(degree+5):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+5):=Nat.one_le_pow _ _ positive
  unfold rawBudget normalBudget
  change 20*size+3000000*((Encoding.vista.encode vista).length+1)^5+
    20*((ProtocolVista.outputWord vista).length+1)+
    (30*((ProtocolAudit.inputWord vista leaders round).length+1)+ProtocolAudit.completeBudget vista leaders round+1)+
    40*(leaders.size+round.size+1)+13≤ (coefficient*4^degree+4000000)*size^(degree+5)
  rw [Nat.add_mul]
  omega
theorem completeBudget_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders : Nat),vista.valid=true →
      completeBudget vista leaders≤ coefficient*((inputWord vista leaders).length+1)^degree := by
  obtain ⟨coefficient,degree,polynomial⟩:=rawBudget_polynomial
  refine ⟨81*coefficient+324,degree+1,?_⟩
  intro vista leaders valid
  let size:=(inputWord vista leaders).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have linear:size≤ size^(degree+1):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+1):=Nat.one_le_pow _ _ positive
  have raised:rawBudget vista leaders≤ coefficient*size^(degree+1):=
    (polynomial vista leaders valid).trans
      (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_right positive (by omega)))
  unfold completeBudget
  rw [Nat.add_mul,Nat.mul_assoc]
  dsimp only [size] at linear one raised ⊢
  omega
theorem complete_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders : Nat),vista.valid=true →
      ∃ time≤ coefficient*((inputWord vista leaders).length+1)^degree,
        Executes complete (inputStore 78 (inputWord vista leaders)) time
          (outputStore 78 (outputWord (Executable.scheduledPlan leaders vista).eval)) := by
  obtain ⟨coefficient,degree,polynomial⟩:=completeBudget_polynomial
  refine ⟨coefficient,degree,?_⟩
  intro vista leaders valid
  obtain ⟨time,bounded,run⟩:=complete_executes vista leaders valid
  exact ⟨time,bounded.trans (polynomial vista leaders valid),run⟩
end Counting.StackMachine.ProtocolDecision
end
section
namespace Counting.StackMachine.CoreAudit
open Routine ProtocolAudit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def answer (vista : Executable.Vista) (leaders round : Nat) : Option Nat :=
  (CoreSchedule.candidate leaders round).bind fun selected=>
    if (Executable.audit? vista leaders selected.1 selected.2).isSome then some selected.1 else none
abbrev schedulerCall : Routine 70 := relocate CoreSchedule.complete (roles 14 (by decide))
abbrev completeRaw : Routine 70 := sequence prepareInput (sequence schedulerCall afterSchedule)
def rawBudget (vista : Executable.Vista) (leaders round : Nat) : Nat :=
  40*((inputWord vista leaders round).length+1)+4000*((ProtocolSchedule.inputWord leaders round).length+1)+
    afterScheduleBudget vista leaders (CoreSchedule.candidate leaders round)+2
theorem completeRaw_executes (vista : Executable.Vista) (leaders round : Nat) :
    ∃ time output,time≤ rawBudget vista leaders round ∧
      Executes completeRaw (inputStore 70 (inputWord vista leaders round)) time output ∧
      output 1=outputWord (answer vista leaders round) := by
  obtain ⟨a,abound,arun⟩:=prepareInput_executes vista leaders round
  obtain ⟨b,bbound,brun⟩:=CoreSchedule.complete_executes leaders round
  have lifted:=lift_executes _ (by decide) _ _ (metadata vista leaders round 0 0) _ brun
  obtain ⟨c,output,cbound,crun,result⟩:=afterSchedule_executes vista leaders round
    (CoreSchedule.candidate leaders round)
  exact ⟨_,output,by dsimp only [rawBudget];omega,arun.sequence (lifted.sequence crun),result⟩
abbrev complete : Routine 70 := isolate completeRaw
def completeBudget (vista : Executable.Vista) (leaders round : Nat) : Nat :=
  73*(rawBudget vista leaders round+(inputWord vista leaders round).length+3)
theorem complete_executes (vista : Executable.Vista) (leaders round : Nat) :
    ∃ time≤ completeBudget vista leaders round,
      Executes complete (inputStore 70 (inputWord vista leaders round)) time
        (outputStore 70 (outputWord (answer vista leaders round))) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista leaders round
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have rawHalt : ∃ time last,time≤ rawBudget vista leaders round ∧
      HaltsAt completeRaw.program (inputWord vista leaders round) time last ∧
      last.store 1=outputWord (answer vista leaders round) :=
    ⟨rawTime,finish,rawBound,⟨ran,halted⟩,by rw [stored];exact result⟩
  obtain ⟨time,bounded,run⟩:=isolate_halts completeRaw (inputWord vista leaders round)
    (outputWord (answer vista leaders round)) _ rawHalt
  exact ⟨time,bounded,run⟩
end Counting.StackMachine.CoreAudit
end
section
namespace Counting.StackMachine.CoreAudit
open Routine ProtocolAudit
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
theorem selected_input_bounded (vista : Executable.Vista) (leaders round candidate last : Nat)
    (chosen : CoreSchedule.candidate leaders round=some (candidate,last)) :
    (AuditPrefix.inputWord vista leaders candidate last).length+1≤
      4002*((inputWord vista leaders round).length+1) := by
  obtain ⟨time,bounded,run⟩:=CoreSchedule.complete_executes leaders round
  rw [chosen] at run
  have length:=AuditComplete.executed_output_length _ _ _ _ run
  change (true::selectedWord candidate last).length≤ (ProtocolSchedule.inputWord leaders round).length+time at length
  simp only [List.length_cons] at length
  have selected:=selectedWord_length candidate last
  have audit:=AuditPrefix.inputWord_length vista leaders candidate last
  have input:=inputWord_length vista leaders round
  have schedule:(ProtocolSchedule.inputWord leaders round).length=2*leaders.size+2*round.size+2 := by
    simp [ProtocolSchedule.inputWord,Encoding.natural_length];omega
  omega
theorem rawBudget_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders round : Nat),
      rawBudget vista leaders round≤ coefficient*((inputWord vista leaders round).length+1)^degree := by
  obtain ⟨coefficient,degree,polynomial⟩:=AuditComplete.completeCostBound_poly
  let factor:=500006+2*coefficient*4002^degree
  refine ⟨factor,degree+1,?_⟩
  intro vista leaders round
  let size:=(inputWord vista leaders round).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have raised:size≤ size^(degree+1):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+1):=Nat.one_le_pow _ _ positive
  have schedule:(ProtocolSchedule.inputWord leaders round).length+1≤ size := by
    simp only [size,inputWord,ProtocolSchedule.inputWord,List.length_append]
    omega
  cases chosen:CoreSchedule.candidate leaders round with
  | none =>
    simp only [rawBudget,chosen,afterScheduleBudget]
    change 40*size+4000*((ProtocolSchedule.inputWord leaders round).length+1)+2+2≤ factor*size^(degree+1)
    have factorLarge:500006≤ factor := by dsimp only [factor];omega
    have enlarge:=Nat.mul_le_mul_right (size^(degree+1)) factorLarge
    omega
  | some pair =>
    rcases pair with ⟨candidate,last⟩
    have inputLimit:=selected_input_bounded vista leaders round candidate last chosen
    have auditBound:AuditComplete.completeBudget vista leaders candidate last≤
        coefficient*(4002*size)^degree := by
      exact (AuditComplete.completeBudget_bounded vista leaders candidate last).trans
        ((polynomial _ (by omega)).trans (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_left inputLimit degree)))
    have powers:size^degree≤ size^(degree+1):=Nat.pow_le_pow_right positive (by omega)
    have auditRaised:2*AuditComplete.completeBudget vista leaders candidate last≤
        (2*coefficient*4002^degree)*size^(degree+1) := by
      calc
        _≤ 2*(coefficient*(4002*size)^degree):=Nat.mul_le_mul_left 2 auditBound
        _= (2*coefficient*4002^degree)*size^degree := by rw [mul_pow];ring
        _≤ (2*coefficient*4002^degree)*size^(degree+1):=Nat.mul_le_mul_left _ powers
    simp only [rawBudget,chosen,afterScheduleBudget,selectedBudget]
    change 40*size+4000*((ProtocolSchedule.inputWord leaders round).length+1)+
      (100*((AuditPrefix.inputWord vista leaders candidate last).length+1)+
        2*AuditComplete.completeBudget vista leaders candidate last+5+1)+2≤ factor*size^(degree+1)
    dsimp only [factor]
    rw [Nat.add_mul]
    change (AuditPrefix.inputWord vista leaders candidate last).length+1≤ 4002*size at inputLimit
    omega
theorem completeBudget_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders round : Nat),
      completeBudget vista leaders round≤ coefficient*((inputWord vista leaders round).length+1)^degree := by
  obtain ⟨coefficient,degree,polynomial⟩:=rawBudget_polynomial
  refine ⟨73*coefficient+292,degree+1,?_⟩
  intro vista leaders round
  let size:=(inputWord vista leaders round).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have raised:size≤ size^(degree+1):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+1):=Nat.one_le_pow _ _ positive
  have rawRaised:rawBudget vista leaders round≤ coefficient*size^(degree+1):=
    (polynomial vista leaders round).trans
      (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_right positive (by omega)))
  unfold completeBudget
  rw [Nat.add_mul,Nat.mul_assoc]
  dsimp only [size] at raised one rawRaised ⊢
  omega
theorem complete_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders round : Nat),
      ∃ time≤ coefficient*((inputWord vista leaders round).length+1)^degree,
        Executes complete (inputStore 70 (inputWord vista leaders round)) time
          (outputStore 70 (outputWord (answer vista leaders round))) := by
  obtain ⟨coefficient,degree,polynomial⟩:=rawBudget_polynomial
  refine ⟨73*coefficient+292,degree+1,?_⟩
  intro vista leaders round
  obtain ⟨time,bounded,run⟩:=complete_executes vista leaders round
  let size:=(inputWord vista leaders round).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have raised:size≤ size^(degree+1):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+1):=Nat.one_le_pow _ _ positive
  have rawRaised:rawBudget vista leaders round≤ coefficient*size^(degree+1):=
    (polynomial vista leaders round).trans
      (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_right positive (by omega)))
  refine ⟨time,bounded.trans ?_,run⟩
  unfold completeBudget
  rw [Nat.add_mul,Nat.mul_assoc]
  dsimp only [size] at raised one rawRaised ⊢
  omega
end Counting.StackMachine.CoreAudit
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.CoreAudit
theorem answer_eq_coreScheduledPlan (vista : Executable.Vista) (leaders : Nat) (positive : 0<leaders) :
    answer vista leaders (vista.node vista.bottom).level=(Executable.coreScheduledPlan leaders vista).eval := by
  change answer vista leaders (vista.node vista.bottom).level=Executable.coreScheduledOutput leaders vista
  rw [Executable.coreScheduledOutput_unfold]
  let round:=(vista.node vista.bottom).level
  change answer vista leaders round=
    if leaders≤ (round+1)/2 ∧ round=2*((round+1)/2)-1 then
      if (Executable.audit? vista leaders ((round+1)/2) ((round+1)/2)).isSome then some ((round+1)/2) else none
    else none
  unfold answer CoreSchedule.candidate
  by_cases odd:round%2=1
  · have half:(round+1)/2=round/2+1 := by omega
    have depth:round=2*(round/2+1)-1 := by omega
    simp only [odd,if_true,half]
    by_cases eligible:leaders≤ round/2+1
    · rw [if_pos eligible,if_pos ⟨eligible,depth⟩]
      rfl
    · rw [if_neg eligible,if_neg (by intro h;exact eligible h.1)]
      rfl
  · have absent:¬(leaders≤ (round+1)/2 ∧ round=2*((round+1)/2)-1) := by omega
    simp only [odd,if_false,Option.bind_none,absent]
end Counting.StackMachine.CoreAudit
end
section
namespace Counting.StackMachine.CoreDecision
open Routine ProtocolDecision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
abbrev coreAuditCall : Routine 78 := relocate CoreAudit.complete (roles 70 (by decide))
abbrev normal : Routine 78 := sequence normalInput coreAuditCall
def normalBudget (vista : Executable.Vista) (leaders round : Nat) : Nat :=
  30*((ProtocolAudit.inputWord vista leaders round).length+1)+CoreAudit.completeBudget vista leaders round+1
theorem normal_executes (vista : Executable.Vista) (leaders round : Nat) (flag : List Bool) :
    ∃ time≤ normalBudget vista leaders round,
      Executes normal (file [] [] (metadata vista leaders round flag)) time
        (file [] (outputWord (CoreAudit.answer vista leaders round)) (metadata vista leaders round flag)) := by
  obtain ⟨a,abound,arun⟩:=normalInput_executes vista leaders round flag
  obtain ⟨b,bbound,brun⟩:=CoreAudit.complete_executes vista leaders round
  have lifted:=lift_executes _ (by decide) _ _ (metadata vista leaders round flag) _ brun
  exact ⟨_,by dsimp only [normalBudget];omega,arun.sequence lifted⟩
abbrev completeRaw : Routine 78 := sequence prepareInput (sequence vistaCall (sequence readSummary normal))
def rawBudget (vista : Executable.Vista) (leaders : Nat) : Nat :=
  20*((inputWord vista leaders).length+1)+3000000*((Encoding.vista.encode vista).length+1)^5+
    20*((ProtocolVista.outputWord vista).length+1)+normalBudget vista leaders (vista.node vista.bottom).level+
    40*(leaders.size+(vista.node vista.bottom).level.size+1)+13
theorem completeRaw_executes (vista : Executable.Vista) (leaders : Nat) (valid : vista.valid=true)
    (positive : 0<leaders) :
    ∃ time output,time≤ rawBudget vista leaders ∧
      Executes completeRaw (inputStore 78 (inputWord vista leaders)) time output ∧
      output 1=outputWord (Executable.coreScheduledPlan leaders vista).eval := by
  obtain ⟨a,abound,arun⟩:=prepareInput_executes vista leaders
  obtain ⟨b,bbound,brun⟩:=ProtocolVista.complete_executes vista valid
  have lifted:=lift_executes _ (by decide) _ _ (metadata vista leaders 0 []) _ brun
  obtain ⟨c,cbound,crun⟩:=readSummary_executes vista leaders
  obtain ⟨d,dbound,drun⟩:=normal_executes vista leaders (vista.node vista.bottom).level
    [ProtocolVista.allRootLeaders vista]
  refine ⟨_,_,by dsimp only [rawBudget];omega,arun.sequence (lifted.sequence (crun.sequence drun)),?_⟩
  simp only [file]
  simpa using congrArg outputWord (CoreAudit.answer_eq_coreScheduledPlan vista leaders positive)
abbrev complete : Routine 78 := isolate completeRaw
def completeBudget (vista : Executable.Vista) (leaders : Nat) : Nat :=
  81*(rawBudget vista leaders+(inputWord vista leaders).length+3)
theorem complete_executes (vista : Executable.Vista) (leaders : Nat) (valid : vista.valid=true)
    (positive : 0<leaders) :
    ∃ time≤ completeBudget vista leaders,
      Executes complete (inputStore 78 (inputWord vista leaders)) time
        (outputStore 78 (outputWord (Executable.coreScheduledPlan leaders vista).eval)) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista leaders valid positive
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have rawHalt : ∃ time last,time≤ rawBudget vista leaders ∧
      HaltsAt completeRaw.program (inputWord vista leaders) time last ∧
      last.store 1=outputWord (Executable.coreScheduledPlan leaders vista).eval :=
    ⟨rawTime,finish,rawBound,⟨ran,halted⟩,by rw [stored];exact result⟩
  exact isolate_halts completeRaw (inputWord vista leaders)
    (outputWord (Executable.coreScheduledPlan leaders vista).eval) _ rawHalt
end Counting.StackMachine.CoreDecision
end
section
namespace Counting.StackMachine.CoreDecision
open Routine ProtocolDecision
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
theorem rawBudget_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders : Nat),vista.valid=true →
      rawBudget vista leaders≤ coefficient*((inputWord vista leaders).length+1)^degree := by
  obtain ⟨coefficient,degree,polynomial⟩:=CoreAudit.completeBudget_polynomial
  refine ⟨coefficient*4^degree+4000000,degree+5,?_⟩
  intro vista leaders valid
  let round:=(vista.node vista.bottom).level
  let size:=(inputWord vista leaders).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have inputLength:(inputWord vista leaders).length=2*leaders.size+(Encoding.vista.encode vista).length+1 := by
    simp [inputWord,Encoding.natural_length];omega
  have nodeBound:=Encoding.nodeBits_le_vista vista vista.bottom (RealizabilityVerifier.bottom_inside vista valid)
  have depthBound:round.size≤ (Encoding.vista.encode vista).length := by
    unfold Encoding.nodeBits at nodeBound
    dsimp only [round]
    omega
  have vistaBound:(Encoding.vista.encode vista).length+1≤ size := by dsimp only [size];omega
  have summaryBound:(ProtocolVista.outputWord vista).length+1≤ 3*size := by
    simp only [ProtocolVista.outputWord,List.length_append,Encoding.natural_length,List.length_singleton]
    dsimp only [round,size] at depthBound ⊢
    omega
  have labels:leaders.size+round.size+1≤ 2*size := by dsimp only [size];omega
  have auditInput:(ProtocolAudit.inputWord vista leaders round).length+1≤ 4*size := by
    rw [ProtocolAudit.inputWord_length]
    dsimp only [size]
    omega
  have auditBound:CoreAudit.completeBudget vista leaders round≤
      coefficient*(4*size)^degree := (polynomial vista leaders round).trans
        (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_left auditInput degree))
  have auditRaised:CoreAudit.completeBudget vista leaders round≤
      (coefficient*4^degree)*size^(degree+5) := by
    calc
      _≤ coefficient*(4*size)^degree:=auditBound
      _= (coefficient*4^degree)*size^degree:=by rw [mul_pow];ring
      _≤ (coefficient*4^degree)*size^(degree+5):=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by omega))
  have vistaCost:3000000*((Encoding.vista.encode vista).length+1)^5≤ 3000000*size^(degree+5):=
    Nat.mul_le_mul_left 3000000 ((Nat.pow_le_pow_left vistaBound 5).trans
      (Nat.pow_le_pow_right positive (by omega)))
  have linear:size≤ size^(degree+5):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+5):=Nat.one_le_pow _ _ positive
  unfold rawBudget normalBudget
  change 20*size+3000000*((Encoding.vista.encode vista).length+1)^5+
    20*((ProtocolVista.outputWord vista).length+1)+
    (30*((ProtocolAudit.inputWord vista leaders round).length+1)+CoreAudit.completeBudget vista leaders round+1)+
    40*(leaders.size+round.size+1)+13≤ (coefficient*4^degree+4000000)*size^(degree+5)
  rw [Nat.add_mul]
  omega
theorem completeBudget_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders : Nat),vista.valid=true →
      completeBudget vista leaders≤ coefficient*((inputWord vista leaders).length+1)^degree := by
  obtain ⟨coefficient,degree,polynomial⟩:=rawBudget_polynomial
  refine ⟨81*coefficient+324,degree+1,?_⟩
  intro vista leaders valid
  let size:=(inputWord vista leaders).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have linear:size≤ size^(degree+1):=Nat.le_self_pow (by omega) _
  have one:1≤ size^(degree+1):=Nat.one_le_pow _ _ positive
  have raised:rawBudget vista leaders≤ coefficient*size^(degree+1):=
    (polynomial vista leaders valid).trans
      (Nat.mul_le_mul_left coefficient (Nat.pow_le_pow_right positive (by omega)))
  unfold completeBudget
  rw [Nat.add_mul,Nat.mul_assoc]
  dsimp only [size] at linear one raised ⊢
  omega
theorem complete_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders : Nat),vista.valid=true → 0<leaders →
      ∃ time≤ coefficient*((inputWord vista leaders).length+1)^degree,
        Executes complete (inputStore 78 (inputWord vista leaders)) time
          (outputStore 78 (outputWord (Executable.coreScheduledPlan leaders vista).eval)) := by
  obtain ⟨coefficient,degree,polynomial⟩:=completeBudget_polynomial
  refine ⟨coefficient,degree,?_⟩
  intro vista leaders valid positive
  obtain ⟨time,bounded,run⟩:=complete_executes vista leaders valid positive
  exact ⟨time,bounded.trans (polynomial vista leaders valid),run⟩
end Counting.StackMachine.CoreDecision
end
section
namespace Counting.StackMachine.ProtocolAdvance
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def file (input output : List Bool) (saved : Fin 8 → List Bool) : Store 254 :=
  fun r=>if r=0 then input else if r=1 then output
    else if h:r.val<248 then [] else saved ⟨r.val-248,by omega⟩
def roles (extra : Nat) (fits : extra≤ 246) : Fin (extra+2) ↪ Fin 256 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 256=>r.val) equal)⟩
theorem lift_executes {extra : Nat} (routine : Routine extra) (fits : extra≤ 246)
    (input output : List Bool) (saved : Fin 8 → List Bool) (time : Nat)
    (run : Executes routine (inputStore extra input) time (outputStore extra output)) :
    Executes (relocate routine (roles extra fits)) (file input [] saved) time (file [] output saved) := by
  apply relocate_executes_frame routine (roles extra fits) _ _ _ _ time _ _ _ run
  · funext r
    have inside : (roles extra fits r).val<248 := by change r.val<248;omega
    have zero : roles extra fits r=0 ↔ r=0 := by
      have fixed : roles extra fits 0=0 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    have one : roles extra fits r=1 ↔ r=1 := by
      have fixed : roles extra fits 1=1 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    simp [file,inputStore,zero,one,inside]
  · intro r
    have inside : (roles extra fits r).val<248 := by change r.val<248;omega
    have zero : roles extra fits r=0 ↔ r=0 := by
      have fixed : roles extra fits 0=0 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    have one : roles extra fits r=1 ↔ r=1 := by
      have fixed : roles extra fits 1=1 := by apply Fin.ext;simp [roles]
      constructor
      · intro equal;exact (roles extra fits).injective (equal.trans fixed.symm)
      · rintro rfl;exact fixed
    simp [file,outputStore,zero,one,inside]
    intro zero one
    have equal := congrArg Fin.val (zero.symm.trans one)
    simp only [Fin.val_zero,Fin.val_one] at equal
    omega
  · intro r outside
    have r0 : r≠0 := by
      intro equal
      subst r
      exact outside 0 rfl
    have r1 : r≠1 := by
      intro equal
      subst r
      exact outside 1 rfl
    simp [file,r0,r1]
@[noinline] def optimizedDecisionCall : Routine 254 := relocate ProtocolDecision.complete (roles 78 (by decide))
@[noinline] def coreDecisionCall : Routine 254 := relocate CoreDecision.complete (roles 78 (by decide))
end Counting.StackMachine.ProtocolAdvance
end
section
namespace Counting.StackMachine.ProtocolAdvance
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
def slot (i : Fin 8) : Fin 256 := ⟨248+i.val,by omega⟩
@[simp] theorem file_slot (input output : List Bool) (saved : Fin 8 → List Bool) (i : Fin 8) :
    file input output saved (slot i)=saved i := by
  have nonzero:slot i≠0 := by intro eq;have h:=congrArg Fin.val eq;change 248+i.val=0 at h;omega
  have nonone:slot i≠1 := by intro eq;have h:=congrArg Fin.val eq;change 248+i.val=1 at h;omega
  simp only [file,if_neg nonzero,if_neg nonone]
  simp [slot]
theorem file_update_slot (input output word : List Bool) (saved : Fin 8 → List Bool) (i : Fin 8) :
    Function.update (file input output saved) (slot i) word=
      file input output (Function.update saved i word) := by
  funext r
  by_cases inside:r.val<248
  · have unequal:r≠slot i := by intro eq;have:=congrArg Fin.val eq;simp only [slot] at this;omega
    simp [file,inside,unequal]
  · have nonzero:r≠0 := by intro eq;subst r;simp at inside
    have nonone:r≠1 := by intro eq;subst r;simp at inside
    have equivalent : r=slot i ↔ (⟨r.val-248,by omega⟩:Fin 8)=i := by
      constructor <;> intro eq <;> apply Fin.ext
      · have h:=congrArg Fin.val eq;change r.val=248+i.val at h;change r.val-248=i.val;omega
      · have h:=congrArg Fin.val eq;change r.val-248=i.val at h;change r.val=248+i.val;omega
    simp [file,inside,nonzero,nonone,Function.update_apply,equivalent]
abbrev readField (i : Fin 8) : Routine 254 := ofProgram (unframeProgram 253 0 (slot i) 255)
theorem readField_executes (i : Fin 8) (notScratch:i≠7) (word rest output : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (readField i) (file (Encoding.frame word++rest) output saved) (5*word.length+2)
      (file rest output (Function.update saved i word)) := by
  have sourceDifferent : (0:Fin 256)≠slot i := by intro eq;have h:=congrArg Fin.val eq;change 0=248+i.val at h;omega
  have targetDifferent : slot i≠255 := by
    intro eq;apply notScratch;apply Fin.ext;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have run:=unframe_canonical_executes 253 (0:Fin 256) (slot i) 255 sourceDifferent
    (by decide) targetDifferent (file (Encoding.frame word++rest) output saved) word rest
    (by simp [file]) (by simpa [file,slot] using scratch)
  rw [file_slot,vacant,List.append_nil] at run
  have consumed : Function.update (file (Encoding.frame word++rest) output saved) 0 rest=
      file rest output saved := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rw [consumed,file_update_slot] at run
  exact run
abbrev prependSaved (i : Fin 8) : Routine 254 :=
  sequence (ofProgram (ListPrograms.copyProgram 253 (slot i) 254 255)) (frameRoutine 253 254 0 255)
theorem prependSaved_executes (i : Fin 8) (fits:i.val<6) (input output : List Bool)
    (saved : Fin 8 → List Bool) (temporary:saved 6=[]) (scratch:saved 7=[]) :
    Executes (prependSaved i) (file input output saved) (10*(saved i).length+7)
      (file (Encoding.frame (saved i)++input) output saved) := by
  have different62:slot i≠254 := by intro eq;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have different63:slot i≠255 := by intro eq;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have a:=copy_executes 253 (slot i) 254 255 different62 different63 (by decide)
    (file input output saved) (by simpa [file] using scratch)
  rw [file_slot] at a
  have t:(file input output saved) 254=[] := by simpa [file] using temporary
  rw [t,List.append_nil] at a
  let copied:=Function.update (file input output saved) 254 (saved i)
  have b:=frame_executes_updates 253 (254:Fin 256) 0 255 (by decide) (by decide) (by decide)
    copied (by simp [copied,file,scratch])
  have target : Function.update (Function.update copied 254 []) 0
      (Encoding.frame (copied 254)++copied 0)=file (Encoding.frame (saved i)++input) output saved := by
    funext r
    by_cases zero:r=0 <;> by_cases temp:r=254 <;> simp [copied,file,zero,temp,temporary]
  rw [target] at b
  change Executes _ copied (5*(saved i).length+4) _ at b
  have combined:=a.sequence b
  convert combined using 1 <;> first | rfl | omega
abbrev copySaved (i : Fin 8) : Routine 254 := ofProgram (ListPrograms.copyProgram 253 (slot i) 0 255)
theorem copySaved_executes (i : Fin 8) (notScratch:i≠7) (input output : List Bool)
    (saved : Fin 8 → List Bool) (scratch:saved 7=[]) :
    Executes (copySaved i) (file input output saved) (5*(saved i).length+2)
      (file (saved i++input) output saved) := by
  have different0:slot i≠0 := by intro eq;have h:=congrArg Fin.val eq;change 248+i.val=0 at h;omega
  have different63:slot i≠255 := by
    intro eq;apply notScratch;apply Fin.ext;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have run:=copy_executes 253 (slot i) 0 255 different0 different63 (by decide)
    (file input output saved) (by simpa [file] using scratch)
  rw [file_slot] at run
  have inputAt:file input output saved 0=input := by simp [file]
  rw [inputAt] at run
  have target : Function.update (file input output saved) 0 (saved i++input)=
      file (saved i++input) output saved := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rwa [target] at run
abbrev moveOutput : Routine 254 := move 253 1 0 255
theorem moveOutput_executes (word : List Bool) (saved : Fin 8 → List Bool) (scratch:saved 7=[]) :
    Executes moveOutput (file [] word saved) (6*word.length+4) (file word [] saved) := by
  have run:=move_executes 253 (1:Fin 256) 0 255 (by decide) (by decide) (by decide)
    (file [] word saved) (by simpa [file] using scratch)
  have source:file [] word saved 1=word := by simp [file]
  have target:file [] word saved 0=[] := by simp [file]
  rw [source,target,List.append_nil] at run
  have final : Function.update (Function.update (file [] word saved) 0 word) 1 []=file word [] saved := by
    funext r;by_cases zero:r=0 <;> by_cases one:r=1 <;> simp [file,zero,one]
  rwa [final] at run
abbrev moveInputSaved (i : Fin 8) : Routine 254 := move 253 0 (slot i) 255
theorem moveInputSaved_executes (i : Fin 8) (notScratch:i≠7) (word output : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (moveInputSaved i) (file word output saved) (6*word.length+4)
      (file [] output (Function.update saved i word)) := by
  have different0:(0:Fin 256)≠slot i := by
    intro eq;have h:=congrArg Fin.val eq;change 0=248+i.val at h;omega
  have different63:slot i≠255 := by
    intro eq;apply notScratch;apply Fin.ext;have h:=congrArg Fin.val eq;change 248+i.val=255 at h;omega
  have run:=move_executes 253 (0:Fin 256) (slot i) 255 different0 (by decide) different63
    (file word output saved) (by simpa [file] using scratch)
  have source:file word output saved 0=word := by simp [file]
  rw [source,file_slot,vacant,List.append_nil,file_update_slot] at run
  have target : Function.update (file word output (Function.update saved i word)) 0 []=
      file [] output (Function.update saved i word) := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rwa [target] at run
abbrev saveOutput (i : Fin 8) : Routine 254 := ofProgram (ListPrograms.copyProgram 253 1 (slot i) 255)
theorem saveOutput_executes (i : Fin 8) (notScratch:i≠7) (word input : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (saveOutput i) (file input word saved) (5*word.length+2)
      (file input word (Function.update saved i word)) := by
  have different1:(1:Fin 256)≠slot i := by
    intro eq;have h:=congrArg Fin.val eq;change 1=248+i.val at h;omega
  have different63:slot i≠255 := by
    intro eq;apply notScratch;apply Fin.ext;have h:=congrArg Fin.val eq;change 248+i.val=255 at h;omega
  have run:=copy_executes 253 (1:Fin 256) (slot i) 255 different1 (by decide) different63
    (file input word saved) (by simpa [file] using scratch)
  have source:file input word saved 1=word := by simp [file]
  rwa [source,file_slot,vacant,List.append_nil,file_update_slot] at run
end Counting.StackMachine.ProtocolAdvance
end


