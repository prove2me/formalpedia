-- Prove2me | Definitions.hex_b6.hex_dd.Def_ADDN_A09_017
-- name    : ADDN_A09_017
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:34:50.613898+00:00
-- url     : https://prove2.me/theorems/b6dd421f-1508-56bd-a91d-182dcff52e24
-- title:
--   ADDN library part A09_017
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAnchorSolve`, `Counting.StackAuditCompleteBank`, `Counting.StackAuditCompleteCostTools`, `Counting.StackAuditCompleteTransfers`, `Counting.StackAuditCompleteInput`, `Counting.StackAuditCompleteAnchor`, `Counting.StackAuditCompleteBridges`, `Counting.StackAuditCompleteSpec`, `Counting.StackAuditCompleteOutput`, `Counting.StackAuditCompleteDescendant`, `Counting.StackAuditCompleteSuffix`, `Counting.StackAuditCompleteDispatch`, `Counting.StackAuditComplete`, `Counting.StackAuditCompleteMajorants`, `Counting.StackAuditCompleteBudgetBounds`, `Counting.StackAuditCompletePolynomial`, `Counting.StackProtocolAuditBank`, `Counting.StackProtocolAuditTransfers`, `Counting.StackProtocolAuditSpec`, `Counting.StackProtocolAuditInput`, `Counting.StackProtocolAuditSelectedInput` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A08_015`, `Definitions.Def_ADDN_A07_025`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_66.hex_3b.Def_ADDN_A08_015
import Definitions.hex_59.hex_9e.Def_ADDN_A07_025

section
namespace Counting.StackMachine.AnchorSolve
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 131072
set_option exponentiation.threshold 10000
private theorem product_power (c b s : Nat) :
    c*(b*s^3)^1500=(c*b^1500)*s^4500 := by
  rw [mul_pow,←pow_mul]
  simp only [Nat.mul_assoc]
def solverFactor : Nat := GaussianCalls.linearPolynomialCoefficient*10008^1500
def polynomialCoefficient : Nat := 7001000000+solverFactor
abbrev routine : Routine 54 := sequence
  (relocate AnchorMatrix.complete (GaussianCalls.roles 48 (by decide)))
  (sequence (move 53 1 0 55) GaussianCalls.complete)
def resultWord (vista : Executable.Vista) (anchor leaders : Nat) : List Bool :=
  (Encoding.optional Encoding.rationalRow).encode
    ((Executable.solveLinear? (Executable.levelNodes vista anchor).length
      (Executable.anchorRows vista anchor leaders)).map Array.toList)
theorem routine_executes (vista : Executable.Vista) (anchor leaders : Nat) :
    ∃ time ≤ polynomialCoefficient*((AnchorMatrix.inputWord anchor leaders vista).length+1)^4500,
      Executes routine (GaussianCalls.file (AnchorMatrix.inputWord anchor leaders vista) [] [] []) time
        (GaussianCalls.file [] (resultWord vista anchor leaders) [] []) := by
  obtain ⟨buildTime,buildBound,building⟩ := AnchorMatrix.complete_executes anchor leaders vista
  let input := AnchorMatrix.inputWord anchor leaders vista
  let intermediate := AnchorMatrix.outputWord anchor leaders vista
  have buildingAs : Executes AnchorMatrix.complete (inputStore 48 input) buildTime (outputStore 48 intermediate) := by
    convert building using 1
    · funext r;fin_cases r <;> simp [inputStore,AnchorMatrix.inputFile,input]
    · funext r;fin_cases r <;> simp [outputStore,AnchorMatrix.outputFile,intermediate]
  have a := GaussianCalls.lift_executes AnchorMatrix.complete (by decide) input intermediate [] [] buildTime buildingAs
  have b := move_executes 53 (1:Fin 56) 0 55 (by decide) (by decide) (by decide)
    (GaussianCalls.file [] intermediate [] []) rfl
  have bs : Function.update (Function.update (GaussianCalls.file [] intermediate [] []) 0 (intermediate++[])) 1 []=
      GaussianCalls.file intermediate [] [] [] := by
    funext r;fin_cases r <;> simp [GaussianCalls.file]
  change Executes _ _ (6*intermediate.length+4)
    (Function.update (Function.update (GaussianCalls.file [] intermediate [] []) 0 (intermediate++[])) 1 []) at b
  rw [bs] at b
  let width := (Executable.levelNodes vista anchor).length
  let equations := Executable.anchorRows vista anchor leaders
  obtain ⟨coeff,rhs⟩ := Executable.anchorRows_integral vista anchor leaders width
  have integral := GaussianSolveLinear.normal_integral width equations coeff rhs
  obtain ⟨solveTime,solveBound,c⟩ := GaussianCalls.complete_executes width equations integral
  have result : GaussianSolveLinear.result width equations=
      (Executable.solveLinear? width equations).map Array.toList :=
    GaussianSolveLinear.result_eq_solveLinear width equations (Executable.anchorRows_sized vista anchor leaders)
  rw [result] at c
  have composed := a.sequence (b.sequence c)
  refine ⟨_,?_,composed⟩
  let size := input.length+1
  have one : 1 ≤ size := by dsimp only [size];omega
  have outputBound := AnchorMatrix.outputWord_length anchor leaders vista
  change intermediate.length ≤ 10007*size^3 at outputBound
  have powerPositive : 1 ≤ size^3 := Nat.one_le_pow _ _ one
  have outputBase : intermediate.length+1 ≤ 10008*size^3 := by omega
  have solvePolynomial := GaussianCalls.linearCost_polynomial width equations integral
  change GaussianCalls.linearCost width equations ≤
    GaussianCalls.linearPolynomialCoefficient*(intermediate.length+1)^1500 at solvePolynomial
  have solveRaised := solveBound.trans (solvePolynomial.trans
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left outputBase 1500)))
  have solveFinal : solveTime ≤ solverFactor*size^4500 := by
    rw [product_power] at solveRaised
    exact solveRaised
  have cubic : size^3 ≤ size^4500 := Nat.pow_le_pow_right one (by decide)
  have sixth : size^6 ≤ size^4500 := Nat.pow_le_pow_right one (by decide)
  have positive : 1 ≤ size^4500 := Nat.one_le_pow _ _ one
  change buildTime ≤ 7000000000*size^6 at buildBound
  change _ ≤ polynomialCoefficient*size^4500
  unfold polynomialCoefficient
  rw [Nat.add_mul]
  omega
theorem routine_halts (vista : Executable.Vista) (anchor leaders : Nat) :
    ∃ steps output,
      steps ≤ polynomialCoefficient*((AnchorMatrix.inputWord anchor leaders vista).length+1)^4500 ∧
      HaltsAt routine.program (AnchorMatrix.inputWord anchor leaders vista) steps output ∧
      output.store 1=resultWord vista anchor leaders := by
  obtain ⟨steps,bounded,last,ran,halted,stored⟩ := routine_executes vista anchor leaders
  refine ⟨steps,last,bounded,⟨?_,halted⟩,?_⟩
  · have start : initial routine.program (AnchorMatrix.inputWord anchor leaders vista)=
        ⟨0,GaussianCalls.file (AnchorMatrix.inputWord anchor leaders vista) [] [] []⟩ := by
      apply congrArg (Config.mk _)
      funext r;fin_cases r <;> simp [GaussianCalls.file]
    rw [start]
    exact ran
  · rw [stored]
    simp [GaussianCalls.file]
end Counting.StackMachine.AnchorSolve
end
section
namespace Counting.StackMachine.AuditComplete
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def file (input output : List Bool) (saved : Fin 8 → List Bool) : Store 62 :=
  fun r=>if r=0 then input else if r=1 then output
    else if h:r.val<56 then [] else saved ⟨r.val-56,by omega⟩
def roles (extra : Nat) (fits : extra≤ 54) : Fin (extra+2) ↪ Fin 64 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 64=>r.val) equal)⟩
theorem lift_executes {extra : Nat} (routine : Routine extra) (fits : extra≤ 54)
    (input output : List Bool) (saved : Fin 8 → List Bool) (time : Nat)
    (run : Executes routine (inputStore extra input) time (outputStore extra output)) :
    Executes (relocate routine (roles extra fits)) (file input [] saved) time (file [] output saved) := by
  apply relocate_executes_frame routine (roles extra fits) _ _ _ _ time _ _ _ run
  · funext r
    have inside : (roles extra fits r).val<56 := by change r.val<56;omega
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
    have inside : (roles extra fits r).val<56 := by change r.val<56;omega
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
abbrev prefixCall : Routine 62 := relocate AuditPrefix.complete (roles 50 (by decide))
abbrev solverCall : Routine 62 := relocate AnchorSolve.routine (roles 54 (by decide))
abbrev postSolverCall : Routine 62 := relocate AuditPostSolver.complete (roles 54 (by decide))
abbrev descendantCall : Routine 62 := relocate AuditDescendant.complete (roles 46 (by decide))
theorem prefixCall_executes (vista : Executable.Vista) (leaders candidate last : Nat) (saved : Fin 8 → List Bool) :
    ∃ time ≤ AuditPrefix.completeCoefficient*((AuditPrefix.inputWord vista leaders candidate last).length+1)^7,
      Executes prefixCall (file (AuditPrefix.inputWord vista leaders candidate last) [] saved) time
        (file [] (Encoding.optionalNatural.encode (Executable.auditPrefix? vista leaders candidate last)) saved) := by
  obtain ⟨time,bounded,run⟩:=AuditPrefix.complete_executes vista leaders candidate last
  exact ⟨time,bounded,lift_executes _ _ _ _ _ _ run⟩
theorem solverCall_executes (vista : Executable.Vista) (anchor leaders : Nat) (saved : Fin 8 → List Bool) :
    ∃ time ≤ AnchorSolve.polynomialCoefficient*((AnchorMatrix.inputWord anchor leaders vista).length+1)^4500,
      Executes solverCall (file (AnchorMatrix.inputWord anchor leaders vista) [] saved) time
        (file [] (AnchorSolve.resultWord vista anchor leaders) saved) := by
  obtain ⟨time,bounded,run⟩:=AnchorSolve.routine_executes vista anchor leaders
  have input : GaussianCalls.file (AnchorMatrix.inputWord anchor leaders vista) [] [] []=
      inputStore 54 (AnchorMatrix.inputWord anchor leaders vista) := by
    funext r;fin_cases r <;> simp [GaussianCalls.file,inputStore]
  have output : GaussianCalls.file [] (AnchorSolve.resultWord vista anchor leaders) [] []=
      outputStore 54 (AnchorSolve.resultWord vista anchor leaders) := by
    funext r;fin_cases r <;> simp [GaussianCalls.file,outputStore]
  rw [input,output] at run
  exact ⟨time,bounded,lift_executes _ _ _ _ _ _ run⟩
theorem postSolverCall_executes (vista : Executable.Vista) (candidate anchor : Nat)
    (values : Option (Array Rat)) (fits : anchor≤ vista.nodes.size) (valid : vista.valid=true)
    (saved : Fin 8 → List Bool) :
    ∃ time ≤ AuditPostSolver.completeCoefficient*((AuditPostSolver.inputWord vista candidate anchor values).length+1)^51,
      Executes postSolverCall (file (AuditPostSolver.inputWord vista candidate anchor values) [] saved) time
        (file [] (AuditPostSolver.outputWord vista candidate anchor values) saved) := by
  obtain ⟨time,bounded,run⟩:=AuditPostSolver.complete_polynomial vista candidate anchor values fits valid
  exact ⟨time,bounded,lift_executes _ _ _ _ _ _ run⟩
theorem descendantCall_executes (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat)
    (fits : last≤ vista.nodes.size) (saved : Fin 8 → List Bool) :
    ∃ time≤ AuditDescendant.completeCoefficient*((AuditDescendant.completeInputWord vista weights anchor last).length+1)^7,
      Executes descendantCall (file (AuditDescendant.completeInputWord vista weights anchor last) [] saved) time
        (file [] [Executable.auditDescendants vista weights anchor last] saved) := by
  obtain ⟨time,bounded,run⟩:=AuditDescendant.complete_executes vista weights anchor last fits
  exact ⟨time,bounded,lift_executes _ _ _ _ _ _ run⟩
end Counting.StackMachine.AuditComplete
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditComplete
def PolyBound (function : Nat → Nat) : Prop :=
  ∃ coefficient degree,∀ size,1≤ size → function size≤ coefficient*size^degree
namespace PolyBound
theorem constant (value : Nat) : PolyBound (fun _=>value) := by
  exact ⟨value,0,by intro size _;simp⟩
theorem identity : PolyBound (fun size=>size) := by
  exact ⟨1,1,by intro size _;simp⟩
theorem add {f g : Nat → Nat} (hf : PolyBound f) (hg : PolyBound g) :
    PolyBound (fun size=>f size+g size) := by
  obtain ⟨a,d,ha⟩:=hf
  obtain ⟨b,e,hb⟩:=hg
  refine ⟨a+b,d+e,?_⟩
  intro size positive
  have first: f size≤ a*size^(d+e):=(ha size positive).trans
    (Nat.mul_le_mul_left a (Nat.pow_le_pow_right positive (by omega)))
  have second:g size≤ b*size^(d+e):=(hb size positive).trans
    (Nat.mul_le_mul_left b (Nat.pow_le_pow_right positive (by omega)))
  rw [Nat.add_mul]
  exact Nat.add_le_add first second
theorem scale {f : Nat → Nat} (hf : PolyBound f) (factor : Nat) :
    PolyBound (fun size=>factor*f size) := by
  obtain ⟨a,d,ha⟩:=hf
  refine ⟨factor*a,d,?_⟩
  intro size positive
  simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left factor (ha size positive)
theorem power {f : Nat → Nat} (hf : PolyBound f) (exponent : Nat) :
    PolyBound (fun size=>(f size)^exponent) := by
  obtain ⟨a,d,ha⟩:=hf
  refine ⟨a^exponent,d*exponent,?_⟩
  intro size positive
  simpa only [mul_pow,←pow_mul] using Nat.pow_le_pow_left (ha size positive) exponent
end PolyBound
theorem executed_output_length {extra : Nat} (routine : Routine extra) (input output : List Bool)
    (time : Nat) (run : Routine.Executes routine (Routine.inputStore extra input) time
      (Routine.outputStore extra output)) : output.length≤ input.length+time := by
  obtain ⟨finish,ran,halted,stored⟩:=run
  have growth:=run_dataLength (initial routine.program input) finish time ran
  rw [initial_dataLength] at growth
  have part:(finish.store 1).length≤ finish.dataLength :=
    Finset.single_le_sum (f:=fun i=>(finish.store i).length)
      (fun _ _=>Nat.zero_le _) (Finset.mem_univ 1)
  rw [stored] at part
  simpa [Routine.outputStore] using part.trans growth
theorem solvedValues_length (vista : Executable.Vista) (leaders anchor : Nat) :
    (AnchorSolve.resultWord vista anchor leaders).length≤
      (AnchorMatrix.inputWord anchor leaders vista).length+
        AnchorSolve.polynomialCoefficient*((AnchorMatrix.inputWord anchor leaders vista).length+1)^4500 := by
  obtain ⟨time,bounded,run⟩:=AnchorSolve.routine_executes vista anchor leaders
  have input : GaussianCalls.file (AnchorMatrix.inputWord anchor leaders vista) [] [] []=
      Routine.inputStore 54 (AnchorMatrix.inputWord anchor leaders vista) := by
    funext r;fin_cases r <;> simp [GaussianCalls.file,Routine.inputStore]
  have output : GaussianCalls.file [] (AnchorSolve.resultWord vista anchor leaders) [] []=
      Routine.outputStore 54 (AnchorSolve.resultWord vista anchor leaders) := by
    funext r;fin_cases r <;> simp [GaussianCalls.file,Routine.outputStore]
  rw [input,output] at run
  exact (executed_output_length _ _ _ _ run).trans (Nat.add_le_add_left bounded _)
theorem postSolver_output_length (vista : Executable.Vista) (candidate anchor : Nat)
    (values : Option (Array Rat)) (fits:anchor≤ vista.nodes.size) (valid:vista.valid=true) :
    (AuditPostSolver.outputWord vista candidate anchor values).length≤
      (AuditPostSolver.inputWord vista candidate anchor values).length+
        AuditPostSolver.completeCoefficient*((AuditPostSolver.inputWord vista candidate anchor values).length+1)^51 := by
  obtain ⟨time,bounded,run⟩:=AuditPostSolver.complete_polynomial vista candidate anchor values fits valid
  exact (executed_output_length _ _ _ _ run).trans (Nat.add_le_add_left bounded _)
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
def slot (i : Fin 8) : Fin 64 := ⟨56+i.val,by omega⟩
@[simp] theorem file_slot (input output : List Bool) (saved : Fin 8 → List Bool) (i : Fin 8) :
    file input output saved (slot i)=saved i := by
  have nonzero:slot i≠0 := by intro eq;have h:=congrArg Fin.val eq;change 56+i.val=0 at h;omega
  have nonone:slot i≠1 := by intro eq;have h:=congrArg Fin.val eq;change 56+i.val=1 at h;omega
  simp only [file,if_neg nonzero,if_neg nonone]
  simp [slot]
theorem file_update_slot (input output word : List Bool) (saved : Fin 8 → List Bool) (i : Fin 8) :
    Function.update (file input output saved) (slot i) word=
      file input output (Function.update saved i word) := by
  funext r
  by_cases inside:r.val<56
  · have unequal:r≠slot i := by intro eq;have:=congrArg Fin.val eq;simp only [slot] at this;omega
    simp [file,inside,unequal]
  · have nonzero:r≠0 := by intro eq;subst r;simp at inside
    have nonone:r≠1 := by intro eq;subst r;simp at inside
    have equivalent : r=slot i ↔ (⟨r.val-56,by omega⟩:Fin 8)=i := by
      constructor <;> intro eq <;> apply Fin.ext
      · have h:=congrArg Fin.val eq;change r.val=56+i.val at h;change r.val-56=i.val;omega
      · have h:=congrArg Fin.val eq;change r.val-56=i.val at h;change r.val=56+i.val;omega
    simp [file,inside,nonzero,nonone,Function.update_apply,equivalent]
abbrev readField (i : Fin 8) : Routine 62 := ofProgram (unframeProgram 61 0 (slot i) 63)
theorem readField_executes (i : Fin 8) (notScratch:i≠7) (word rest output : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (readField i) (file (Encoding.frame word++rest) output saved) (5*word.length+2)
      (file rest output (Function.update saved i word)) := by
  have sourceDifferent : (0:Fin 64)≠slot i := by intro eq;have h:=congrArg Fin.val eq;change 0=56+i.val at h;omega
  have targetDifferent : slot i≠63 := by
    intro eq;apply notScratch;apply Fin.ext;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have run:=unframe_canonical_executes 61 (0:Fin 64) (slot i) 63 sourceDifferent
    (by decide) targetDifferent (file (Encoding.frame word++rest) output saved) word rest
    (by simp [file]) (by simpa [file,slot] using scratch)
  rw [file_slot,vacant,List.append_nil] at run
  have consumed : Function.update (file (Encoding.frame word++rest) output saved) 0 rest=
      file rest output saved := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rw [consumed,file_update_slot] at run
  exact run
abbrev prependSaved (i : Fin 8) : Routine 62 :=
  sequence (ofProgram (ListPrograms.copyProgram 61 (slot i) 62 63)) (frameRoutine 61 62 0 63)
theorem prependSaved_executes (i : Fin 8) (fits:i.val<6) (input output : List Bool)
    (saved : Fin 8 → List Bool) (temporary:saved 6=[]) (scratch:saved 7=[]) :
    Executes (prependSaved i) (file input output saved) (10*(saved i).length+7)
      (file (Encoding.frame (saved i)++input) output saved) := by
  have different62:slot i≠62 := by intro eq;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have different63:slot i≠63 := by intro eq;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have a:=copy_executes 61 (slot i) 62 63 different62 different63 (by decide)
    (file input output saved) (by simpa [file] using scratch)
  rw [file_slot] at a
  have t:(file input output saved) 62=[] := by simpa [file] using temporary
  rw [t,List.append_nil] at a
  let copied:=Function.update (file input output saved) 62 (saved i)
  have b:=frame_executes_updates 61 (62:Fin 64) 0 63 (by decide) (by decide) (by decide)
    copied (by simp [copied,file,scratch])
  have target : Function.update (Function.update copied 62 []) 0
      (Encoding.frame (copied 62)++copied 0)=file (Encoding.frame (saved i)++input) output saved := by
    funext r
    by_cases zero:r=0 <;> by_cases temp:r=62 <;> simp [copied,file,zero,temp,temporary]
  rw [target] at b
  change Executes _ copied (5*(saved i).length+4) _ at b
  have combined:=a.sequence b
  convert combined using 1 <;> first | rfl | omega
abbrev copySaved (i : Fin 8) : Routine 62 := ofProgram (ListPrograms.copyProgram 61 (slot i) 0 63)
theorem copySaved_executes (i : Fin 8) (notScratch:i≠7) (input output : List Bool)
    (saved : Fin 8 → List Bool) (scratch:saved 7=[]) :
    Executes (copySaved i) (file input output saved) (5*(saved i).length+2)
      (file (saved i++input) output saved) := by
  have different0:slot i≠0 := by intro eq;have h:=congrArg Fin.val eq;change 56+i.val=0 at h;omega
  have different63:slot i≠63 := by
    intro eq;apply notScratch;apply Fin.ext;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have run:=copy_executes 61 (slot i) 0 63 different0 different63 (by decide)
    (file input output saved) (by simpa [file] using scratch)
  rw [file_slot] at run
  have inputAt:file input output saved 0=input := by simp [file]
  rw [inputAt] at run
  have target : Function.update (file input output saved) 0 (saved i++input)=
      file (saved i++input) output saved := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rwa [target] at run
abbrev moveOutput : Routine 62 := move 61 1 0 63
theorem moveOutput_executes (word : List Bool) (saved : Fin 8 → List Bool) (scratch:saved 7=[]) :
    Executes moveOutput (file [] word saved) (6*word.length+4) (file word [] saved) := by
  have run:=move_executes 61 (1:Fin 64) 0 63 (by decide) (by decide) (by decide)
    (file [] word saved) (by simpa [file] using scratch)
  have source:file [] word saved 1=word := by simp [file]
  have target:file [] word saved 0=[] := by simp [file]
  rw [source,target,List.append_nil] at run
  have final : Function.update (Function.update (file [] word saved) 0 word) 1 []=file word [] saved := by
    funext r;by_cases zero:r=0 <;> by_cases one:r=1 <;> simp [file,zero,one]
  rwa [final] at run
abbrev moveInputSaved (i : Fin 8) : Routine 62 := move 61 0 (slot i) 63
theorem moveInputSaved_executes (i : Fin 8) (notScratch:i≠7) (word output : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (moveInputSaved i) (file word output saved) (6*word.length+4)
      (file [] output (Function.update saved i word)) := by
  have different0:(0:Fin 64)≠slot i := by
    intro eq;have h:=congrArg Fin.val eq;change 0=56+i.val at h;omega
  have different63:slot i≠63 := by
    intro eq;apply notScratch;apply Fin.ext;have h:=congrArg Fin.val eq;change 56+i.val=63 at h;omega
  have run:=move_executes 61 (0:Fin 64) (slot i) 63 different0 (by decide) different63
    (file word output saved) (by simpa [file] using scratch)
  have source:file word output saved 0=word := by simp [file]
  rw [source,file_slot,vacant,List.append_nil,file_update_slot] at run
  have target : Function.update (file word output (Function.update saved i word)) 0 []=
      file [] output (Function.update saved i word) := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rwa [target] at run
abbrev saveOutput (i : Fin 8) : Routine 62 := ofProgram (ListPrograms.copyProgram 61 1 (slot i) 63)
theorem saveOutput_executes (i : Fin 8) (notScratch:i≠7) (word input : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (saveOutput i) (file input word saved) (5*word.length+2)
      (file input word (Function.update saved i word)) := by
  have different1:(1:Fin 64)≠slot i := by
    intro eq;have h:=congrArg Fin.val eq;change 1=56+i.val at h;omega
  have different63:slot i≠63 := by
    intro eq;apply notScratch;apply Fin.ext;have h:=congrArg Fin.val eq;change 56+i.val=63 at h;omega
  have run:=copy_executes 61 (1:Fin 64) (slot i) 63 different1 (by decide) different63
    (file input word saved) (by simpa [file] using scratch)
  have source:file input word saved 1=word := by simp [file]
  rwa [source,file_slot,vacant,List.append_nil,file_update_slot] at run
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def metadata (vista : Executable.Vista) (leaders candidate last : Nat) (anchor weights : List Bool) : Fin 8 → List Bool :=
  ![leaders.bits,candidate.bits,last.bits,Encoding.vista.encode vista,anchor,weights,[],[]]
abbrev restoreInput : Routine 62 := sequence (copySaved 3)
  (sequence (prependSaved 2) (sequence (prependSaved 1) (prependSaved 0)))
theorem restoreInput_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time≤ 30*((AuditPrefix.inputWord vista leaders candidate last).length+1),
      Executes restoreInput (file [] [] (metadata vista leaders candidate last [] [])) time
        (file (AuditPrefix.inputWord vista leaders candidate last) [] (metadata vista leaders candidate last [] [])) := by
  let saved:=metadata vista leaders candidate last [] []
  have a:=copySaved_executes 3 (by decide) [] [] saved rfl
  have b:=prependSaved_executes 2 (by decide) (saved 3) [] saved rfl rfl
  have c:=prependSaved_executes 1 (by decide) (Encoding.frame (saved 2)++saved 3) [] saved rfl rfl
  have d:=prependSaved_executes 0 (by decide)
    (Encoding.frame (saved 1)++(Encoding.frame (saved 2)++saved 3)) [] saved rfl rfl
  simp only [List.append_nil] at a
  have run:=a.sequence (b.sequence (c.sequence d))
  have word : Encoding.frame (saved 0)++(Encoding.frame (saved 1)++(Encoding.frame (saved 2)++saved 3))=
      AuditPrefix.inputWord vista leaders candidate last := by
    simp [saved,metadata,AuditPrefix.inputWord,Encoding.natural,List.append_assoc]
  rw [word] at run
  refine ⟨_,?_,run⟩
  change 5*(Encoding.vista.encode vista).length+2+1+
    (10*last.bits.length+7+1+(10*candidate.bits.length+7+1+(10*leaders.bits.length+7)))≤ _
  simp only [Encoding.bits_length]
  have size:=AuditPrefix.inputWord_length vista leaders candidate last
  omega
abbrev parseInput : Routine 62 := sequence (readField 0)
  (sequence (readField 1) (sequence (readField 2) (moveInputSaved 3)))
theorem parseInput_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time≤ 20*((AuditPrefix.inputWord vista leaders candidate last).length+1),
      Executes parseInput (inputStore 62 (AuditPrefix.inputWord vista leaders candidate last)) time
        (file [] [] (metadata vista leaders candidate last [] [])) := by
  let code:=Encoding.vista.encode vista
  let zero : Fin 8 → List Bool:=fun _=>[]
  let one:=Function.update zero 0 leaders.bits
  let two:=Function.update one 1 candidate.bits
  let three:=Function.update two 2 last.bits
  have a:=readField_executes 0 (by decide) leaders.bits
    (Encoding.natural.encode candidate++Encoding.natural.encode last++code) [] zero rfl rfl
  have b:=readField_executes 1 (by decide) candidate.bits
    (Encoding.natural.encode last++code) [] one (by simp [one,zero]) (by simp [one,zero])
  have c:=readField_executes 2 (by decide) last.bits code [] two
    (by simp [two,one,zero]) (by simp [two,one,zero])
  have d:=moveInputSaved_executes 3 (by decide) code [] three
    (by simp [three,two,one,zero]) (by simp [three,two,one,zero])
  have begin : file (Encoding.frame leaders.bits++
      (Encoding.natural.encode candidate++Encoding.natural.encode last++code)) [] zero=
      inputStore 62 (AuditPrefix.inputWord vista leaders candidate last) := by
    funext r
    simp [file,inputStore,zero,AuditPrefix.inputWord,Encoding.natural,code,List.append_assoc]
  rw [begin] at a
  have middle1 : Encoding.natural.encode candidate++Encoding.natural.encode last++code=
      Encoding.frame candidate.bits++(Encoding.natural.encode last++code) := by
    simp [Encoding.natural,List.append_assoc]
  rw [middle1] at a
  have middle2 : Encoding.natural.encode last++code=Encoding.frame last.bits++code := rfl
  rw [middle2] at b
  have final : Function.update three 3 code=metadata vista leaders candidate last [] [] := by
    funext r;fin_cases r <;> simp [three,two,one,zero,metadata,code]
  rw [final] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  simp only [Encoding.bits_length]
  have size:=AuditPrefix.inputWord_length vista leaders candidate last
  dsimp only [code]
  omega
abbrev prepareInput : Routine 62 := sequence parseInput restoreInput
theorem prepareInput_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time≤ 51*((AuditPrefix.inputWord vista leaders candidate last).length+1),
      Executes prepareInput (inputStore 62 (AuditPrefix.inputWord vista leaders candidate last)) time
        (file (AuditPrefix.inputWord vista leaders candidate last) [] (metadata vista leaders candidate last [] [])) := by
  obtain ⟨a,abound,arun⟩:=parseInput_executes vista leaders candidate last
  obtain ⟨b,bbound,brun⟩:=restoreInput_executes vista leaders candidate last
  exact ⟨_,by omega,arun.sequence brun⟩
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
abbrev readAnchor : Routine 62 := sequence moveOutput (readField 4)
theorem readAnchor_executes (vista : Executable.Vista) (leaders candidate last : Nat) (anchor : Option Nat) :
    ∃ time≤ 20*((AuditPrefix.anchorCode anchor).size+1),
      Executes readAnchor
        (file [] (Encoding.optionalNatural.encode anchor) (metadata vista leaders candidate last [] [])) time
        (file [] [] (metadata vista leaders candidate last (AuditPrefix.anchorCode anchor).bits [])) := by
  let saved:=metadata vista leaders candidate last [] []
  have a:=moveOutput_executes (Encoding.optionalNatural.encode anchor) saved rfl
  have b:=readField_executes 4 (by decide) (AuditPrefix.anchorCode anchor).bits [] [] saved rfl rfl
  have word : Encoding.optionalNatural.encode anchor=Encoding.frame (AuditPrefix.anchorCode anchor).bits++[] := by
    simp [Encoding.optionalNatural,Encoding.transport,Encoding.natural,AuditPrefix.anchorCode]
  rw [word] at a
  have final : Function.update saved 4 (AuditPrefix.anchorCode anchor).bits=
      metadata vista leaders candidate last (AuditPrefix.anchorCode anchor).bits [] := by
    funext r;fin_cases r <;> simp [saved,metadata]
  rw [final] at b
  rw [word]
  refine ⟨_,?_,a.sequence b⟩
  simp only [List.length_append,List.length_nil,Nat.add_zero,Encoding.frame_length,Encoding.bits_length]
  omega
def predecessorRoles : Binary.PredWorkspace 56 := ⟨![60,62,0,2,3,4,5,6],by decide⟩
abbrev decrementAnchor : Routine 62 := sequence (Binary.predecessor 56 predecessorRoles)
  (sequence (clear 60) (move 61 62 60 63))
theorem decrementAnchor_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat) :
    ∃ time≤ 100*((anchor+1).size+anchor.size+1),
      Executes decrementAnchor
        (file [] [] (metadata vista leaders candidate last (anchor+1).bits [])) time
        (file [] [] (metadata vista leaders candidate last anchor.bits [])) := by
  let saved:=metadata vista leaders candidate last (anchor+1).bits []
  let start:=file [] [] saved
  obtain ⟨predTime,predBound,a⟩:=Binary.predecessor_executes 56 predecessorRoles start (anchor+1)
    (by simp [start,file,saved,metadata,predecessorRoles])
    (by intro i member;fin_cases i <;> simp_all [start,file,saved,metadata,predecessorRoles])
  simp only [Nat.add_sub_cancel] at a
  let copied:=Function.update start 62 anchor.bits
  change Executes _ start predTime copied at a
  have b:=clear_executes (60:Fin 64) copied
  have source:copied 60=(anchor+1).bits := by simp [copied,start,file,saved,metadata]
  rw [source,Encoding.bits_length] at b
  let erased:=Function.update copied 60 []
  have c:=move_executes 61 (62:Fin 64) 60 63 (by decide) (by decide) (by decide) erased
    (by simp [erased,copied,start,file,saved,metadata])
  have next:erased 62=anchor.bits := by simp [erased,copied]
  have empty:erased 60=[] := by simp [erased]
  rw [next,empty,List.append_nil,Encoding.bits_length] at c
  have final : Function.update (Function.update erased 60 anchor.bits) 62 []=
      file [] [] (metadata vista leaders candidate last anchor.bits []) := by
    funext r;fin_cases r <;> simp [erased,copied,start,file,saved,metadata]
  rw [final] at c
  exact ⟨_,by omega,a.sequence (b.sequence c)⟩
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev solverInput : Routine 62 := sequence (copySaved 3)
  (sequence (prependSaved 0) (prependSaved 4))
theorem solverInput_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat) :
    ∃ time≤ 30*((AnchorMatrix.inputWord anchor leaders vista).length+1),
      Executes solverInput (file [] [] (metadata vista leaders candidate last anchor.bits [])) time
        (file (AnchorMatrix.inputWord anchor leaders vista) [] (metadata vista leaders candidate last anchor.bits [])) := by
  let saved:=metadata vista leaders candidate last anchor.bits []
  have a:=copySaved_executes 3 (by decide) [] [] saved rfl
  simp only [List.append_nil] at a
  have b:=prependSaved_executes 0 (by decide) (saved 3) [] saved rfl rfl
  have c:=prependSaved_executes 4 (by decide) (Encoding.frame (saved 0)++saved 3) [] saved rfl rfl
  have run:=a.sequence (b.sequence c)
  have word : Encoding.frame (saved 4)++(Encoding.frame (saved 0)++saved 3)=
      AnchorMatrix.inputWord anchor leaders vista := by
    simp [saved,metadata,AnchorMatrix.inputWord,Encoding.natural,List.append_assoc]
  rw [word] at run
  refine ⟨_,?_,run⟩
  simp [saved,metadata,AnchorMatrix.inputWord,Encoding.natural_length,List.length_append,Encoding.bits_length]
  omega
abbrev postSolverInput : Routine 62 := sequence moveOutput
  (sequence (prependSaved 3) (sequence (prependSaved 4) (prependSaved 1)))
theorem postSolverInput_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (values : Option (Array Rat)) :
    ∃ time≤ 30*((AuditPostSolver.inputWord vista candidate anchor values).length+1),
      Executes postSolverInput
        (file [] (AuditPositive.inputWord values) (metadata vista leaders candidate last anchor.bits [])) time
        (file (AuditPostSolver.inputWord vista candidate anchor values) []
          (metadata vista leaders candidate last anchor.bits [])) := by
  let saved:=metadata vista leaders candidate last anchor.bits []
  let payload:=AuditPositive.inputWord values
  have a:=moveOutput_executes payload saved rfl
  have b:=prependSaved_executes 3 (by decide) payload [] saved rfl rfl
  have c:=prependSaved_executes 4 (by decide) (Encoding.frame (saved 3)++payload) [] saved rfl rfl
  have d:=prependSaved_executes 1 (by decide)
    (Encoding.frame (saved 4)++(Encoding.frame (saved 3)++payload)) [] saved rfl rfl
  have run:=a.sequence (b.sequence (c.sequence d))
  have word : Encoding.frame (saved 1)++(Encoding.frame (saved 4)++(Encoding.frame (saved 3)++payload))=
      AuditPostSolver.inputWord vista candidate anchor values := by
    simp [saved,metadata,AuditPostSolver.inputWord,Encoding.natural,payload,List.append_assoc]
  rw [word] at run
  refine ⟨_,?_,run⟩
  simp [saved,metadata,AuditPostSolver.inputWord,Encoding.natural_length,Encoding.frame_length,
    List.length_append,Encoding.bits_length,payload]
  omega
abbrev descendantInput : Routine 62 := sequence (saveOutput 5)
  (sequence moveOutput (sequence (prependSaved 3) (sequence (prependSaved 2) (prependSaved 4))))
theorem descendantInput_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (weights : Array Nat) :
    ∃ time≤ 40*((AuditDescendant.completeInputWord vista weights anchor last).length+1),
      Executes descendantInput
        (file [] ((Encoding.array Encoding.natural).encode weights)
          (metadata vista leaders candidate last anchor.bits [])) time
        (file (AuditDescendant.completeInputWord vista weights anchor last) []
          (metadata vista leaders candidate last anchor.bits ((Encoding.array Encoding.natural).encode weights))) := by
  let payload:=(Encoding.array Encoding.natural).encode weights
  let before:=metadata vista leaders candidate last anchor.bits []
  let saved:=metadata vista leaders candidate last anchor.bits payload
  have a:=saveOutput_executes 5 (by decide) payload [] before rfl rfl
  have stored : Function.update before 5 payload=saved := by
    funext r;fin_cases r <;> simp [before,saved,metadata]
  rw [stored] at a
  have b:=moveOutput_executes payload saved rfl
  have c:=prependSaved_executes 3 (by decide) payload [] saved rfl rfl
  have d:=prependSaved_executes 2 (by decide) (Encoding.frame (saved 3)++payload) [] saved rfl rfl
  have e:=prependSaved_executes 4 (by decide)
    (Encoding.frame (saved 2)++(Encoding.frame (saved 3)++payload)) [] saved rfl rfl
  have run:=a.sequence (b.sequence (c.sequence (d.sequence e)))
  have word : Encoding.frame (saved 4)++(Encoding.frame (saved 2)++(Encoding.frame (saved 3)++payload))=
      AuditDescendant.completeInputWord vista weights anchor last := by
    simp [saved,metadata,AuditDescendant.completeInputWord,Encoding.natural,payload,List.append_assoc]
  rw [word] at run
  refine ⟨_,?_,run⟩
  simp [saved,metadata,AuditDescendant.completeInputWord,Encoding.natural_length,Encoding.frame_length,
    List.length_append,Encoding.bits_length,payload]
  omega
end Counting.StackMachine.AuditComplete
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditComplete
def witnessWord (answer : Option Executable.AuditWitness) : List Bool :=
  match answer with
  | none => [false]
  | some witness => true::(Encoding.natural.encode witness.anchor++
      (Encoding.array Encoding.natural).encode witness.weights)
theorem prefix_success_bounds (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (found : Executable.auditPrefix? vista leaders candidate last=some anchor) :
    vista.valid=true ∧ anchor≤ last ∧ last+1≤ vista.nodes.size := by
  rw [AuditPrefix.auditPrefix_eq_counts] at found
  cases opening : AuditPrefix.openingAccepted vista leaders candidate last with
  | false => simp [opening] at found
  | true =>
    simp only [opening,ite_true] at found
    have bounds:=AuditPrefix.openingAccepted_bounds vista leaders candidate last opening
    have anchorBound : anchor≤ last := by
      unfold AuditPrefix.countsPrefix? at found
      split at found
      · contradiction
      split at found
      · contradiction
      split at found
      · contradiction
      have member:=List.mem_of_find?_eq_some found
      simp only [List.mem_reverse,List.mem_range] at member
      omega
    exact ⟨bounds.1,anchorBound,bounds.2.2.2.2.2⟩
theorem suffix_eq (vista : Executable.Vista) (candidate last anchor : Nat)
    (values : Option (Array Rat)) :
    Executable.auditSuffix? vista candidate last anchor values =
      (AuditPostSolver.result vista candidate anchor values).bind (fun weights =>
        if Executable.auditDescendants vista weights anchor last then
          some ⟨anchor,weights⟩ else none) := by
  rw [AuditPostSolver.auditSuffix_after_result]
  simp only [Executable.auditDescendants_eq]
  cases AuditPostSolver.result vista candidate anchor values with
  | none => rfl
  | some weights =>
    simp only [bind,Option.bind_some]
    split <;> simp_all
theorem audit_eq (vista : Executable.Vista) (leaders candidate last : Nat) :
    Executable.audit? vista leaders candidate last =
      (Executable.auditPrefix? vista leaders candidate last).bind (fun anchor =>
        Executable.auditSuffix? vista candidate last anchor
          (Executable.solveLinear? (Executable.levelNodes vista anchor).length
            (Executable.anchorRows vista anchor leaders))) := by
  unfold Executable.audit? Executable.auditPlan
  cases Executable.auditPrefix? vista leaders candidate last <;> rfl
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev emitWitness : Routine 62 := sequence (copySaved 5)
  (sequence (prependSaved 4) (sequence (move 61 0 1 63) (pushBit 1 true)))
theorem emitWitness_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (weights : Array Nat) :
    ∃ time≤ 40*(anchor.size+((Encoding.array Encoding.natural).encode weights).length+1),
      Executes emitWitness
        (file [] [] (metadata vista leaders candidate last anchor.bits ((Encoding.array Encoding.natural).encode weights))) time
        (file [] (witnessWord (some ⟨anchor,weights⟩))
          (metadata vista leaders candidate last anchor.bits ((Encoding.array Encoding.natural).encode weights))) := by
  let word:=(Encoding.array Encoding.natural).encode weights
  let saved:=metadata vista leaders candidate last anchor.bits word
  have a:=copySaved_executes 5 (by decide) [] [] saved rfl
  simp only [List.append_nil] at a
  have b:=prependSaved_executes 4 (by decide) (saved 5) [] saved rfl rfl
  let payload:=Encoding.natural.encode anchor++word
  have encoded : Encoding.frame (saved 4)++saved 5=payload := by simp [saved,metadata,payload,Encoding.natural]
  rw [encoded] at b
  have c:=move_executes 61 (0:Fin 64) 1 63 (by decide) (by decide) (by decide)
    (file payload [] saved) (by simp [file,saved,metadata])
  have source:file payload [] saved 0=payload := by simp [file]
  have vacant:file payload [] saved 1=[] := by simp [file]
  rw [source,vacant,List.append_nil] at c
  have moved : Function.update (Function.update (file payload [] saved) 1 payload) 0 []=
      file [] payload saved := by
    funext r;by_cases zero:r=0 <;> by_cases one:r=1 <;> simp [file,zero,one]
  rw [moved] at c
  have d:=pushBit_executes (1:Fin 64) true (file [] payload saved)
  have pushed : Function.update (file [] payload saved) 1 (true::file [] payload saved 1)=
      file [] (witnessWord (some ⟨anchor,weights⟩)) saved := by
    funext r;by_cases one:r=1 <;> simp [file,one,witnessWord,payload,word]
  rw [pushed] at d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  simp [saved,metadata,payload,word,Encoding.natural_length,List.length_append,Encoding.bits_length]
  omega
abbrev finishDescendant : Routine 62 := branchRoutine 1 emitWitness (pushBit 1 false)
theorem finishDescendant_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (weights : Array Nat) (accepted : Bool) :
    ∃ time≤ 41*(anchor.size+((Encoding.array Encoding.natural).encode weights).length+1),
      Executes finishDescendant
        (file [] [accepted] (metadata vista leaders candidate last anchor.bits ((Encoding.array Encoding.natural).encode weights))) time
        (file [] (witnessWord (if accepted then some ⟨anchor,weights⟩ else none))
          (metadata vista leaders candidate last anchor.bits ((Encoding.array Encoding.natural).encode weights))) := by
  let saved:=metadata vista leaders candidate last anchor.bits ((Encoding.array Encoding.natural).encode weights)
  have popped : Function.update (file [] [accepted] saved) 1 []=file [] [] saved := by
    funext r;by_cases one:r=1 <;> simp [file,one]
  cases accepted with
  | false =>
    have a:=pushBit_executes (1:Fin 64) false (file [] [] saved)
    have result : Function.update (file [] [] saved) 1 (false::file [] [] saved 1)=file [] [false] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    rw [result] at a
    have run:=branch_executes_false (1:Fin 64) emitWitness (pushBit 1 false)
      (file [] [false] saved) _ [] 1 (by simp [file]) (by rw [popped];exact a)
    exact ⟨2,by omega,run⟩
  | true =>
    obtain ⟨time,bounded,a⟩:=emitWitness_executes vista leaders candidate last anchor weights
    have run:=branch_executes_true (1:Fin 64) emitWitness (pushBit 1 false)
      (file [] [true] saved) _ [] time (by simp [file]) (by rw [popped];exact a)
    exact ⟨_,by omega,run⟩
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def descendantBudget (vista : Executable.Vista) (weights : Array Nat) (anchor last : Nat) : Nat :=
  40*((AuditDescendant.completeInputWord vista weights anchor last).length+1)+
  AuditDescendant.completeCoefficient*((AuditDescendant.completeInputWord vista weights anchor last).length+1)^7+
  41*(anchor.size+((Encoding.array Encoding.natural).encode weights).length+1)+2
abbrev descendantSuccess : Routine 62 := sequence descendantInput
  (sequence descendantCall finishDescendant)
theorem descendantSuccess_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (weights : Array Nat) (fits:last≤ vista.nodes.size) :
    ∃ time≤ descendantBudget vista weights anchor last,
      Executes descendantSuccess
        (file [] ((Encoding.array Encoding.natural).encode weights)
          (metadata vista leaders candidate last anchor.bits [])) time
        (file [] (witnessWord (if Executable.auditDescendants vista weights anchor last then
            some ⟨anchor,weights⟩ else none))
          (metadata vista leaders candidate last anchor.bits ((Encoding.array Encoding.natural).encode weights))) := by
  obtain ⟨a,abound,arun⟩:=descendantInput_executes vista leaders candidate last anchor weights
  obtain ⟨b,bbound,brun⟩:=descendantCall_executes vista weights anchor last fits
    (metadata vista leaders candidate last anchor.bits ((Encoding.array Encoding.natural).encode weights))
  obtain ⟨c,cbound,crun⟩:=finishDescendant_executes vista leaders candidate last anchor weights
    (Executable.auditDescendants vista weights anchor last)
  exact ⟨_,by dsimp only [descendantBudget];omega,arun.sequence (brun.sequence crun)⟩
def optionalWeightsWord (weights : Option (Array Nat)) : List Bool :=
  weights.map (Encoding.array Encoding.natural).encode |>.getD []
def weightsBudget (vista : Executable.Vista) (anchor last : Nat) : Option (Array Nat) → Nat
  | none=>2
  | some weights=>1+descendantBudget vista weights anchor last
abbrev handleWeights : Routine 62 := branchRoutine 1 descendantSuccess (pushBit 1 false)
theorem handleWeights_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (weights : Option (Array Nat)) (fits:last≤ vista.nodes.size) :
    ∃ time≤ weightsBudget vista anchor last weights,
      Executes handleWeights
        (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode weights)
          (metadata vista leaders candidate last anchor.bits [])) time
        (file [] (witnessWord (weights.bind (fun values =>
          if Executable.auditDescendants vista values anchor last then some ⟨anchor,values⟩ else none)))
          (metadata vista leaders candidate last anchor.bits (optionalWeightsWord weights))) := by
  let saved:=metadata vista leaders candidate last anchor.bits []
  cases weights with
  | none =>
    have a:=pushBit_executes (1:Fin 64) false (file [] [] saved)
    have result : Function.update (file [] [] saved) 1 (false::file [] [] saved 1)=file [] [false] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    rw [result] at a
    have popped : Function.update (file [] [false] saved) 1 []=file [] [] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    have run:=branch_executes_false (1:Fin 64) descendantSuccess (pushBit 1 false)
      (file [] [false] saved) _ [] 1 (by simp [file]) (by rw [popped];exact a)
    exact ⟨2,by simp [weightsBudget],run⟩
  | some weights =>
    let word:=(Encoding.array Encoding.natural).encode weights
    obtain ⟨time,bounded,a⟩:=descendantSuccess_executes vista leaders candidate last anchor weights fits
    have popped : Function.update (file [] (true::word) saved) 1 word=file [] word saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    have run:=branch_executes_true (1:Fin 64) descendantSuccess (pushBit 1 false)
      (file [] (true::word) saved) _ word time (by simp [file]) (by rw [popped];exact a)
    exact ⟨_,by dsimp only [weightsBudget];omega,run⟩
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
def suffixBudget (vista : Executable.Vista) (candidate last anchor : Nat) (values : Option (Array Rat)) : Nat :=
  30*((AuditPostSolver.inputWord vista candidate anchor values).length+1)+
  AuditPostSolver.completeCoefficient*((AuditPostSolver.inputWord vista candidate anchor values).length+1)^51+
  weightsBudget vista anchor last (AuditPostSolver.result vista candidate anchor values)+2
abbrev suffixComplete : Routine 62 := sequence postSolverInput (sequence postSolverCall handleWeights)
theorem suffixComplete_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (values : Option (Array Rat)) (anchorBound:anchor≤ vista.nodes.size)
    (lastBound:last≤ vista.nodes.size) (valid:vista.valid=true) :
    ∃ time≤ suffixBudget vista candidate last anchor values,
      Executes suffixComplete
        (file [] (AuditPositive.inputWord values) (metadata vista leaders candidate last anchor.bits [])) time
        (file [] (witnessWord (Executable.auditSuffix? vista candidate last anchor values))
          (metadata vista leaders candidate last anchor.bits
            (optionalWeightsWord (AuditPostSolver.result vista candidate anchor values)))) := by
  obtain ⟨a,abound,arun⟩:=postSolverInput_executes vista leaders candidate last anchor values
  obtain ⟨b,bbound,brun⟩:=postSolverCall_executes vista candidate anchor values anchorBound valid
    (metadata vista leaders candidate last anchor.bits [])
  obtain ⟨c,cbound,crun⟩:=handleWeights_executes vista leaders candidate last anchor
    (AuditPostSolver.result vista candidate anchor values) lastBound
  rw [←suffix_eq] at crun
  exact ⟨_,by dsimp only [suffixBudget];omega,arun.sequence (brun.sequence crun)⟩
def solvedValues (vista : Executable.Vista) (leaders anchor : Nat) : Option (Array Rat) :=
  Executable.solveLinear? (Executable.levelNodes vista anchor).length
    (Executable.anchorRows vista anchor leaders)
def selectedBudget (vista : Executable.Vista) (leaders candidate last anchor : Nat) : Nat :=
  30*((AnchorMatrix.inputWord anchor leaders vista).length+1)+
  AnchorSolve.polynomialCoefficient*((AnchorMatrix.inputWord anchor leaders vista).length+1)^4500+
  suffixBudget vista candidate last anchor (solvedValues vista leaders anchor)+2
abbrev selected : Routine 62 := sequence solverInput (sequence solverCall suffixComplete)
theorem selected_executes (vista : Executable.Vista) (leaders candidate last anchor : Nat)
    (anchorBound:anchor≤ vista.nodes.size) (lastBound:last≤ vista.nodes.size) (valid:vista.valid=true) :
    ∃ time≤ selectedBudget vista leaders candidate last anchor,
      Executes selected
        (file [] [] (metadata vista leaders candidate last anchor.bits [])) time
        (file [] (witnessWord (Executable.auditSuffix? vista candidate last anchor (solvedValues vista leaders anchor)))
          (metadata vista leaders candidate last anchor.bits
            (optionalWeightsWord (AuditPostSolver.result vista candidate anchor (solvedValues vista leaders anchor))))) := by
  obtain ⟨a,abound,arun⟩:=solverInput_executes vista leaders candidate last anchor
  obtain ⟨b,bbound,brun⟩:=solverCall_executes vista anchor leaders
    (metadata vista leaders candidate last anchor.bits [])
  obtain ⟨c,cbound,crun⟩:=suffixComplete_executes vista leaders candidate last anchor
    (solvedValues vista leaders anchor) anchorBound lastBound valid
  have answer : AnchorSolve.resultWord vista anchor leaders=AuditPositive.inputWord (solvedValues vista leaders anchor) := rfl
  rw [answer] at brun
  exact ⟨_,by dsimp only [selectedBudget];omega,arun.sequence (brun.sequence crun)⟩
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
abbrev successfulPrefix : Routine 62 := sequence decrementAnchor selected
def dispatchBudget (vista : Executable.Vista) (leaders candidate last : Nat) : Option Nat → Nat
  | none=>2
  | some anchor=>100*((anchor+1).size+anchor.size+1)+selectedBudget vista leaders candidate last anchor+2
def answerAfterPrefix (vista : Executable.Vista) (leaders candidate last : Nat) : Option Nat → Option Executable.AuditWitness
  | none=>none
  | some anchor=>Executable.auditSuffix? vista candidate last anchor (solvedValues vista leaders anchor)
def metadataAfterPrefix (vista : Executable.Vista) (leaders candidate last : Nat) : Option Nat → Fin 8 → List Bool
  | none=>metadata vista leaders candidate last [] []
  | some anchor=>metadata vista leaders candidate last anchor.bits
      (optionalWeightsWord (AuditPostSolver.result vista candidate anchor (solvedValues vista leaders anchor)))
abbrev dispatchPrefix : Routine 62 := branchRoutine 1 (pushBit 1 false) successfulPrefix
theorem dispatchPrefix_executes (vista : Executable.Vista) (leaders candidate last : Nat) (choice : Option Nat)
    (found : Executable.auditPrefix? vista leaders candidate last=choice) :
    ∃ time≤ dispatchBudget vista leaders candidate last choice,
      Executes dispatchPrefix
        (file [] [decide (choice=none)] (metadata vista leaders candidate last (AuditPrefix.anchorCode choice).bits [])) time
        (file [] (witnessWord (answerAfterPrefix vista leaders candidate last choice))
          (metadataAfterPrefix vista leaders candidate last choice)) := by
  cases choice with
  | none =>
    let saved:=metadata vista leaders candidate last [] []
    have a:=pushBit_executes (1:Fin 64) false (file [] [] saved)
    have result : Function.update (file [] [] saved) 1 (false::file [] [] saved 1)=file [] [false] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    rw [result] at a
    have popped : Function.update (file [] [true] saved) 1 []=file [] [] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    have run:=branch_executes_true (1:Fin 64) (pushBit 1 false) successfulPrefix
      (file [] [true] saved) _ [] 1 (by simp [file]) (by rw [popped];exact a)
    exact ⟨2,by simp [dispatchBudget],run⟩
  | some anchor =>
    obtain ⟨valid,anchorLast,lastNodes⟩:=prefix_success_bounds vista leaders candidate last anchor found
    obtain ⟨a,abound,arun⟩:=decrementAnchor_executes vista leaders candidate last anchor
    obtain ⟨b,bbound,brun⟩:=selected_executes vista leaders candidate last anchor (by omega) (by omega) valid
    let saved:=metadata vista leaders candidate last (anchor+1).bits []
    have popped : Function.update (file [] [false] saved) 1 []=file [] [] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    have run:=branch_executes_false (1:Fin 64) (pushBit 1 false) successfulPrefix
      (file [] [false] saved) _ [] _ (by simp [file]) (by rw [popped];exact arun.sequence brun)
    exact ⟨_,by dsimp only [dispatchBudget];omega,run⟩
abbrev afterPrefix : Routine 62 := sequence readAnchor
  (sequence (DagValidation.emptyFlag 60 1) dispatchPrefix)
def afterPrefixBudget (vista : Executable.Vista) (leaders candidate last : Nat) (choice : Option Nat) : Nat :=
  20*((AuditPrefix.anchorCode choice).size+1)+dispatchBudget vista leaders candidate last choice+5
theorem afterPrefix_executes (vista : Executable.Vista) (leaders candidate last : Nat) (choice : Option Nat)
    (found : Executable.auditPrefix? vista leaders candidate last=choice) :
    ∃ time≤ afterPrefixBudget vista leaders candidate last choice,
      Executes afterPrefix
        (file [] (Encoding.optionalNatural.encode choice) (metadata vista leaders candidate last [] [])) time
        (file [] (witnessWord (answerAfterPrefix vista leaders candidate last choice))
          (metadataAfterPrefix vista leaders candidate last choice)) := by
  obtain ⟨a,abound,arun⟩:=readAnchor_executes vista leaders candidate last choice
  let saved:=metadata vista leaders candidate last (AuditPrefix.anchorCode choice).bits []
  have b:=DagValidation.emptyFlag_executes (60:Fin 64) 1 (file [] [] saved)
  have source : file [] [] saved 60=(AuditPrefix.anchorCode choice).bits := by simp [file,saved,metadata]
  have vacant : file [] [] saved 1=[] := by simp [file]
  rw [source,vacant] at b
  have zero : (AuditPrefix.anchorCode choice).bits=[] ↔ choice=none := by
    cases choice with
    | none=>simp [AuditPrefix.anchorCode]
    | some anchor=>
      have nonempty:(anchor+1).bits≠[] := by
        intro empty
        have equal:=congrArg Encoding.value empty
        simp only [Encoding.value_bits,Encoding.value] at equal
        omega
      simp [AuditPrefix.anchorCode,nonempty]
  simp only [zero] at b
  have marked : Function.update (file [] [] saved) 1 [decide (choice=none)]=
      file [] [decide (choice=none)] saved := by
    funext r;by_cases one:r=1 <;> simp [file,one]
  rw [marked] at b
  obtain ⟨c,cbound,crun⟩:=dispatchPrefix_executes vista leaders candidate last choice found
  have flagCost : DagValidation.emptyFlagCost (AuditPrefix.anchorCode choice).bits≤ 3 := by
    unfold DagValidation.emptyFlagCost;split <;> omega
  exact ⟨_,by dsimp only [afterPrefixBudget];omega,arun.sequence (b.sequence crun)⟩
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.AuditComplete
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
abbrev completeRaw : Routine 62 := sequence prepareInput (sequence prefixCall afterPrefix)
def rawBudget (vista : Executable.Vista) (leaders candidate last : Nat) : Nat :=
  51*((AuditPrefix.inputWord vista leaders candidate last).length+1)+
  AuditPrefix.completeCoefficient*((AuditPrefix.inputWord vista leaders candidate last).length+1)^7+
  afterPrefixBudget vista leaders candidate last (Executable.auditPrefix? vista leaders candidate last)+2
theorem completeRaw_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time output,time≤ rawBudget vista leaders candidate last ∧
      Executes completeRaw (inputStore 62 (AuditPrefix.inputWord vista leaders candidate last)) time output ∧
      output 1=witnessWord (Executable.audit? vista leaders candidate last) := by
  obtain ⟨a,abound,arun⟩:=prepareInput_executes vista leaders candidate last
  obtain ⟨b,bbound,brun⟩:=prefixCall_executes vista leaders candidate last
    (metadata vista leaders candidate last [] [])
  obtain ⟨c,cbound,crun⟩:=afterPrefix_executes vista leaders candidate last
    (Executable.auditPrefix? vista leaders candidate last) rfl
  refine ⟨_,_,by dsimp only [rawBudget];omega,arun.sequence (brun.sequence crun),?_⟩
  have answer : answerAfterPrefix vista leaders candidate last (Executable.auditPrefix? vista leaders candidate last)=
      Executable.audit? vista leaders candidate last := by
    rw [audit_eq]
    cases Executable.auditPrefix? vista leaders candidate last <;> rfl
  simpa [file] using congrArg witnessWord answer
abbrev complete : Routine 62 := isolate completeRaw
def completeBudget (vista : Executable.Vista) (leaders candidate last : Nat) : Nat :=
  65*rawBudget vista leaders candidate last+64*(AuditPrefix.inputWord vista leaders candidate last).length+129
theorem complete_executes (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time≤ completeBudget vista leaders candidate last,
      Executes complete (inputStore 62 (AuditPrefix.inputWord vista leaders candidate last)) time
        (outputStore 62 (witnessWord (Executable.audit? vista leaders candidate last))) := by
  obtain ⟨rawTime,rawOutput,rawBound,rawRun,result⟩:=completeRaw_executes vista leaders candidate last
  obtain ⟨finish,ran,halted,stored⟩:=rawRun
  have ran' : Machine.run (step completeRaw.program) rawTime
      (initial completeRaw.program (AuditPrefix.inputWord vista leaders candidate last))=some finish := ran
  have growth:=run_dataLength (initial completeRaw.program (AuditPrefix.inputWord vista leaders candidate last))
    finish rawTime ran'
  rw [initial_dataLength] at growth
  have registerBound (r:Fin 64) :
      (rawOutput r).length≤ (AuditPrefix.inputWord vista leaders candidate last).length+rawTime := by
    rw [←stored]
    have part : (finish.store r).length≤ finish.dataLength :=
      Finset.single_le_sum (f:=fun i=>(finish.store i).length)
        (fun _ _=>Nat.zero_le _) (Finset.mem_univ r)
    exact part.trans growth
  obtain ⟨clearTime,clearBound,clean⟩:=clearRegisters_executes (workRegisters 62) rawOutput
    ((AuditPrefix.inputWord vista leaders candidate last).length+rawTime) registerBound
  have final : clearedStore (workRegisters 62) rawOutput=
      outputStore 62 (witnessWord (Executable.audit? vista leaders candidate last)) := by
    funext r
    by_cases output:r=1
    · subst r;simpa [clearedStore,workRegisters,outputStore] using result
    · simp [clearedStore,workRegisters,outputStore,output]
  rw [final] at clean
  have raw : Executes completeRaw (inputStore 62 (AuditPrefix.inputWord vista leaders candidate last)) rawTime rawOutput :=
    ⟨finish,ran,halted,stored⟩
  refine ⟨_,?_,raw.sequence clean⟩
  have workCount : (workRegisters 62).length≤ 64 :=
    (List.length_filter_le _ _).trans_eq (by simp)
  have cleanup:=clearBound.trans
    (Nat.mul_le_mul_right ((AuditPrefix.inputWord vista leaders candidate last).length+rawTime+2) workCount)
  dsimp only [completeBudget]
  omega
theorem complete_halts (vista : Executable.Vista) (leaders candidate last : Nat) :
    ∃ time finish,time≤ completeBudget vista leaders candidate last ∧
      HaltsAt complete.program (AuditPrefix.inputWord vista leaders candidate last) time finish ∧
      finish.store 1=witnessWord (Executable.audit? vista leaders candidate last) := by
  obtain ⟨time,bound,finish,ran,halted,stored⟩:=complete_executes vista leaders candidate last
  exact ⟨time,finish,bound,⟨ran,halted⟩,by rw [stored];rfl⟩
end Counting.StackMachine.AuditComplete
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditComplete
def anchorInputBound (size : Nat) : Nat := 8*size
def solverOutputBound (size : Nat) : Nat :=
  anchorInputBound size+AnchorSolve.polynomialCoefficient*(anchorInputBound size)^4500
def postInputBound (size : Nat) : Nat := 10*size+solverOutputBound size
def weightsOutputBound (size : Nat) : Nat :=
  postInputBound size+AuditPostSolver.completeCoefficient*(postInputBound size)^51
def descendantInputBound (size : Nat) : Nat := 10*size+weightsOutputBound size
def descendantCostBound (size : Nat) : Nat :=
  40*descendantInputBound size+AuditDescendant.completeCoefficient*(descendantInputBound size)^7+
    41*(size+weightsOutputBound size+1)+2
def suffixCostBound (size : Nat) : Nat :=
  30*postInputBound size+AuditPostSolver.completeCoefficient*(postInputBound size)^51+
    descendantCostBound size+4
def selectedCostBound (size : Nat) : Nat :=
  30*anchorInputBound size+AnchorSolve.polynomialCoefficient*(anchorInputBound size)^4500+
    suffixCostBound size+2
def afterPrefixCostBound (size : Nat) : Nat :=
  20*(size+1)+100*(size+size+1)+selectedCostBound size+9
def rawCostBound (size : Nat) : Nat :=
  51*size+AuditPrefix.completeCoefficient*size^7+afterPrefixCostBound size+2
def completeCostBound (size : Nat) : Nat := 65*rawCostBound size+64*size+129
theorem anchorInputBound_poly : PolyBound anchorInputBound := PolyBound.identity.scale 8
theorem solverOutputBound_poly : PolyBound solverOutputBound :=
  anchorInputBound_poly.add ((anchorInputBound_poly.power 4500).scale AnchorSolve.polynomialCoefficient)
theorem postInputBound_poly : PolyBound postInputBound :=
  (PolyBound.identity.scale 10).add solverOutputBound_poly
theorem weightsOutputBound_poly : PolyBound weightsOutputBound :=
  postInputBound_poly.add ((postInputBound_poly.power 51).scale AuditPostSolver.completeCoefficient)
theorem descendantInputBound_poly : PolyBound descendantInputBound :=
  (PolyBound.identity.scale 10).add weightsOutputBound_poly
theorem descendantCostBound_poly : PolyBound descendantCostBound :=
  (((descendantInputBound_poly.scale 40).add
    ((descendantInputBound_poly.power 7).scale AuditDescendant.completeCoefficient)).add
      (((PolyBound.identity.add weightsOutputBound_poly).add (PolyBound.constant 1)).scale 41)).add (PolyBound.constant 2)
theorem suffixCostBound_poly : PolyBound suffixCostBound :=
  (((postInputBound_poly.scale 30).add
    ((postInputBound_poly.power 51).scale AuditPostSolver.completeCoefficient)).add
      descendantCostBound_poly).add (PolyBound.constant 4)
theorem selectedCostBound_poly : PolyBound selectedCostBound :=
  (((anchorInputBound_poly.scale 30).add
    ((anchorInputBound_poly.power 4500).scale AnchorSolve.polynomialCoefficient)).add
      suffixCostBound_poly).add (PolyBound.constant 2)
theorem afterPrefixCostBound_poly : PolyBound afterPrefixCostBound :=
  ((((PolyBound.identity.add (PolyBound.constant 1)).scale 20).add
    (((PolyBound.identity.add PolyBound.identity).add (PolyBound.constant 1)).scale 100)).add
      selectedCostBound_poly).add (PolyBound.constant 9)
theorem rawCostBound_poly : PolyBound rawCostBound :=
  (((PolyBound.identity.scale 51).add ((PolyBound.identity.power 7).scale AuditPrefix.completeCoefficient)).add
    afterPrefixCostBound_poly).add (PolyBound.constant 2)
theorem completeCostBound_poly : PolyBound completeCostBound :=
  ((rawCostBound_poly.scale 65).add (PolyBound.identity.scale 64)).add (PolyBound.constant 129)
end Counting.StackMachine.AuditComplete
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditComplete
set_option maxHeartbeats 1200000
theorem descendantBudget_bounded (vista : Executable.Vista) (weights : Array Nat) (anchor last size : Nat)
    (positive:1≤ size) (anchorBits:anchor.size≤ size) (lastBits:last.size≤ size)
    (vistaBits:(Encoding.vista.encode vista).length≤ size)
    (weightBits:((Encoding.array Encoding.natural).encode weights).length≤ weightsOutputBound size) :
    descendantBudget vista weights anchor last≤ descendantCostBound size := by
  have input:(AuditDescendant.completeInputWord vista weights anchor last).length+1≤ descendantInputBound size := by
    rw [AuditDescendant.completeInputWord_length]
    dsimp only [descendantInputBound]
    omega
  have setup:=Nat.mul_le_mul_left 40 input
  have body:=Nat.mul_le_mul_left AuditDescendant.completeCoefficient (Nat.pow_le_pow_left input 7)
  have output:=Nat.mul_le_mul_left 41 (show anchor.size+((Encoding.array Encoding.natural).encode weights).length+1≤
      size+weightsOutputBound size+1 by omega)
  dsimp only [descendantBudget,descendantCostBound]
  omega
theorem weightsBudget_bounded (vista : Executable.Vista) (weights : Option (Array Nat)) (anchor last size : Nat)
    (positive:1≤ size) (anchorBits:anchor.size≤ size) (lastBits:last.size≤ size)
    (vistaBits:(Encoding.vista.encode vista).length≤ size)
    (weightBits:(optionalWeightsWord weights).length≤ weightsOutputBound size) :
    weightsBudget vista anchor last weights≤ descendantCostBound size+2 := by
  cases weights with
  | none=>simp [weightsBudget]
  | some weights=>
    have bounded:=descendantBudget_bounded vista weights anchor last size positive anchorBits lastBits vistaBits weightBits
    dsimp only [weightsBudget]
    omega
theorem selectedBudget_bounded (vista : Executable.Vista) (leaders candidate last anchor size : Nat)
    (positive:1≤ size) (leaderBits:leaders.size≤ size) (candidateBits:candidate.size≤ size)
    (lastBits:last.size≤ size) (anchorBits:anchor.size≤ size)
    (vistaBits:(Encoding.vista.encode vista).length≤ size)
    (anchorBound:anchor≤ vista.nodes.size) (valid:vista.valid=true) :
    selectedBudget vista leaders candidate last anchor≤ selectedCostBound size := by
  let values:=solvedValues vista leaders anchor
  have matrix:(AnchorMatrix.inputWord anchor leaders vista).length+1≤ anchorInputBound size := by
    simp only [AnchorMatrix.inputWord,List.length_append,Encoding.natural_length]
    dsimp only [anchorInputBound]
    omega
  have solverCost:=Nat.mul_le_mul_left AnchorSolve.polynomialCoefficient (Nat.pow_le_pow_left matrix 4500)
  have solverLength: (AuditPositive.inputWord values).length≤ solverOutputBound size := by
    have actual:=solvedValues_length vista leaders anchor
    change (AuditPositive.inputWord values).length≤ _ at actual
    dsimp only [solverOutputBound]
    omega
  have postInput:(AuditPostSolver.inputWord vista candidate anchor values).length+1≤ postInputBound size := by
    simp only [AuditPostSolver.inputWord,List.length_append,Encoding.natural_length,Encoding.frame_length]
    dsimp only [postInputBound]
    omega
  have postCost:=Nat.mul_le_mul_left AuditPostSolver.completeCoefficient (Nat.pow_le_pow_left postInput 51)
  have postLength:(AuditPostSolver.outputWord vista candidate anchor values).length≤ weightsOutputBound size := by
    have actual:=postSolver_output_length vista candidate anchor values anchorBound valid
    dsimp only [weightsOutputBound]
    omega
  have weightsLength:(optionalWeightsWord (AuditPostSolver.result vista candidate anchor values)).length≤ weightsOutputBound size := by
    have relation:(optionalWeightsWord (AuditPostSolver.result vista candidate anchor values)).length≤
        (AuditPostSolver.outputWord vista candidate anchor values).length := by
      cases answer:AuditPostSolver.result vista candidate anchor values <;>
        simp [optionalWeightsWord,AuditPostSolver.outputWord,answer,Encoding.optional]
    exact relation.trans postLength
  have weightCost:=weightsBudget_bounded vista (AuditPostSolver.result vista candidate anchor values) anchor last size
    positive anchorBits lastBits vistaBits weightsLength
  have suffix:suffixBudget vista candidate last anchor values≤ suffixCostBound size := by
    have setup:=Nat.mul_le_mul_left 30 postInput
    dsimp only [suffixBudget,suffixCostBound]
    omega
  have setup:=Nat.mul_le_mul_left 30 matrix
  dsimp only [selectedBudget,selectedCostBound]
  change suffixBudget vista candidate last anchor (solvedValues vista leaders anchor)≤ suffixCostBound size at suffix
  omega
theorem afterPrefixBudget_bounded (vista : Executable.Vista) (leaders candidate last : Nat) :
    afterPrefixBudget vista leaders candidate last (Executable.auditPrefix? vista leaders candidate last)≤
      afterPrefixCostBound ((AuditPrefix.inputWord vista leaders candidate last).length+1) := by
  let size:=(AuditPrefix.inputWord vista leaders candidate last).length+1
  have positive:1≤ size := by dsimp only [size];omega
  have inputSize:=AuditPrefix.inputWord_length vista leaders candidate last
  have leaderBits:leaders.size≤ size := by dsimp only [size];omega
  have candidateBits:candidate.size≤ size := by dsimp only [size];omega
  have lastBits:last.size≤ size := by dsimp only [size];omega
  have vistaBits:(Encoding.vista.encode vista).length≤ size := by dsimp only [size];omega
  cases found:Executable.auditPrefix? vista leaders candidate last with
  | none=>
    change 27≤ afterPrefixCostBound size
    dsimp only [afterPrefixCostBound]
    omega
  | some anchor=>
    obtain ⟨valid,anchorLast,lastNodes⟩:=prefix_success_bounds vista leaders candidate last anchor found
    have nodeCount:=Encoding.array_size_le_length Encoding.node vista.nodes
      (by intro node _;exact Encoding.node_positive_length node)
    have nodeCode:((Encoding.array Encoding.node).encode vista.nodes).length≤ (Encoding.vista.encode vista).length := by
      change _≤ (((Encoding.array Encoding.node).encode vista.nodes)++Encoding.natural.encode vista.bottom).length
      simp only [List.length_append];omega
    have anchorSmall:anchor+1≤ size := by omega
    have anchorBits:anchor.size≤ size := (Nat.size_le.mpr Nat.lt_two_pow_self).trans (by omega)
    have codeBits:(anchor+1).size≤ size := (Nat.size_le.mpr Nat.lt_two_pow_self).trans anchorSmall
    have body:=selectedBudget_bounded vista leaders candidate last anchor size positive leaderBits candidateBits
      lastBits anchorBits vistaBits (by omega) valid
    dsimp only [afterPrefixBudget,AuditPrefix.anchorCode,dispatchBudget,afterPrefixCostBound]
    change 20*((anchor+1).size+1)+(100*((anchor+1).size+anchor.size+1)+
      selectedBudget vista leaders candidate last anchor+2)+5≤ 20*(size+1)+100*(size+size+1)+selectedCostBound size+9
    omega
theorem rawBudget_bounded (vista : Executable.Vista) (leaders candidate last : Nat) :
    rawBudget vista leaders candidate last≤ rawCostBound ((AuditPrefix.inputWord vista leaders candidate last).length+1) := by
  have after:=afterPrefixBudget_bounded vista leaders candidate last
  dsimp only [rawBudget,rawCostBound]
  omega
theorem completeBudget_bounded (vista : Executable.Vista) (leaders candidate last : Nat) :
    completeBudget vista leaders candidate last≤ completeCostBound ((AuditPrefix.inputWord vista leaders candidate last).length+1) := by
  have raw:=rawBudget_bounded vista leaders candidate last
  dsimp only [completeBudget,completeCostBound]
  omega
end Counting.StackMachine.AuditComplete
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditComplete
open Routine
theorem complete_polynomial : ∃ coefficient degree,
    ∀ (vista : Executable.Vista) (leaders candidate last : Nat),
      ∃ time≤ coefficient*((AuditPrefix.inputWord vista leaders candidate last).length+1)^degree,
        Executes complete (inputStore 62 (AuditPrefix.inputWord vista leaders candidate last)) time
          (outputStore 62 (witnessWord (Executable.audit? vista leaders candidate last))) := by
  obtain ⟨coefficient,degree,polynomial⟩:=completeCostBound_poly
  refine ⟨coefficient,degree,?_⟩
  intro vista leaders candidate last
  obtain ⟨time,bound,run⟩:=complete_executes vista leaders candidate last
  exact ⟨time,bound.trans ((completeBudget_bounded vista leaders candidate last).trans
    (polynomial _ (by omega))),run⟩
end Counting.StackMachine.AuditComplete
end
section
namespace Counting.StackMachine.ProtocolAudit
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def file (input output : List Bool) (saved : Fin 8 → List Bool) : Store 70 :=
  fun r=>if r=0 then input else if r=1 then output
    else if h:r.val<64 then [] else saved ⟨r.val-64,by omega⟩
def roles (extra : Nat) (fits : extra≤ 62) : Fin (extra+2) ↪ Fin 72 :=
  ⟨fun r=>⟨r.val,by omega⟩,by intro a b equal;exact Fin.ext (congrArg (fun r:Fin 72=>r.val) equal)⟩
theorem lift_executes {extra : Nat} (routine : Routine extra) (fits : extra≤ 62)
    (input output : List Bool) (saved : Fin 8 → List Bool) (time : Nat)
    (run : Executes routine (inputStore extra input) time (outputStore extra output)) :
    Executes (relocate routine (roles extra fits)) (file input [] saved) time (file [] output saved) := by
  apply relocate_executes_frame routine (roles extra fits) _ _ _ _ time _ _ _ run
  · funext r
    have inside : (roles extra fits r).val<64 := by change r.val<64;omega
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
    have inside : (roles extra fits r).val<64 := by change r.val<64;omega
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
abbrev schedulerCall : Routine 70 := relocate ProtocolSchedule.complete (roles 14 (by decide))
abbrev auditCall : Routine 70 := relocate AuditComplete.complete (roles 62 (by decide))
end Counting.StackMachine.ProtocolAudit
end
section
namespace Counting.StackMachine.ProtocolAudit
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
def slot (i : Fin 8) : Fin 72 := ⟨64+i.val,by omega⟩
@[simp] theorem file_slot (input output : List Bool) (saved : Fin 8 → List Bool) (i : Fin 8) :
    file input output saved (slot i)=saved i := by
  have nonzero:slot i≠0 := by intro eq;have h:=congrArg Fin.val eq;change 64+i.val=0 at h;omega
  have nonone:slot i≠1 := by intro eq;have h:=congrArg Fin.val eq;change 64+i.val=1 at h;omega
  simp only [file,if_neg nonzero,if_neg nonone]
  simp [slot]
theorem file_update_slot (input output word : List Bool) (saved : Fin 8 → List Bool) (i : Fin 8) :
    Function.update (file input output saved) (slot i) word=
      file input output (Function.update saved i word) := by
  funext r
  by_cases inside:r.val<64
  · have unequal:r≠slot i := by intro eq;have:=congrArg Fin.val eq;simp only [slot] at this;omega
    simp [file,inside,unequal]
  · have nonzero:r≠0 := by intro eq;subst r;simp at inside
    have nonone:r≠1 := by intro eq;subst r;simp at inside
    have equivalent : r=slot i ↔ (⟨r.val-64,by omega⟩:Fin 8)=i := by
      constructor <;> intro eq <;> apply Fin.ext
      · have h:=congrArg Fin.val eq;change r.val=64+i.val at h;change r.val-64=i.val;omega
      · have h:=congrArg Fin.val eq;change r.val-64=i.val at h;change r.val=64+i.val;omega
    simp [file,inside,nonzero,nonone,Function.update_apply,equivalent]
abbrev readField (i : Fin 8) : Routine 70 := ofProgram (unframeProgram 69 0 (slot i) 71)
theorem readField_executes (i : Fin 8) (notScratch:i≠7) (word rest output : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (readField i) (file (Encoding.frame word++rest) output saved) (5*word.length+2)
      (file rest output (Function.update saved i word)) := by
  have sourceDifferent : (0:Fin 72)≠slot i := by intro eq;have h:=congrArg Fin.val eq;change 0=64+i.val at h;omega
  have targetDifferent : slot i≠71 := by
    intro eq;apply notScratch;apply Fin.ext;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have run:=unframe_canonical_executes 69 (0:Fin 72) (slot i) 71 sourceDifferent
    (by decide) targetDifferent (file (Encoding.frame word++rest) output saved) word rest
    (by simp [file]) (by simpa [file,slot] using scratch)
  rw [file_slot,vacant,List.append_nil] at run
  have consumed : Function.update (file (Encoding.frame word++rest) output saved) 0 rest=
      file rest output saved := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rw [consumed,file_update_slot] at run
  exact run
abbrev prependSaved (i : Fin 8) : Routine 70 :=
  sequence (ofProgram (ListPrograms.copyProgram 69 (slot i) 70 71)) (frameRoutine 69 70 0 71)
theorem prependSaved_executes (i : Fin 8) (fits:i.val<6) (input output : List Bool)
    (saved : Fin 8 → List Bool) (temporary:saved 6=[]) (scratch:saved 7=[]) :
    Executes (prependSaved i) (file input output saved) (10*(saved i).length+7)
      (file (Encoding.frame (saved i)++input) output saved) := by
  have different62:slot i≠70 := by intro eq;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have different63:slot i≠71 := by intro eq;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have a:=copy_executes 69 (slot i) 70 71 different62 different63 (by decide)
    (file input output saved) (by simpa [file] using scratch)
  rw [file_slot] at a
  have t:(file input output saved) 70=[] := by simpa [file] using temporary
  rw [t,List.append_nil] at a
  let copied:=Function.update (file input output saved) 70 (saved i)
  have b:=frame_executes_updates 69 (70:Fin 72) 0 71 (by decide) (by decide) (by decide)
    copied (by simp [copied,file,scratch])
  have target : Function.update (Function.update copied 70 []) 0
      (Encoding.frame (copied 70)++copied 0)=file (Encoding.frame (saved i)++input) output saved := by
    funext r
    by_cases zero:r=0 <;> by_cases temp:r=70 <;> simp [copied,file,zero,temp,temporary]
  rw [target] at b
  change Executes _ copied (5*(saved i).length+4) _ at b
  have combined:=a.sequence b
  convert combined using 1 <;> first | rfl | omega
abbrev copySaved (i : Fin 8) : Routine 70 := ofProgram (ListPrograms.copyProgram 69 (slot i) 0 71)
theorem copySaved_executes (i : Fin 8) (notScratch:i≠7) (input output : List Bool)
    (saved : Fin 8 → List Bool) (scratch:saved 7=[]) :
    Executes (copySaved i) (file input output saved) (5*(saved i).length+2)
      (file (saved i++input) output saved) := by
  have different0:slot i≠0 := by intro eq;have h:=congrArg Fin.val eq;change 64+i.val=0 at h;omega
  have different63:slot i≠71 := by
    intro eq;apply notScratch;apply Fin.ext;have:=congrArg Fin.val eq;dsimp [slot] at this;omega
  have run:=copy_executes 69 (slot i) 0 71 different0 different63 (by decide)
    (file input output saved) (by simpa [file] using scratch)
  rw [file_slot] at run
  have inputAt:file input output saved 0=input := by simp [file]
  rw [inputAt] at run
  have target : Function.update (file input output saved) 0 (saved i++input)=
      file (saved i++input) output saved := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rwa [target] at run
abbrev moveOutput : Routine 70 := move 69 1 0 71
theorem moveOutput_executes (word : List Bool) (saved : Fin 8 → List Bool) (scratch:saved 7=[]) :
    Executes moveOutput (file [] word saved) (6*word.length+4) (file word [] saved) := by
  have run:=move_executes 69 (1:Fin 72) 0 71 (by decide) (by decide) (by decide)
    (file [] word saved) (by simpa [file] using scratch)
  have source:file [] word saved 1=word := by simp [file]
  have target:file [] word saved 0=[] := by simp [file]
  rw [source,target,List.append_nil] at run
  have final : Function.update (Function.update (file [] word saved) 0 word) 1 []=file word [] saved := by
    funext r;by_cases zero:r=0 <;> by_cases one:r=1 <;> simp [file,zero,one]
  rwa [final] at run
abbrev moveInputSaved (i : Fin 8) : Routine 70 := move 69 0 (slot i) 71
theorem moveInputSaved_executes (i : Fin 8) (notScratch:i≠7) (word output : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (moveInputSaved i) (file word output saved) (6*word.length+4)
      (file [] output (Function.update saved i word)) := by
  have different0:(0:Fin 72)≠slot i := by
    intro eq;have h:=congrArg Fin.val eq;change 0=64+i.val at h;omega
  have different63:slot i≠71 := by
    intro eq;apply notScratch;apply Fin.ext;have h:=congrArg Fin.val eq;change 64+i.val=71 at h;omega
  have run:=move_executes 69 (0:Fin 72) (slot i) 71 different0 (by decide) different63
    (file word output saved) (by simpa [file] using scratch)
  have source:file word output saved 0=word := by simp [file]
  rw [source,file_slot,vacant,List.append_nil,file_update_slot] at run
  have target : Function.update (file word output (Function.update saved i word)) 0 []=
      file [] output (Function.update saved i word) := by
    funext r;by_cases zero:r=0 <;> simp [file,zero]
  rwa [target] at run
abbrev saveOutput (i : Fin 8) : Routine 70 := ofProgram (ListPrograms.copyProgram 69 1 (slot i) 71)
theorem saveOutput_executes (i : Fin 8) (notScratch:i≠7) (word input : List Bool)
    (saved : Fin 8 → List Bool) (vacant:saved i=[]) (scratch:saved 7=[]) :
    Executes (saveOutput i) (file input word saved) (5*word.length+2)
      (file input word (Function.update saved i word)) := by
  have different1:(1:Fin 72)≠slot i := by
    intro eq;have h:=congrArg Fin.val eq;change 1=64+i.val at h;omega
  have different63:slot i≠71 := by
    intro eq;apply notScratch;apply Fin.ext;have h:=congrArg Fin.val eq;change 64+i.val=71 at h;omega
  have run:=copy_executes 69 (1:Fin 72) (slot i) 71 different1 (by decide) different63
    (file input word saved) (by simpa [file] using scratch)
  have source:file input word saved 1=word := by simp [file]
  rwa [source,file_slot,vacant,List.append_nil,file_update_slot] at run
end Counting.StackMachine.ProtocolAudit
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.ProtocolAudit
def answer (vista : Executable.Vista) (leaders round : Nat) : Option Nat :=
  (Executable.candidateAt leaders round).bind fun selected=>
    if (Executable.audit? vista leaders selected.1 selected.2).isSome then some selected.1 else none
def inputWord (vista : Executable.Vista) (leaders round : Nat) : List Bool :=
  Encoding.natural.encode leaders++Encoding.natural.encode round++Encoding.vista.encode vista
def outputWord (value : Option Nat) : List Bool := (Encoding.optional Encoding.natural).encode value
def selectedWord (candidate last : Nat) : List Bool :=
  Encoding.natural.encode candidate++Encoding.natural.encode last
def metadata (vista : Executable.Vista) (leaders round candidate last : Nat) : Fin 8 → List Bool :=
  ![leaders.bits,round.bits,Encoding.vista.encode vista,candidate.bits,last.bits,[],[],[]]
theorem inputWord_length (vista : Executable.Vista) (leaders round : Nat) :
    (inputWord vista leaders round).length=
      2*leaders.size+2*round.size+(Encoding.vista.encode vista).length+2 := by
  simp [inputWord,Encoding.natural_length];omega
theorem selectedWord_length (candidate last : Nat) :
    (selectedWord candidate last).length=2*candidate.size+2*last.size+2 := by
  simp [selectedWord,Encoding.natural_length];omega
end Counting.StackMachine.ProtocolAudit
end
section
namespace Counting.StackMachine.ProtocolAudit
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
abbrev parseInput : Routine 70 := sequence (readField 0)
  (sequence (readField 1) (moveInputSaved 2))
theorem parseInput_executes (vista : Executable.Vista) (leaders round : Nat) :
    ∃ time≤ 20*((inputWord vista leaders round).length+1),
      Executes parseInput (inputStore 70 (inputWord vista leaders round)) time
        (file [] [] (metadata vista leaders round 0 0)) := by
  let code:=Encoding.vista.encode vista
  let zero : Fin 8 → List Bool:=fun _=>[]
  let one:=Function.update zero 0 leaders.bits
  let two:=Function.update one 1 round.bits
  have a:=readField_executes 0 (by decide) leaders.bits
    (Encoding.natural.encode round++code) [] zero rfl rfl
  have b:=readField_executes 1 (by decide) round.bits code [] one
    (by simp [one,zero]) (by simp [one,zero])
  have c:=moveInputSaved_executes 2 (by decide) code [] two
    (by simp [two,one,zero]) (by simp [two,one,zero])
  have begin : file (Encoding.frame leaders.bits++(Encoding.natural.encode round++code)) [] zero=
      inputStore 70 (inputWord vista leaders round) := by
    funext r
    simp [file,inputStore,zero,inputWord,Encoding.natural,code,List.append_assoc]
  rw [begin] at a
  have middle : Encoding.natural.encode round++code=Encoding.frame round.bits++code := rfl
  rw [middle] at a
  have final : Function.update two 2 code=metadata vista leaders round 0 0 := by
    funext r;fin_cases r <;> simp [two,one,zero,metadata,code]
  rw [final] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  simp only [Encoding.bits_length]
  have size:=inputWord_length vista leaders round
  dsimp only [code]
  omega
abbrev schedulerInput : Routine 70 := sequence (prependSaved 1) (prependSaved 0)
theorem schedulerInput_executes (vista : Executable.Vista) (leaders round : Nat) :
    Executes schedulerInput (file [] [] (metadata vista leaders round 0 0))
      (10*round.size+10*leaders.size+15)
      (file (ProtocolSchedule.inputWord leaders round) [] (metadata vista leaders round 0 0)) := by
  let saved:=metadata vista leaders round 0 0
  have a:=prependSaved_executes 1 (by decide) [] [] saved rfl rfl
  have b:=prependSaved_executes 0 (by decide) (Encoding.frame (saved 1)) [] saved rfl rfl
  simp only [List.append_nil] at a
  have run:=a.sequence b
  have word : Encoding.frame (saved 0)++Encoding.frame (saved 1)=ProtocolSchedule.inputWord leaders round := rfl
  rw [word] at run
  convert run using 1
  simp [saved,metadata,Encoding.bits_length]
  omega
abbrev prepareInput : Routine 70 := sequence parseInput schedulerInput
theorem prepareInput_executes (vista : Executable.Vista) (leaders round : Nat) :
    ∃ time≤ 40*((inputWord vista leaders round).length+1),
      Executes prepareInput (inputStore 70 (inputWord vista leaders round)) time
        (file (ProtocolSchedule.inputWord leaders round) [] (metadata vista leaders round 0 0)) := by
  obtain ⟨a,abound,arun⟩:=parseInput_executes vista leaders round
  have brun:=schedulerInput_executes vista leaders round
  have size:=inputWord_length vista leaders round
  exact ⟨_,by omega,arun.sequence brun⟩
end Counting.StackMachine.ProtocolAudit
end
section
namespace Counting.StackMachine.ProtocolAudit
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
abbrev parseSelected : Routine 70 := sequence moveOutput (sequence (readField 3) (readField 4))
theorem parseSelected_executes (vista : Executable.Vista) (leaders round candidate last : Nat) :
    ∃ time≤ 20*((selectedWord candidate last).length+1),
      Executes parseSelected
        (file [] (selectedWord candidate last) (metadata vista leaders round 0 0)) time
        (file [] [] (metadata vista leaders round candidate last)) := by
  let zero:=metadata vista leaders round 0 0
  let one:=Function.update zero 3 candidate.bits
  have a:=moveOutput_executes (selectedWord candidate last) zero rfl
  have b:=readField_executes 3 (by decide) candidate.bits (Encoding.natural.encode last) [] zero rfl rfl
  have c:=readField_executes 4 (by decide) last.bits [] [] one
    (by simp [one,zero,metadata]) (by simp [one,zero,metadata])
  have input : selectedWord candidate last=Encoding.frame candidate.bits++Encoding.natural.encode last := rfl
  rw [input] at a
  simp only [List.append_nil] at c
  have final : Function.update one 4 last.bits=metadata vista leaders round candidate last := by
    funext r;fin_cases r <;> simp [one,zero,metadata]
  rw [final] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  rw [←input]
  simp only [Encoding.bits_length]
  have size:=selectedWord_length candidate last
  omega
abbrev auditInput : Routine 70 := sequence (copySaved 2)
  (sequence (prependSaved 4) (sequence (prependSaved 3) (prependSaved 0)))
theorem auditInput_executes (vista : Executable.Vista) (leaders round candidate last : Nat) :
    ∃ time≤ 30*((AuditPrefix.inputWord vista leaders candidate last).length+1),
      Executes auditInput (file [] [] (metadata vista leaders round candidate last)) time
        (file (AuditPrefix.inputWord vista leaders candidate last) [] (metadata vista leaders round candidate last)) := by
  let saved:=metadata vista leaders round candidate last
  have a:=copySaved_executes 2 (by decide) [] [] saved rfl
  have b:=prependSaved_executes 4 (by decide) (saved 2) [] saved rfl rfl
  have c:=prependSaved_executes 3 (by decide) (Encoding.frame (saved 4)++saved 2) [] saved rfl rfl
  have d:=prependSaved_executes 0 (by decide)
    (Encoding.frame (saved 3)++(Encoding.frame (saved 4)++saved 2)) [] saved rfl rfl
  simp only [List.append_nil] at a
  have run:=a.sequence (b.sequence (c.sequence d))
  have word : Encoding.frame (saved 0)++(Encoding.frame (saved 3)++(Encoding.frame (saved 4)++saved 2))=
      AuditPrefix.inputWord vista leaders candidate last := by
    simp [saved,metadata,AuditPrefix.inputWord,Encoding.natural,List.append_assoc]
  rw [word] at run
  refine ⟨_,?_,run⟩
  change 5*(Encoding.vista.encode vista).length+2+1+
    (10*last.bits.length+7+1+(10*candidate.bits.length+7+1+(10*leaders.bits.length+7)))≤ _
  simp only [Encoding.bits_length]
  have size:=AuditPrefix.inputWord_length vista leaders candidate last
  omega
abbrev prepareSelected : Routine 70 := sequence parseSelected auditInput
theorem prepareSelected_executes (vista : Executable.Vista) (leaders round candidate last : Nat) :
    ∃ time≤ 51*((AuditPrefix.inputWord vista leaders candidate last).length+1),
      Executes prepareSelected
        (file [] (selectedWord candidate last) (metadata vista leaders round 0 0)) time
        (file (AuditPrefix.inputWord vista leaders candidate last) [] (metadata vista leaders round candidate last)) := by
  obtain ⟨a,abound,arun⟩:=parseSelected_executes vista leaders round candidate last
  obtain ⟨b,bbound,brun⟩:=auditInput_executes vista leaders round candidate last
  have selected: (selectedWord candidate last).length≤ (AuditPrefix.inputWord vista leaders candidate last).length := by
    rw [selectedWord_length,AuditPrefix.inputWord_length]
    omega
  exact ⟨_,by omega,arun.sequence brun⟩
end Counting.StackMachine.ProtocolAudit
end


