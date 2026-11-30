-- Prove2me | Definitions.hex_59.hex_9e.Def_ADDN_A07_025
-- name    : ADDN_A07_025
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:49:57.345187+00:00
-- url     : https://prove2.me/theorems/599e49f0-9566-5a82-b248-80b1d296446b
-- title:
--   ADDN library part A07_025
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackAuditPostSolverInput`, `Counting.StackAuditPostSolverBranch`, `Counting.StackAuditPostSolverHistoryInput`, `Counting.StackAuditPostSolverSuccess`, `Counting.StackAuditPostSolverComplete`, `Counting.StackAuditPostSolverSizes`, `Counting.StackAuditPostSolverPolynomial`, `Counting.StackDagMapInternBank`, `Counting.StackDagImportRead`, `Counting.StackDagImportCommit`, `Counting.StackDagImportHeader`, `Counting.StackVistaRawAssemble`, `Counting.StackDagCanonicalCollectLevel` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A06_014`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_7b.hex_b2.Def_ADDN_A06_014

section
namespace Counting.StackMachine.AuditPostSolver
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def metadata (anchor : Nat) (vista : Executable.Vista) : Fin 6 → List Bool :=
  ![[],anchor.bits,Encoding.vista.encode vista,[],[],[]]
def inputWord (vista : Executable.Vista) (candidate anchor : Nat) (values : Option (Array Rat)) : List Bool :=
  Encoding.natural.encode candidate++Encoding.natural.encode anchor++
    Encoding.frame (Encoding.vista.encode vista)++AuditPositive.inputWord values
abbrev prepareInput : Routine 54 := sequence (ofProgram (unframeProgram 53 0 50 55))
  (sequence (ofProgram (unframeProgram 53 0 51 55))
    (sequence (ofProgram (unframeProgram 53 0 52 55)) (frameRoutine 53 50 0 55)))
theorem prepareInput_executes (vista : Executable.Vista) (candidate anchor : Nat) (values : Option (Array Rat)) :
    ∃ time ≤ 100*((inputWord vista candidate anchor values).length+1)^2,
      Executes prepareInput (inputStore 54 (inputWord vista candidate anchor values)) time
        (file (AuditCandidate.inputWord values candidate) [] (metadata anchor vista)) := by
  let raw:=AuditPositive.inputWord values
  let code:=Encoding.vista.encode vista
  let initial:=file (inputWord vista candidate anchor values) [] ![[],[],[],[],[],[]]
  let first:=file (Encoding.natural.encode anchor++Encoding.frame code++raw) []
    ![candidate.bits,[],[],[],[],[]]
  have a:=unframe_canonical_executes 53 (0:Fin 56) 50 55 (by decide) (by decide) (by decide)
    initial candidate.bits (Encoding.natural.encode anchor++Encoding.frame code++raw)
    (by simp [initial,file,inputWord,Encoding.natural,List.append_assoc,raw,code]) rfl
  have aResult : Function.update (Function.update initial 0 (Encoding.natural.encode anchor++Encoding.frame code++raw)) 50
      (candidate.bits++initial 50)=first := by
    funext r;fin_cases r <;> simp [initial,first,file]
  rw [aResult] at a
  let second:=file (Encoding.frame code++raw) [] ![candidate.bits,anchor.bits,[],[],[],[]]
  have b:=unframe_canonical_executes 53 (0:Fin 56) 51 55 (by decide) (by decide) (by decide)
    first anchor.bits (Encoding.frame code++raw) (by simp [first,file,Encoding.natural,List.append_assoc]) rfl
  have bResult : Function.update (Function.update first 0 (Encoding.frame code++raw)) 51 (anchor.bits++first 51)=second := by
    funext r;fin_cases r <;> simp [first,second,file]
  rw [bResult] at b
  let third:=file raw [] ![candidate.bits,anchor.bits,code,[],[],[]]
  have c:=unframe_canonical_executes 53 (0:Fin 56) 52 55 (by decide) (by decide) (by decide)
    second code raw rfl rfl
  have cResult : Function.update (Function.update second 0 raw) 52 (code++second 52)=third := by
    funext r;fin_cases r <;> simp [second,third,file]
  rw [cResult] at c
  have d:=frame_executes_updates 53 (50:Fin 56) 0 55 (by decide) (by decide) (by decide) third rfl
  have dResult : Function.update (Function.update third 50 []) 0 (Encoding.frame (third 50)++third 0)=
      file (AuditCandidate.inputWord values candidate) [] (metadata anchor vista) := by
    funext r;fin_cases r <;> simp [third,file,metadata,AuditCandidate.inputWord,Encoding.natural,raw,code]
  rw [dResult] at d
  change Executes _ third (5*candidate.bits.length+4) _ at d
  have start : initial=inputStore 54 (inputWord vista candidate anchor values) := by
    funext r;fin_cases r <;> simp [initial,file,inputStore]
  rw [start] at a
  have inputSize : (inputWord vista candidate anchor values).length=
      2*candidate.size+1+(2*anchor.size+1)+(2*code.length+1)+raw.length := by
    simp only [inputWord,List.length_append,Encoding.natural_length,Encoding.frame_length,code,raw]
  have linear : (inputWord vista candidate anchor values).length+1 ≤
      ((inputWord vista candidate anchor values).length+1)^2 := Nat.le_self_pow (by decide) _
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  simp only [Encoding.bits_length]
  omega
end Counting.StackMachine.AuditPostSolver
end
section
namespace Counting.StackMachine.AuditPostSolver
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev saveWeights : Routine 54 := ofProgram (ListPrograms.copyProgram 53 1 53 55)
theorem saveWeights_executes (anchor : Nat) (vista : Executable.Vista) (word : List Bool) :
    Executes saveWeights (file [] word (metadata anchor vista)) (5*word.length+2)
      (file [] word (Function.update (metadata anchor vista) 3 word)) := by
  have run:=copy_executes 53 (1:Fin 56) 53 55 (by decide) (by decide) (by decide)
    (file [] word (metadata anchor vista)) (by simp [file,metadata])
  have source : file [] word (metadata anchor vista) 1=word := by simp [file]
  have target : file [] word (metadata anchor vista) 53=[] := by simp [file,metadata]
  rw [source,target,List.append_nil] at run
  have result : Function.update (file [] word (metadata anchor vista)) 53 word=
      file [] word (Function.update (metadata anchor vista) 3 word) := by
    funext r;fin_cases r <;> simp [file,metadata]
  rw [result] at run
  exact run
abbrev keepWeights : Routine 54 := sequence (move 53 53 1 55) (pushBit 1 true)
abbrev rejectWeights : Routine 54 := sequence (clear 53) (pushBit 1 false)
abbrev chooseBalance : Routine 54 := branchRoutine 1 keepWeights rejectWeights
theorem chooseBalance_executes (anchor : Nat) (vista : Executable.Vista) (weights : Array Nat) (accepted : Bool) :
    ∃ time ≤ 10*(((Encoding.array Encoding.natural).encode weights).length+1),
      Executes chooseBalance
        (file [] [accepted] (Function.update (metadata anchor vista) 3 ((Encoding.array Encoding.natural).encode weights))) time
        (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode (if accepted then some weights else none))
          (metadata anchor vista)) := by
  let word:=(Encoding.array Encoding.natural).encode weights
  let saved:=Function.update (metadata anchor vista) 3 word
  let popped:=file [] [] saved
  have cleared (bit : Bool) : Function.update (file [] [bit] saved) 1 []=popped := by
    funext r
    by_cases one:r=1 <;> simp [popped,file,one]
  cases accepted with
  | true=>
    have a:=move_executes 53 (53:Fin 56) 1 55 (by decide) (by decide) (by decide) popped
      (by simp [popped,file,saved,metadata])
    have source : popped 53=word := by simp [popped,file,saved]
    have target : popped 1=[] := by simp [popped,file]
    rw [source,target,List.append_nil] at a
    let moved:=file [] word (metadata anchor vista)
    have result : Function.update (Function.update popped 1 word) 53 []=moved := by
      funext r;fin_cases r <;> simp [popped,moved,file,saved,metadata]
    rw [result] at a
    have b:=pushBit_executes (1:Fin 56) true moved
    have final : Function.update moved 1 (true::moved 1)=file [] (true::word) (metadata anchor vista) := by
      funext r
      by_cases one:r=1 <;> simp [moved,file,one]
    rw [final] at b
    have branch:=branch_executes_true (1:Fin 56) keepWeights rejectWeights
      (file [] [true] saved) _ [] _ (by simp [file]) (by rw [cleared];exact a.sequence b)
    exact ⟨_,by dsimp only [word];omega,branch⟩
  | false=>
    have a:=clear_executes (53:Fin 56) popped
    have source : popped 53=word := by simp [popped,file,saved]
    rw [source] at a
    let erased:=file [] [] (metadata anchor vista)
    have result : Function.update popped 53 []=erased := by
      funext r;fin_cases r <;> simp [popped,erased,file,saved,metadata]
    rw [result] at a
    have b:=pushBit_executes (1:Fin 56) false erased
    have final : Function.update erased 1 (false::erased 1)=file [] [false] (metadata anchor vista) := by
      funext r
      by_cases one:r=1 <;> simp [erased,file,one]
    rw [final] at b
    have branch:=branch_executes_false (1:Fin 56) keepWeights rejectWeights
      (file [] [false] saved) _ [] _ (by simp [file]) (by rw [cleared];exact a.sequence b)
    exact ⟨_,by dsimp only [word];omega,branch⟩
end Counting.StackMachine.AuditPostSolver
end
section
namespace Counting.StackMachine.AuditPostSolver
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
abbrev historyInput : Routine 54 := sequence (move 53 1 0 55)
  (sequence (ofProgram (ListPrograms.copyProgram 53 52 54 55))
    (sequence (frameRoutine 53 54 0 55)
      (sequence (ofProgram (ListPrograms.copyProgram 53 51 54 55)) (frameRoutine 53 54 0 55))))
theorem historyInput_executes (anchor : Nat) (vista : Executable.Vista) (word : List Bool)
    (saved : Fin 6 → List Bool) (anchorAt : saved 1=anchor.bits)
    (vistaAt : saved 2=Encoding.vista.encode vista) (scratch4 : saved 4=[]) (scratch5 : saved 5=[]) :
    ∃ time ≤ 20*(word.length+(Encoding.vista.encode vista).length+anchor.size+2),
      Executes historyInput (file [] word saved) time
        (file (Encoding.natural.encode anchor++Encoding.frame (Encoding.vista.encode vista)++word) [] saved) := by
  let code:=Encoding.vista.encode vista
  let start:=file [] word saved
  have a:=move_executes 53 (1:Fin 56) 0 55 (by decide) (by decide) (by decide) start
    (by simp [start,file,scratch5])
  have source : start 1=word := by simp [start,file]
  have target : start 0=[] := by simp [start,file]
  rw [source,target,List.append_nil] at a
  let moved:=file word [] saved
  have aResult : Function.update (Function.update start 0 word) 1 []=moved := by
    funext r
    by_cases r0:r=0 <;> by_cases r1:r=1 <;> simp [start,moved,file,r0,r1]
  rw [aResult] at a
  have b:=copy_executes 53 (52:Fin 56) 54 55 (by decide) (by decide) (by decide) moved
    (by simp [moved,file,scratch5])
  have codeSource : moved 52=code := by simp [moved,file,vistaAt,code]
  have copyEmpty : moved 54=[] := by simp [moved,file,scratch4]
  rw [codeSource,copyEmpty,List.append_nil] at b
  let copied:=Function.update moved 54 code
  have c:=frame_executes_updates 53 (54:Fin 56) 0 55 (by decide) (by decide) (by decide) copied
    (by simp [copied,moved,file,scratch5])
  let framed:=file (Encoding.frame code++word) [] saved
  have cResult : Function.update (Function.update copied 54 []) 0 (Encoding.frame (copied 54)++copied 0)=framed := by
    funext r
    by_cases r0:r=0 <;> by_cases r1:r=1 <;> by_cases r54:r=54 <;>
      simp [copied,moved,framed,file,r0,r1,r54,scratch4]
  rw [cResult] at c
  change Executes _ copied (5*code.length+4) framed at c
  have d:=copy_executes 53 (51:Fin 56) 54 55 (by decide) (by decide) (by decide) framed
    (by simp [framed,file,scratch5])
  have anchorSource : framed 51=anchor.bits := by simp [framed,file,anchorAt]
  have anchorEmpty : framed 54=[] := by simp [framed,file,scratch4]
  rw [anchorSource,anchorEmpty,List.append_nil] at d
  let anchorCopied:=Function.update framed 54 anchor.bits
  have e:=frame_executes_updates 53 (54:Fin 56) 0 55 (by decide) (by decide) (by decide) anchorCopied
    (by simp [anchorCopied,framed,file,scratch5])
  have eResult : Function.update (Function.update anchorCopied 54 []) 0
      (Encoding.frame (anchorCopied 54)++anchorCopied 0)=
      file (Encoding.natural.encode anchor++Encoding.frame code++word) [] saved := by
    funext r
    by_cases r0:r=0 <;> by_cases r1:r=1 <;> by_cases r54:r=54 <;>
      simp [anchorCopied,framed,file,r0,r1,r54,scratch4,Encoding.natural,List.append_assoc]
  rw [eResult] at e
  change Executes _ anchorCopied (5*anchor.bits.length+4) _ at e
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  simp only [Encoding.bits_length]
  dsimp only [code]
  omega
end Counting.StackMachine.AuditPostSolver
end
section
namespace Counting.StackMachine.AuditPostSolver
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def propagatedResult (anchor : Nat) (vista : Executable.Vista) (natural : Array Nat) : Option (Array Nat) :=
  let weights:=Executable.propagateWeights vista anchor natural
  if Executable.auditBalance vista weights anchor then some weights else none
def successBudget (anchor : Nat) (vista : Executable.Vista) (natural : Array Nat) : Nat :=
  let weights:=Executable.propagateWeights vista anchor natural
  let oldWord:=(Encoding.array Encoding.natural).encode natural
  let newWord:=(Encoding.array Encoding.natural).encode weights
  20*(oldWord.length+(Encoding.vista.encode vista).length+anchor.size+2)+
    AuditPropagation.propagationCoefficient*((AuditPropagation.propagationInputWord anchor vista natural).length+1)^32+
    (5*newWord.length+2)+20*(newWord.length+(Encoding.vista.encode vista).length+anchor.size+2)+
    AuditBalance.balanceCoefficient*((AuditBalance.balanceInputWord anchor vista weights).length+1)^17+
    10*(newWord.length+1)+5
abbrev success : Routine 54 := sequence historyInput
  (sequence propagationCall (sequence saveWeights
    (sequence historyInput (sequence balanceCall chooseBalance))))
theorem success_executes (anchor : Nat) (vista : Executable.Vista) (natural : Array Nat)
    (fits : anchor≤ vista.nodes.size) (valid : vista.valid=true) :
    ∃ time ≤ successBudget anchor vista natural,
      Executes success (file [] ((Encoding.array Encoding.natural).encode natural) (metadata anchor vista)) time
        (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode (propagatedResult anchor vista natural))
          (metadata anchor vista)) := by
  let weights:=Executable.propagateWeights vista anchor natural
  let oldWord:=(Encoding.array Encoding.natural).encode natural
  let newWord:=(Encoding.array Encoding.natural).encode weights
  have input (values : Array Nat) :
      Encoding.natural.encode anchor++Encoding.frame (Encoding.vista.encode vista)++
        (Encoding.array Encoding.natural).encode values=AuditPropagation.propagationInputWord anchor vista values := by
    simp only [AuditPropagation.propagationInputWord,AuditPropagation.propagationInputCodec,
      Encoding.product,Encoding.framed,List.append_assoc]
  obtain ⟨firstTime,firstBound,a⟩:=historyInput_executes anchor vista oldWord (metadata anchor vista) rfl rfl rfl rfl
  change Executes _ _ firstTime
    (file (Encoding.natural.encode anchor++Encoding.frame (Encoding.vista.encode vista)++
      (Encoding.array Encoding.natural).encode natural) [] _) at a
  rw [input natural] at a
  obtain ⟨propTime,propBound,b⟩:=propagationCall_executes anchor vista natural fits (metadata anchor vista)
  change Executes _ _ propTime (file [] newWord (metadata anchor vista)) at b
  have c:=saveWeights_executes anchor vista newWord
  let saved:=Function.update (metadata anchor vista) 3 newWord
  obtain ⟨secondTime,secondBound,d⟩:=historyInput_executes anchor vista newWord saved
    (by simp [saved,metadata]) (by simp [saved,metadata]) (by simp [saved,metadata]) (by simp [saved,metadata])
  change Executes _ _ secondTime
    (file (Encoding.natural.encode anchor++Encoding.frame (Encoding.vista.encode vista)++
      (Encoding.array Encoding.natural).encode weights) [] _) at d
  rw [input weights] at d
  obtain ⟨balanceTime,balanceBound,e⟩:=balanceCall_executes anchor vista weights fits valid
    (Executable.propagateWeights_size vista anchor natural) saved
  obtain ⟨chooseTime,chooseBound,f⟩:=chooseBalance_executes anchor vista weights
    (Executable.auditBalance vista weights anchor)
  change chooseTime ≤ 10*(newWord.length+1) at chooseBound
  change Executes _ _ chooseTime
    (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode (propagatedResult anchor vista natural)) _) at f
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence (e.sequence f))))⟩
  dsimp only [successBudget]
  change _ ≤ 20*(oldWord.length+(Encoding.vista.encode vista).length+anchor.size+2)+
    AuditPropagation.propagationCoefficient*((AuditPropagation.propagationInputWord anchor vista natural).length+1)^32+
    (5*newWord.length+2)+20*(newWord.length+(Encoding.vista.encode vista).length+anchor.size+2)+
    AuditBalance.balanceCoefficient*((AuditBalance.balanceInputWord anchor vista weights).length+1)^17+
    10*(newWord.length+1)+5
  omega
end Counting.StackMachine.AuditPostSolver
end
section
namespace Counting.StackMachine.AuditPostSolver
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def handleBudget (anchor : Nat) (vista : Executable.Vista) : Option (Array Nat) → Nat
  | none=>2
  | some natural=>successBudget anchor vista natural+1
abbrev handleCandidate : Routine 54 := branchRoutine 1 success (pushBit 1 false)
theorem handleCandidate_executes (anchor : Nat) (vista : Executable.Vista) (natural : Option (Array Nat))
    (fits : anchor≤ vista.nodes.size) (valid : vista.valid=true) :
    ∃ time ≤ handleBudget anchor vista natural,
      Executes handleCandidate
        (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode natural) (metadata anchor vista)) time
        (file [] ((Encoding.optional (Encoding.array Encoding.natural)).encode
          (natural.bind (propagatedResult anchor vista))) (metadata anchor vista)) := by
  cases natural with
  | none=>
    let empty:=file [] [] (metadata anchor vista)
    have a:=pushBit_executes (1:Fin 56) false empty
    have final : Function.update empty 1 (false::empty 1)=file [] [false] (metadata anchor vista) := by
      funext r
      by_cases one:r=1 <;> simp [empty,file,one]
    rw [final] at a
    have popped : Function.update (file [] [false] (metadata anchor vista)) 1 []=empty := by
      funext r
      by_cases one:r=1 <;> simp [empty,file,one]
    have branch:=branch_executes_false (1:Fin 56) success (pushBit 1 false)
      (file [] [false] (metadata anchor vista)) _ [] 1 (by simp [file]) (by rw [popped];exact a)
    exact ⟨2,by simp [handleBudget],branch⟩
  | some natural=>
    let word:=(Encoding.array Encoding.natural).encode natural
    obtain ⟨time,bounded,run⟩:=success_executes anchor vista natural fits valid
    have popped : Function.update (file [] (true::word) (metadata anchor vista)) 1 word=
        file [] word (metadata anchor vista) := by
      funext r
      by_cases one:r=1 <;> simp [file,one]
    have branch:=branch_executes_true (1:Fin 56) success (pushBit 1 false)
      (file [] (true::word) (metadata anchor vista)) _ word time (by simp [file]) (by rw [popped];exact run)
    exact ⟨1+time,by dsimp only [handleBudget];omega,branch⟩
abbrev finish : Routine 54 := clearRegisters [51,52]
theorem finish_executes (anchor : Nat) (vista : Executable.Vista) (word : List Bool) :
    ∃ time ≤ 2*(anchor.size+(Encoding.vista.encode vista).length+2),
      Executes finish (file [] word (metadata anchor vista)) time (outputStore 54 word) := by
  let store:=file [] word (metadata anchor vista)
  let limit:=anchor.size+(Encoding.vista.encode vista).length
  have bounded (i : Fin 56) (member : i∈([51,52] : List (Fin 56))) : (store i).length ≤ limit := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl <;> simp [store,file,metadata,limit,Encoding.bits_length]
  obtain ⟨time,bounded,run⟩:=DagValidation.clear_selected_executes [51,52] store limit bounded
  have cleared : clearedStore [51,52] store=outputStore 54 word := by
    funext r;fin_cases r <;> simp [clearedStore,store,file,metadata,outputStore]
  rw [cleared] at run
  exact ⟨time,bounded,run⟩
abbrev complete : Routine 54 := sequence prepareInput (sequence candidateCall (sequence handleCandidate finish))
def outputWord (vista : Executable.Vista) (candidate anchor : Nat) (values : Option (Array Rat)) : List Bool :=
  (Encoding.optional (Encoding.array Encoding.natural)).encode (result vista candidate anchor values)
def completeBudget (vista : Executable.Vista) (candidate anchor : Nat) (values : Option (Array Rat)) : Nat :=
  100*((inputWord vista candidate anchor values).length+1)^2+
    500000*((AuditCandidate.inputWord values candidate).length+1)^3+
    handleBudget anchor vista (AuditCandidate.result values candidate)+
    2*(anchor.size+(Encoding.vista.encode vista).length+2)+3
theorem complete_executes (vista : Executable.Vista) (candidate anchor : Nat) (values : Option (Array Rat))
    (fits : anchor≤ vista.nodes.size) (valid : vista.valid=true) :
    ∃ time ≤ completeBudget vista candidate anchor values,
      Executes complete (inputStore 54 (inputWord vista candidate anchor values)) time
        (outputStore 54 (outputWord vista candidate anchor values)) := by
  obtain ⟨inputTime,inputBound,a⟩:=prepareInput_executes vista candidate anchor values
  obtain ⟨candidateTime,candidateBound,b⟩:=candidateCall_executes values candidate (metadata anchor vista)
  obtain ⟨bodyTime,bodyBound,c⟩:=handleCandidate_executes anchor vista (AuditCandidate.result values candidate) fits valid
  have same : (AuditCandidate.result values candidate).bind (propagatedResult anchor vista)=
      result vista candidate anchor values := rfl
  rw [same] at c
  obtain ⟨finishTime,finishBound,d⟩:=finish_executes anchor vista (outputWord vista candidate anchor values)
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence d))⟩
  dsimp only [completeBudget]
  omega
end Counting.StackMachine.AuditPostSolver
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPostSolver
set_option maxHeartbeats 1600000
theorem candidate_some_length (values : Option (Array Rat)) (candidate : Nat) (natural : Array Nat)
    (success : AuditCandidate.result values candidate=some natural) :
    ((Encoding.array Encoding.natural).encode natural).length ≤ (AuditPositive.inputWord values).length := by
  have bounded:=AuditPositive.output_length values
  cases converted : AuditPositive.result values with
  | none=>simp [AuditCandidate.result,converted] at success
  | some found=>
    have same : found=natural := by
      simp only [AuditCandidate.result,converted,bind,Option.bind_some] at success
      split at success
      · exact Option.some.inj success
      · contradiction
    rw [←same]
    change ((Encoding.optional (Encoding.array Encoding.natural)).encode (AuditPositive.result values)).length ≤ _ at bounded
    rw [converted] at bounded
    simp only [Encoding.optional,List.length_cons] at bounded
    omega
def successCoefficient : Nat := AuditPropagation.propagationCoefficient+
  AuditBalance.balanceCoefficient*1100^17+1000000
theorem successBudget_polynomial (anchor : Nat) (vista : Executable.Vista) (natural : Array Nat)
    (fits : anchor≤ vista.nodes.size) :
    successBudget anchor vista natural ≤
      successCoefficient*((AuditPropagation.propagationInputWord anchor vista natural).length+1)^51 := by
  let S:=(AuditPropagation.propagationInputWord anchor vista natural).length+1
  let weights:=Executable.propagateWeights vista anchor natural
  let oldWord:=(Encoding.array Encoding.natural).encode natural
  let newWord:=(Encoding.array Encoding.natural).encode weights
  have positive : 1 ≤ S := by dsimp only [S];omega
  have inputSize : (AuditPropagation.propagationInputWord anchor vista natural).length=
      2*anchor.size+1+(2*(Encoding.vista.encode vista).length+1)+oldWord.length := by
    simp only [AuditPropagation.propagationInputWord,AuditPropagation.propagationInputCodec,
      Encoding.product,Encoding.framed,List.length_append,Encoding.natural_length,Encoding.frame_length,oldWord]
    omega
  have oldBound : oldWord.length ≤ S := by dsimp only [S];omega
  have codeBound : (Encoding.vista.encode vista).length ≤ S := by dsimp only [S];omega
  have anchorBound : anchor.size ≤ S := by dsimp only [S];omega
  have outputBound:=AuditPropagation.propagateWeights_input_encoded_length anchor vista natural fits
  change newWord.length ≤ 1080*S^3 at outputBound
  have linear : S ≤ S^3 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ S^3 := Nat.one_le_pow _ _ positive
  have balanceSize : (AuditBalance.balanceInputWord anchor vista weights).length+1=
      2*anchor.size+1+(2*(Encoding.vista.encode vista).length+1)+newWord.length+1 := by
    simp only [AuditBalance.balanceInputWord,AuditPropagation.propagationInputWord,
      AuditPropagation.propagationInputCodec,Encoding.product,Encoding.framed,List.length_append,
      Encoding.natural_length,Encoding.frame_length,newWord]
    omega
  have balanceBase : (AuditBalance.balanceInputWord anchor vista weights).length+1 ≤ 1100*S^3 := by omega
  have balance : AuditBalance.balanceCoefficient*((AuditBalance.balanceInputWord anchor vista weights).length+1)^17 ≤
      (AuditBalance.balanceCoefficient*1100^17)*S^51 := by
    calc
      _ ≤ AuditBalance.balanceCoefficient*(1100*S^3)^17 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left balanceBase 17)
      _ = _ := by rw [mul_pow,←pow_mul];simp only [Nat.mul_assoc]
  have propagation := Nat.mul_le_mul_left AuditPropagation.propagationCoefficient
    (Nat.pow_le_pow_right positive (by decide : 32≤51))
  have cubic : S^3 ≤ S^51 := Nat.pow_le_pow_right positive (by decide)
  have rest : 20*(oldWord.length+(Encoding.vista.encode vista).length+anchor.size+2)+
      (5*newWord.length+2)+20*(newWord.length+(Encoding.vista.encode vista).length+anchor.size+2)+
      10*(newWord.length+1)+5 ≤ 1000000*S^51 := by omega
  change successBudget anchor vista natural ≤ successCoefficient*S^51
  dsimp only [successBudget]
  change 20*(oldWord.length+(Encoding.vista.encode vista).length+anchor.size+2)+
    AuditPropagation.propagationCoefficient*S^32+(5*newWord.length+2)+
    20*(newWord.length+(Encoding.vista.encode vista).length+anchor.size+2)+
    AuditBalance.balanceCoefficient*((AuditBalance.balanceInputWord anchor vista weights).length+1)^17+
    10*(newWord.length+1)+5 ≤ successCoefficient*S^51
  dsimp only [successCoefficient]
  simp only [Nat.add_mul]
  omega
end Counting.StackMachine.AuditPostSolver
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.StackMachine.AuditPostSolver
open Routine
set_option maxHeartbeats 1800000
def completeCoefficient : Nat := successCoefficient+1000000
theorem completeBudget_polynomial (vista : Executable.Vista) (candidate anchor : Nat) (values : Option (Array Rat))
    (fits : anchor≤ vista.nodes.size) :
    completeBudget vista candidate anchor values ≤
      completeCoefficient*((inputWord vista candidate anchor values).length+1)^51 := by
  let S:=(inputWord vista candidate anchor values).length+1
  have positive : 1 ≤ S := by dsimp only [S];omega
  have inputSize : (inputWord vista candidate anchor values).length=
      2*candidate.size+1+(2*anchor.size+1)+(2*(Encoding.vista.encode vista).length+1)+
        (AuditPositive.inputWord values).length := by
    simp only [inputWord,List.length_append,Encoding.natural_length,Encoding.frame_length]
  have anchorBound : anchor.size ≤ S := by dsimp only [S];omega
  have codeBound : (Encoding.vista.encode vista).length ≤ S := by dsimp only [S];omega
  have candidateBase : (AuditCandidate.inputWord values candidate).length+1 ≤ S := by
    simp only [AuditCandidate.inputWord,List.length_append,Encoding.natural_length]
    dsimp only [S]
    omega
  have candidateBound:=Nat.mul_le_mul_left 500000 (Nat.pow_le_pow_left candidateBase 3)
  have one : 1 ≤ S^51 := Nat.one_le_pow _ _ positive
  have handleBound : handleBudget anchor vista (AuditCandidate.result values candidate) ≤
      (successCoefficient+2)*S^51 := by
    cases found : AuditCandidate.result values candidate with
    | none=>
      dsimp only [handleBudget]
      simp only [Nat.add_mul]
      omega
    | some natural=>
      have size:=candidate_some_length values candidate natural found
      have base : (AuditPropagation.propagationInputWord anchor vista natural).length+1 ≤ S := by
        simp only [AuditPropagation.propagationInputWord,AuditPropagation.propagationInputCodec,
          Encoding.product,Encoding.framed,List.length_append,Encoding.natural_length,Encoding.frame_length]
        dsimp only [S]
        omega
      have body:=successBudget_polynomial anchor vista natural fits
      have raised:=body.trans (Nat.mul_le_mul_left successCoefficient (Nat.pow_le_pow_left base 51))
      dsimp only [handleBudget]
      simp only [Nat.add_mul]
      omega
  have square : S^2 ≤ S^51 := Nat.pow_le_pow_right positive (by decide)
  have cubic : S^3 ≤ S^51 := Nat.pow_le_pow_right positive (by decide)
  have linear : S ≤ S^51 := Nat.le_self_pow (by decide) _
  change completeBudget vista candidate anchor values ≤ completeCoefficient*S^51
  dsimp only [completeBudget]
  change 100*S^2+500000*((AuditCandidate.inputWord values candidate).length+1)^3+
    handleBudget anchor vista (AuditCandidate.result values candidate)+
    2*(anchor.size+(Encoding.vista.encode vista).length+2)+3 ≤ completeCoefficient*S^51
  dsimp only [completeCoefficient]
  simp only [Nat.add_mul] at handleBound ⊢
  omega
theorem complete_polynomial (vista : Executable.Vista) (candidate anchor : Nat) (values : Option (Array Rat))
    (fits : anchor≤ vista.nodes.size) (valid : vista.valid=true) :
    ∃ time ≤ completeCoefficient*((inputWord vista candidate anchor values).length+1)^51,
      Executes complete (inputStore 54 (inputWord vista candidate anchor values)) time
        (outputStore 54 (outputWord vista candidate anchor values)) := by
  obtain ⟨time,bounded,run⟩:=complete_executes vista candidate anchor values fits valid
  exact ⟨time,bounded.trans (completeBudget_polynomial vista candidate anchor values fits),run⟩
theorem complete_halts (vista : Executable.Vista) (candidate anchor : Nat) (values : Option (Array Rat))
    (fits : anchor≤ vista.nodes.size) (valid : vista.valid=true) :
    ∃ time last,time ≤ completeCoefficient*((inputWord vista candidate anchor values).length+1)^51 ∧
      HaltsAt complete.program (inputWord vista candidate anchor values) time last ∧
      last.store 1=outputWord vista candidate anchor values := by
  obtain ⟨time,bounded,last,ran,halted,stored⟩:=complete_polynomial vista candidate anchor values fits valid
  exact ⟨time,last,bounded,⟨ran,halted⟩,by rw [stored];rfl⟩
end Counting.StackMachine.AuditPostSolver
end
section
namespace Counting.StackMachine.DagUpdate.Import
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def lowRoles : Fin 64 ↪ Fin 96 := ⟨fun r=>⟨r.val,by have:=r.isLt;omega⟩,by
  intro a b equal
  apply Fin.ext
  exact congrArg (fun r : Fin 96=>r.val) equal⟩
def mapNode : Routine 94 := mapRegisters lowRoles NodeMap.referenceMap
def internNode : Routine 94 := mapRegisters lowRoles Intern.internNode
theorem mapNode_executes (store : Store 94) (mapping : Array Nat) (node : Executable.Node)
    (suffix : List Bool)
    (source : store 0=Encoding.node.encode node++suffix)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (empty : ∀ r : Fin 96,2 ≤ r.val → r.val ≤ 48 → store r=[]) :
    ∃ time ≤ 30000000000*((store 0).length+(store 1).length+1)^7,
      Executes mapNode store time
        (Function.update (Function.update store 0 suffix) 3
          (Encoding.node.encode (Executable.referenceMap mapping node))) := by
  let localStore : Store 62 := store ∘ lowRoles
  obtain ⟨time,bound,ran⟩ := NodeMap.referenceMap_executes_polynomial localStore mapping node suffix
    source mappingAt (fun r lower upper=>empty (lowRoles r) lower upper)
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame NodeMap.referenceMap lowRoles store
    (Function.update (Function.update store 0 suffix) 3
      (Encoding.node.encode (Executable.referenceMap mapping node))) localStore
    (Function.update (Function.update localStore 0 suffix) 3
      (Encoding.node.encode (Executable.referenceMap mapping node))) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [localStore,lowRoles]
  · intro r outside
    have n0 : r≠0 := fun eq=>outside 0 (by simpa [lowRoles] using eq.symm)
    have n3 : r≠3 := fun eq=>outside 3 (by simpa [lowRoles] using eq.symm)
    simp [n0,n3]
theorem internNode_executes (store : Store 94) (pool : Array Executable.Node) (node : Executable.Node)
    (source : store 0=(Encoding.array Encoding.node).encode pool)
    (nodeAt : store 1=Encoding.node.encode node)
    (empty : ∀ r : Fin 96,2 ≤ r.val → r.val ≤ 37 → store r=[]) :
    ∃ time ≤ 8000*((store 0).length+(store 1).length+1)^4,
      Executes internNode store time
        (Function.update (Function.update store 2 ((Encoding.array Encoding.node).encode (Executable.intern pool node).1))
          3 (Executable.intern pool node).2.bits) := by
  let localStore : Store 62 := store ∘ lowRoles
  obtain ⟨time,bound,ran⟩ := Intern.internNode_executes_array localStore pool node source nodeAt
    (fun r lower upper=>empty (lowRoles r) lower upper)
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame Intern.internNode lowRoles store
    (Function.update (Function.update store 2 ((Encoding.array Encoding.node).encode (Executable.intern pool node).1))
      3 (Executable.intern pool node).2.bits) localStore
    (Function.update (Function.update localStore 2 ((Encoding.array Encoding.node).encode (Executable.intern pool node).1))
      3 (Executable.intern pool node).2.bits) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [localStore,lowRoles]
  · intro r outside
    have n2 : r≠2 := fun eq=>outside 2 (by simpa [lowRoles] using eq.symm)
    have n3 : r≠3 := fun eq=>outside 3 (by simpa [lowRoles] using eq.symm)
    simp [n2,n3]
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Import
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def nodeReaderRoles : Fin 20 ↪ Fin 96 :=
  ⟨![70,71,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,0,69,74],by decide⟩
def readImportNode : Routine 94 := mapRegisters nodeReaderRoles readForward
theorem readImportNode_executes (store : Store 94) (node : Executable.Node) (suffix : List Bool)
    (source : store 70=Encoding.node.encode node++suffix) (status : store 71=[true])
    (outputEmpty : store 0=[])
    (empty : ∀ r : Fin 96,2 ≤ r.val → r.val ≤ 16 → store r=[]) :
    ∃ time ≤ 2100*((store 70).length+1)^3,
      Executes readImportNode store time
        (Function.update (Function.update store 70 suffix) 0 (Encoding.node.encode node)) := by
  let localStore : Store 18 := store ∘ nodeReaderRoles
  obtain ⟨time,bound,ran⟩ := readForward_executes localStore node suffix true [] source status (by
    intro r lower upper
    fin_cases r <;> simp_all [localStore,nodeReaderRoles])
  refine ⟨time,bound,?_⟩
  apply relocate_executes_frame readForward nodeReaderRoles store
    (Function.update (Function.update store 70 suffix) 0 (Encoding.node.encode node)) localStore
    (Function.update (Function.update localStore 0 suffix) 17 (Encoding.node.encode node)) time rfl _ _ ran
  · intro r
    fin_cases r <;> simp [localStore,nodeReaderRoles]
  · intro r outside
    have n70 : r≠70 := fun eq=>outside 0 (by simpa [nodeReaderRoles] using eq.symm)
    have n0 : r≠0 := fun eq=>outside 17 (by simpa [nodeReaderRoles] using eq.symm)
    simp [n70,n0]
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Import
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def mappingAppendRoles : Fin 10 ↪ Fin 96 := ⟨![1,2,72,3,4,5,6,7,8,9],by decide⟩
def commitNode : Routine 94 := sequence (frameRoutine 93 66 2 4)
  (sequence (mapRegisters mappingAppendRoles appendCanonical)
    (sequence (clear 1) (sequence (move 93 3 1 4) (sequence (clear 2)
      (sequence (clear 64) (sequence (move 93 65 64 4) (pushBit 72 true)))))))
def commitBudget (mapping : Array Nat) (oldPool nextPool : Array Executable.Node) (index : Nat) : Nat :=
  appendCanonicalBudget Encoding.natural mapping.toList index+7*index.bits.length+
  ((Encoding.array Encoding.natural).encode mapping).length+
  ((Encoding.array Encoding.node).encode oldPool).length+
  6*((Encoding.array Encoding.natural).encode (mapping.push index)).length+
  6*((Encoding.array Encoding.node).encode nextPool).length+24
def committed (store : Store 94) (mapping : Array Nat) (nextPool : Array Executable.Node)
    (index : Nat) : Store 94 :=
  Function.update (Function.update (Function.update (Function.update (Function.update store
    1 ((Encoding.array Encoding.natural).encode (mapping.push index)))
    64 ((Encoding.array Encoding.node).encode nextPool)) 65 []) 66 [])
    72 (List.replicate (mapping.size+1) true)
theorem commitNode_executes (store : Store 94) (mapping : Array Nat)
    (oldPool nextPool : Array Executable.Node) (index : Nat)
    (mappingAt : store 1=(Encoding.array Encoding.natural).encode mapping)
    (poolAt : store 64=(Encoding.array Encoding.node).encode oldPool)
    (nextAt : store 65=(Encoding.array Encoding.node).encode nextPool)
    (indexAt : store 66=index.bits) (counter : store 72=List.replicate mapping.size true)
    (empty : ∀ r : Fin 96,2 ≤ r.val → r.val ≤ 9 → store r=[]) :
    ∃ time ≤ commitBudget mapping oldPool nextPool index,
      Executes commitNode store time (committed store mapping nextPool index) := by
  let mappingCode := (Encoding.array Encoding.natural).encode mapping
  let nextMapping := (Encoding.array Encoding.natural).encode (mapping.push index)
  let oldCode := (Encoding.array Encoding.node).encode oldPool
  let nextCode := (Encoding.array Encoding.node).encode nextPool
  have framing := frame_executes_updates 93 (66:Fin 96) 2 4 (by decide) (by decide) (by decide)
    store (empty 4 (by decide) (by decide))
  rw [indexAt,empty 2 (by decide) (by decide),List.append_nil] at framing
  let framed := Function.update (Function.update store 66 []) 2 (Encoding.natural.encode index)
  let localStore : Store 8 := framed ∘ mappingAppendRoles
  obtain ⟨appendTime,appendBound,appending⟩ := appendCanonical_executes Encoding.natural mapping.toList index localStore
    (by simpa [localStore,framed,mappingAppendRoles,Encoding.array,Encoding.transport] using mappingAt)
    (by rfl)
    (by simpa [localStore,framed,mappingAppendRoles] using counter) (by
      intro r lower
      fin_cases r <;> simp_all [localStore,framed,mappingAppendRoles])
  have nextCodeEq : (Encoding.list Encoding.natural).encode (mapping.toList++[index])=nextMapping := by
    simp [nextMapping,Encoding.array,Encoding.transport]
  rw [nextCodeEq] at appending
  let appended := Function.update framed 3 nextMapping
  have relocated : Executes (mapRegisters mappingAppendRoles appendCanonical) framed appendTime appended := by
    apply relocate_executes_frame appendCanonical mappingAppendRoles framed appended localStore
      (Function.update localStore 3 nextMapping) appendTime rfl _ _ appending
    · intro r
      fin_cases r <;> simp [appended,localStore,mappingAppendRoles]
    · intro r outside
      have different : r≠3 := fun eq=>outside 3 (by simpa [mappingAppendRoles] using eq.symm)
      simp [appended,different]
  have eraseMapping := clear_executes (1:Fin 96) appended
  have oldMapping : appended 1=mappingCode := by simp [appended,framed,mappingAt,mappingCode]
  rw [oldMapping] at eraseMapping
  let noMapping := Function.update appended 1 []
  have moveMapping := move_executes 93 (3:Fin 96) 1 4 (by decide) (by decide) (by decide)
    noMapping (by simp [noMapping,appended,framed,empty])
  have newMapping : noMapping 3=nextMapping := by simp [noMapping,appended]
  have targetEmpty : noMapping 1=[] := by simp [noMapping]
  rw [newMapping,targetEmpty,List.append_nil] at moveMapping
  let mapped := Function.update (Function.update noMapping 1 nextMapping) 3 []
  have eraseIndex := clear_executes (2:Fin 96) mapped
  have framedIndex : mapped 2=Encoding.natural.encode index := by simp [mapped,noMapping,appended,framed]
  rw [framedIndex,Encoding.natural_length,←Encoding.bits_length] at eraseIndex
  let noIndex := Function.update mapped 2 []
  have erasePool := clear_executes (64:Fin 96) noIndex
  have oldPoolCode : noIndex 64=oldCode := by simp [noIndex,mapped,noMapping,appended,framed,poolAt,oldCode]
  rw [oldPoolCode] at erasePool
  let noPool := Function.update noIndex 64 []
  have movePool := move_executes 93 (65:Fin 96) 64 4 (by decide) (by decide) (by decide)
    noPool (by simp [noPool,noIndex,mapped,noMapping,appended,framed,empty])
  have newPoolCode : noPool 65=nextCode := by
    simp [noPool,noIndex,mapped,noMapping,appended,framed,nextAt,nextCode]
  have poolEmpty : noPool 64=[] := by simp [noPool]
  rw [newPoolCode,poolEmpty,List.append_nil] at movePool
  let pooled := Function.update (Function.update noPool 64 nextCode) 65 []
  have increment := pushBit_executes (72:Fin 96) true pooled
  have current : pooled 72=List.replicate mapping.size true := by
    simp [pooled,noPool,noIndex,mapped,noMapping,appended,framed,counter]
  rw [current,←List.replicate_succ] at increment
  have final : Function.update pooled 72 (List.replicate (mapping.size+1) true)=
      committed store mapping nextPool index := by
    funext r
    fin_cases r <;> simp [pooled,noPool,noIndex,mapped,noMapping,appended,framed,committed,
      nextCode,nextMapping,empty]
  rw [final] at increment
  refine ⟨_,?_,framing.sequence (relocated.sequence (eraseMapping.sequence
    (moveMapping.sequence (eraseIndex.sequence (erasePool.sequence (movePool.sequence increment))))))⟩
  dsimp only [commitBudget,mappingCode,nextMapping,oldCode,nextCode]
  omega
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Import
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def headerRoles : FullListWorkspace 79 :=
  ⟨![70,71,2,3,73,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def readHeader : Routine 94 := readListHeader 79 headerRoles
theorem readHeader_executes (store : Store 94) (nodes : List Executable.Node) (suffix : List Bool)
    (source : store 70=(Encoding.list Encoding.node).encode nodes++suffix)
    (status : store 71=[true])
    (empty : ∀ r : Fin 96,(2 ≤ r.val ∧ r.val ≤ 16) ∨ r=73 → store r=[]) :
    ∃ time ≤ 1820*((store 70).length+1)^3,
      Executes readHeader store time
        (Function.update (Function.update store 70 (Encoding.sequence Encoding.node nodes++suffix))
          73 (List.replicate nodes.length true)) := by
  apply readListHeader_canonical 79 headerRoles store true [] status _ Encoding.node _ nodes suffix source
  · intro r member
    fin_cases r <;> simp_all [headerRoles]
  · intro value
    rw [Encoding.node_length]
    unfold Encoding.nodeBits
    omega
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Raw
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
def assembleRoles : Fin 64 ↪ Fin 96 := ⟨![0,3,75,1,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,80,41,82,83,44,81,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63],by decide⟩
def assembleNode : Routine 94 := mapRegisters assembleRoles NodeMap.assemble
def assembledStore (store : Store 94) (node : Executable.Node) : Store 94 :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update store 75 []) 80 []) 81 []) 82 []) 83 []) 1 (Encoding.node.encode node)
theorem assembleNode_executes (store : Store 94) (node : Executable.Node)
    (levelAt : store 80=node.level.bits) (parentAt : store 81=(NodeMap.parentNumber node).bits)
    (leaderAt : store 82=[node.leader]) (degreeAt : store 83=node.degree.bits)
    (incomingAt : store 75=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming)
    (empty : ∀ r:Fin 96,r=1 ∨ r=41 ∨ r=46 ∨ r=47 ∨ r=48 → store r=[]) :
    Executes assembleNode store
      (9*(node.level.bits.length+(NodeMap.parentNumber node).bits.length+node.degree.bits.length)+
        2*((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode node.incoming).length+
        2*(Encoding.node.encode node).length+35)
      (assembledStore store node) := by
  let localStore : Store 62 := store ∘ assembleRoles
  have run := NodeMap.assemble_executes localStore node levelAt parentAt leaderAt degreeAt incomingAt
    (empty 1 (by simp)) (empty 46 (by simp)) (empty 47 (by simp)) (empty 48 (by simp))
  have e41 : localStore 41=[] := empty 41 (by simp)
  rw [e41,List.length_nil,Nat.add_zero] at run
  apply relocate_executes_frame NodeMap.assemble assembleRoles store (assembledStore store node)
    localStore (NodeMap.assembledResult localStore node) _ rfl _ _ run
  · intro r
    fin_cases r <;> simp [assembledStore,NodeMap.assembledResult,localStore,assembleRoles,empty]
  · intro r outside
    have n1 : r≠1 := fun eq=>outside 3 (by simpa [assembleRoles] using eq.symm)
    have n75 : r≠75 := fun eq=>outside 2 (by simpa [assembleRoles] using eq.symm)
    have n80 : r≠80 := fun eq=>outside 40 (by simpa [assembleRoles] using eq.symm)
    have n81 : r≠81 := fun eq=>outside 45 (by simpa [assembleRoles] using eq.symm)
    have n82 : r≠82 := fun eq=>outside 42 (by simpa [assembleRoles] using eq.symm)
    have n83 : r≠83 := fun eq=>outside 43 (by simpa [assembleRoles] using eq.symm)
    simp [assembledStore,n1,n75,n80,n81,n82,n83]
def incrementAndAssemble : Routine 94 := sequence (DagValidation.incrementRoutine 93 79 80 69)
  (sequence (DagValidation.incrementRoutine 93 79 81 69) assembleNode)
def newNode (round bottom : Nat) (leader : Bool) (degree : Nat) (edges : List (Nat×Nat)) : Executable.Node :=
  ⟨round+1,some bottom,leader,degree,edges⟩
def assembleBudget (round bottom : Nat) (leader : Bool) (degree : Nat) (edges : List (Nat×Nat)) : Nat :=
  let node := newNode round bottom leader degree edges
  4*round.size+4*bottom.size+
    9*(node.level.bits.length+(NodeMap.parentNumber node).bits.length+node.degree.bits.length)+
    2*((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges).length+
    2*(Encoding.node.encode node).length+51
theorem incrementAndAssemble_executes (store : Store 94) (round bottom : Nat)
    (leader : Bool) (degree : Nat) (edges : List (Nat×Nat))
    (roundAt : store 80=round.bits) (bottomAt : store 81=bottom.bits)
    (leaderAt : store 82=[leader]) (degreeAt : store 83=degree.bits)
    (edgesAt : store 75=(Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode edges)
    (empty : ∀ r:Fin 96,r=1 ∨ r=41 ∨ r=46 ∨ r=47 ∨ r=48 ∨ r=69 ∨ r=79 → store r=[]) :
    ∃ time ≤ assembleBudget round bottom leader degree edges,
      Executes incrementAndAssemble store time (assembledStore store (newNode round bottom leader degree edges)) := by
  obtain ⟨t0,b0,r0⟩ := DagValidation.increment_natural 93 (79:Fin 96) 80 69
    (by decide) (by decide) (by decide) store
    (empty 79 (by simp)) (empty 69 (by simp)) round roundAt
  let a := Function.update store 80 (round+1).bits
  obtain ⟨t1,b1,r1⟩ := DagValidation.increment_natural 93 (79:Fin 96) 81 69
    (by decide) (by decide) (by decide) a
    (by simp [a,empty]) (by simp [a,empty]) bottom (by simp [a,bottomAt])
  let b := Function.update a 81 (bottom+1).bits
  let node := newNode round bottom leader degree edges
  have assembled := assembleNode_executes b node
    (by simp [b,a,node,newNode]) (by simp [b,node,newNode,NodeMap.parentNumber])
    (by simp [b,a,node,newNode,leaderAt]) (by simp [b,a,node,newNode,degreeAt])
    (by simp [b,a,node,newNode,edgesAt]) (by
      intro r eligible
      rcases eligible with rfl|rfl|rfl|rfl|rfl <;> simp [b,a,empty])
  have result : assembledStore b node=assembledStore store node := by
    funext r
    fin_cases r <;> simp [assembledStore,b,a]
  rw [result] at assembled
  refine ⟨_,?_,r0.sequence (r1.sequence assembled)⟩
  dsimp only [assembleBudget,node,newNode] at *
  omega
end Counting.StackMachine.DagUpdate.Raw
end
section
namespace Counting.StackMachine.DagUpdate.Canonical
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def collectLevelRoles : Fin 6 ↪ Fin 96 := ⟨![66,82,67,68,69,70],by decide⟩
def collectLevel : Routine 94 := sequence (ofProgram (ListPrograms.copyProgram 93 3 65 4))
  (sequence (ofProgram (unframeProgram 93 65 66 4))
    (sequence (clear 65) (sequence (Compare.preservingEquality 90 collectLevelRoles) (clear 66))))
theorem collectLevel_executes (store : Store 94) (node : Executable.Node) (level : Nat)
    (source : store 3=Encoding.node.encode node) (levelAt : store 82=level.bits)
    (empty : ∀ r:Fin 96,r=4 ∨ (65≤ r.val ∧ r.val≤70) → store r=[]) :
    ∃ time ≤ 30*((store 3).length+(store 82).length+1),
      Executes collectLevel store time (Function.update store 67 [decide (node.level=level)]) := by
  let rest := (Encoding.product Encoding.optionalNatural (Encoding.product Encoding.boolean
    (Encoding.product Encoding.natural (Encoding.list (Encoding.product Encoding.natural Encoding.natural))))).encode
    (node.parent,node.leader,node.degree,node.incoming)
  have encoded : Encoding.node.encode node=Encoding.frame node.level.bits++rest := rfl
  have copy := copy_executes 93 (3:Fin 96) 65 4 (by decide) (by decide) (by decide) store (empty 4 (by simp))
  rw [empty 65 (by simp),List.append_nil,source] at copy
  let a := Function.update store 65 (Encoding.node.encode node)
  have read := unframe_canonical_executes 93 (65:Fin 96) 66 4 (by decide) (by decide) (by decide)
    a node.level.bits rest (by simp [a,encoded]) (by simp [a,empty])
  rw [show a 66=[] by simp [a,empty],List.append_nil] at read
  let b := Function.update (Function.update a 65 rest) 66 node.level.bits
  have clearRest := clear_executes (65:Fin 96) b
  rw [show b 65=rest by simp [b]] at clearRest
  let c := Function.update b 65 []
  have compare := Compare.preservingEquality_executes 90 collectLevelRoles c
    (by simp [collectLevelRoles,c,b,a,empty]) (by simp [collectLevelRoles,c,b,a,empty])
    (by simp [collectLevelRoles,c,b,a,empty])
  have left : c (collectLevelRoles 0)=node.level.bits := by simp [collectLevelRoles,c,b]
  have right : c (collectLevelRoles 1)=level.bits := by simp [collectLevelRoles,c,b,a,levelAt]
  have out : c (collectLevelRoles 2)=[] := by simp [collectLevelRoles,c,b,a,empty]
  rw [left,right,out] at compare
  simp only [Encoding.bits_injective.eq_iff] at compare
  let d := Function.update c 67 [decide (node.level=level)]
  have clearLevel := clear_executes (66:Fin 96) d
  rw [show d 66=node.level.bits by simp [d,c,b]] at clearLevel
  have final : Function.update d 66 []=Function.update store 67 [decide (node.level=level)] := by
    funext r
    by_cases r65:r=65 <;> by_cases r66:r=66 <;> by_cases r67:r=67 <;>
      simp [d,c,b,a,r65,r66,r67,empty]
  rw [final] at clearLevel
  refine ⟨_,?_,copy.sequence (read.sequence (clearRest.sequence (compare.sequence clearLevel)))⟩
  have length : (Encoding.node.encode node).length=2*node.level.bits.length+1+rest.length := by
    rw [encoded,List.length_append,Encoding.frame_length]
  have bound := Compare.preservingCost_le node.level.bits level.bits
  rw [source,levelAt]
  omega
end Counting.StackMachine.DagUpdate.Canonical
end


