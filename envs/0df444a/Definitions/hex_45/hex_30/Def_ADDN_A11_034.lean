-- Prove2me | Definitions.hex_45.hex_30.Def_ADDN_A11_034
-- name    : ADDN_A11_034
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:38:55.490697+00:00
-- url     : https://prove2.me/theorems/45302654-a6b5-5a98-a801-e44ac44d477e
-- title:
--   ADDN library part A11_034
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackProtocolAdvanceInput`, `Counting.StackProtocolAdvanceOutput`, `Counting.StackProtocolAdvanceDecision`, `Counting.StackVistaRawPrepare`, `Counting.StackVistaRawComplete`, `Counting.StackVistaMessageBounds`, `Counting.StackVistaMessagesBounds`, `Counting.StackVistaRawBounds`, `Counting.StackVistaRawPolynomial`, `Counting.StackProtocolUpdatePrepare`, `Counting.StackProtocolUpdateBounds`, `Counting.StackProtocolUpdateRaw`, `Counting.StackProtocolUpdateCanonical`, `Counting.StackProtocolUpdateComplete`, `Counting.StackProtocolAdvanceUpdate`, `Counting.StackProtocolAdvanceControl` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A10_030`, `Definitions.Def_ADDN_A10_039`, `Definitions.Def_ADDN_A10_056`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_52.hex_0b.Def_ADDN_A10_030
import Definitions.hex_55.hex_0e.Def_ADDN_A10_039
import Definitions.hex_39.hex_7f.Def_ADDN_A10_056

section
namespace Counting.StackMachine.ProtocolAdvance
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
def metadata (output : List Bool) (leaders : Nat) (vista : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) (degree : Nat) (updated : List Bool) : Fin 8 → List Bool :=
  ![output,leaders.bits,Encoding.vista.encode vista,messagesCodec.encode messages,degree.bits,updated,[],[]]
abbrev parseInput : Routine 254 := sequence (readField 0) (sequence (readField 1)
  (sequence (readField 2) (sequence (readField 3) (readField 4))))
theorem parseInput_executes (state : Executable.LocalState) (messages : List (Executable.Vista×Nat)) (degree : Nat) :
    ∃ time≤ 20*((inputWord state messages degree).length+1),
      Executes parseInput (inputStore 254 (inputWord state messages degree)) time
        (file [] [] (metadata ((Encoding.optional Encoding.natural).encode state.output)
          state.leaders state.vista messages degree [])) := by
  let oldOutput:=(Encoding.optional Encoding.natural).encode state.output
  let view:=Encoding.vista.encode state.vista
  let received:=messagesCodec.encode messages
  let zero : Fin 8 → List Bool:=fun _=>[]
  let one:=Function.update zero 0 oldOutput
  let two:=Function.update one 1 state.leaders.bits
  let three:=Function.update two 2 view
  let four:=Function.update three 3 received
  have a:=readField_executes 0 (by decide) oldOutput
    (Encoding.natural.encode state.leaders++Encoding.frame view++Encoding.frame received++Encoding.natural.encode degree) [] zero rfl rfl
  have b:=readField_executes 1 (by decide) state.leaders.bits
    (Encoding.frame view++Encoding.frame received++Encoding.natural.encode degree) [] one
    (by simp [one,zero]) (by simp [one,zero])
  have c:=readField_executes 2 (by decide) view
    (Encoding.frame received++Encoding.natural.encode degree) [] two
    (by simp [two,one,zero]) (by simp [two,one,zero])
  have d:=readField_executes 3 (by decide) received (Encoding.natural.encode degree) [] three
    (by simp [three,two,one,zero]) (by simp [three,two,one,zero])
  have e:=readField_executes 4 (by decide) degree.bits [] [] four
    (by simp [four,three,two,one,zero]) (by simp [four,three,two,one,zero])
  simp only [List.append_nil] at e
  have start:file (Encoding.frame oldOutput++(Encoding.natural.encode state.leaders++
      Encoding.frame view++Encoding.frame received++Encoding.natural.encode degree)) [] zero=
      inputStore 254 (inputWord state messages degree) := by
    rw [inputWord_fields]
    funext r;simp [file,inputStore,zero,oldOutput,view,received,List.append_assoc]
  rw [start] at a
  have mid1:Encoding.natural.encode state.leaders++Encoding.frame view++Encoding.frame received++Encoding.natural.encode degree=
      Encoding.frame state.leaders.bits++(Encoding.frame view++Encoding.frame received++Encoding.natural.encode degree) := by
    simp [Encoding.natural,List.append_assoc]
  rw [mid1] at a
  have mid2:Encoding.frame view++Encoding.frame received++Encoding.natural.encode degree=
      Encoding.frame view++(Encoding.frame received++Encoding.natural.encode degree) := List.append_assoc _ _ _
  rw [mid2] at b
  have final:Function.update four 4 degree.bits=metadata oldOutput state.leaders state.vista messages degree [] := by
    funext r;fin_cases r <;> simp [four,three,two,one,zero,metadata,view,received]
  rw [final] at e
  simp only [List.append_assoc] at a b c d
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  rw [inputWord_fields]
  simp only [List.length_append,Encoding.frame_length,Encoding.natural_length,Encoding.bits_length]
  dsimp only [oldOutput,view,received]
  omega
end Counting.StackMachine.ProtocolAdvance
end
section
namespace Counting.StackMachine.ProtocolAdvance
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 10000
abbrev emitState (view : Fin 8) : Routine 254 := sequence (prependSaved view)
  (sequence (prependSaved 1) (sequence (prependSaved 0)
    (sequence (move 253 0 1 255) (pushBit 1 true))))
theorem emitState_executes (view : Fin 8) (fits:view.val<6) (saved : Fin 8 → List Bool)
    (temporary:saved 6=[]) (scratch:saved 7=[]) :
    ∃ time≤ 50*((saved view).length+(saved 1).length+(saved 0).length+1),
      Executes (emitState view) (file [] [] saved) time
        (file [] (true::(Encoding.frame (saved 0)++Encoding.frame (saved 1)++Encoding.frame (saved view))) saved) := by
  have a:=prependSaved_executes view fits [] [] saved temporary scratch
  have b:=prependSaved_executes 1 (by decide) (Encoding.frame (saved view)) [] saved temporary scratch
  have c:=prependSaved_executes 0 (by decide) (Encoding.frame (saved 1)++Encoding.frame (saved view)) [] saved temporary scratch
  simp only [List.append_nil] at a
  let payload:=Encoding.frame (saved 0)++(Encoding.frame (saved 1)++Encoding.frame (saved view))
  have d:=move_executes 253 (0:Fin 256) 1 255 (by decide) (by decide) (by decide)
    (file payload [] saved) (by simpa [file] using scratch)
  have source:file payload [] saved 0=payload := by simp [file]
  have vacant:file payload [] saved 1=[] := by simp [file]
  rw [source,vacant,List.append_nil] at d
  have moved:Function.update (Function.update (file payload [] saved) 1 payload) 0 []=file [] payload saved := by
    funext r;by_cases zero:r=0 <;> by_cases one:r=1 <;> simp [file,zero,one]
  rw [moved] at d
  have e:=pushBit_executes (1:Fin 256) true (file [] payload saved)
  have result:Function.update (file [] payload saved) 1 (true::file [] payload saved 1)=
      file [] (true::(Encoding.frame (saved 0)++Encoding.frame (saved 1)++Encoding.frame (saved view))) saved := by
    funext r;by_cases one:r=1 <;> simp [file,one,payload,List.append_assoc]
  rw [result] at e
  refine ⟨_,?_,a.sequence (b.sequence (c.sequence (d.sequence e)))⟩
  dsimp only [payload]
  simp only [List.length_append,Encoding.frame_length]
  omega
abbrev restoreHalted : Routine 254 := sequence (pushBit 248 true) (emitState 2)
theorem restoreHalted_executes (state : Executable.LocalState) (messages : List (Executable.Vista×Nat))
    (degree value : Nat) (halted : state.output=some value) :
    ∃ time≤ 60*((stateWord state).length+1),
      Executes restoreHalted
        (file [] [] (metadata (Encoding.natural.encode value) state.leaders state.vista messages degree [])) time
        (file [] (outputWord (some state))
          (metadata ((Encoding.optional Encoding.natural).encode state.output) state.leaders state.vista messages degree [])) := by
  let saved:=metadata (Encoding.natural.encode value) state.leaders state.vista messages degree []
  have a:=pushBit_executes (248:Fin 256) true (file [] [] saved)
  have source:file [] [] saved 248=Encoding.natural.encode value := by simp [file,saved,metadata]
  rw [source] at a
  have target:Function.update (file [] [] saved) 248 (true::Encoding.natural.encode value)=
      file [] [] (metadata ((Encoding.optional Encoding.natural).encode state.output)
        state.leaders state.vista messages degree []) := by
    change Function.update _ (slot 0) _=_
    rw [file_update_slot]
    congr 1
    funext r;fin_cases r <;> simp [saved,metadata,halted,Encoding.optional]
  rw [target] at a
  let restored:=metadata ((Encoding.optional Encoding.natural).encode state.output) state.leaders state.vista messages degree []
  obtain ⟨b,bbound,brun⟩:=emitState_executes 2 (by decide) restored rfl rfl
  have word:true::(Encoding.frame (restored 0)++Encoding.frame (restored 1)++Encoding.frame (restored 2))=
      outputWord (some state) := by
    simp only [outputWord,answerCodec,Encoding.optional]
    change true::_=true::stateWord state
    rw [stateWord_fields]
    rfl
  rw [word] at brun
  refine ⟨_,?_,a.sequence brun⟩
  have length:=congrArg List.length (stateWord_fields state)
  simp only [List.length_append,Encoding.frame_length,Encoding.natural_length] at length
  change b≤ 50*((Encoding.vista.encode state.vista).length+state.leaders.bits.length+
    ((Encoding.optional Encoding.natural).encode state.output).length+1) at bbound
  rw [Encoding.bits_length] at bbound
  omega
end Counting.StackMachine.ProtocolAdvance
end
section
namespace Counting.StackMachine.ProtocolAdvance
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
def decision (core : Bool) (leaders : Nat) (vista : Executable.Vista) : Option Nat :=
  if core then (Executable.coreScheduledPlan leaders vista).eval else (Executable.scheduledPlan leaders vista).eval
def decisionBudget (core : Bool) (leaders : Nat) (vista : Executable.Vista) : Nat :=
  if core then CoreDecision.completeBudget vista leaders else ProtocolDecision.completeBudget vista leaders
@[noinline] def decisionCall (core : Bool) : Routine 254 := if core then coreDecisionCall else optimizedDecisionCall
theorem decisionCall_executes (core : Bool) (leaders : Nat) (vista : Executable.Vista)
    (valid:vista.valid=true) (positive:0<leaders) (saved : Fin 8 → List Bool) :
    ∃ time≤ decisionBudget core leaders vista,
      Executes (decisionCall core) (file (ProtocolDecision.inputWord vista leaders) [] saved) time
        (file [] ((Encoding.optional Encoding.natural).encode (decision core leaders vista)) saved) := by
  cases core with
  | false=>
    simp only [decisionCall,decisionBudget,decision,Bool.false_eq_true,if_false,optimizedDecisionCall]
    obtain ⟨time,bounded,run⟩:=ProtocolDecision.complete_executes vista leaders valid
    exact ⟨time,bounded,lift_executes ProtocolDecision.complete (by decide) _ _ saved _ run⟩
  | true=>
    simp only [decisionCall,decisionBudget,decision,if_true,coreDecisionCall]
    obtain ⟨time,bounded,run⟩:=CoreDecision.complete_executes vista leaders valid positive
    exact ⟨time,bounded,lift_executes CoreDecision.complete (by decide) _ _ saved _ run⟩
abbrev prepareDecision : Routine 254 := sequence (copySaved 5) (prependSaved 1)
theorem prepareDecision_executes (leaders : Nat) (old updated : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) (degree : Nat) :
    ∃ time≤ 20*((ProtocolDecision.inputWord updated leaders).length+1),
      Executes prepareDecision (file [] [] (metadata [] leaders old messages degree (Encoding.vista.encode updated))) time
        (file (ProtocolDecision.inputWord updated leaders) []
          (metadata [] leaders old messages degree (Encoding.vista.encode updated))) := by
  let saved:=metadata [] leaders old messages degree (Encoding.vista.encode updated)
  have a:=copySaved_executes 5 (by decide) [] [] saved rfl
  simp only [List.append_nil] at a
  have b:=prependSaved_executes 1 (by decide) (saved 5) [] saved rfl rfl
  have word:Encoding.frame (saved 1)++saved 5=ProtocolDecision.inputWord updated leaders := rfl
  rw [word] at b
  refine ⟨_,?_,a.sequence b⟩
  change 5*(Encoding.vista.encode updated).length+2+1+(10*leaders.bits.length+7)≤ _
  simp only [ProtocolDecision.inputWord,List.length_append,Encoding.natural_length,Encoding.bits_length]
  omega
abbrev finishDecision : Routine 254 := sequence (saveOutput 0) (sequence (clear 1) (emitState 5))
theorem finishDecision_executes (leaders : Nat) (old updated : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) (degree : Nat) (answer : Option Nat) :
    ∃ time≤ 70*((Encoding.vista.encode updated).length+leaders.size+
        ((Encoding.optional Encoding.natural).encode answer).length+1),
      Executes finishDecision
        (file [] ((Encoding.optional Encoding.natural).encode answer)
          (metadata [] leaders old messages degree (Encoding.vista.encode updated))) time
        (file [] (outputWord (some ⟨leaders,updated,answer⟩))
          (metadata ((Encoding.optional Encoding.natural).encode answer) leaders old messages degree (Encoding.vista.encode updated))) := by
  let word:=(Encoding.optional Encoding.natural).encode answer
  let saved:=metadata [] leaders old messages degree (Encoding.vista.encode updated)
  let final:=metadata word leaders old messages degree (Encoding.vista.encode updated)
  have a:=saveOutput_executes 0 (by decide) word [] saved rfl rfl
  have savedValue:Function.update saved 0 word=final := by
    funext r;fin_cases r <;> simp [saved,final,metadata]
  rw [savedValue] at a
  have b:=clear_executes (1:Fin 256) (file [] word final)
  have source:file [] word final 1=word := by simp [file]
  rw [source] at b
  have cleaned:Function.update (file [] word final) 1 []=file [] [] final := by
    funext r;by_cases one:r=1 <;> simp [file,one]
  rw [cleaned] at b
  obtain ⟨c,cbound,crun⟩:=emitState_executes 5 (by decide) final rfl rfl
  have output:true::(Encoding.frame (final 0)++Encoding.frame (final 1)++Encoding.frame (final 5))=
      outputWord (some ⟨leaders,updated,answer⟩) := by
    simp only [outputWord,answerCodec,Encoding.optional]
    change true::_=true::stateWord ⟨leaders,updated,answer⟩
    rw [stateWord_fields]
    rfl
  rw [output] at crun
  refine ⟨_,?_,a.sequence (b.sequence crun)⟩
  change c≤ 50*((Encoding.vista.encode updated).length+leaders.bits.length+word.length+1) at cbound
  rw [Encoding.bits_length] at cbound
  change 5*word.length+2+1+(word.length+1+1+c)≤ 70*((Encoding.vista.encode updated).length+leaders.size+word.length+1)
  omega
@[noinline] def decideAndReturn (core : Bool) : Routine 254 := sequence prepareDecision (sequence (decisionCall core) finishDecision)
def decideBudget (core : Bool) (leaders : Nat) (vista : Executable.Vista) : Nat :=
  200*((ProtocolDecision.inputWord vista leaders).length+1)+71*decisionBudget core leaders vista+2
theorem decideAndReturn_executes (core : Bool) (leaders : Nat) (old updated : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) (degree : Nat) (valid:updated.valid=true) (positive:0<leaders) :
    ∃ time≤ decideBudget core leaders updated,
      Executes (decideAndReturn core)
        (file [] [] (metadata [] leaders old messages degree (Encoding.vista.encode updated))) time
        (file [] (outputWord (some ⟨leaders,updated,decision core leaders updated⟩))
          (metadata ((Encoding.optional Encoding.natural).encode (decision core leaders updated)) leaders old messages degree (Encoding.vista.encode updated))) := by
  unfold decideAndReturn
  obtain ⟨a,abound,arun⟩:=prepareDecision_executes leaders old updated messages degree
  obtain ⟨b,bbound,brun⟩:=decisionCall_executes core leaders updated valid positive
    (metadata [] leaders old messages degree (Encoding.vista.encode updated))
  have length:((Encoding.optional Encoding.natural).encode (decision core leaders updated)).length≤
      (ProtocolDecision.inputWord updated leaders).length+decisionBudget core leaders updated := by
    cases core with
    | false=>
      simp only [decision,decisionBudget,Bool.false_eq_true,if_false]
      obtain ⟨time,bounded,run⟩:=ProtocolDecision.complete_executes updated leaders valid
      exact (AuditComplete.executed_output_length ProtocolDecision.complete _ _ _ run).trans (Nat.add_le_add_left bounded _)
    | true=>
      simp only [decision,decisionBudget,if_true]
      obtain ⟨time,bounded,run⟩:=CoreDecision.complete_executes updated leaders valid positive
      exact (AuditComplete.executed_output_length CoreDecision.complete _ _ _ run).trans (Nat.add_le_add_left bounded _)
  obtain ⟨c,cbound,crun⟩:=finishDecision_executes leaders old updated messages degree (decision core leaders updated)
  have input:(ProtocolDecision.inputWord updated leaders).length=2*leaders.size+(Encoding.vista.encode updated).length+1 := by
    simp [ProtocolDecision.inputWord,Encoding.natural_length];omega
  exact ⟨_,by dsimp only [decideBudget];omega,arun.sequence (brun.sequence crun)⟩
end Counting.StackMachine.ProtocolAdvance
end
section
namespace Counting.StackMachine.DagUpdate.Raw
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
abbrev Input := Nat × Bool × Nat × Executable.Vista × List (Executable.Vista×Nat)
def inputCodec : Encoding.Codec Input := Encoding.product Encoding.natural
  (Encoding.product Encoding.boolean (Encoding.product Encoding.natural
    (Encoding.product Encoding.vista (Encoding.list Receive.messageCodec))))
def inputWord (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) : List Bool :=
  inputCodec.encode (round,leader,degree,old,messages)
def prepareLabels : Routine 94 := sequence (ofProgram (unframeProgram 93 0 80 69))
  (sequence (readBit 0 82) (sequence (ofProgram (unframeProgram 93 0 83 69)) (pushBit 71 true)))
def labelsStore (round : Nat) (leader : Bool) (degree : Nat) (suffix : List Bool) : Store 94 :=
  Function.update (Function.update (Function.update (Function.update
    (Function.update (fun _=>[]) 0 suffix) 80 round.bits) 82 [leader]) 83 degree.bits) 71 [true]
theorem prepareLabels_executes (round : Nat) (leader : Bool) (degree : Nat) (suffix : List Bool) :
    Executes prepareLabels (inputStore 94 (Encoding.natural.encode round++
        Encoding.boolean.encode leader++Encoding.natural.encode degree++suffix))
      (5*round.bits.length+5*degree.bits.length+10)
      (labelsStore round leader degree suffix) := by
  let initial := inputStore 94 (Encoding.natural.encode round++
    Encoding.boolean.encode leader++Encoding.natural.encode degree++suffix)
  let tail := leader::(Encoding.frame degree.bits++suffix)
  have first := unframe_canonical_executes 93 (0:Fin 96) 80 69 (by decide) (by decide) (by decide)
    initial round.bits tail (by simp [initial,inputStore,tail,Encoding.natural,Encoding.boolean,List.append_assoc]) rfl
  rw [show initial 80=[] by rfl,List.append_nil] at first
  let a := Function.update (Function.update initial 0 tail) 80 round.bits
  have second := readBit_executes (0:Fin 96) 82 (by decide) a leader (Encoding.frame degree.bits++suffix)
    (by simp [a,tail])
  rw [show a 82=[] by simp [a,initial,inputStore]] at second
  let b := Function.update (Function.update a 0 (Encoding.frame degree.bits++suffix)) 82 [leader]
  have third := unframe_canonical_executes 93 (0:Fin 96) 83 69 (by decide) (by decide) (by decide)
    b degree.bits suffix (by simp [b]) (by simp [b,a,initial,inputStore])
  rw [show b 83=[] by simp [b,a,initial,inputStore],List.append_nil] at third
  let c := Function.update (Function.update b 0 suffix) 83 degree.bits
  have fourth := pushBit_executes (71:Fin 96) true c
  rw [show c 71=[] by simp [c,b,a,initial,inputStore]] at fourth
  have final : Function.update c 71 [true]=labelsStore round leader degree suffix := by
    funext r
    by_cases r0:r=0 <;> by_cases r71:r=71 <;> by_cases r80:r=80 <;>
      by_cases r82:r=82 <;> by_cases r83:r=83 <;>
      simp [labelsStore,c,b,a,initial,inputStore,r0,r71,r80,r82,r83]
  rw [final] at fourth
  convert first.sequence (second.sequence (third.sequence fourth)) using 1 <;> first | rfl | omega
def prepareNodes : Routine 94 := sequence readNodes
  (sequence (ofProgram (unframeProgram 93 0 81 69))
    (sequence (move 93 0 70 69) (pushBit 75 false)))
def preparedStore (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) : Store 94 :=
  Function.update (Function.update (Function.update (Function.update
    (labelsStore round leader degree []) 64 ((Encoding.array Encoding.node).encode old.nodes))
    81 old.bottom.bits) 70 ((Encoding.list Receive.messageCodec).encode messages)) 75 [false]
def prepareBudget (round degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) : Nat :=
  let tail := Encoding.vista.encode old++(Encoding.list Receive.messageCodec).encode messages
  5*round.bits.length+5*degree.bits.length+
    Complexity.polynomial DagParser.nodes.coefficient DagParser.nodes.exponent tail.length+
    2*((Encoding.array Encoding.node).encode old.nodes).length+5*old.bottom.bits.length+
    6*((Encoding.list Receive.messageCodec).encode messages).length+23
def prepare : Routine 94 := sequence prepareLabels prepareNodes
theorem prepare_executes (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) :
    ∃ time ≤ prepareBudget round degree old messages,
      Executes prepare (inputStore 94 (inputWord round leader degree old messages)) time
        (preparedStore round leader degree old messages) := by
  let R := (Encoding.list Receive.messageCodec).encode messages
  let tail := Encoding.vista.encode old++R
  have first := prepareLabels_executes round leader degree tail
  have inputEq : Encoding.natural.encode round++Encoding.boolean.encode leader++
      Encoding.natural.encode degree++tail=inputWord round leader degree old messages := by
    simp [inputWord,inputCodec,Encoding.product,tail,R,List.append_assoc]
  rw [inputEq] at first
  let a := labelsStore round leader degree tail
  obtain ⟨nodesTime,nodesBound,nodesRun⟩ := readNodes_executes a old.nodes
    (Encoding.natural.encode old.bottom++R)
    (by simp [a,labelsStore,tail,Encoding.vista,Encoding.transport,Encoding.product,List.append_assoc])
    (by simp [a,labelsStore]) (by simp [a,labelsStore]) (by
      intro r lo hi
      have r0:r≠0 := by intro eq;subst r;norm_num at lo
      have r71:r≠71 := by intro eq;subst r;norm_num at hi
      have r80:r≠80 := by intro eq;subst r;norm_num at hi
      have r82:r≠82 := by intro eq;subst r;norm_num at hi
      have r83:r≠83 := by intro eq;subst r;norm_num at hi
      simp [a,labelsStore,r0,r71,r80,r82,r83])
  let b := Function.update (Function.update a 0 (Encoding.natural.encode old.bottom++R))
    64 ((Encoding.array Encoding.node).encode old.nodes)
  have bottom := unframe_canonical_executes 93 (0:Fin 96) 81 69 (by decide) (by decide) (by decide)
    b old.bottom.bits R (by simp [b,Encoding.natural]) (by simp [b,a,labelsStore])
  rw [show b 81=[] by simp [b,a,labelsStore],List.append_nil] at bottom
  let c := Function.update (Function.update b 0 R) 81 old.bottom.bits
  have moved := move_executes 93 (0:Fin 96) 70 69 (by decide) (by decide) (by decide)
    c (by simp [c,b,a,labelsStore])
  rw [show c 0=R by simp [c],show c 70=[] by simp [c,b,a,labelsStore],List.append_nil] at moved
  let d := Function.update (Function.update c 70 R) 0 []
  have edge := pushBit_executes (75:Fin 96) false d
  rw [show d 75=[] by simp [d,c,b,a,labelsStore]] at edge
  have final : Function.update d 75 [false]=preparedStore round leader degree old messages := by
    funext r
    fin_cases r <;> simp [preparedStore,d,c,b,a,labelsStore,R]
  rw [final] at edge
  refine ⟨_,?_,first.sequence (nodesRun.sequence (bottom.sequence (moved.sequence edge)))⟩
  have source : a 0=tail := by simp [a,labelsStore]
  rw [source] at nodesBound
  dsimp only [prepareBudget]
  change nodesTime ≤ Complexity.polynomial DagParser.nodes.coefficient DagParser.nodes.exponent tail.length+
    2*((Encoding.array Encoding.node).encode old.nodes).length+2 at nodesBound
  dsimp only [tail,R] at *
  omega
end Counting.StackMachine.DagUpdate.Raw
end
section
namespace Counting.StackMachine.DagUpdate.Raw
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
def updated (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) : Executable.Vista :=
  let merged := messages.foldl Executable.mergeMessage (old.nodes,[])
  internVista merged.1 (newNode round old.bottom leader degree merged.2)
def complete : Routine 94 := sequence prepare
  (sequence Receive.mergeMessages (sequence incrementAndAssemble finish))
def completeBudget (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) : Nat :=
  let merged := messages.foldl Executable.mergeMessage (old.nodes,[])
  prepareBudget round degree old messages+
    1820*(((Encoding.list Receive.messageCodec).encode messages).length+1)^3+
    Receive.messageLoopBudget (old.nodes,[]) messages []+
    assembleBudget round old.bottom leader degree merged.2+
    finishBudget merged.1 (newNode round old.bottom leader degree merged.2)+4
theorem complete_executes (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) :
    ∃ time ≤ completeBudget round leader degree old messages,
      Executes complete (inputStore 94 (inputWord round leader degree old messages)) time
        (outputStore 94 (Encoding.vista.encode (updated round leader degree old messages))) := by
  obtain ⟨tp,bp,rp⟩ := prepare_executes round leader degree old messages
  let ready := preparedStore round leader degree old messages
  let merged := messages.foldl Executable.mergeMessage (old.nodes,[])
  let node := newNode round old.bottom leader degree merged.2
  obtain ⟨tm,bm,rm⟩ := Receive.mergeMessages_executes ready (old.nodes,[]) messages []
    (by simp [ready,preparedStore]) (by simp [ready,preparedStore])
    (by simp [ready,preparedStore,edgeCodec,Encoding.list,Encoding.natural,Encoding.sequence,Encoding.frame])
    (by simp [ready,preparedStore,labelsStore]) (by simp [ready,preparedStore,labelsStore]) (by
      intro r small n64 n70 n71
      have n75:r≠75 := by intro eq;subst r;norm_num at small
      have n80:r≠80 := by intro eq;subst r;norm_num at small
      have n81:r≠81 := by intro eq;subst r;norm_num at small
      have n82:r≠82 := by intro eq;subst r;norm_num at small
      have n83:r≠83 := by intro eq;subst r;norm_num at small
      simp [ready,preparedStore,labelsStore,n64,n70,n71,n75,n80,n81,n82,n83])
  let imported := Receive.messagesResult ready (old.nodes,[]) messages []
  obtain ⟨ta,ba,ra⟩ := incrementAndAssemble_executes imported round old.bottom leader degree merged.2
    (by simp [imported,Receive.messagesResult,ready,preparedStore,labelsStore])
    (by simp [imported,Receive.messagesResult,ready,preparedStore])
    (by simp [imported,Receive.messagesResult,ready,preparedStore,labelsStore])
    (by simp [imported,Receive.messagesResult,ready,preparedStore,labelsStore])
    (by simp [imported,Receive.messagesResult,merged,edgeCodec]) (by
      intro r eligible
      rcases eligible with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [imported,Receive.messagesResult,ready,preparedStore,labelsStore])
  let assembled := assembledStore imported node
  obtain ⟨tf,bf,rf⟩ := finish_executes assembled merged.1 node
    (by simp [assembled,assembledStore,imported,Receive.messagesResult,merged])
    (by simp [assembled,assembledStore])
    (by simp [assembled,assembledStore,imported,Receive.messagesResult,ready,preparedStore,labelsStore]) (by
      intro r eligible
      rcases eligible with rfl|⟨lo,hi⟩|rfl
      · simp [assembled,assembledStore,imported,Receive.messagesResult,ready,preparedStore,labelsStore]
      · have n1:r≠1 := by intro eq;subst r;norm_num at lo
        have high : ∀ j:Fin 96,37<j.val → r≠j := by
          intro j big eq
          have equal := congrArg (fun k:Fin 96=>k.val) eq
          omega
        simp [assembled,assembledStore,imported,Receive.messagesResult,ready,preparedStore,labelsStore,
          n1,high 64 (by decide),high 70 (by decide),high 71 (by decide),high 75 (by decide),
          high 76 (by decide),high 80 (by decide),high 81 (by decide),high 82 (by decide),high 83 (by decide)]
      · simp [assembled,assembledStore,imported,Receive.messagesResult,ready,preparedStore,labelsStore])
  have final : finishedStore assembled merged.1 node=
      outputStore 94 (Encoding.vista.encode (updated round leader degree old messages)) := by
    funext r
    fin_cases r <;> simp [finishedStore,assembled,assembledStore,imported,Receive.messagesResult,
      ready,preparedStore,labelsStore,outputStore,updated,merged,node]
  rw [final] at rf
  refine ⟨_,?_,rp.sequence (rm.sequence (ra.sequence rf))⟩
  have source : ready 70=(Encoding.list Receive.messageCodec).encode messages := by simp [ready,preparedStore]
  rw [source] at bm
  dsimp only [completeBudget]
  dsimp only [merged,node] at ba bf
  omega
theorem updated_eq_rawUpdate (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) (valid : old.valid=true)
    (roundEq : (old.node old.bottom).level=round) (leaderEq : (old.node old.bottom).leader=leader)
    (messageValid : ∀ message∈messages,message.1.valid=true ∧
      (message.1.node message.1.bottom).level=round) :
    updated round leader degree old messages=Executable.rawUpdate old messages degree := by
  have fresh := Executable.rawUpdate_starting_old_intern old messages degree valid (by
    intro message member
    obtain ⟨good,same⟩ := messageValid message member
    exact ⟨good,same.trans roundEq.symm⟩)
  rw [roundEq,leaderEq] at fresh
  rw [Executable.rawUpdate_starting_old old messages degree valid,roundEq,leaderEq]
  unfold updated internVista newNode
  dsimp only at fresh ⊢
  rw [fresh]
end Counting.StackMachine.DagUpdate.Raw
end
section
namespace Counting.StackMachine.DagUpdate.Receive
set_option backward.isDefEq.respectTransparency false
theorem mergeTailBudget_cap (mapping : Array Nat) (bottom count : Nat) (edges : List (Nat×Nat))
    (cap : Nat) (positive : 1≤ cap)
    (mapBound : ((Encoding.array Encoding.natural).encode mapping).length≤ cap)
    (bottomBound : bottom.bits.length≤ cap) (countBound : count.bits.length≤ cap)
    (edgeBound : ((Encoding.list edgeCodec).encode edges).length≤ cap)
    (outputBound : ((Encoding.list edgeCodec).encode
      (Executable.addCount (mapping[bottom]?.getD 0) count edges)).length≤ cap) :
    mergeTailBudget mapping bottom count edges≤1000000*cap^3 := by
  have indexBound : (mapping[bottom]?.getD 0).bits.length≤ cap := by
    rw [Encoding.bits_length]
    exact (Encoding.naturalArray_entry_size_le mapping bottom).trans mapBound
  have queryLength : (Encoding.natural.encode bottom).length=2*bottom.bits.length+1 := by
    simp only [Encoding.natural_length,Encoding.bits_length]
  have readBase : ((Encoding.array Encoding.natural).encode mapping).length+
      (Encoding.natural.encode bottom).length+1≤5*cap := by rw [queryLength];omega
  have addBase : ((Encoding.list edgeCodec).encode edges).length+
      (mapping[bottom]?.getD 0).bits.length+count.bits.length+1≤4*cap := by omega
  have readPower := Nat.pow_le_pow_left readBase 3
  have addPower := Nat.pow_le_pow_left addBase 3
  have linear : cap≤ cap^3 := Nat.le_self_pow (by decide) _
  dsimp only [mergeTailBudget]
  rw [queryLength] at readPower ⊢
  nlinarith only [readPower,addPower,linear,mapBound,bottomBound,countBound,indexBound,
    edgeBound,outputBound,positive]
def messageStepCoefficient : Nat := Import.importCoefficient*4^15+1000001
theorem messageStepBudget_cap (state : Executable.MergeState) (message : Executable.Vista×Nat)
    (sourceLength cap : Nat) (positive : 1≤ cap)
    (poolBound : ((Encoding.array Encoding.node).encode state.1).length≤ cap)
    (messageBound : (messageCodec.encode message).length≤ cap)
    (sourceBound : sourceLength≤ cap)
    (edgeBound : ((Encoding.list edgeCodec).encode state.2).length≤ cap)
    (mappingBound : ((Encoding.array Encoding.natural).encode (Executable.importVista state.1 message.1).2).length≤ cap)
    (nextEdgeBound : ((Encoding.list edgeCodec).encode (Executable.mergeMessage state message).2).length≤ cap) :
    messageStepBudget state.1 message state.2 sourceLength ≤ messageStepCoefficient*cap^15 := by
  have nodeBound := (Executable.message_fields_length message).trans messageBound
  have bottomBound : message.1.bottom.bits.length≤ cap := by
    simp only [messageCodec,Encoding.product,Encoding.vista,Encoding.transport,
      List.length_append,Encoding.natural_length] at messageBound
    rw [Encoding.bits_length]
    omega
  have countBound : message.2.bits.length≤ cap := by
    rw [Encoding.bits_length]
    exact (Executable.message_count_bits message).trans messageBound
  have tailBound := mergeTailBudget_cap (Executable.importVista state.1 message.1).2
    message.1.bottom message.2 state.2 cap positive mappingBound bottomBound countBound edgeBound nextEdgeBound
  have importBound := Import.importNodesBudget_polynomial state.1 message.1.nodes.toList sourceLength
  have inputBound : ((Encoding.array Encoding.node).encode state.1).length+
      ((Encoding.list Encoding.node).encode message.1.nodes.toList).length+sourceLength+1≤4*cap := by
    change ((Encoding.list Encoding.node).encode message.1.nodes.toList).length≤ cap at nodeBound
    omega
  have importPower := Nat.pow_le_pow_left inputBound 15
  have degree : cap^3≤ cap^15 := Nat.pow_le_pow_right positive (by decide)
  have one : 1≤ cap^15 := one_le_pow₀ positive
  have bodyLimit : Import.importNodesBudget state.1 message.1.nodes.toList sourceLength ≤
      (Import.importCoefficient*4^15)*cap^15 := by
    calc
      _ ≤ Import.importCoefficient*(4*cap)^15 :=
        importBound.trans (Nat.mul_le_mul_left _ importPower)
      _ = _ := by ring
  have tailLimit := tailBound.trans (Nat.mul_le_mul_left 1000000 degree)
  dsimp only [messageStepBudget,messageStepCoefficient]
  nlinarith only [bodyLimit,tailLimit,one]
end Counting.StackMachine.DagUpdate.Receive
end
section
namespace Counting.StackMachine.DagUpdate.Receive
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def messagesBase (state : Executable.MergeState) (messages : List (Executable.Vista×Nat))
    (suffix : List Bool) : Nat :=
  ((Encoding.array Encoding.node).encode state.1).length+
    ((Encoding.list edgeCodec).encode state.2).length+
    (Encoding.sequence messageCodec messages).length+suffix.length+1
theorem messageStepBudget_prefix (initial : Executable.MergeState)
    (messages visited remaining : List (Executable.Vista×Nat)) (message : Executable.Vista×Nat)
    (suffix : List Bool) (partition : visited++message::remaining=messages) :
    let state := visited.foldl Executable.mergeMessage initial
    messageStepBudget state.1 message state.2
      (Encoding.sequence messageCodec (message::remaining)++suffix).length ≤
      messageStepCoefficient*10000^15*(messagesBase initial messages suffix)^60 := by
  let state := visited.foldl Executable.mergeMessage initial
  let K := messagesBase initial messages suffix
  let cap := 10000*K^4
  have positive : 1≤ K := by dsimp only [K,messagesBase];omega
  have square : K≤ K^2 := Nat.le_self_pow (by decide) _
  have fourth : K^2≤ K^4 := Nat.pow_le_pow_right positive (by decide)
  have one : 1≤ K^4 := one_le_pow₀ positive
  have capPositive : 1≤ cap := by dsimp only [cap];omega
  have originalBase : ((Encoding.array Encoding.node).encode initial.1).length+
      ((Encoding.list (Encoding.product Encoding.natural Encoding.natural)).encode initial.2).length+
      (Encoding.sequence Executable.messageEncoding messages).length+1 ≤ K := by
    dsimp only [K,messagesBase,edgeCodec,messageCodec,Executable.messageEncoding]
    omega
  have prefixBound := Executable.mergeMessages_prefix_encoded_polynomial initial visited messages
    ⟨message::remaining,partition⟩
  dsimp only at prefixBound
  have squareBound := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left originalBase 2)
  have poolBound : ((Encoding.array Encoding.node).encode state.1).length≤20*K^2 :=
    prefixBound.1.trans squareBound
  have edgeBound : ((Encoding.list edgeCodec).encode state.2).length≤20*K^2 :=
    prefixBound.2.trans squareBound
  have following := Executable.mergeMessages_prefix_encoded_polynomial initial (visited++[message]) messages
    ⟨remaining,by simpa only [List.append_assoc,List.singleton_append] using partition⟩
  dsimp only at following
  have nextEq : (visited++[message]).foldl Executable.mergeMessage initial=
      Executable.mergeMessage state message := by
    simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,state]
  rw [nextEq] at following
  have nextEdge : ((Encoding.list edgeCodec).encode (Executable.mergeMessage state message).2).length≤20*K^2 :=
    following.2.trans squareBound
  have sourceBound : (Encoding.sequence messageCodec (message::remaining)++suffix).length≤ K := by
    have full : (Encoding.sequence messageCodec messages).length=
        (Encoding.sequence messageCodec visited).length+
          (Encoding.sequence messageCodec (message::remaining)).length := by
      rw [←partition]
      simp only [Encoding.sequence_length,List.map_append,List.sum_append]
    dsimp only [K,messagesBase]
    rw [List.length_append]
    omega
  have messageBound : (messageCodec.encode message).length≤ K := by
    simp only [Encoding.sequence,List.length_append] at sourceBound
    omega
  have nodeBound := (Executable.message_fields_length message).trans messageBound
  have imported := (Executable.importVista_encoded_polynomial state.1 message.1).2
  have mapBase : ((Encoding.array Encoding.node).encode state.1).length+
      ((Encoding.array Encoding.node).encode message.1.nodes).length+1≤22*K^2 := by omega
  have mappingBound : ((Encoding.array Encoding.natural).encode
      (Executable.importVista state.1 message.1).2).length≤ cap := by
    have bounded := imported.trans (Nat.mul_le_mul_left 10 (Nat.pow_le_pow_left mapBase 2))
    change _ ≤ 10000*K^4
    nlinarith only [bounded,show (22*K^2)^2=484*K^4 by ring]
  have bounded := messageStepBudget_cap state message _ cap capPositive
    (poolBound.trans (by dsimp only [cap];omega))
    (messageBound.trans (by dsimp only [cap];omega))
    (sourceBound.trans (by dsimp only [cap];omega))
    (edgeBound.trans (by dsimp only [cap];omega)) mappingBound
    (nextEdge.trans (by dsimp only [cap];omega))
  calc
    _ ≤ messageStepCoefficient*cap^15 := bounded
    _ = messageStepCoefficient*10000^15*K^60 := by dsimp only [cap];ring
theorem messageLoopBudget_suffix_bound (initial : Executable.MergeState)
    (messages visited remaining : List (Executable.Vista×Nat)) (suffix : List Bool)
    (partition : visited++remaining=messages) :
    messageLoopBudget (visited.foldl Executable.mergeMessage initial) remaining suffix ≤
      remaining.length*(messageStepCoefficient*10000^15*(messagesBase initial messages suffix)^60+2)+1 := by
  induction remaining generalizing visited with
  | nil => simp [messageLoopBudget]
  | cons message remaining ih =>
    have first := messageStepBudget_prefix initial messages visited remaining message suffix partition
    have tail := ih (visited++[message])
      (by simpa only [List.append_assoc,List.singleton_append] using partition)
    have nextEq : (visited++[message]).foldl Executable.mergeMessage initial=
        Executable.mergeMessage (visited.foldl Executable.mergeMessage initial) message := by
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil]
    rw [nextEq] at tail
    dsimp only at first
    simp only [messageLoopBudget,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega
def messageLoopCoefficient : Nat := messageStepCoefficient*10000^15+3
theorem messageLoopBudget_polynomial (state : Executable.MergeState)
    (messages : List (Executable.Vista×Nat)) (suffix : List Bool) :
    messageLoopBudget state messages suffix ≤
      messageLoopCoefficient*(messagesBase state messages suffix)^61 := by
  have full := messageLoopBudget_suffix_bound state messages [] messages suffix rfl
  simp only [List.foldl_nil] at full
  let K := messagesBase state messages suffix
  have count : messages.length≤ K := by
    have bounded := Executable.message_count_length messages
    dsimp only [K,messagesBase,messageCodec,Executable.messageEncoding] at *
    omega
  have positive : 1≤ K := by dsimp only [K,messagesBase];omega
  have scaled := Nat.mul_le_mul_right (messageStepCoefficient*10000^15*K^60+2) count
  have linear : K≤ K^61 := Nat.le_self_pow (by decide) _
  have one : 1≤ K^61 := one_le_pow₀ positive
  change _ ≤ messageLoopCoefficient*K^61
  change messageLoopBudget state messages suffix ≤ messages.length*
    (messageStepCoefficient*10000^15*K^60+2)+1 at full
  dsimp only [messageLoopCoefficient]
  nlinarith only [full,scaled,linear,one,show K*K^60=K^61 by ring]
end Counting.StackMachine.DagUpdate.Receive
end
section
namespace Counting.StackMachine.DagUpdate.Raw
open EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
theorem inputWord_length (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) :
    (inputWord round leader degree old messages).length =
      2*round.size+2*degree.size+2*old.bottom.size+4+
      ((Encoding.array Encoding.node).encode old.nodes).length+
      ((Encoding.list Receive.messageCodec).encode messages).length := by
  simp only [inputWord, inputCodec, Encoding.product, Encoding.boolean, Encoding.vista,
    Encoding.transport, Encoding.array, List.length_append, List.length_cons,
    List.length_nil, Encoding.natural_length]
  omega
theorem natural_successor_size (value : Nat) : (value+1).size ≤ value.size+1 := by
  apply Nat.size_le.mpr
  have bound := Nat.lt_size_self value
  have positive : 0 < 2^value.size := Nat.two_pow_pos _
  rw [pow_succ]
  omega
theorem input_messagesBase (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) :
    Receive.messagesBase (old.nodes,[]) messages [] ≤
      (inputWord round leader degree old messages).length+1 := by
  rw [inputWord_length]
  simp only [Receive.messagesBase, edgeCodec, Encoding.list, Encoding.natural_length,
    Encoding.sequence, List.length_nil, Nat.size_zero, Nat.mul_zero, Nat.zero_add,
    Nat.add_zero, List.length_append]
  omega
theorem merged_encoded_bound (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) :
    let K := (inputWord round leader degree old messages).length+1
    let merged := messages.foldl Executable.mergeMessage (old.nodes,[])
    ((Encoding.array Encoding.node).encode merged.1).length ≤ 20*K^2 ∧
      ((Encoding.list edgeCodec).encode merged.2).length ≤ 20*K^2 := by
  have bounds := Executable.mergeMessages_encoded_polynomial (old.nodes,[]) messages
  have base := input_messagesBase round leader degree old messages
  have scaling := Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left base 2)
  exact ⟨bounds.1.trans scaling, bounds.2.trans scaling⟩
theorem newNode_encoded_length (round bottom : Nat) (leader : Bool) (degree : Nat)
    (edges : List (Nat×Nat)) :
    (Encoding.node.encode (newNode round bottom leader degree edges)).length =
      2*(round+1).size+2*(bottom+1).size+2*degree.size+4+
      ((Encoding.list edgeCodec).encode edges).length := by
  simp only [edgeCodec, newNode, Encoding.node, Encoding.transport, Encoding.nodeFields, Encoding.product,
    Encoding.optionalNatural, Option.map_some, Option.getD_some, Encoding.boolean,
    List.length_append, List.length_cons, List.length_nil, Encoding.natural_length]
  omega
theorem newNode_encoded_bound (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) :
    let K := (inputWord round leader degree old messages).length+1
    let merged := messages.foldl Executable.mergeMessage (old.nodes,[])
    (Encoding.node.encode (newNode round old.bottom leader degree merged.2)).length ≤ 40*K^2 := by
  let K := (inputWord round leader degree old messages).length+1
  have edges := (merged_encoded_bound round leader degree old messages).2
  have length := inputWord_length round leader degree old messages
  have nextRound := natural_successor_size round
  have nextBottom := natural_successor_size old.bottom
  have positive : 1 ≤ K := by dsimp [K]; omega
  have square : K ≤ K^2 := Nat.le_self_pow (by decide) _
  change _ ≤ 40*K^2
  rw [newNode_encoded_length]
  change _ ≤ 20*K^2 at edges
  have metadata : 2*round.size+2*old.bottom.size+2*degree.size+4 ≤ K := by dsimp [K]; omega
  omega
theorem prepareBudget_polynomial (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) :
    prepareBudget round degree old messages ≤
      (DagParser.nodes.coefficient+100)*((inputWord round leader degree old messages).length+1)^4 := by
  let K := (inputWord round leader degree old messages).length+1
  let P := ((Encoding.array Encoding.node).encode old.nodes).length
  let R := ((Encoding.list Receive.messageCodec).encode messages).length
  have length := inputWord_length round leader degree old messages
  have tailLength : (Encoding.vista.encode old++(Encoding.list Receive.messageCodec).encode messages).length =
      P+2*old.bottom.size+1+R := by
    simp only [P, R, Encoding.vista, Encoding.transport, Encoding.product, Encoding.array,
      List.length_append, Encoding.natural_length]
    omega
  have tailBound : P+2*old.bottom.size+1+R+1 ≤ K := by dsimp [P,R,K] at *; omega
  have parser : Complexity.polynomial DagParser.nodes.coefficient DagParser.nodes.exponent
      (Encoding.vista.encode old++(Encoding.list Receive.messageCodec).encode messages).length ≤
      DagParser.nodes.coefficient*K^4 := by
    change DagParser.nodes.coefficient*(_+1)^4 ≤ _
    rw [tailLength]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left tailBound 4)
  have linear : K ≤ K^4 := Nat.le_self_pow (by decide) _
  have overhead : 5*round.size+5*degree.size+2*P+5*old.bottom.size+6*R+23 ≤ 100*K := by
    dsimp [P,R,K] at *
    omega
  change _ ≤ (DagParser.nodes.coefficient+100)*K^4
  unfold prepareBudget
  simp only [Encoding.bits_length]
  dsimp only [P,R] at overhead
  nlinarith only [parser,overhead,linear]
theorem assembleBudget_polynomial (round : Nat) (leader : Bool) (degree : Nat) (old : Executable.Vista)
    (messages : List (Executable.Vista×Nat)) :
    let merged := messages.foldl Executable.mergeMessage (old.nodes,[])
    assembleBudget round old.bottom leader degree merged.2 ≤
      300*((inputWord round leader degree old messages).length+1)^2 := by
  let K := (inputWord round leader degree old messages).length+1
  have length := inputWord_length round leader degree old messages
  have edges := (merged_encoded_bound round leader degree old messages).2
  have node := newNode_encoded_bound round leader degree old messages
  have nextRound := natural_successor_size round
  have nextBottom := natural_successor_size old.bottom
  have positive : 1 ≤ K := by dsimp [K]; omega
  have square : K ≤ K^2 := Nat.le_self_pow (by decide) _
  have metadata : round.size+old.bottom.size+degree.size ≤ K := by dsimp [K]; omega
  change _ ≤ 300*K^2
  change _ ≤ 20*K^2 at edges
  change _ ≤ 40*K^2 at node
  unfold assembleBudget
  simp only [edgeCodec,newNode,NodeMap.parentNumber,Option.map_some,Option.getD_some,Encoding.bits_length] at *
  omega
theorem intern_encoded_length (pool : Array Executable.Node) (node : Executable.Node) :
    ((Encoding.array Encoding.node).encode (Executable.intern pool node).1).length ≤
      ((Encoding.array Encoding.node).encode pool).length+(Encoding.node.encode node).length+2 := by
  unfold Executable.intern
  split
  · dsimp only
    omega
  · have next := natural_successor_size pool.size
    simp only [Encoding.array_length,Array.size_push,Array.toList_push,List.map_append,
      List.sum_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    omega
def finishCoefficient : Nat := 8000*61^4+1000
theorem finishBudget_cap (pool : Array Executable.Node) (node : Executable.Node) (K : Nat)
    (positive : 1 ≤ K)
    (poolBound : ((Encoding.array Encoding.node).encode pool).length ≤ 20*K^2)
    (nodeBound : (Encoding.node.encode node).length ≤ 40*K^2) :
    finishBudget pool node ≤ finishCoefficient*K^8 := by
  let P := ((Encoding.array Encoding.node).encode pool).length
  let Q := (Encoding.node.encode node).length
  have result := intern_encoded_length pool node
  have index : (Executable.intern pool node).2.size ≤ P+1 := by
    have bound := Executable.intern_index_lt pool node
    have capacity := Executable.intern_size_le_succ pool node
    have count := Encoding.array_size_le_length Encoding.node pool
      (fun node _ => Encoding.node_positive_length node)
    have size : (Executable.intern pool node).2.size ≤ (Executable.intern pool node).2 :=
      Nat.size_le.mpr Nat.lt_two_pow_self
    dsimp [P]
    omega
  have one : 1 ≤ K^2 := one_le_pow₀ positive
  have scale : P+Q+1 ≤ 61*K^2 := by dsimp [P,Q]; omega
  have fourth := Nat.mul_le_mul_left 8000 (Nat.pow_le_pow_left scale 4)
  have fourthEq : 8000*(61*K^2)^4 = 8000*61^4*K^8 := by ring
  rw [fourthEq] at fourth
  have square : K^2 ≤ K^8 := Nat.pow_le_pow_right positive (by decide)
  unfold finishBudget
  simp only [Encoding.bits_length]
  change 8000*(P+Q+1)^4+7*P+Q+5*(Executable.intern pool node).2.size+
    6*((Encoding.array Encoding.node).encode (Executable.intern pool node).1).length+22 ≤ _
  change P ≤ 20*K^2 at poolBound
  change Q ≤ 40*K^2 at nodeBound
  change _ ≤ P+Q+2 at result
  unfold finishCoefficient
  nlinarith only [fourth,square,poolBound,nodeBound,result,index,one]
end Counting.StackMachine.DagUpdate.Raw
end
section
namespace Counting.StackMachine.DagUpdate.Raw
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def completeCoefficient : Nat :=
  Receive.messageLoopCoefficient+DagParser.nodes.coefficient+8000*61^4+5000
theorem completeBudget_polynomial (round : Nat) (leader : Bool) (degree : Nat)
    (old : Executable.Vista) (messages : List (Executable.Vista×Nat)) :
    completeBudget round leader degree old messages ≤
      completeCoefficient*((inputWord round leader degree old messages).length+1)^61 := by
  let K := (inputWord round leader degree old messages).length+1
  let merged := messages.foldl Executable.mergeMessage (old.nodes,[])
  let node := newNode round old.bottom leader degree merged.2
  have positive : 1 ≤ K := by dsimp [K]; omega
  have base := input_messagesBase round leader degree old messages
  have loopLimit := (Receive.messageLoopBudget_polynomial (old.nodes,[]) messages []).trans
    (Nat.mul_le_mul_left Receive.messageLoopCoefficient (Nat.pow_le_pow_left base 61))
  have poolLimit := (merged_encoded_bound round leader degree old messages).1
  have nodeLimit := newNode_encoded_bound round leader degree old messages
  have finishLimit := finishBudget_cap merged.1 node K positive poolLimit nodeLimit
  have assembleLimit := assembleBudget_polynomial round leader degree old messages
  have prepareLimit := prepareBudget_polynomial round leader degree old messages
  have length := inputWord_length round leader degree old messages
  have headerBase : ((Encoding.list Receive.messageCodec).encode messages).length+1 ≤ K := by
    dsimp [K]; omega
  have headerLimit := Nat.mul_le_mul_left 1820 (Nat.pow_le_pow_left headerBase 3)
  have second : K^2 ≤ K^61 := Nat.pow_le_pow_right positive (by decide)
  have third : K^3 ≤ K^61 := Nat.pow_le_pow_right positive (by decide)
  have fourth : K^4 ≤ K^61 := Nat.pow_le_pow_right positive (by decide)
  have eighth : K^8 ≤ K^61 := Nat.pow_le_pow_right positive (by decide)
  have one : 1 ≤ K^61 := one_le_pow₀ positive
  have preparing := prepareLimit.trans (Nat.mul_le_mul_left (DagParser.nodes.coefficient+100) fourth)
  have assembling := assembleLimit.trans (Nat.mul_le_mul_left 300 second)
  have finishing := finishLimit.trans (Nat.mul_le_mul_left finishCoefficient eighth)
  have header := headerLimit.trans (Nat.mul_le_mul_left 1820 third)
  change _ ≤ completeCoefficient*K^61
  unfold completeBudget
  change prepareBudget round degree old messages+
    1820*(((Encoding.list Receive.messageCodec).encode messages).length+1)^3+
    Receive.messageLoopBudget (old.nodes,[]) messages []+
    assembleBudget round old.bottom leader degree merged.2+finishBudget merged.1 node+4 ≤ _
  change Receive.messageLoopBudget (old.nodes,[]) messages [] ≤ Receive.messageLoopCoefficient*K^61 at loopLimit
  unfold completeCoefficient finishCoefficient at *
  nlinarith only [preparing,assembling,finishing,header,loopLimit,one]
theorem complete_polynomial (round : Nat) (leader : Bool) (degree : Nat)
    (old : Executable.Vista) (messages : List (Executable.Vista×Nat)) :
    ∃ time ≤ completeCoefficient*((inputWord round leader degree old messages).length+1)^61,
      Executes complete (inputStore 94 (inputWord round leader degree old messages)) time
        (outputStore 94 (Encoding.vista.encode (updated round leader degree old messages))) := by
  obtain ⟨time,bound,run⟩ := complete_executes round leader degree old messages
  exact ⟨time,bound.trans (completeBudget_polynomial round leader degree old messages),run⟩
end Counting.StackMachine.DagUpdate.Raw
end
section
namespace Counting.StackMachine.ProtocolUpdate
open Routine EncodingPrograms NetworkComplement
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
abbrev Input := Executable.Vista × List (Executable.Vista×Nat) × Nat
def inputCodec : Encoding.Codec Input := Encoding.product (Encoding.framed Encoding.vista)
  (Encoding.product (Encoding.framed (Encoding.list DagUpdate.Receive.messageCodec)) Encoding.natural)
def inputWord (old : Executable.Vista) (messages : List (Executable.Vista×Nat)) (degree : Nat) : List Bool :=
  inputCodec.encode (old,messages,degree)
theorem inputWord_eq (old : Executable.Vista) (messages : List (Executable.Vista×Nat)) (degree : Nat) :
    inputWord old messages degree = Encoding.frame (Encoding.vista.encode old)++
      Encoding.frame ((Encoding.list DagUpdate.Receive.messageCodec).encode messages)++Encoding.natural.encode degree := by
  simp only [inputWord,inputCodec,Encoding.product,Encoding.framed,List.append_assoc]
def preparedData (old : Executable.Vista) (messages : List (Executable.Vista×Nat)) (degree : Nat) : Fin 30→List Bool :=
  fun r=>if r=0 then Encoding.vista.encode old
    else if r=1 then (Encoding.list DagUpdate.Receive.messageCodec).encode messages
    else if r=2 then Encoding.natural.encode degree else []
def prepare : Routine 158 := sequence (ofProgram (unframeProgram 157 0 130 1))
  (sequence (ofProgram (unframeProgram 157 0 131 1)) (move 157 0 132 1))
theorem prepare_executes (old : Executable.Vista) (messages : List (Executable.Vista×Nat)) (degree : Nat) :
    ∃time≤10*(inputWord old messages degree).length+10,
      Executes prepare (inputStore 158 (inputWord old messages degree)) time
        (file (preparedData old messages degree)) := by
  let V:=Encoding.vista.encode old
  let M:=(Encoding.list DagUpdate.Receive.messageCodec).encode messages
  let D:=Encoding.natural.encode degree
  let initial:=inputStore 158 (inputWord old messages degree)
  have a:=unframe_canonical_executes 157 (0:Fin 160) 130 1 (by decide) (by decide) (by decide)
    initial V (Encoding.frame M++D) (by simp [initial,inputStore,inputWord_eq,V,M,D,List.append_assoc]) (by simp [initial,inputStore])
  rw [show initial 130=[] by simp [initial,inputStore],List.append_nil] at a
  let first:=Function.update (Function.update initial 0 (Encoding.frame M++D)) 130 V
  have b:=unframe_canonical_executes 157 (0:Fin 160) 131 1 (by decide) (by decide) (by decide)
    first M D (by simp [first]) (by simp [first,initial,inputStore])
  rw [show first 131=[] by simp [first,initial,inputStore],List.append_nil] at b
  let second:=Function.update (Function.update first 0 D) 131 M
  have c:=move_executes 157 (0:Fin 160) 132 1 (by decide) (by decide) (by decide)
    second (by simp [second,first,initial,inputStore])
  rw [show second 0=D by simp [second],show second 132=[] by simp [second,first,initial,inputStore],List.append_nil] at c
  have final : Function.update (Function.update second 132 D) 0 []=file (preparedData old messages degree) := by
    funext r
    fin_cases r <;> simp [second,first,initial,inputStore,file,preparedData,V,M,D]
  rw [final] at c
  have length : (inputWord old messages degree).length=2*V.length+2*M.length+D.length+2 := by
    simp only [inputWord_eq,List.length_append,Encoding.frame_length,V,M,D]
    omega
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  omega
def metadata : Routine 158 := call ProtocolBottom.complete (by decide) 0 3
theorem metadata_executes (old : Executable.Vista) (messages : List (Executable.Vista×Nat)) (degree : Nat)
    (valid : old.valid=true) :
    ∃time≤1000040*((Encoding.vista.encode old).length+1)^4,
      Executes metadata (file (preparedData old messages degree)) time
        (file (Function.update (preparedData old messages degree) 3 (ProtocolBottom.outputWord old))) := by
  obtain ⟨time,bounded,run⟩:=ProtocolBottom.complete_executes old valid
  have called:=call_executes ProtocolBottom.complete (by decide) (preparedData old messages degree) 0 3
    (by simp [preparedData]) (ProtocolBottom.outputWord old) time run
  have nodeBound:=Encoding.nodeBits_le_vista old old.bottom (RealizabilityVerifier.bottom_inside old valid)
  have outputBound:(ProtocolBottom.outputWord old).length≤3*((Encoding.vista.encode old).length+1) := by
    simp only [ProtocolBottom.outputWord,List.length_append,List.length_singleton,Encoding.natural_length]
    unfold Encoding.nodeBits at nodeBound
    omega
  have linear:(Encoding.vista.encode old).length+1≤((Encoding.vista.encode old).length+1)^4:=
    Nat.le_self_pow (by decide) _
  refine ⟨_,?_,called⟩
  simp only [preparedData,↓reduceIte] at *
  omega
def assemble : Routine 158 := sequence (copyExternal 1 4)
  (sequence (copyExternal 0 4) (sequence (copyExternal 2 4) (copyExternal 3 4)))
theorem assemble_executes (data : Fin 30→List Bool) (empty : data 4=[]) :
    Executes assemble (file data)
      (5*((data 1).length+(data 0).length+(data 2).length+(data 3).length)+11)
      (file (Function.update data 4 (data 3++data 2++data 0++data 1))) := by
  have a:=copyExternal_executes data 1 4 (by decide)
  rw [empty,List.append_nil] at a
  let d1:=Function.update data 4 (data 1)
  have b:=copyExternal_executes d1 0 4 (by decide)
  simp only [d1,Function.update_of_ne (by decide : (0:Fin 30)≠4),Function.update_self] at b
  let d2:=Function.update d1 4 (data 0++data 1)
  have c:=copyExternal_executes d2 2 4 (by decide)
  simp only [d2,d1,Function.update_of_ne (by decide : (2:Fin 30)≠4),Function.update_self] at c
  let d3:=Function.update d2 4 (data 2++(data 0++data 1))
  have d:=copyExternal_executes d3 3 4 (by decide)
  simp only [d3,d2,d1,Function.update_of_ne (by decide : (3:Fin 30)≠4),Function.update_self] at d
  have final : Function.update d3 4 (data 3++(data 2++(data 0++data 1)))=
      Function.update data 4 (data 3++data 2++data 0++data 1) := by
    simp only [d3,d2,d1,Function.update_idem,List.append_assoc]
  rw [final] at d
  have run:=a.sequence (b.sequence (c.sequence d))
  simpa only [assemble,show 5*(data 1).length+2+1+(5*(data 0).length+2+1+
    (5*(data 2).length+2+1+(5*(data 3).length+2)))=
    5*((data 1).length+(data 0).length+(data 2).length+(data 3).length)+11 by omega] using run
end Counting.StackMachine.ProtocolUpdate
end
section
namespace Counting.StackMachine.ProtocolUpdate
open Routine Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def rawWord (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) : List Bool :=
  DagUpdate.Raw.inputWord (old.node old.bottom).level (old.node old.bottom).leader degree old messages
theorem rawWord_eq (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) :
    rawWord old messages degree=ProtocolBottom.outputWord old++Encoding.natural.encode degree++
      Encoding.vista.encode old++(Encoding.list DagUpdate.Receive.messageCodec).encode messages := by
  simp only [rawWord,DagUpdate.Raw.inputWord,DagUpdate.Raw.inputCodec,Encoding.product,
    ProtocolBottom.outputWord,Encoding.boolean,List.append_assoc]
theorem rawWord_length (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) (valid : old.valid=true) :
    (rawWord old messages degree).length+1≤4*((inputWord old messages degree).length+1) := by
  have nodeBound:=Encoding.nodeBits_le_vista old old.bottom (RealizabilityVerifier.bottom_inside old valid)
  have bottomBound:(ProtocolBottom.outputWord old).length≤3*((Encoding.vista.encode old).length+1) := by
    simp only [ProtocolBottom.outputWord,List.length_append,List.length_singleton,Encoding.natural_length]
    unfold Encoding.nodeBits at nodeBound
    omega
  simp only [rawWord_eq,inputWord_eq,List.length_append,Encoding.frame_length] at *
  omega
theorem updated_encoding_length (round : Nat) (leader : Bool) (degree : Nat) (old : Vista)
    (messages : List (Vista×Nat)) :
    (Encoding.vista.encode (DagUpdate.Raw.updated round leader degree old messages)).length≤
      110*((DagUpdate.Raw.inputWord round leader degree old messages).length+1)^2 := by
  let K:=(DagUpdate.Raw.inputWord round leader degree old messages).length+1
  let pool:=(messages.foldl mergeMessage (old.nodes,[])).1
  let node:=DagUpdate.Raw.newNode round old.bottom leader degree (messages.foldl mergeMessage (old.nodes,[])).2
  let result:=intern pool node
  have poolBound:= (DagUpdate.Raw.merged_encoded_bound round leader degree old messages).1
  have nodeBound:= DagUpdate.Raw.newNode_encoded_bound round leader degree old messages
  change ((Encoding.array Encoding.node).encode pool).length≤20*K^2 at poolBound
  change (Encoding.node.encode node).length≤40*K^2 at nodeBound
  have nodesBound:=DagUpdate.Raw.intern_encoded_length pool node
  have indexBound:result.2.size≤((Encoding.array Encoding.node).encode pool).length+1 := by
    have index:=intern_index_lt pool node
    have capacity:=intern_size_le_succ pool node
    have count:=Encoding.array_size_le_length Encoding.node pool (fun node _=>Encoding.node_positive_length node)
    have bits:result.2.size≤ result.2:=Nat.size_le.mpr Nat.lt_two_pow_self
    change result.2<(intern pool node).1.size at index
    omega
  have positive:1≤ K^2 := by dsimp [K];exact Nat.one_le_pow' _ _
  change (Encoding.vista.encode (⟨result.1,result.2⟩:Vista)).length≤110*K^2
  simp only [Encoding.vista,Encoding.transport,Encoding.product,List.length_append,Encoding.natural_length]
  change ((Encoding.array Encoding.node).encode result.1).length+ (2*result.2.size+1)≤110*K^2
  change ((Encoding.array Encoding.node).encode result.1).length≤
    ((Encoding.array Encoding.node).encode pool).length+(Encoding.node.encode node).length+2 at nodesBound
  omega
theorem rawUpdate_encoding_length (old : Vista) (messages : List (Vista×Nat)) (degree : Nat)
    (valid : old.valid=true)
    (received : ∀m∈messages,m.1.valid=true ∧ (m.1.node m.1.bottom).level=(old.node old.bottom).level) :
    (Encoding.vista.encode (rawUpdate old messages degree)).length≤
      1760*((inputWord old messages degree).length+1)^2 := by
  have bound:=updated_encoding_length (old.node old.bottom).level (old.node old.bottom).leader degree old messages
  rw [DagUpdate.Raw.updated_eq_rawUpdate _ _ _ _ _ valid rfl rfl received] at bound
  have squared:=Nat.pow_le_pow_left (rawWord_length old messages degree valid) 2
  have scaled:=Nat.mul_le_mul_left 110 squared
  rw [Nat.mul_pow] at scaled
  change _≤110*(4^2*((inputWord old messages degree).length+1)^2) at scaled
  rw [←Nat.mul_assoc,show 110*4^2=1760 by norm_num] at scaled
  exact bound.trans scaled
end Counting.StackMachine.ProtocolUpdate
end
section
namespace Counting.StackMachine.ProtocolUpdate
open Routine NetworkComplement Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
def metadataData (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) : Fin 30→List Bool :=
  Function.update (preparedData old messages degree) 3 (ProtocolBottom.outputWord old)
def assembledData (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) : Fin 30→List Bool :=
  Function.update (metadataData old messages degree) 4 (rawWord old messages degree)
def rawData (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) : Fin 30→List Bool :=
  Function.update (assembledData old messages degree) 5 (Encoding.vista.encode (rawUpdate old messages degree))
def rawCall : Routine 158 := call DagUpdate.Raw.complete (by decide) 4 5
def rawStage : Routine 158 := sequence metadata (sequence assemble rawCall)
def rawStageCoefficient : Nat := DagUpdate.Raw.completeCoefficient*4^61+1200000
theorem assemble_metadata (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) :
    Executes assemble (file (metadataData old messages degree))
      (5*(rawWord old messages degree).length+11) (file (assembledData old messages degree)) := by
  have run:=assemble_executes (metadataData old messages degree) (by simp [metadataData,preparedData])
  have h0:metadataData old messages degree 0=Encoding.vista.encode old := by simp [metadataData,preparedData]
  have h1:metadataData old messages degree 1=(Encoding.list DagUpdate.Receive.messageCodec).encode messages := by simp [metadataData,preparedData]
  have h2:metadataData old messages degree 2=Encoding.natural.encode degree := by simp [metadataData,preparedData]
  have h3:metadataData old messages degree 3=ProtocolBottom.outputWord old := by simp [metadataData]
  rw [h0,h1,h2,h3] at run
  simpa only [assembledData,rawWord_eq,List.length_append,List.append_assoc,
    Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using run
theorem rawStage_executes (old : Vista) (messages : List (Vista×Nat)) (degree : Nat)
    (valid : old.valid=true)
    (received : ∀m∈messages,m.1.valid=true ∧ (m.1.node m.1.bottom).level=(old.node old.bottom).level) :
    ∃time≤ rawStageCoefficient*((inputWord old messages degree).length+1)^61,
      Executes rawStage (file (preparedData old messages degree)) time (file (rawData old messages degree)) := by
  obtain ⟨tm,bm,rm⟩:=metadata_executes old messages degree valid
  have ra:=assemble_metadata old messages degree
  obtain ⟨tr,br,rr⟩:=DagUpdate.Raw.complete_polynomial (old.node old.bottom).level
    (old.node old.bottom).leader degree old messages
  rw [DagUpdate.Raw.updated_eq_rawUpdate _ _ _ _ _ valid rfl rfl received] at rr
  have rawAt : assembledData old messages degree 4=rawWord old messages degree := by simp [assembledData]
  have rr' : Executes DagUpdate.Raw.complete (inputStore 94 (assembledData old messages degree 4)) tr
      (outputStore 94 (Encoding.vista.encode (rawUpdate old messages degree))) := by
    simpa only [rawAt,rawWord] using rr
  have called:=call_executes DagUpdate.Raw.complete (by decide) (assembledData old messages degree) 4 5
    (by simp [assembledData,metadataData,preparedData]) _ tr rr'
  rw [rawAt] at called
  let N:=(inputWord old messages degree).length+1
  have positive:1≤ N:=by dsimp [N];omega
  have oldBound:(Encoding.vista.encode old).length+1≤ N := by
    simp only [N,inputWord_eq,List.length_append,Encoding.frame_length];omega
  have metaBound:=bm.trans (Nat.mul_le_mul_left 1000040 (Nat.pow_le_pow_left oldBound 4))
  have rawBase:=rawWord_length old messages degree valid
  have rawPower:=Nat.pow_le_pow_left rawBase 61
  rw [Nat.mul_pow] at rawPower
  have rawBound : tr≤(DagUpdate.Raw.completeCoefficient*4^61)*N^61 := by
    change tr≤ DagUpdate.Raw.completeCoefficient*((rawWord old messages degree).length+1)^61 at br
    exact br.trans (by simpa only [Nat.mul_assoc] using Nat.mul_le_mul_left DagUpdate.Raw.completeCoefficient rawPower)
  have outputBound:=rawUpdate_encoding_length old messages degree valid received
  have linear:N≤ N^61:=Nat.le_self_pow (by decide) _
  have square:N^2≤ N^61:=Nat.pow_le_pow_right positive (by decide)
  have fourth:N^4≤ N^61:=Nat.pow_le_pow_right positive (by decide)
  have one:1≤ N^61:=one_le_pow₀ positive
  have metaRaised:=metaBound.trans (Nat.mul_le_mul_left 1000040 fourth)
  have outputRaised:=outputBound.trans (Nat.mul_le_mul_left 1760 square)
  have inputRaised:(rawWord old messages degree).length≤4*N^61 := by
    have scaled:=Nat.mul_le_mul_left 4 linear
    change (rawWord old messages degree).length+1≤4*N at rawBase
    omega
  have run:=rm.sequence (ra.sequence called)
  refine ⟨_,?_,run⟩
  change tm+1+(5*(rawWord old messages degree).length+11+1+
    (5*(rawWord old messages degree).length+6*(Encoding.vista.encode (rawUpdate old messages degree)).length+tr+8))≤
      (DagUpdate.Raw.completeCoefficient*4^61+1200000)*N^61
  rw [Nat.add_mul]
  omega
end Counting.StackMachine.ProtocolUpdate
end
section
namespace Counting.StackMachine.ProtocolUpdate
open Routine NetworkComplement Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
theorem output_length_of_execution {registers : Nat} (routine : Routine registers)
    (input output : List Bool) (time : Nat)
    (run : Executes routine (inputStore registers input) time (outputStore registers output)) :
    output.length ≤ input.length+time := by
  obtain ⟨last,ran,_,stored⟩:=run
  have bound:=run_dataLength (initial routine.program input) last time ran
  rw [initial_dataLength] at bound
  have component:(last.store 1).length≤ last.dataLength:=
    Finset.single_le_sum (f:=fun r=>(last.store r).length) (fun _ _=>Nat.zero_le _) (Finset.mem_univ 1)
  rw [stored] at component
  simpa only [outputStore,↓reduceIte] using component.trans bound
def canonicalData (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) : Fin 30→List Bool :=
  Function.update (rawData old messages degree) 6
    (Encoding.vista.encode (canonicalize (rawUpdate old messages degree)))
def canonicalCall : Routine 158 := call DagUpdate.Canonical.completeCanonical (by decide) 5 6
def canonicalCallCoefficient : Nat := 7*DagUpdate.Canonical.completeCanonicalCoefficient+30
theorem canonicalCall_executes (old : Vista) (messages : List (Vista×Nat)) (degree : Nat)
    (valid : old.valid=true)
    (received : ∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧
      (m.1.node m.1.bottom).level=(old.node old.bottom).level) :
    ∃time≤ canonicalCallCoefficient*((Encoding.vista.encode (rawUpdate old messages degree)).length+1)^136,
      Executes canonicalCall (file (rawData old messages degree)) time (file (canonicalData old messages degree)) ∧
      (Encoding.vista.encode (canonicalize (rawUpdate old messages degree))).length≤
        (DagUpdate.Canonical.completeCanonicalCoefficient+1)*
          ((Encoding.vista.encode (rawUpdate old messages degree)).length+1)^136 := by
  let source:=rawUpdate old messages degree
  have good:=rawUpdate_valid old messages degree valid received
  have nonempty:0 < source.nodes.size := Nat.zero_lt_of_lt (rawUpdate_bottom_lt old messages degree)
  obtain ⟨time,bound,run⟩:=DagUpdate.Canonical.completeCanonical_executes source
    (nodesValid_of_valid source good) nonempty
  have length:=output_length_of_execution DagUpdate.Canonical.completeCanonical _ _ time run
  have rawAt:rawData old messages degree 5=Encoding.vista.encode source := by simp [rawData,source]
  have run' : Executes DagUpdate.Canonical.completeCanonical (inputStore 128 (rawData old messages degree 5)) time
      (outputStore 128 (Encoding.vista.encode (canonicalize source))) := by simpa only [rawAt] using run
  have called:=call_executes DagUpdate.Canonical.completeCanonical (by decide) (rawData old messages degree) 5 6
    (by simp [rawData,assembledData,metadataData,preparedData]) _ time run'
  rw [rawAt] at called
  have linear:(Encoding.vista.encode source).length+1≤((Encoding.vista.encode source).length+1)^136:=
    Nat.le_self_pow (by decide) _
  have outBound:(Encoding.vista.encode (canonicalize source)).length≤
      (DagUpdate.Canonical.completeCanonicalCoefficient+1)*((Encoding.vista.encode source).length+1)^136 := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  refine ⟨_,?_,called,outBound⟩
  change _≤(7*DagUpdate.Canonical.completeCanonicalCoefficient+30)*((Encoding.vista.encode source).length+1)^136
  rw [Nat.add_mul, Nat.mul_assoc]
  omega
def finish : Routine 158 := sequence
  (ofProgram (ListPrograms.copyProgram 157 (context 6) 1 0)) (pushBit 1 true)
def outputWord (output : Option Vista) : List Bool := (Encoding.optional Encoding.vista).encode output
theorem finish_executes (data : Fin 30→List Bool) (vista : Vista) (value : data 6=Encoding.vista.encode vista) :
    ∃output,Executes finish (file data) (5*(Encoding.vista.encode vista).length+4) output ∧
      output 1=outputWord (some vista) := by
  have copy:=copy_executes 157 (context 6) 1 0
    (context_ne_local 6 1 (by decide)) (context_ne_local 6 0 (by decide)) (by decide) (file data) (by simp)
  rw [file_context,value,show file data 1=[] by simp,List.append_nil] at copy
  let copied:=Function.update (file data) 1 (Encoding.vista.encode vista)
  have tag:=pushBit_executes (1:Fin 160) true copied
  rw [show copied 1=Encoding.vista.encode vista by simp [copied]] at tag
  refine ⟨Function.update copied 1 (true::Encoding.vista.encode vista),?_,?_⟩
  · simpa only [finish,show 5*(Encoding.vista.encode vista).length+2+1+1=
      5*(Encoding.vista.encode vista).length+4 by omega] using copy.sequence tag
  · simp [outputWord,Encoding.optional]
end Counting.StackMachine.ProtocolUpdate
end
section
namespace Counting.StackMachine.ProtocolUpdate
open Routine NetworkComplement Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
def completeRaw : Routine 158 := sequence prepare (sequence rawStage (sequence canonicalCall finish))
def completeRawCoefficient : Nat := rawStageCoefficient+
  (12*DagUpdate.Canonical.completeCanonicalCoefficient+40)*1761^136+100
private theorem cost_arithmetic (R C P S N a b c output : Nat) (linear : N≤ S) (positive : 1≤ S)
    (first : a≤10*N) (raw : b≤ R*S) (canonical : c≤(7*C+30)*P*S)
    (encoded : output≤(C+1)*P*S) :
    a+1+(b+1+(c+1+(5*output+4)))≤(R+(12*C+40)*P+100)*S := by
  simp only [Nat.add_mul,Nat.mul_assoc] at *
  omega
private theorem cleanup_cost (C N S : Nat) (linear : N+1≤ S) :
    161*(C*S+N+3)≤161*(C+4)*S := by
  simp only [Nat.add_mul,Nat.mul_add,Nat.mul_assoc] at *
  omega
theorem completeRaw_executes (old : Vista) (messages : List (Vista×Nat)) (degree : Nat)
    (valid : old.valid=true)
    (received : ∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧
      (m.1.node m.1.bottom).level=(old.node old.bottom).level) :
    ∃time output,time≤ completeRawCoefficient*((inputWord old messages degree).length+1)^272 ∧
      Executes completeRaw (inputStore 158 (inputWord old messages degree)) time output ∧
      output 1=outputWord (updateVista? old messages degree) := by
  obtain ⟨tp,bp,rp⟩:=prepare_executes old messages degree
  obtain ⟨tr,br,rr⟩:=rawStage_executes old messages degree valid
    (fun m member=>⟨(received m member).1,(received m member).2.2⟩)
  obtain ⟨tc,bc,rc,outBound⟩:=canonicalCall_executes old messages degree valid received
  obtain ⟨output,rf,answer⟩:=finish_executes (canonicalData old messages degree)
    (canonicalize (rawUpdate old messages degree)) (by simp [canonicalData])
  have defined:=updateVista_defined old messages degree valid (by
    apply List.all_eq_true.mpr
    intro m member
    obtain ⟨good,positive,same⟩:=received m member
    simp [good,positive,same])
  rw [←defined] at answer
  let N:=(inputWord old messages degree).length+1
  have positive:1≤ N:=by dsimp [N];omega
  have rawLength:=rawUpdate_encoding_length old messages degree valid
    (fun m member=>⟨(received m member).1,(received m member).2.2⟩)
  have squarePositive:1≤ N^2:=one_le_pow₀ positive
  have base:(Encoding.vista.encode (rawUpdate old messages degree)).length+1≤1761*N^2 := by
    change _≤1760*N^2 at rawLength
    omega
  have powered:=Nat.pow_le_pow_left base 136
  rw [Nat.mul_pow,←Nat.pow_mul] at powered
  change ((Encoding.vista.encode (rawUpdate old messages degree)).length+1)^136≤1761^136*N^272 at powered
  have canonicalBound:tc≤(7*DagUpdate.Canonical.completeCanonicalCoefficient+30)*1761^136*N^272 := by
    exact bc.trans (by simpa only [canonicalCallCoefficient,Nat.mul_assoc] using
      Nat.mul_le_mul_left canonicalCallCoefficient powered)
  have encodedBound:(Encoding.vista.encode (canonicalize (rawUpdate old messages degree))).length≤
      (DagUpdate.Canonical.completeCanonicalCoefficient+1)*1761^136*N^272 := by
    exact outBound.trans (by simpa only [Nat.mul_assoc] using
      (Nat.mul_le_mul_left (DagUpdate.Canonical.completeCanonicalCoefficient+1) powered))
  have rawBound:=br.trans (Nat.mul_le_mul_left rawStageCoefficient
    (Nat.pow_le_pow_right positive (by decide : 61≤272)))
  have first:tp≤10*N := by dsimp [N];omega
  have total:=cost_arithmetic rawStageCoefficient DagUpdate.Canonical.completeCanonicalCoefficient
    (1761^136) (N^272) N tp tr tc _ (Nat.le_self_pow (by decide) _) (one_le_pow₀ positive)
    first rawBound canonicalBound encodedBound
  exact ⟨_,output,total,rp.sequence (rr.sequence (rc.sequence rf)),answer⟩
def complete : Routine 158 := isolate completeRaw
def completeCoefficient : Nat := 161*(completeRawCoefficient+4)
theorem complete_executes (old : Vista) (messages : List (Vista×Nat)) (degree : Nat)
    (valid : old.valid=true)
    (received : ∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧
      (m.1.node m.1.bottom).level=(old.node old.bottom).level) :
    ∃time≤ completeCoefficient*((inputWord old messages degree).length+1)^272,
      Executes complete (inputStore 158 (inputWord old messages degree)) time
        (outputStore 158 (outputWord (updateVista? old messages degree))) := by
  obtain ⟨steps,output,bounded,run,value⟩:=completeRaw_executes old messages degree valid received
  obtain ⟨last,ran,halted,stored⟩:=run
  have halts:∃time last,time≤ completeRawCoefficient*((inputWord old messages degree).length+1)^272 ∧
      HaltsAt completeRaw.program (inputWord old messages degree) time last ∧
      last.store 1=outputWord (updateVista? old messages degree) :=
    ⟨steps,last,bounded,⟨ran,halted⟩,by rw [stored];exact value⟩
  obtain ⟨time,bound,execution⟩:=isolate_halts completeRaw (inputWord old messages degree)
    (outputWord (updateVista? old messages degree)) _ halts
  have linear:(inputWord old messages degree).length+1≤((inputWord old messages degree).length+1)^272:=
    Nat.le_self_pow (by decide) _
  refine ⟨time,bound.trans ?_,execution⟩
  exact cleanup_cost completeRawCoefficient (inputWord old messages degree).length _ linear
end Counting.StackMachine.ProtocolUpdate
end
section
namespace Counting.StackMachine.ProtocolAdvance
open Routine Executable EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
abbrev prepareUpdate : Routine 254 := sequence (prependSaved 4)
  (sequence (prependSaved 3) (prependSaved 2))
theorem prepareUpdate_executes (leaders : Nat) (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) :
    ∃time≤ 20*((ProtocolUpdate.inputWord old messages degree).length+1),
      Executes prepareUpdate (file [] [] (metadata [] leaders old messages degree [])) time
        (file (ProtocolUpdate.inputWord old messages degree) [] (metadata [] leaders old messages degree [])) := by
  let saved:=metadata [] leaders old messages degree []
  have a:=prependSaved_executes 4 (by decide) [] [] saved rfl rfl
  simp only [List.append_nil] at a
  have b:=prependSaved_executes 3 (by decide) (Encoding.frame (saved 4)) [] saved rfl rfl
  have c:=prependSaved_executes 2 (by decide) (Encoding.frame (saved 3)++Encoding.frame (saved 4)) [] saved rfl rfl
  have word:Encoding.frame (saved 2)++(Encoding.frame (saved 3)++Encoding.frame (saved 4))=
      ProtocolUpdate.inputWord old messages degree := rfl
  rw [word] at c
  refine ⟨_,?_,a.sequence (b.sequence c)⟩
  simp only [ProtocolUpdate.inputWord_eq,List.length_append,Encoding.frame_length,Encoding.natural_length]
  change 10*degree.bits.length+7+1+(10*(messagesCodec.encode messages).length+7+1+
    (10*(Encoding.vista.encode old).length+7))≤ _
  rw [Encoding.bits_length]
  change _≤ 20*(2*(Encoding.vista.encode old).length+1+(2*(messagesCodec.encode messages).length+1)+(2*degree.size+1)+1)
  omega
@[noinline] def updateCall : Routine 254 := relocate ProtocolUpdate.complete (roles 158 (by decide))
abbrev saveUpdated : Routine 254 := sequence moveOutput (moveInputSaved 5)
theorem saveUpdated_executes (leaders : Nat) (old updated : Vista) (messages : List (Vista×Nat)) (degree : Nat) :
    Executes saveUpdated (file [] (Encoding.vista.encode updated) (metadata [] leaders old messages degree []))
      (12*(Encoding.vista.encode updated).length+9)
      (file [] [] (metadata [] leaders old messages degree (Encoding.vista.encode updated))) := by
  let saved:=metadata [] leaders old messages degree []
  have a:=moveOutput_executes (Encoding.vista.encode updated) saved rfl
  have b:=moveInputSaved_executes 5 (by decide) (Encoding.vista.encode updated) [] saved rfl rfl
  have final:Function.update saved 5 (Encoding.vista.encode updated)=
      metadata [] leaders old messages degree (Encoding.vista.encode updated) := by
    funext r;fin_cases r <;> simp [saved,metadata]
  rw [final] at b
  convert a.sequence b using 1
  omega
@[noinline] def useUpdated (core : Bool) : Routine 254 := sequence saveUpdated (decideAndReturn core)
abbrev reject : Routine 254 := pushBit 1 false
@[noinline] def afterUpdate (core : Bool) : Routine 254 := branchRoutine 1 (useUpdated core) reject
@[noinline] def updateAndDecide (core : Bool) : Routine 254 := sequence prepareUpdate (sequence updateCall (afterUpdate core))
def updateBudget (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) : Nat :=
  ProtocolUpdate.completeCoefficient*((ProtocolUpdate.inputWord old messages degree).length+1)^272
def activeBudget (core : Bool) (leaders : Nat) (old updated : Vista) (messages : List (Vista×Nat)) (degree : Nat) : Nat :=
  20*((ProtocolUpdate.inputWord old messages degree).length+1)+updateBudget old messages degree+
    12*(Encoding.vista.encode updated).length+decideBudget core leaders updated+20
theorem updateAndDecide_executes (core : Bool) (leaders : Nat) (old updated : Vista)
    (messages : List (Vista×Nat)) (degree : Nat) (valid:old.valid=true) (positive:0<leaders)
    (received:∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(old.node old.bottom).level)
    (success:updateVista? old messages degree=some updated) :
    ∃time≤ activeBudget core leaders old updated messages degree,
      Executes (updateAndDecide core) (file [] [] (metadata [] leaders old messages degree [])) time
        (file [] (outputWord (some ⟨leaders,updated,decision core leaders updated⟩))
          (metadata ((Encoding.optional Encoding.natural).encode (decision core leaders updated))
            leaders old messages degree (Encoding.vista.encode updated))) := by
  unfold updateAndDecide
  let saved:=metadata [] leaders old messages degree []
  obtain ⟨a,ab,ar⟩:=prepareUpdate_executes leaders old messages degree
  obtain ⟨b,bb,br⟩:=ProtocolUpdate.complete_executes old messages degree valid received
  rw [success] at br
  have lifted:=lift_executes ProtocolUpdate.complete (by decide) _ _ saved b br
  change Executes updateCall (file (ProtocolUpdate.inputWord old messages degree) [] saved) b
    (file [] (true::Encoding.vista.encode updated) saved) at lifted
  have cr:=saveUpdated_executes leaders old updated messages degree
  obtain ⟨d,db,dr⟩:=decideAndReturn_executes core leaders old updated messages degree
    (updateVista_valid _ _ _ _ success) positive
  have consumed:Function.update (file [] (true::Encoding.vista.encode updated) saved) 1 (Encoding.vista.encode updated)=
      file [] (Encoding.vista.encode updated) saved := by
    funext r;by_cases one:r=1 <;> simp [file,one]
  have branch:=branch_executes_true (1:Fin 256) (useUpdated core) reject
    (file [] (true::Encoding.vista.encode updated) saved) _ (Encoding.vista.encode updated) _ rfl
    (by rw [consumed];unfold useUpdated;exact cr.sequence dr)
  exact ⟨_,by dsimp only [activeBudget,updateBudget];omega,ar.sequence (lifted.sequence branch)⟩
end Counting.StackMachine.ProtocolAdvance
end
section
namespace Counting.StackMachine.ProtocolAdvance
open Routine Executable EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
def transition (core : Bool) (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat) : Option LocalState :=
  if core then advanceCore? state messages degree else advance? state messages degree
theorem transition_unfold (core : Bool) (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat) :
    transition core state messages degree=
      if state.output.isSome then some state else if state.leaders=0 then none else
        (updateVista? state.vista messages degree).map
          (fun vista=>⟨state.leaders,vista,decision core state.leaders vista⟩) := by
  cases core <;> simp only [transition,Bool.false_eq_true,if_false,if_true]
  · unfold advance? advancePlan
    split
    · rfl
    · split
      · simp_all [SolverPlan.eval]
      · cases updateVista? state.vista messages degree with
        | none=>simp_all [SolverPlan.eval]
        | some vista=>simp_all [decision]
  · unfold advanceCore? advanceCorePlan
    split
    · rfl
    · split
      · simp_all [SolverPlan.eval]
      · cases updateVista? state.vista messages degree with
        | none=>simp_all [SolverPlan.eval]
        | some vista=>simp_all [decision]
abbrev checkLeaders : Routine 254 := DagValidation.emptyFlag 249 1
@[noinline] def afterLeaders (core : Bool) : Routine 254 := branchRoutine 1 reject (updateAndDecide core)
@[noinline] def active (core : Bool) : Routine 254 := sequence checkLeaders (afterLeaders core)
@[noinline] def dispatch (core : Bool) : Routine 254 := branchRoutine 248 restoreHalted (active core)
theorem checkLeaders_executes (leaders : Nat) (old : Vista) (messages : List (Vista×Nat)) (degree : Nat) :
    ∃time≤3,Executes checkLeaders (file [] [] (metadata [] leaders old messages degree [])) time
      (file [] [decide (leaders=0)] (metadata [] leaders old messages degree [])) := by
  let saved:=metadata [] leaders old messages degree []
  have run:=DagValidation.emptyFlag_executes (249:Fin 256) 1 (file [] [] saved)
  have source:file [] [] saved 249=leaders.bits := by simp [file,saved,metadata]
  have output:file [] [] saved 1=[] := by simp [file]
  rw [source,output] at run
  have zero:leaders.bits=[] ↔ leaders=0 := by
    constructor
    · intro equal;have value:=congrArg Encoding.value equal
      simpa only [Encoding.value_bits,Encoding.value] using value
    · rintro rfl;rfl
  simp only [zero] at run
  have final:Function.update (file [] [] saved) 1 [decide (leaders=0)]=file [] [decide (leaders=0)] saved := by
    funext r;by_cases one:r=1 <;> simp [file,one]
  rw [final] at run
  exact ⟨_,by unfold DagValidation.emptyFlagCost;split <;> omega,run⟩
theorem active_executes (core : Bool) (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat)
    (updated : Vista) (valid:state.vista.valid=true)
    (received:∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(state.vista.node state.vista.bottom).level)
    (success:updateVista? state.vista messages degree=some updated) (running:state.output=none) :
    ∃time output,time≤ activeBudget core state.leaders state.vista updated messages degree+6 ∧
      Executes (active core) (file [] [] (metadata [] state.leaders state.vista messages degree [])) time output ∧
      output 1=outputWord (transition core state messages degree) := by
  unfold active
  let saved:=metadata [] state.leaders state.vista messages degree []
  obtain ⟨a,ab,ar⟩:=checkLeaders_executes state.leaders state.vista messages degree
  have popped:Function.update (file [] [decide (state.leaders=0)] saved) 1 []=file [] [] saved := by
    funext r;by_cases one:r=1 <;> simp [file,one]
  by_cases zero:state.leaders=0
  · have br:=pushBit_executes (1:Fin 256) false (file [] [] saved)
    have target:Function.update (file [] [] saved) 1 (false::file [] [] saved 1)=file [] [false] saved := by
      funext r;by_cases one:r=1 <;> simp [file,one]
    rw [target] at br
    have branch:=branch_executes_true (1:Fin 256) reject (updateAndDecide core)
      (file [] [decide (state.leaders=0)] saved) _ [] _ (by simp [file,zero])
      (by rw [popped];exact br)
    refine ⟨_,_,by omega,ar.sequence branch,?_⟩
    simp [file,transition_unfold,running,zero,outputWord,answerCodec,Encoding.optional]
  · obtain ⟨b,bb,br⟩:=updateAndDecide_executes core state.leaders state.vista updated messages degree
      valid (by omega) received success
    have branch:=branch_executes_false (1:Fin 256) reject (updateAndDecide core)
      (file [] [decide (state.leaders=0)] saved) _ [] b (by simp [file,zero])
      (by rw [popped];exact br)
    refine ⟨_,_,by omega,ar.sequence branch,?_⟩
    simp [file,transition_unfold,running,zero,success]
theorem dispatch_executes (core : Bool) (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat)
    (updated : Vista) (valid:state.vista.valid=true)
    (received:∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(state.vista.node state.vista.bottom).level)
    (success:updateVista? state.vista messages degree=some updated) :
    ∃time output,time≤ 60*((stateWord state).length+1)+activeBudget core state.leaders state.vista updated messages degree+8 ∧
      Executes (dispatch core)
        (file [] [] (metadata ((Encoding.optional Encoding.natural).encode state.output) state.leaders state.vista messages degree [])) time output ∧
      output 1=outputWord (transition core state messages degree) := by
  unfold dispatch
  let saved:=metadata ((Encoding.optional Encoding.natural).encode state.output) state.leaders state.vista messages degree []
  cases halted:state.output with
  | none=>
    have popped:Function.update (file [] [] saved) 248 []=
        file [] [] (metadata [] state.leaders state.vista messages degree []) := by
      change Function.update (file [] [] saved) (slot 0) ([]:List Bool)=_
      rw [file_update_slot]
      congr 1;funext r;fin_cases r <;> simp [saved,metadata]
    obtain ⟨time,output,bound,run,value⟩:=active_executes core state messages degree updated valid received success halted
    have branch:=branch_executes_false (248:Fin 256) restoreHalted (active core)
      (file [] [] saved) output [] time (by simp [file,saved,metadata,halted,Encoding.optional])
      (by rw [popped];exact run)
    dsimp only [saved] at branch
    rw [halted] at branch
    exact ⟨_,output,by omega,branch,value⟩
  | some value=>
    have popped:Function.update (file [] [] saved) 248 (Encoding.natural.encode value)=
        file [] [] (metadata (Encoding.natural.encode value) state.leaders state.vista messages degree []) := by
      change Function.update (file [] [] saved) (slot 0) (Encoding.natural.encode value)=_
      rw [file_update_slot]
      congr 1;funext r;fin_cases r <;> simp [saved,metadata]
    obtain ⟨time,bound,run⟩:=restoreHalted_executes state messages degree value halted
    have branch:=branch_executes_true (248:Fin 256) restoreHalted (active core)
      (file [] [] saved) _ (Encoding.natural.encode value) time
      (by simp [file,saved,metadata,halted,Encoding.optional]) (by rw [popped];exact run)
    dsimp only [saved] at branch
    rw [halted] at branch
    refine ⟨_,_,by omega,branch,?_⟩
    simp [file,transition_unfold,halted]
end Counting.StackMachine.ProtocolAdvance
end


