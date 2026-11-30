-- Prove2me | Definitions.hex_31.hex_17.Def_ADDN_A12_057
-- name    : ADDN_A12_057
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:57:06.284776+00:00
-- url     : https://prove2.me/theorems/31173bdb-84a2-59ce-a7c0-6ff72ebeb671
-- title:
--   ADDN library part A12_057
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackProtocolAdvanceComplete`, `Counting.StackProtocolAdvancePolynomial`, `Counting.MachineProtocolAdvance`, `Counting.NetworkVistaReceiverAssemble`, `Counting.NetworkVistaReceiverPrepare`, `Counting.NetworkVistaReceiverCall`, `Counting.NetworkVistaReceiverStep`, `Counting.NetworkVistaRunRoundState`, `Counting.NetworkVistaRunScan`, `Counting.NetworkVistaRunRound`, `Counting.NetworkVistaRunComplete` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A11_034`, `Definitions.Def_ADDN_A11_059`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_45.hex_30.Def_ADDN_A11_034
import Definitions.hex_49.hex_f4.Def_ADDN_A11_059

section
namespace Counting.StackMachine.ProtocolAdvance
open Routine Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 10000
@[noinline] def completeRaw (core : Bool) : Routine 254 := sequence parseInput (dispatch core)
def rawBudget (core : Bool) (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat) (updated : Vista) : Nat :=
  20*((inputWord state messages degree).length+1)+60*((stateWord state).length+1)+
    activeBudget core state.leaders state.vista updated messages degree+10
theorem completeRaw_executes (core : Bool) (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat)
    (updated : Vista) (valid:state.vista.valid=true)
    (received:∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(state.vista.node state.vista.bottom).level)
    (success:updateVista? state.vista messages degree=some updated) :
    ∃time output,time≤ rawBudget core state messages degree updated ∧
      Executes (completeRaw core) (inputStore 254 (inputWord state messages degree)) time output ∧
      output 1=outputWord (transition core state messages degree) := by
  unfold completeRaw
  obtain ⟨a,ab,ar⟩:=parseInput_executes state messages degree
  obtain ⟨b,output,bb,br,value⟩:=dispatch_executes core state messages degree updated valid received success
  exact ⟨_,output,by dsimp only [rawBudget];omega,ar.sequence br,value⟩
@[noinline] def complete (core : Bool) : Routine 254 := isolate (completeRaw core)
def completeBudget (core : Bool) (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat) (updated : Vista) : Nat :=
  257*(rawBudget core state messages degree updated+(inputWord state messages degree).length+3)
theorem complete_executes (core : Bool) (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat)
    (updated : Vista) (valid:state.vista.valid=true)
    (received:∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(state.vista.node state.vista.bottom).level)
    (success:updateVista? state.vista messages degree=some updated) :
    ∃time≤ completeBudget core state messages degree updated,
      Executes (complete core) (inputStore 254 (inputWord state messages degree)) time
        (outputStore 254 (outputWord (transition core state messages degree))) := by
  unfold complete
  obtain ⟨steps,output,bounded,run,result⟩:=completeRaw_executes core state messages degree updated valid received success
  obtain ⟨last,ran,halted,stored⟩:=run
  have halts:∃time last,time≤ rawBudget core state messages degree updated ∧
      HaltsAt (completeRaw core).program (inputWord state messages degree) time last ∧
      last.store 1=outputWord (transition core state messages degree) :=
    ⟨steps,last,bounded,⟨ran,halted⟩,by rw [stored];exact result⟩
  exact isolate_halts (completeRaw core) (inputWord state messages degree)
    (outputWord (transition core state messages degree)) _ halts
end Counting.StackMachine.ProtocolAdvance
end
section
namespace Counting.StackMachine.ProtocolAdvance
open Routine Executable
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000
set_option exponentiation.threshold 1024
theorem decisionBudget_polynomial (core : Bool) : ∃C d,∀(vista : Vista) (leaders : Nat),vista.valid=true →
    decisionBudget core leaders vista≤ C*((ProtocolDecision.inputWord vista leaders).length+1)^d := by
  cases core with
  | false=>simpa only [decisionBudget,Bool.false_eq_true,if_false] using ProtocolDecision.completeBudget_polynomial
  | true=>simpa only [decisionBudget,if_true] using CoreDecision.completeBudget_polynomial
theorem decideBudget_polynomial (core : Bool) : ∃C d,∀(vista : Vista) (leaders : Nat),vista.valid=true →
    decideBudget core leaders vista≤ C*((ProtocolDecision.inputWord vista leaders).length+1)^d := by
  obtain ⟨C,d,polynomial⟩:=decisionBudget_polynomial core
  refine ⟨71*C+202,d+1,?_⟩
  intro vista leaders valid
  let N:=(ProtocolDecision.inputWord vista leaders).length+1
  have linear:N≤ N^(d+1):=Nat.le_self_pow (by omega) _
  have one:1≤ N^(d+1):=Nat.one_le_pow' _ _
  have raised:(decisionBudget core leaders vista)≤ C*N^(d+1):=
    (polynomial vista leaders valid).trans (Nat.mul_le_mul_left C
      (Nat.pow_le_pow_right (by omega) (by omega)))
  unfold decideBudget
  change 200*N+71*decisionBudget core leaders vista+2≤(71*C+202)*N^(d+1)
  rw [Nat.add_mul,Nat.mul_assoc]
  omega
theorem input_component_bounds (state : LocalState) (messages : List (Vista×Nat)) (degree : Nat) :
    (stateWord state).length+1≤(inputWord state messages degree).length+1 ∧
    (ProtocolUpdate.inputWord state.vista messages degree).length+1≤(inputWord state messages degree).length+1 ∧
    state.leaders.size≤(inputWord state messages degree).length+1 := by
  rw [stateWord_fields,inputWord_fields,ProtocolUpdate.inputWord_eq]
  simp only [List.length_append,Encoding.frame_length,Encoding.natural_length]
  change _ ∧ 2*(Encoding.vista.encode state.vista).length+1+
    (2*(messagesCodec.encode messages).length+1)+(2*degree.size+1)+1≤ _ ∧ _
  omega
private theorem completeBudget_polynomial_with_coefficient (core : Bool) (U : Nat)
    (coefficient_eq : ProtocolUpdate.completeCoefficient = U) : ∃C d,
    ∀(state : LocalState) (messages : List (Vista×Nat)) (degree : Nat) (updated : Vista),
      state.vista.valid=true →
      (∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(state.vista.node state.vista.bottom).level) →
      updateVista? state.vista messages degree=some updated →
      completeBudget core state messages degree updated≤ C*((inputWord state messages degree).length+1)^d := by
  obtain ⟨D,d,decisionPoly⟩:=decideBudget_polynomial core
  let C:=D*(U+5)^d+13*U+200
  refine ⟨257*(C+4),272*(d+1),?_⟩
  intro state messages degree updated valid received success
  let N:=(inputWord state messages degree).length+1
  let P:=N^(272*(d+1))
  have positive:1≤ N:=by clear coefficient_eq;dsimp [N];omega
  obtain ⟨stateBound,updateInput,leadersBound⟩:=input_component_bounds state messages degree
  change (stateWord state).length+1≤ N at stateBound
  change (ProtocolUpdate.inputWord state.vista messages degree).length+1≤ N at updateInput
  change state.leaders.size≤ N at leadersBound
  have linear:N≤ P:=Nat.le_self_pow (by clear coefficient_eq;omega) _
  have one:1≤ P:=one_le_pow₀ positive
  have powRaised:N^272≤ P:=Nat.pow_le_pow_right positive (by clear coefficient_eq;omega)
  obtain ⟨time,bounded,run⟩:=ProtocolUpdate.complete_executes state.vista messages degree valid received
  rw [coefficient_eq] at bounded
  have outputBound:=ProtocolUpdate.output_length_of_execution ProtocolUpdate.complete
    (ProtocolUpdate.inputWord state.vista messages degree)
    (ProtocolUpdate.outputWord (updateVista? state.vista messages degree)) time run
  rw [success] at outputBound
  change (Encoding.vista.encode updated).length+1≤(ProtocolUpdate.inputWord state.vista messages degree).length+time at outputBound
  have updateCost:updateBudget state.vista messages degree≤ U*N^272:=by
    unfold updateBudget
    rw [coefficient_eq]
    exact Nat.mul_le_mul_left U (Nat.pow_le_pow_left updateInput 272)
  clear coefficient_eq
  have updaterBound:time≤ U*N^272:=bounded.trans
    (Nat.mul_le_mul_left U (Nat.pow_le_pow_left updateInput 272))
  have initialLinear:N≤ N^272:=Nat.le_self_pow (by decide) _
  have viewBound:(Encoding.vista.encode updated).length≤(U+1)*N^272 := by
    rw [Nat.add_mul,Nat.one_mul]
    omega
  have decisionInput:(ProtocolDecision.inputWord updated state.leaders).length+1≤(U+5)*N^272 := by
    simp only [ProtocolDecision.inputWord,List.length_append,Encoding.natural_length]
    rw [show U+5=(U+1)+4 by omega,Nat.add_mul]
    omega
  have decisionBound:decideBudget core state.leaders updated≤ D*(U+5)^d*P := by
    calc
      _≤ D*((ProtocolDecision.inputWord updated state.leaders).length+1)^d:=decisionPoly _ _ (updateVista_valid _ _ _ _ success)
      _≤ D*((U+5)*N^272)^d:=Nat.mul_le_mul_left D (Nat.pow_le_pow_left decisionInput d)
      _=D*(U+5)^d*N^(272*d):=by rw [Nat.mul_pow,←Nat.pow_mul,Nat.mul_assoc]
      _≤ D*(U+5)^d*P:=Nat.mul_le_mul_left _ (Nat.pow_le_pow_right positive (by omega))
  have updateRaised:updateBudget state.vista messages degree≤ U*P:=updateCost.trans (Nat.mul_le_mul_left U powRaised)
  have viewRaised:(Encoding.vista.encode updated).length≤(U+1)*P:=viewBound.trans (Nat.mul_le_mul_left (U+1) powRaised)
  have raw:rawBudget core state messages degree updated≤ C*P := by
    unfold rawBudget activeBudget
    change 20*N+60*((stateWord state).length+1)+
      (20*((ProtocolUpdate.inputWord state.vista messages degree).length+1)+
       updateBudget state.vista messages degree+12*(Encoding.vista.encode updated).length+
       decideBudget core state.leaders updated+20)+10≤ C*P
    dsimp only [C]
    rw [Nat.add_mul,Nat.add_mul]
    simp only [Nat.mul_assoc] at decisionBound ⊢
    rw [Nat.add_mul,Nat.one_mul] at viewRaised
    omega
  unfold completeBudget
  change 257*(rawBudget core state messages degree updated+(inputWord state messages degree).length+3)≤257*(C+4)*P
  rw [Nat.mul_assoc]
  apply Nat.mul_le_mul_left
  rw [Nat.add_mul]
  omega
theorem completeBudget_polynomial (core : Bool) : ∃C d,
    ∀(state : LocalState) (messages : List (Vista×Nat)) (degree : Nat) (updated : Vista),
      state.vista.valid=true →
      (∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(state.vista.node state.vista.bottom).level) →
      updateVista? state.vista messages degree=some updated →
      completeBudget core state messages degree updated≤ C*((inputWord state messages degree).length+1)^d :=
  completeBudget_polynomial_with_coefficient core ProtocolUpdate.completeCoefficient rfl
theorem complete_polynomial (core : Bool) : ∃C d,
    ∀(state : LocalState) (messages : List (Vista×Nat)) (degree : Nat),
      state.vista.valid=true →
      (∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(state.vista.node state.vista.bottom).level) →
      ∃time≤ C*((inputWord state messages degree).length+1)^d,
        Executes (complete core) (inputStore 254 (inputWord state messages degree)) time
          (outputStore 254 (outputWord (transition core state messages degree))) := by
  obtain ⟨C,d,poly⟩:=completeBudget_polynomial core
  refine ⟨C,d,?_⟩
  intro state messages degree valid received
  obtain ⟨updated,success,_,_⟩:=updateVista_total state.vista messages degree valid received
  obtain ⟨time,bound,run⟩:=complete_executes core state messages degree updated valid received success
  exact ⟨time,bound.trans (poly state messages degree updated valid received success),run⟩
end Counting.StackMachine.ProtocolAdvance
end
section
set_option backward.isDefEq.respectTransparency false
namespace Counting.Machine
open StackMachine.ProtocolAdvance
def advanceProgram (core : Bool) : Program := StackMachine.Compiler.compile (complete core).program
theorem advance_polynomial (core : Bool) : ∃C d,
    ∀(state : Executable.LocalState) (messages : List (Executable.Vista×Nat)) (degree : Nat),
      state.vista.valid=true →
      (∀m∈messages,m.1.valid=true ∧ 0 < m.2 ∧ (m.1.node m.1.bottom).level=(state.vista.node state.vista.bottom).level) →
      ∃time output,time≤ C*((inputWord state messages degree).length+1)^d ∧
        HaltsAt (advanceProgram core) (inputWord state messages degree) time output ∧
        output.tape.denotes=Turing.Tape.mk₁ ((outputWord (transition core state messages degree)).map bitSymbol) := by
  obtain ⟨C,d,polynomial⟩:=complete_polynomial core
  refine ⟨20*(C+259)^2,(d+1)*2,?_⟩
  intro state messages degree valid received
  obtain ⟨steps,bound,finish,ran,halted,stored⟩:=polynomial state messages degree valid received
  have stackHalt:StackMachine.HaltsAt (complete core).program (inputWord state messages degree) steps finish:=⟨ran,halted⟩
  obtain ⟨time,output,timeBound,executed,tape⟩:=StackMachine.Compiler.compile_halts stackHalt
  refine ⟨time,output,timeBound.trans ?_,executed,?_⟩
  · let N:=(inputWord state messages degree).length+1
    have positive:1≤ N:=by dsimp [N];omega
    have linear:N≤ N^(d+1):=Nat.le_self_pow (by omega) _
    have one:1≤ N^(d+1):=one_le_pow₀ positive
    have raised:=bound.trans (Nat.mul_le_mul_left C (Nat.pow_le_pow_right positive (show d≤ d+1 by omega)))
    have base:(inputWord state messages degree).length+254+steps+4≤(C+259)*N^(d+1) := by
      rw [Nat.add_mul]
      dsimp only [N] at linear one raised ⊢
      omega
    calc
      _≤20*((C+259)*N^(d+1))^2:=Nat.mul_le_mul_left 20 (Nat.pow_le_pow_left base 2)
      _= _:=by rw [Nat.mul_pow,←Nat.pow_mul];simp only [Nat.mul_assoc,N]
  · have value:finish.store 1=outputWord (transition core state messages degree) := by rw [stored];rfl
    rw [value] at tape
    exact tape
end Counting.Machine
end
section
namespace Counting.StackMachine.NetworkVista.Receiver
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 200000
def assembleFields : List (Fin 30) := [8,9,10,12,15]
def assembledData (data : Fin 30→List Bool) (word : List Bool) : Fin 30→List Bool :=
  NetworkCertificate.erased assembleFields (Function.update (Function.update data 11 []) 13 word)
def assemble : Routine 128 := sequence (copyExternal 12 13)
  (sequence (copyExternal 10 13)
    (sequence (frameRoutine 127 (context 11) (context 13) (context 14))
      (sequence (copyExternal 8 13)
        (sequence (copyExternal 0 13) (NetworkCertificate.clearFields assembleFields)))))
theorem assemble_executes (data : Fin 30→List Bool) (round degree : Nat) (leader : Bool)
    (old : Executable.Vista) (messages : List (Executable.Vista×Nat))
    (roundAt : data 0=Encoding.natural.encode round)
    (leaderAt : data 8=Encoding.boolean.encode leader)
    (vistaAt : data 10=Encoding.vista.encode old) (degreeAt : data 11=degree.bits)
    (messagesAt : data 12=(Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode messages)
    (e13 : data 13=[]) (e14 : data 14=[])
    (bound : Nat) (bounded : ∀r,(data r).length≤ bound) :
    ∃ time ≤ 100*(bound+1), Executes assemble (file data) time
      (file (assembledData data (DagUpdate.Raw.inputWord round leader degree old messages))) := by
  have first := copyExternal_executes data 12 13 (by decide)
  rw [e13,List.append_nil] at first
  let a := Function.update data 13 (data 12)
  have second := copyExternal_executes a 10 13 (by decide)
  let b := Function.update a 13 (data 10++data 12)
  have second' : Executes (copyExternal 10 13) (file a) (5*(data 10).length+2) (file b) := by
    simpa [a,b] using second
  have third := frame_executes 127 (context 11) (context 13) (context 14)
    (by intro eq;have := context.injective eq;contradiction)
    (by intro eq;have := context.injective eq;contradiction)
    (by intro eq;have := context.injective eq;contradiction) (file b) (by simp [b,a,e14])
  have frameInput : file b (context 11)=data 11 := by simp [b,a]
  rw [frameInput] at third
  let c := Function.update (Function.update b 11 []) 13 (Encoding.frame (data 11)++(data 10++data 12))
  have frameFinal : frameResult 127 (context 11) (context 13) (context 14) (file b)=file c := by
    funext r
    fin_cases r <;> simp [frameResult,file,context,c,b,a,e14]
  rw [frameFinal] at third
  have fourth := copyExternal_executes c 8 13 (by decide)
  let d := Function.update c 13 (data 8++(Encoding.frame (data 11)++(data 10++data 12)))
  have fourth' : Executes (copyExternal 8 13) (file c) (5*(data 8).length+2) (file d) := by
    simpa [d,c,b,a] using fourth
  have fifth := copyExternal_executes d 0 13 (by decide)
  let word := data 0++(data 8++(Encoding.frame (data 11)++(data 10++data 12)))
  let e := Function.update d 13 word
  have fifth' : Executes (copyExternal 0 13) (file d) (5*(data 0).length+2) (file e) := by
    simpa [e,word,d,c,b,a] using fifth
  have eachBound : ∀r,(e r).length≤6*bound+1 := by
    intro r
    by_cases r13:r=13
    · subst r
      simp only [e,Function.update_self,word,List.length_append,Encoding.frame_length]
      have := bounded 0;have := bounded 8;have := bounded 11;have := bounded 10;have := bounded 12
      omega
    by_cases r11:r=11
    · subst r;simp [e,d,c,b,a]
    simpa [e,d,c,b,a,r13,r11] using (bounded r).trans (by omega : bound≤6*bound+1)
  obtain ⟨t6,b6,r6⟩ := NetworkCertificate.clearFields_executes assembleFields e (6*bound+1) eachBound
  have encoded : word=DagUpdate.Raw.inputWord round leader degree old messages := by
    simp only [word,roundAt,leaderAt,degreeAt,vistaAt,messagesAt,DagUpdate.Raw.inputWord,
      DagUpdate.Raw.inputCodec,Encoding.product,Encoding.natural,DagUpdate.Receive.messageCodec]
  have final : NetworkCertificate.erased assembleFields e=assembledData data word := by
    simp only [e,d,c,b,a,Function.update_idem,assembledData]
    rw [Function.update_comm (by decide : (13:Fin 30)≠11)]
    simp only [Function.update_idem]
  rw [final,encoded] at r6
  refine ⟨_,?_,first.sequence (second'.sequence (third.sequence (fourth'.sequence (fifth'.sequence r6))))⟩
  have b0:=bounded 0;have b8:=bounded 8;have b10:=bounded 10;have b11:=bounded 11;have b12:=bounded 12
  simp only [assembleFields,List.length_cons,List.length_nil] at b6
  omega
end Counting.StackMachine.NetworkVista.Receiver
end
section
namespace Counting.StackMachine.NetworkVista.Receiver
open Routine EncodingPrograms RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 200000
def receiverMessages (n : Nat) (graph : Simulation.RoundGraph) (views : Fin n→Executable.Vista) (receiver : Fin n) :=
  Executable.senderBundles (List.finRange n) (Encoding.matrixEdge graph n) views receiver
def receiverRow {n : Nat} (graph : Simulation.RoundGraph) (receiver : Fin n) := graph[receiver.val]?.getD #[]
def receiverDegree {n : Nat} (graph : Simulation.RoundGraph) (receiver : Fin n) := (receiverRow graph receiver).toList.sum
def readyWord (n depth : Nat) (leaders : Fin n→Bool) (views : Fin n→Executable.Vista)
    (graph : Simulation.RoundGraph) (receiver : Fin n) :=
  DagUpdate.Raw.inputWord depth (leaders receiver) (receiverDegree graph receiver) (views receiver)
    (receiverMessages n graph views receiver)
def prepare : Routine 128 := sequence (pushBit (context 15) true)
  (sequence readFields (sequence ownDegree (sequence incoming assemble)))
theorem prepare_executes (data : Fin 30→List Bool) (n depth : Nat)
    (leaders : Fin n→Bool) (views : Fin n→Executable.Vista) (graph : Simulation.RoundGraph) (receiver : Fin n)
    (shape : Encoding.matrixShape n graph=true)
    (depthAt : data 0=Encoding.natural.encode depth)
    (leadersAt : data 1=(Encoding.array Encoding.boolean).encode (Array.ofFn leaders))
    (viewsAt : data 2=(Encoding.array Encoding.vista).encode (Array.ofFn views))
    (graphAt : data 3=(Encoding.array (Encoding.array Encoding.natural)).encode graph)
    (position : (data 4).length=receiver.val)
    (empty : ∀r:Fin 30,7≤ r.val → r.val≤15 → data r=[])
    (B : Nat) (positive : 1≤ B) (population : n≤ B) (bounded : ∀r,(data r).length≤ B) :
    ∃ time ≤ 1000000000*(B+1)^6,
      Executes prepare (file data) time
        (file (Function.update data 13 (readyWord n depth leaders views graph receiver))) ∧
      (readyWord n depth leaders views graph receiver).length≤8*B+3 := by
  have e (r:Fin 30) (low:7≤ r.val) (high:r.val≤15) := empty r low high
  have graphSize : graph.size=n := by
    simp only [Encoding.matrixShape,Bool.and_eq_true,beq_iff_eq] at shape
    exact shape.1
  let rows : Fin n→Array Nat := fun r=>receiverRow graph r
  have rowsEq : Array.ofFn rows=graph := by
    subst n
    simp [rows,receiverRow]
  have rowBound : ((Encoding.array Encoding.natural).encode (receiverRow graph receiver)).length≤ B := by
    have inside : receiver.val<graph.size := by have := receiver.isLt;omega
    have member : receiverRow graph receiver∈graph.toList := by
      simp [receiverRow,Array.getElem?_eq_getElem inside]
    have bound := Encoding.array_member_length_le (Encoding.array Encoding.natural) graph _ member
    rw [←graphAt] at bound
    exact bound.trans (bounded 3)
  have viewBound : (Encoding.vista.encode (views receiver)).length≤ B := by
    have bound := Encoding.array_member_length_le Encoding.vista (Array.ofFn views) (views receiver) (by simp)
    rw [←viewsAt] at bound
    exact bound.trans (bounded 2)
  have degreeBound : (receiverDegree graph receiver).bits.length≤ B := (row_sum_bits_le _).trans rowBound
  have messageBound : ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
      (receiverMessages n graph views receiver)).length≤4*B+1 := by
    have bound := messages_length_bound n graph views receiver shape
    rw [←viewsAt,←graphAt] at bound
    have := bounded 2;have := bounded 3
    change ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
      (receiverMessages n graph views receiver)).length≤2*n+1+(data 2).length+(data 3).length at bound
    omega
  let a := Function.update data 15 [true]
  have start := pushBit_executes (context 15) true (file data)
  rw [file_context,e 15 (by decide) (by decide),file_update] at start
  obtain ⟨t0,b0,r0⟩ := readFields_executes a n leaders views rows receiver (by simp [a])
    (by simp [a,e 8 (by decide) (by decide)]) (by simp [a,e 9 (by decide) (by decide)])
    (by simp [a,e 10 (by decide) (by decide)]) (by simp [a,leadersAt]) (by simp [a,viewsAt])
    (by simp [a,rowsEq,graphAt]) (by simpa [a] using position)
  let b := fieldsData a (leaders receiver) (views receiver) (rows receiver)
  obtain ⟨t1,b1,r1⟩ := ownDegree_executes b (receiverRow graph receiver)
    (by simp [b,fieldsData,rows]) (by simp [b,fieldsData,a,e 11 (by decide) (by decide)])
  let c := Function.update b 11 (receiverDegree graph receiver).bits
  obtain ⟨t2,b2,r2⟩ := incoming_executes c n graph views receiver
    (by simp [c,b,fieldsData,a]) (by simp [c,b,fieldsData,a,e 12 (by decide) (by decide)])
    shape (by simp [c,b,fieldsData,a,viewsAt]) (by simp [c,b,fieldsData,a,graphAt])
    (by simpa [c,b,fieldsData,a] using position)
  let d := Function.update c 12 ((Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
    (receiverMessages n graph views receiver))
  have dBound : ∀r,(d r).length≤4*B+1 := by
    intro r
    by_cases r8:r=8
    · subst r;simp [d,c,b,fieldsData,a,Encoding.boolean]
    by_cases r9:r=9
    · subst r;simpa [d,c,b,fieldsData,rows] using rowBound.trans (by omega : B≤4*B+1)
    by_cases r10:r=10
    · subst r;simpa only [d,c,b,fieldsData,Function.update_of_ne (by decide : (10:Fin 30)≠12),Function.update_of_ne (by decide : (10:Fin 30)≠11),Function.update_of_ne (by decide : (10:Fin 30)≠9),Function.update_self] using viewBound.trans (by omega : B≤4*B+1)
    by_cases r11:r=11
    · subst r;simpa [d,c] using degreeBound.trans (by omega : B≤4*B+1)
    by_cases r12:r=12
    · subst r;simpa [d] using messageBound
    by_cases r15:r=15
    · subst r;simp [d,c,b,fieldsData,a]
    simpa [d,c,b,fieldsData,a,r8,r9,r10,r11,r12,r15] using (bounded r).trans (by omega : B≤4*B+1)
  obtain ⟨t3,b3,r3⟩ := assemble_executes d depth (receiverDegree graph receiver) (leaders receiver) (views receiver)
    (receiverMessages n graph views receiver) (by simp [d,c,b,fieldsData,a,depthAt])
    (by simp [d,c,b,fieldsData]) (by simp [d,c,b,fieldsData]) (by simp [d,c]) (by simp [d])
    (by simp [d,c,b,fieldsData,a,e 13 (by decide) (by decide)])
    (by simp [d,c,b,fieldsData,a,e 14 (by decide) (by decide)]) (4*B+1) dBound
  have final : assembledData d (readyWord n depth leaders views graph receiver)=
      Function.update data 13 (readyWord n depth leaders views graph receiver) := by
    funext r
    fin_cases r <;> simp [assembledData,NetworkCertificate.erased,assembleFields,d,c,b,fieldsData,a,e]
  change Executes assemble (file d) t3 (file (assembledData d (readyWord n depth leaders views graph receiver))) at r3
  rw [final] at r3
  have time0 : t0≤100000*(4*(B+1))^6 := by
    apply b0.trans
    have := bounded 1;have := bounded 2;have := bounded 3;have := bounded 4
    simp only [a,Function.update_of_ne (by decide : (1:Fin 30)≠15),Function.update_of_ne (by decide : (2:Fin 30)≠15),Function.update_of_ne (by decide : (3:Fin 30)≠15),Function.update_of_ne (by decide : (4:Fin 30)≠15)]
    gcongr;omega
  have time1 : t1≤2100*(B+1)^3 := by
    apply b1.trans
    simp only [b,fieldsData,Function.update_self]
    gcongr
  have time2 : t2≤26000*(4*(B+1))^5 := by
    apply b2.trans
    have := bounded 2;have := bounded 3;have := bounded 4
    simp only [Complexity.polynomial,c,b,fieldsData,a]
    simp only [Function.update_of_ne (by decide : (2:Fin 30)≠11),Function.update_of_ne (by decide : (3:Fin 30)≠11),Function.update_of_ne (by decide : (4:Fin 30)≠11)]
    simp
    gcongr;omega
  have p3 : (B+1)^3≤(B+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have p5 : (B+1)^5≤(B+1)^6 := Nat.pow_le_pow_right (by omega) (by decide)
  have linear : B+1≤(B+1)^6 := Nat.le_self_pow (by decide) _
  refine ⟨1+1+(t0+1+(t1+1+(t2+1+t3))),?_,start.sequence (r0.sequence (r1.sequence (r2.sequence r3))),?_⟩
  · simp only [Nat.mul_pow] at time0 time2
    nlinarith only [time0,time1,time2,b3,p3,p5,linear]
  · have leaderLength : (Encoding.boolean.encode (leaders receiver)).length=1 := rfl
    have depthBound := bounded 0
    rw [depthAt] at depthBound
    change (Encoding.natural.encode depth++(Encoding.boolean.encode (leaders receiver)++
      (Encoding.natural.encode (receiverDegree graph receiver)++(Encoding.vista.encode (views receiver)++
        (Encoding.list (Encoding.product Encoding.vista Encoding.natural)).encode
          (receiverMessages n graph views receiver))))).length≤8*B+3
    simp only [List.length_append,leaderLength,Encoding.natural_length]
    rw [Encoding.bits_length] at degreeBound
    rw [Encoding.natural_length] at depthBound
    omega
end Counting.StackMachine.NetworkVista.Receiver
end
section
namespace Counting.StackMachine.NetworkVista.Receiver
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option maxRecDepth 200000
def rawCallRoles : Fin 96 ↪ Fin 130 where
  toFun i := ![113,107,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,41,42,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,68,69,70,71,72,73,74,75,76,77,78,79,80,81,82,83,84,85,86,87,88,89,90,91,92,93,94,95] i
  inj' := by decide
def rawCall : Routine 128 := relocate DagUpdate.Raw.complete rawCallRoles
theorem rawCall_executes (data : Fin 30→List Bool) (round degree : Nat) (leader : Bool)
    (old : Executable.Vista) (messages : List (Executable.Vista×Nat))
    (input : data 13=DagUpdate.Raw.inputWord round leader degree old messages) (vacant : data 7=[]) :
    ∃ time ≤ Complexity.polynomial DagUpdate.Raw.completeCoefficient 61
        (DagUpdate.Raw.inputWord round leader degree old messages).length,
      Executes rawCall (file data) time
        (file (Function.update (Function.update data 13 []) 7
          (Encoding.vista.encode (DagUpdate.Raw.updated round leader degree old messages)))) := by
  obtain ⟨time,bound,run⟩ := DagUpdate.Raw.complete_polynomial round leader degree old messages
  have initial : file data ∘ rawCallRoles=inputStore 94 (DagUpdate.Raw.inputWord round leader degree old messages) := by
    funext r
    fin_cases r <;> simp [rawCallRoles,inputStore,file,input,vacant]
  rw [←initial] at run
  have output : outputStore 94 (Encoding.vista.encode (DagUpdate.Raw.updated round leader degree old messages))=
      Function.update (Function.update (file data ∘ rawCallRoles) 0 []) 1
        (Encoding.vista.encode (DagUpdate.Raw.updated round leader degree old messages)) := by
    rw [initial]
    funext r
    by_cases r0:r=0 <;> by_cases r1:r=1 <;> simp [outputStore,inputStore,r0,r1]
  rw [output] at run
  have wide := relocate_executes DagUpdate.Raw.complete rawCallRoles (file data) time _ run
  rw [relocatedStore_update,relocatedStore_update,relocatedStore_original] at wide
  have at0 : rawCallRoles 0=context 13 := by simp [rawCallRoles,context]
  have at1 : rawCallRoles 1=context 7 := by simp [rawCallRoles,context]
  rw [at0,at1,file_update,file_update] at wide
  exact ⟨time,bound,wide⟩
end Counting.StackMachine.NetworkVista.Receiver
end
section
namespace Counting.StackMachine.NetworkVista.Receiver
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 1000000
def step : Routine 128 := sequence prepare rawCall
def stepCoefficient : Nat := DagUpdate.Raw.completeCoefficient*8^61+1000000010
def receiverUpdated (n depth : Nat) (leaders : Fin n→Bool) (views : Fin n→Executable.Vista)
    (graph : Simulation.RoundGraph) (receiver : Fin n) :=
  DagUpdate.Raw.updated depth (leaders receiver) (receiverDegree graph receiver) (views receiver)
    (receiverMessages n graph views receiver)
theorem step_executes (data : Fin 30→List Bool) (n depth : Nat)
    (leaders : Fin n→Bool) (views : Fin n→Executable.Vista) (graph : Simulation.RoundGraph) (receiver : Fin n)
    (shape : Encoding.matrixShape n graph=true)
    (depthAt : data 0=Encoding.natural.encode depth)
    (leadersAt : data 1=(Encoding.array Encoding.boolean).encode (Array.ofFn leaders))
    (viewsAt : data 2=(Encoding.array Encoding.vista).encode (Array.ofFn views))
    (graphAt : data 3=(Encoding.array (Encoding.array Encoding.natural)).encode graph)
    (position : (data 4).length=receiver.val)
    (empty : ∀r:Fin 30,7≤ r.val → r.val≤15 → data r=[])
    (B : Nat) (positive : 1≤ B) (population : n≤ B) (bounded : ∀r,(data r).length≤ B) :
    ∃ time ≤ Complexity.polynomial stepCoefficient 61 B,
      Executes step (file data) time
        (file (Function.update data 7 (Encoding.vista.encode (receiverUpdated n depth leaders views graph receiver)))) := by
  obtain ⟨t0,b0,r0,size⟩ := prepare_executes data n depth leaders views graph receiver shape
    depthAt leadersAt viewsAt graphAt position empty B positive population bounded
  let ready := Function.update data 13 (readyWord n depth leaders views graph receiver)
  obtain ⟨t1,b1,r1⟩ := rawCall_executes ready depth (receiverDegree graph receiver) (leaders receiver)
    (views receiver) (receiverMessages n graph views receiver) (by simp [ready,readyWord])
    (by simp [ready,empty 7 (by decide) (by decide)])
  have final : Function.update (Function.update ready 13 []) 7
        (Encoding.vista.encode (receiverUpdated n depth leaders views graph receiver))=
      Function.update data 7 (Encoding.vista.encode (receiverUpdated n depth leaders views graph receiver)) := by
    have restore : Function.update data 13 []=data := by
      funext r
      by_cases same:r=13
      · subst r;simp [empty 13 (by decide) (by decide)]
      · simp [same]
    simp only [ready,Function.update_idem,restore]
  change Executes rawCall (file ready) t1 (file (Function.update (Function.update ready 13 []) 7
    (Encoding.vista.encode (receiverUpdated n depth leaders views graph receiver)))) at r1
  rw [final] at r1
  have big : (readyWord n depth leaders views graph receiver).length+1≤8*(B+1) := by omega
  have power := Nat.pow_le_pow_left big 61
  rw [Nat.mul_pow] at power
  have lifted := Nat.mul_le_mul_left DagUpdate.Raw.completeCoefficient power
  have p6 : (B+1)^6≤(B+1)^61 := Nat.pow_le_pow_right (by omega) (by decide)
  have one : 1≤(B+1)^61 := Nat.one_le_pow _ _ (by omega)
  have firstBound := b0.trans (Nat.mul_le_mul_left 1000000000 p6)
  change t1≤ DagUpdate.Raw.completeCoefficient*((readyWord n depth leaders views graph receiver).length+1)^61 at b1
  have rawBound : t1≤(DagUpdate.Raw.completeCoefficient*8^61)*(B+1)^61 :=
    b1.trans (by simpa only [←Nat.mul_assoc] using lifted)
  refine ⟨t0+1+t1,?_,r0.sequence r1⟩
  change t0+1+t1≤(DagUpdate.Raw.completeCoefficient*8^61+1000000010)*(B+1)^61
  rw [Nat.add_mul]
  omega
theorem receiverUpdated_eq_rawUpdate (n depth : Nat) (leaders : Fin n→Bool) (views : Fin n→Executable.Vista)
    (graph : Simulation.RoundGraph) (receiver : Fin n)
    (valid : ∀agent,(views agent).valid=true)
    (levels : ∀agent,((views agent).node (views agent).bottom).level=depth)
    (labels : ∀agent,((views agent).node (views agent).bottom).leader=leaders agent) :
    receiverUpdated n depth leaders views graph receiver=
      Executable.rawUpdate (views receiver) (receiverMessages n graph views receiver) (receiverDegree graph receiver) := by
  apply DagUpdate.Raw.updated_eq_rawUpdate depth (leaders receiver) (receiverDegree graph receiver)
    (views receiver) (receiverMessages n graph views receiver) (valid receiver) (levels receiver) (labels receiver)
  intro message member
  obtain ⟨sender,_,_,rfl⟩ := Executable.mem_senderBundles _ _ _ _ _ member
  exact ⟨valid sender,levels sender⟩
end Counting.StackMachine.NetworkVista.Receiver
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
def preparedData (input : Simulation.Input) (depth : Fin input.rounds.size) (counter : List Bool) : Fin 30→List Bool :=
  preparedRound (stateData input depth.val counter) input.rounds[depth.val]
    (Encoding.sequence matrixCodec (input.rounds.toList.drop (depth.val+1)))
theorem prepareRound_input_executes (input : Simulation.Input) (depth : Fin input.rounds.size) (counter : List Bool) :
    ∃ time ≤ prepareRoundBudget (stateData input depth.val counter),
      Executes prepareRound (file (stateData input depth.val counter)) time (file (preparedData input depth counter)) := by
  apply prepareRound_executes
  · change Encoding.sequence matrixCodec (input.rounds.toList.drop depth.val)=_
    rw [List.drop_eq_getElem_cons (by simp)]
    simp only [Encoding.sequence,Array.getElem_toList,matrixCodec]
  all_goals rfl
theorem preparedData_bounded (input : Simulation.Input) (depth : Fin input.rounds.size) (counter : List Bool)
    (count : counter.length ≤ input.rounds.size) :
    ∀ r,(preparedData input depth counter r).length ≤ stateCapacity input := by
  have old := stateData_bounded input depth.val counter (Nat.le_of_lt depth.isLt) count
  have remaining := remainingMatrices_length_bound input (depth.val+1)
  have graph : (matrixCodec.encode input.rounds[depth.val]).length ≤ (Encoding.networkInput.encode input).length := by
    have bound := Encoding.array_member_length_le matrixCodec input.rounds input.rounds[depth.val]
      (by simp only [Array.mem_toList_iff];exact Array.getElem_mem depth.isLt)
    have full : ((Encoding.array matrixCodec).encode input.rounds).length ≤
        (Encoding.networkInput.encode input).length := by rw [Encoding.networkInput_length];exact Nat.le_add_left _ _
    exact bound.trans full
  have n := Encoding.network_agents_le_length input
  have linear : (Encoding.networkInput.encode input).length+1 ≤
      ((Encoding.networkInput.encode input).length+1)^6 := Nat.le_self_pow (by decide) _
  intro r
  by_cases r3:r=3
  · subst r
    simp only [preparedData,preparedRound,Function.update_of_ne (by decide : (3:Fin 30)≠6),Function.update_self]
    change (matrixCodec.encode input.rounds[depth.val]).length ≤ stateCapacity input
    dsimp [stateCapacity];omega
  by_cases r6:r=6
  · subst r
    change (List.replicate input.leaders.size true).length ≤ stateCapacity input
    rw [List.length_replicate]
    dsimp [stateCapacity];omega
  by_cases r20:r=20
  · subst r
    simp only [preparedData,preparedRound,Function.update_of_ne (by decide : (20:Fin 30)≠6),
      Function.update_of_ne (by decide : (20:Fin 30)≠3),Function.update_self]
    dsimp [stateCapacity];omega
  simpa only [preparedData,preparedRound,Function.update_of_ne r6,Function.update_of_ne r3,
    Function.update_of_ne r20] using old r
theorem receiverUpdated_input (input : Simulation.Input) (depth : Fin input.rounds.size)
    (shape : Encoding.matrixShape input.leaders.size input.rounds[depth.val]=true)
    (receiver : Encoding.InputAgent input) :
    Receiver.receiverUpdated input.leaders.size depth.val (Encoding.inputLeader input)
      (Encoding.rawInputVistaRun input depth.val) input.rounds[depth.val] receiver=
        Encoding.rawInputVistaRun input (depth.val+1) receiver := by
  rw [Receiver.receiverUpdated_eq_rawUpdate _ _ _ _ _ _
    (fun agent=>(Encoding.rawInputVistaRun_correct input depth.val agent).1)
    (fun agent=>(Encoding.rawInputVistaRun_correct input depth.val agent).2.1)
    (Encoding.rawInputVistaRun_leader input depth.val)]
  rw [Encoding.rawInputVistaRun,Encoding.inputGraph_listed input depth]
  congr 1
  unfold Receiver.receiverDegree Receiver.receiverRow
  rw [Encoding.matrix_row_sum _ _ shape receiver,Encoding.finRange_sum]
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 200000
def scanRoles : Fin 4 ↪ Fin 130 := ⟨![106,104,105,107],by decide⟩
def scan : Routine 128 := receiverLoop 128 scanRoles Receiver.step
def scanData (data : Fin 30→List Bool) (counter index emitted : List Bool) : Fin 30→List Bool :=
  Function.update (Function.update (Function.update (Function.update data 6 counter) 4 index) 5 emitted) 7 []
theorem scanFrame_file (data : Fin 30→List Bool) (counter index emitted : List Bool) :
    receiverFrame scanRoles (file data) counter index emitted=file (scanData data counter index emitted) := by
  change Function.update (Function.update (Function.update (Function.update (file data)
    (context 6) counter) (context 4) index) (context 5) emitted) (context 7) []=_
  rw [file_update,file_update,file_update,file_update]
  rfl
def scanBound (input : Simulation.Input) : Nat :=
  Complexity.polynomial Receiver.stepCoefficient 61 (stateCapacity input)
def scannedData (input : Simulation.Input) (depth : Fin input.rounds.size) (counter : List Bool) : Fin 30→List Bool :=
  scanData (preparedData input depth counter) [] (List.replicate input.leaders.size true)
    (Encoding.sequence Encoding.vista (List.ofFn (Encoding.rawInputVistaRun input (depth.val+1)))).reverse
theorem scan_input_executes (input : Simulation.Input) (depth : Fin input.rounds.size)
    (counter : List Bool) (count : counter.length ≤ input.rounds.size)
    (shape : Encoding.matrixShape input.leaders.size input.rounds[depth.val]=true) :
    ∃ time ≤ input.leaders.size*(3*scanBound input+6)+1,
      Executes scan (file (preparedData input depth counter)) time (file (scannedData input depth counter)) := by
  let base := preparedData input depth counter
  let next := List.ofFn (Encoding.rawInputVistaRun input (depth.val+1))
  let capacity := stateCapacity input
  have baseBound := preparedData_bounded input depth counter count
  have positive : 1 ≤ capacity := by
    have one : 1 ≤ ((Encoding.networkInput.encode input).length+1)^6 := Nat.one_le_pow' _ _
    dsimp only [capacity,stateCapacity];omega
  have population : input.leaders.size ≤ capacity := by
    have bound := baseBound 6
    change (List.replicate input.leaders.size true).length ≤ capacity at bound
    simpa only [List.length_replicate] using bound
  have nextLength : (Encoding.sequence Encoding.vista next).length ≤ capacity := by
    have bound := viewArray_length_bound input (depth.val+1) (by have := depth.isLt;omega)
    rw [Encoding.rawInputVistaArrayRun_eq] at bound
    simp only [Encoding.array,Encoding.transport,Encoding.list,Array.toList_ofFn,List.length_ofFn,List.length_append] at bound
    change (Encoding.natural.encode input.leaders.size).length+(Encoding.sequence Encoding.vista next).length ≤ _ at bound
    dsimp only [capacity,stateCapacity]
    omega
  have each : ∀ (done : Nat) (vista : Executable.Vista),next[done]?=some vista →
      ∀ (remaining emitted : List Bool),remaining.length ≤ capacity → emitted.length ≤ capacity →
        ∃ time ≤ scanBound input,Executes Receiver.step
          (receiverFrame scanRoles (file base) remaining (List.replicate done true++[]) emitted) time
          (Function.update (receiverFrame scanRoles (file base) remaining (List.replicate done true++[]) emitted)
            (scanRoles 3) (Encoding.vista.encode vista)) := by
    intro done vista lookup remaining emitted remainingBound emittedBound
    have inside : done < input.leaders.size := by
      have member := (List.getElem?_eq_some_iff.mp lookup).1
      simpa only [next,List.length_ofFn] using member
    let receiver : Encoding.InputAgent input := ⟨done,inside⟩
    have viewEq : vista=Encoding.rawInputVistaRun input (depth.val+1) receiver := by
      have element := (List.getElem?_eq_some_iff.mp lookup).2
      simpa only [next,List.getElem_ofFn] using element.symm
    let data := scanData base remaining (List.replicate done true) emitted
    have leaderArray : Array.ofFn (Encoding.inputLeader input)=input.leaders := by
      exact Array.ext (by simp) (by intro i h₁ h₂;simp [Encoding.inputLeader])
    have bounded : ∀ r,(data r).length ≤ capacity := by
      intro r
      by_cases r4:r=4
      · subst r;simp only [data,scanData,Function.update_of_ne (by decide : (4:Fin 30)≠7),
          Function.update_of_ne (by decide : (4:Fin 30)≠5),Function.update_self,List.length_replicate]
        omega
      by_cases r5:r=5
      · subst r;simpa [data,scanData] using emittedBound
      by_cases r6:r=6
      · subst r;simpa [data,scanData] using remainingBound
      by_cases r7:r=7
      · subst r;simp [data,scanData]
      simpa only [data,scanData,Function.update_of_ne r4,Function.update_of_ne r5,
        Function.update_of_ne r6,Function.update_of_ne r7] using baseBound r
    obtain ⟨time,bound,run⟩ := Receiver.step_executes data input.leaders.size depth.val
      (Encoding.inputLeader input) (Encoding.rawInputVistaRun input depth.val) input.rounds[depth.val] receiver shape
      (by simp [data,scanData,base,preparedData,preparedRound,stateData])
      (by simp [data,scanData,base,preparedData,preparedRound,stateData,leaderArray])
      (by simp [data,scanData,base,preparedData,preparedRound,stateData,Encoding.rawInputVistaArrayRun_eq])
      (by simp [data,scanData,base,preparedData,preparedRound])
      (by simp [data,scanData,receiver]) (by
        intro r lo hi
        fin_cases r <;> simp_all [data,scanData,base,preparedData,preparedRound,stateData])
      capacity positive population bounded
    rw [receiverUpdated_input input depth shape receiver,←viewEq] at run
    refine ⟨time,bound,?_⟩
    simp only [List.append_nil,scanFrame_file]
    change Executes Receiver.step (file data) time
      (Function.update (file data) (context 7) (Encoding.vista.encode vista))
    rw [file_update]
    exact run
  have codeBound : ∀ vista∈next,(Encoding.vista.encode vista).length ≤ scanBound input := by
    intro vista member
    have length : (Encoding.vista.encode vista).length ≤ (Encoding.sequence Encoding.vista next).length := by
      rw [Encoding.sequence_length]
      exact List.single_le_sum (fun _ _=>Nat.zero_le _) _ (List.mem_map.mpr ⟨vista,member,rfl⟩)
    have power : capacity ≤ (capacity+1)^61 :=
      (Nat.le_succ _).trans (Nat.le_self_pow (by decide) _)
    have coefficient : 1 ≤ Receiver.stepCoefficient := by
      unfold Receiver.stepCoefficient
      omega
    have scale := Nat.mul_le_mul_right ((capacity+1)^61) coefficient
    change _ ≤ Receiver.stepCoefficient*(capacity+1)^61
    omega
  obtain ⟨time,bound,run⟩ := receiverLoop_bounded_executes 128 scanRoles Receiver.step (file base) next
    (List.replicate input.leaders.size true) [] [] (by simp [next]) (scanBound input) capacity
    (by simpa using population) (by simpa using nextLength) each codeBound
  rw [scanFrame_file,scanFrame_file] at run
  have initial : scanData base (List.replicate input.leaders.size true) [] []=base := by
    funext r
    fin_cases r <;> simp [scanData,base,preparedData,preparedRound,stateData]
  rw [initial] at run
  simp only [List.append_nil,List.length_ofFn,next] at run bound
  exact ⟨time,bound,run⟩
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option maxRecDepth 5000
set_option exponentiation.threshold 1000
def oneRound : Routine 128 := sequence prepareRound (sequence scan finishRound)
def oneRoundCoefficient : Nat :=
  (3*Receiver.stepCoefficient+NetworkRecognition.matrix.coefficient+100)*1001^62
theorem scannedData_bounded (input : Simulation.Input) (depth : Fin input.rounds.size)
    (counter : List Bool) (count : counter.length ≤ input.rounds.size) :
    ∀ r,(scannedData input depth counter r).length ≤ stateCapacity input := by
  have old := preparedData_bounded input depth counter count
  have next := viewArray_length_bound input (depth.val+1) (by have := depth.isLt;omega)
  rw [Encoding.rawInputVistaArrayRun_eq] at next
  simp only [Encoding.array,Encoding.transport,Encoding.list,Array.toList_ofFn,
    List.length_ofFn,List.length_append] at next
  have n := Encoding.network_agents_le_length input
  have linear : (Encoding.networkInput.encode input).length+1 ≤
      ((Encoding.networkInput.encode input).length+1)^6 := Nat.le_self_pow (by decide) _
  intro r
  by_cases r4:r=4
  · subst r
    simp only [scannedData,scanData,Function.update_of_ne (by decide : (4:Fin 30)≠7),
      Function.update_of_ne (by decide : (4:Fin 30)≠5),Function.update_self,List.length_replicate]
    dsimp [stateCapacity];omega
  by_cases r5:r=5
  · subst r
    simp only [scannedData,scanData,Function.update_of_ne (by decide : (5:Fin 30)≠7),Function.update_self,List.length_reverse]
    dsimp [stateCapacity];omega
  by_cases r6:r=6
  · subst r;simp [scannedData,scanData]
  by_cases r7:r=7
  · subst r;simp [scannedData,scanData]
  simpa only [scannedData,scanData,Function.update_of_ne r4,Function.update_of_ne r5,
    Function.update_of_ne r6,Function.update_of_ne r7] using old r
private theorem round_budget_arithmetic (c p C X Y source population parserCost scanCost : Nat)
    (sourceBound : source ≤ C) (populationBound : population ≤ C) (successor : C+1=X)
    (linear : X≤ Y) (_positive : 1≤ Y) (parserBound : parserCost≤ p*Y)
    (scanBounded : scanCost≤3*c*Y+6*X) :
    parserCost+14*source+5*population+22+(scanCost+1)+40*X+2≤(3*c+p+100)*Y := by
  rw [Nat.add_mul,Nat.add_mul,Nat.mul_assoc 3]
  rw [Nat.mul_assoc 3] at scanBounded
  omega
theorem oneRound_budget (input : Simulation.Input) (depth : Fin input.rounds.size)
    (counter : List Bool) (count : counter.length ≤ input.rounds.size) :
    prepareRoundBudget (stateData input depth.val counter)+
      (input.leaders.size*(3*scanBound input+6)+1)+40*(stateCapacity input+1)+2 ≤
      oneRoundCoefficient*((Encoding.networkInput.encode input).length+1)^372 := by
  let C := stateCapacity input
  let X := C+1
  have old := stateData_bounded input depth.val counter (Nat.le_of_lt depth.isLt) count
  have source : (stateData input depth.val counter 20).length ≤ C := old 20
  have population : input.leaders.size ≤ C := by
    have bound := old 22
    change (List.replicate input.leaders.size true).length ≤ C at bound
    simpa only [List.length_replicate] using bound
  have positive : 1 ≤ X := by dsimp [X];omega
  have linear : X ≤ X^62 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ X^62 := one_le_pow₀ positive
  have parserDegree : NetworkRecognition.matrix.exponent ≤ 62 := by decide
  have parserPower := (Nat.pow_le_pow_left (show (stateData input depth.val counter 20).length+1 ≤ X by
    dsimp [X];omega) NetworkRecognition.matrix.exponent).trans
    (Nat.pow_le_pow_right positive parserDegree)
  have parserBound := Nat.mul_le_mul_left NetworkRecognition.matrix.coefficient parserPower
  have scanBounded := Nat.mul_le_mul_right (3*scanBound input+6) (show input.leaders.size ≤ X by dsimp [X];omega)
  have scanIdentity : X*(3*scanBound input+6)=3*Receiver.stepCoefficient*X^62+6*X := by
    change X*(3*(Receiver.stepCoefficient*X^61)+6)=3*Receiver.stepCoefficient*X^62+6*X
    rw [Nat.mul_add,←Nat.mul_assoc 3, Nat.mul_comm X (3*Receiver.stepCoefficient*X^61),
      Nat.mul_assoc (3*Receiver.stepCoefficient),←Nat.pow_succ,Nat.mul_comm X 6]
  rw [scanIdentity] at scanBounded
  have total : prepareRoundBudget (stateData input depth.val counter)+
      (input.leaders.size*(3*scanBound input+6)+1)+40*(stateCapacity input+1)+2 ≤
      (3*Receiver.stepCoefficient+NetworkRecognition.matrix.coefficient+100)*X^62 := by
    dsimp only [prepareRoundBudget,Complexity.polynomial]
    rw [show (stateData input depth.val counter 22).length=input.leaders.size by simp [stateData]]
    exact round_budget_arithmetic Receiver.stepCoefficient NetworkRecognition.matrix.coefficient
      C X (X^62) (stateData input depth.val counter 20).length input.leaders.size _ _
      source population rfl linear one parserBound scanBounded
  have cap : X ≤ 1001*((Encoding.networkInput.encode input).length+1)^6 := by
    have p : 1 ≤ ((Encoding.networkInput.encode input).length+1)^6 := Nat.one_le_pow' _ _
    dsimp only [X,C,stateCapacity]
    omega
  calc
    _ ≤ (3*Receiver.stepCoefficient+NetworkRecognition.matrix.coefficient+100)*X^62 := total
    _ ≤ (3*Receiver.stepCoefficient+NetworkRecognition.matrix.coefficient+100)*
      (1001*((Encoding.networkInput.encode input).length+1)^6)^62 :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left cap 62)
    _ = _ := by
      change _=((3*Receiver.stepCoefficient+NetworkRecognition.matrix.coefficient+100)*1001^62)*
        ((Encoding.networkInput.encode input).length+1)^372
      rw [Nat.mul_pow,←Nat.pow_mul,←Nat.mul_assoc]
theorem oneRound_executes (input : Simulation.Input) (depth : Fin input.rounds.size)
    (counter : List Bool) (count : counter.length ≤ input.rounds.size)
    (valid : Encoding.networkValid input=true) :
    ∃ time ≤ oneRoundCoefficient*((Encoding.networkInput.encode input).length+1)^372,
      Executes oneRound (file (stateData input depth.val counter)) time
        (file (stateData input (depth.val+1) counter)) := by
  have shape := ((Encoding.networkValid_iff input).mp valid).2.2 depth |>.1
  obtain ⟨tp,bp,rp⟩ := prepareRound_input_executes input depth counter
  obtain ⟨ts,bs,rs⟩ := scan_input_executes input depth counter count shape
  let next := List.ofFn (Encoding.rawInputVistaRun input (depth.val+1))
  let after := scannedData input depth counter
  obtain ⟨tf,bf,rf⟩ := finishRound_executes after depth.val next
    (by simp [after,scannedData,scanData,preparedData,preparedRound,stateData])
    (by simp [after,scannedData,scanData,next])
    (by simp [after,scannedData,scanData,preparedData,preparedRound,stateData,next])
    (by simp [after,scannedData,scanData,preparedData,preparedRound,stateData])
    (by simp [after,scannedData,scanData,preparedData,preparedRound,stateData])
    (by simp [after,scannedData,scanData,preparedData,preparedRound,stateData])
    (stateCapacity input) (scannedData_bounded input depth counter count)
  have final : finishedRound after depth.val next=stateData input (depth.val+1) counter := by
    funext r
    fin_cases r <;> simp [finishedRound,after,scannedData,scanData,preparedData,preparedRound,stateData,next,
      Encoding.rawInputVistaArrayRun_eq,Encoding.array,Encoding.transport,matrixCodec]
  rw [final] at rf
  refine ⟨_,?_,rp.sequence (rs.sequence rf)⟩
  have total := oneRound_budget input depth counter count
  omega
end Counting.StackMachine.NetworkVista.Run
end
section
namespace Counting.StackMachine.NetworkVista.Run
open Routine RealizabilityCall
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
set_option exponentiation.threshold 1024
private theorem roundsCost_bound (C L count time : Nat) (population : count ≤ L)
    (bound : time ≤ count*(C*(L+1)^372+2)+1) :
    time ≤ (C+3)*(L+1)^373 := by
  have scaled := Nat.mul_le_mul_right (C*(L+1)^372+2) (show count≤ L+1 by omega)
  have linear : L+1≤(L+1)^373 := Nat.le_self_pow (by decide) _
  have one : 1≤(L+1)^373 := Nat.one_le_pow' _ _
  have powers : (L+1)*(C*(L+1)^372)=C*(L+1)^373 := by
    rw [pow_succ (L+1) 372]
    exact (Nat.mul_left_comm (L+1) C ((L+1)^372)).trans
      (congrArg (C*·) (Nat.mul_comm (L+1) ((L+1)^372)))
  simp only [Nat.mul_add] at scaled bound
  rw [powers] at scaled
  rw [Nat.add_mul]
  omega
private theorem completeCost_bound (C A N a b c : Nat) (positive : 1≤ N)
    (first : a≤ A*N^3) (middle : b≤(C+3)*N^373) (last : c≤141000*N^6) :
    a+1+(b+1+c) ≤ (C+A+141010)*N^373 := by
  have p3 : N^3≤ N^373 := Nat.pow_le_pow_right positive (by decide)
  have p6 : N^6≤ N^373 := Nat.pow_le_pow_right positive (by decide)
  have one : 1≤ N^373 := one_le_pow₀ positive
  have f := first.trans (Nat.mul_le_mul_left A p3)
  have l := last.trans (Nat.mul_le_mul_left 141000 p6)
  rw [Nat.add_mul] at middle
  rw [Nat.add_mul,Nat.add_mul]
  omega
def allRounds : Routine 128 := forEach (context 21) oneRound
theorem allRounds_executes (input : Simulation.Input) (valid : Encoding.networkValid input=true) :
    ∃ time ≤ (oneRoundCoefficient+3)*((Encoding.networkInput.encode input).length+1)^373,
      Executes allRounds (file (stateData input 0 (List.replicate input.rounds.size true))) time
        (file (stateData input input.rounds.size [])) := by
  obtain ⟨time,bound,run⟩ := roundLoop_executes input oneRound
    (oneRoundCoefficient*((Encoding.networkInput.encode input).length+1)^372)
    (fun depth counter count=>oneRound_executes input depth counter count valid)
    0 (List.replicate input.rounds.size true) (by simp)
  simp only [List.length_replicate,Nat.zero_add] at bound run
  exact ⟨time,roundsCost_bound _ _ _ _ (Encoding.network_rounds_le_length input) bound,run⟩
def complete : Routine 128 := sequence setup (sequence allRounds finish)
def completeCoefficient : Nat := oneRoundCoefficient+setupCoefficient+141010
theorem complete_executes (input : Simulation.Input) (valid : Encoding.networkValid input=true) :
    ∃ time ≤ completeCoefficient*((Encoding.networkInput.encode input).length+1)^373,
      Executes complete (inputStore 128 (Encoding.networkInput.encode input)) time
        (outputStore 128 ((Encoding.array Encoding.vista).encode (Encoding.rawInputVistas input))) := by
  obtain ⟨t0,b0,r0⟩ := setup_state_executes input
  obtain ⟨t1,b1,r1⟩ := allRounds_executes input valid
  obtain ⟨t2,b2,r2⟩ := finish_state_executes input
  refine ⟨_,?_,r0.sequence (r1.sequence r2)⟩
  exact completeCost_bound oneRoundCoefficient setupCoefficient _ _ _ _ (by omega) b0 b1 b2
end Counting.StackMachine.NetworkVista.Run
end


