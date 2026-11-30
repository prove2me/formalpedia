-- Prove2me | Definitions.hex_55.hex_0e.Def_ADDN_A10_039
-- name    : ADDN_A10_039
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T17:30:06.803694+00:00
-- url     : https://prove2.me/theorems/550ea9d4-9fbc-5809-a4f9-88c1cdc37271
-- title:
--   ADDN library part A10_039
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagImportPolynomial`, `Counting.StackVistaMessageStep`, `Counting.StackVistaMessageLoop`, `Counting.StackVistaMessages`, `Counting.StackVistaMessagesComplete` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A09_038`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_f1.hex_98.Def_ADDN_A09_038

section
namespace Counting.StackMachine.DagUpdate.Import
open Routine
set_option backward.isDefEq.respectTransparency false
theorem loopBudget_suffix_bound (pool : Array Executable.Node) (nodes : List Executable.Node)
    (sourceLength : Nat) (visited remaining : List Executable.Node)
    (partition : visited++remaining=nodes) :
    let state := visited.foldl advance (pool,#[])
    loopBudget state.2 state.1 remaining sourceLength ≤
      remaining.length*(importStepCoefficient*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.list Encoding.node).encode nodes).length+sourceLength+1)^14+2)+1 := by
  induction remaining generalizing visited with
  | nil => simp [loopBudget]
  | cons node remaining ih =>
    let state := visited.foldl advance (pool,#[])
    have inside : visited.length < nodes.length := by
      rw [←partition,List.length_append,List.length_cons]
      omega
    have stateEq : Executable.importPrefixState pool nodes visited.length=state := by
      simp only [Executable.importPrefixState,←partition,List.take_left]
      rfl
    have nodeEq : nodes[visited.length]'inside=node := by simp [←partition]
    have first := stepBudget_prefix pool nodes visited.length sourceLength inside
    rw [stateEq,nodeEq] at first
    have tail := ih (visited++[node]) (by simpa only [List.append_assoc,List.singleton_append] using partition)
    have nextEq : (visited++[node]).foldl advance (pool,#[])=advance state node := by
      simp only [List.foldl_append,List.foldl_cons,List.foldl_nil,state]
    dsimp only at tail
    rw [nextEq] at tail
    change loopBudget state.2 state.1 (node::remaining) sourceLength ≤ _
    simp only [loopBudget,List.length_cons,Nat.add_mul,Nat.one_mul]
    change stepBudget state.2 state.1 node sourceLength+2+
      loopBudget (advance state node).2 (advance state node).1 remaining sourceLength ≤ _
    omega
theorem loopBudget_polynomial (pool : Array Executable.Node) (nodes : List Executable.Node)
    (sourceLength : Nat) :
    loopBudget #[] pool nodes sourceLength ≤
      (importStepCoefficient+3)*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.list Encoding.node).encode nodes).length+sourceLength+1)^15 := by
  obtain ⟨K,hK⟩ : ∃ K,K=((Encoding.array Encoding.node).encode pool).length+
    ((Encoding.list Encoding.node).encode nodes).length+sourceLength+1:=⟨_,rfl⟩
  rw [← hK]
  have bound := loopBudget_suffix_bound pool nodes sourceLength [] nodes rfl
  simp only [List.foldl_nil] at bound
  change loopBudget #[] pool nodes sourceLength ≤ nodes.length*(importStepCoefficient*(((Encoding.array Encoding.node).encode pool).length+
    ((Encoding.list Encoding.node).encode nodes).length+sourceLength+1)^14+2)+1 at bound
  rw [← hK] at bound
  have count : nodes.length ≤ ((Encoding.list Encoding.node).encode nodes).length := by
    simpa only [Encoding.array,Encoding.transport,List.toList_toArray,List.size_toArray] using
      Encoding.array_size_le_length Encoding.node nodes.toArray (fun node _=>Encoding.node_positive_length node)
  have countK : nodes.length ≤ K := by omega
  have positive : 1 ≤ K := by omega
  have multiply := Nat.mul_le_mul_right (importStepCoefficient*K^14+2) countK
  have linear : K ≤ K^15 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^15 := one_le_pow₀ positive
  have power : K*K^14=K^15 := by ring
  change _ ≤ (importStepCoefficient+3)*K^15
  nlinarith only [bound,multiply,linear,one,power]
def importCoefficient : Nat := importStepCoefficient+1830
theorem importNodesBudget_polynomial (pool : Array Executable.Node) (nodes : List Executable.Node)
    (sourceLength : Nat) :
    importNodesBudget pool nodes sourceLength ≤
      importCoefficient*(((Encoding.array Encoding.node).encode pool).length+
        ((Encoding.list Encoding.node).encode nodes).length+sourceLength+1)^15 := by
  let K := ((Encoding.array Encoding.node).encode pool).length+
    ((Encoding.list Encoding.node).encode nodes).length+sourceLength+1
  have loopBound := loopBudget_polynomial pool nodes sourceLength
  change loopBudget #[] pool nodes sourceLength ≤ (importStepCoefficient+3)*K^15 at loopBound
  have positive : 1 ≤ K := by dsimp only [K];omega
  have base : sourceLength+1 ≤ K := by dsimp only [K];omega
  have header := Nat.pow_le_pow_left base 3
  have cubic : K^3 ≤ K^15 := Nat.pow_le_pow_right positive (by decide)
  have count : nodes.length ≤ ((Encoding.list Encoding.node).encode nodes).length := by
    simpa only [Encoding.array,Encoding.transport,List.toList_toArray,List.size_toArray] using
      Encoding.array_size_le_length Encoding.node nodes.toArray (fun node _=>Encoding.node_positive_length node)
  have countK : nodes.length ≤ K := by dsimp only [K];omega
  have linear : K ≤ K^15 := Nat.le_self_pow (by decide) _
  have one : 1 ≤ K^15 := one_le_pow₀ positive
  change importNodesBudget pool nodes sourceLength ≤ importCoefficient*K^15
  dsimp only [importNodesBudget,importCoefficient]
  nlinarith only [loopBound,header,cubic,countK,linear,one]
theorem importNodes_executes_polynomial (store : Store 94) (pool : Array Executable.Node)
    (nodes : List Executable.Node) (suffix : List Bool)
    (source : store 70=(Encoding.list Encoding.node).encode nodes++suffix)
    (poolAt : store 64=(Encoding.array Encoding.node).encode pool)
    (status : store 71=[true])
    (empty : ∀ r : Fin 96,(r.val ≤ 68 ∧ r≠64) ∨ r=72 ∨ r=73 → store r=[]) :
    ∃ time ≤ (importCoefficient*2^15)*((store 70).length+(store 64).length+1)^15,
      Executes importNodes store time (importResult store pool nodes suffix) := by
  obtain ⟨time,bound,ran⟩ := importNodes_executes store pool nodes suffix source poolAt status empty
  refine ⟨time,bound.trans ((importNodesBudget_polynomial pool nodes _).trans ?_),ran⟩
  have sourceBound : ((Encoding.list Encoding.node).encode nodes).length ≤ (store 70).length := by
    rw [source,List.length_append]
    omega
  have base : ((Encoding.array Encoding.node).encode pool).length+
      ((Encoding.list Encoding.node).encode nodes).length+(store 70).length+1 ≤
      2*((store 70).length+(store 64).length+1) := by rw [poolAt];omega
  calc
    _ ≤ importCoefficient*(2*((store 70).length+(store 64).length+1))^15 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left base 15)
    _ = _ := by ring
end Counting.StackMachine.DagUpdate.Import
end
section
namespace Counting.StackMachine.DagUpdate.Receive
open Routine
set_option backward.isDefEq.respectTransparency false
def messageCodec : Encoding.Codec (Executable.Vista×Nat) :=
  Encoding.product Encoding.vista Encoding.natural
def messageStep : Routine 94 := sequence Import.importNodes mergeTail
def messageStepBudget (pool : Array Executable.Node) (message : Executable.Vista×Nat)
    (edges : List (Nat×Nat)) (sourceLength : Nat) : Nat :=
  Import.importNodesBudget pool message.1.nodes.toList sourceLength+1+
    mergeTailBudget (Executable.importVista pool message.1).2 message.1.bottom message.2 edges
def messageResult (store : Store 94) (state : Executable.MergeState)
    (message : Executable.Vista×Nat) (suffix : List Bool) : Store 94 :=
  let next := Executable.mergeMessage state message
  Function.update (Function.update (Function.update store 70 suffix)
    64 ((Encoding.array Encoding.node).encode next.1))
    75 ((Encoding.list edgeCodec).encode next.2)
theorem messageStep_executes (store : Store 94) (state : Executable.MergeState)
    (message : Executable.Vista×Nat) (suffix : List Bool)
    (source : store 70=messageCodec.encode message++suffix)
    (poolAt : store 64=(Encoding.array Encoding.node).encode state.1)
    (edgesAt : store 75=(Encoding.list edgeCodec).encode state.2)
    (status : store 71=[true])
    (empty : ∀ r : Fin 96,r.val≤73 → r≠64 → r≠70 → r≠71 → store r=[]) :
    ∃ time ≤ messageStepBudget state.1 message state.2 (store 70).length,
      Executes messageStep store time (messageResult store state message suffix) := by
  let tail := Encoding.natural.encode message.1.bottom++Encoding.natural.encode message.2++suffix
  have input : store 70=(Encoding.array Encoding.node).encode message.1.nodes++tail := by
    simpa only [messageCodec,Encoding.product,Encoding.vista,Encoding.transport,
      Encoding.array,List.append_assoc,tail] using source
  obtain ⟨importTime,importBound,importRun⟩ := Import.importNodes_executes_importVista
    store state.1 message.1 tail input poolAt status (by
      intro r eligible
      rcases eligible with ⟨small,ne⟩|rfl|rfl
      · apply empty r (by omega) ne
        · intro eq;subst r;norm_num at small
        · intro eq;subst r;norm_num at small
      · exact empty _ (by decide) (by decide) (by decide) (by decide)
      · exact empty _ (by decide) (by decide) (by decide) (by decide))
  let imported := Function.update (Function.update (Function.update store 70 tail)
    1 ((Encoding.array Encoding.natural).encode (Executable.importVista state.1 message.1).2))
    64 ((Encoding.array Encoding.node).encode (Executable.importVista state.1 message.1).1)
  have scratch (r : Fin 96) (small : r.val≤34) (ne : r≠1) : imported r=[] := by
    have n64 : r≠64 := by intro eq;subst r;norm_num at small
    have n70 : r≠70 := by intro eq;subst r;norm_num at small
    have n71 : r≠71 := by intro eq;subst r;norm_num at small
    simp [imported,n64,n70,ne,empty r (by omega) n64 n70 n71]
  obtain ⟨tailTime,tailBound,tailRun⟩ := mergeTail_executes imported
    (Executable.importVista state.1 message.1).2 message.1.bottom message.2 state.2 suffix
    (by simp [imported,tail]) (by simp [imported])
    (by simp [imported,edgesAt]) scratch
  have final : Function.update (Function.update (Function.update imported 70 suffix) 1 []) 75
      ((Encoding.list edgeCodec).encode
        (Executable.addCount ((Executable.importVista state.1 message.1).2[message.1.bottom]?.getD 0)
          message.2 state.2))=messageResult store state message suffix := by
    funext r
    by_cases r1 : r=1 <;> by_cases r64 : r=64 <;> by_cases r70 : r=70 <;>
      by_cases r75 : r=75 <;>
      simp [messageResult,Executable.mergeMessage,imported,r1,r64,r70,r75,empty]
  rw [final] at tailRun
  exact ⟨_,by unfold messageStepBudget;omega,importRun.sequence tailRun⟩
end Counting.StackMachine.DagUpdate.Receive
end
section
namespace Counting.StackMachine.DagUpdate.Receive
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
abbrev messageLoop : Routine 94 := forEach 76 messageStep
def messageLoopBudget (state : Executable.MergeState) : List (Executable.Vista×Nat) → List Bool → Nat
  | [],_ => 1
  | message::messages,suffix =>
      messageStepBudget state.1 message state.2
        (Encoding.sequence messageCodec (message::messages)++suffix).length+2+
      messageLoopBudget (Executable.mergeMessage state message) messages suffix
def messagesResult (store : Store 94) (state : Executable.MergeState)
    (messages : List (Executable.Vista×Nat)) (suffix : List Bool) : Store 94 :=
  let next := messages.foldl Executable.mergeMessage state
  Function.update (Function.update (Function.update (Function.update store 70 suffix)
    64 ((Encoding.array Encoding.node).encode next.1))
    75 ((Encoding.list edgeCodec).encode next.2)) 76 []
theorem messageLoop_executes (store : Store 94) (state : Executable.MergeState)
    (messages : List (Executable.Vista×Nat)) (suffix : List Bool)
    (source : store 70=Encoding.sequence messageCodec messages++suffix)
    (poolAt : store 64=(Encoding.array Encoding.node).encode state.1)
    (edgesAt : store 75=(Encoding.list edgeCodec).encode state.2)
    (status : store 71=[true])
    (counter : store 76=List.replicate messages.length true)
    (empty : ∀ r : Fin 96,r.val≤73 → r≠64 → r≠70 → r≠71 → store r=[]) :
    ∃ time ≤ messageLoopBudget state messages suffix,
      Executes messageLoop store time (messagesResult store state messages suffix) := by
  induction messages generalizing store state with
  | nil =>
    have counterEmpty : store 76=[] := by simpa using counter
    have sourceAt : store 70=suffix := by simpa [Encoding.sequence] using source
    obtain ⟨run,halt⟩ := repeat_empty (76:Fin 96) messageStep store counterEmpty
    have final : messagesResult store state [] suffix=store := by
      funext r
      by_cases r64 : r=64 <;> by_cases r70 : r=70 <;> by_cases r75 : r=75 <;>
        by_cases r76 : r=76 <;>
        simp [messagesResult,r64,r70,r75,r76,poolAt,edgesAt,sourceAt,counterEmpty]
    exact ⟨1,le_rfl,⟨1,store⟩,run,halt,final.symm⟩
  | cons message messages ih =>
    let consumed := Function.update store 76 (List.replicate messages.length true)
    have consumedEmpty (r : Fin 96) (small : r.val≤73) (n64 : r≠64)
        (n70 : r≠70) (n71 : r≠71) : consumed r=[] := by
      have n76 : r≠76 := by intro eq;subst r;norm_num at small
      simp [consumed,n76,empty r small n64 n70 n71]
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩ := messageStep_executes
      consumed state message (Encoding.sequence messageCodec messages++suffix)
      (by simpa [consumed,Encoding.sequence,List.append_assoc] using source)
      (by simp [consumed,poolAt]) (by simp [consumed,edgesAt])
      (by simp [consumed,status]) consumedEmpty
    let next := Executable.mergeMessage state message
    let middle := messageResult consumed state message (Encoding.sequence messageCodec messages++suffix)
    have middleEmpty (r : Fin 96) (small : r.val≤73) (n64 : r≠64)
        (n70 : r≠70) (n71 : r≠71) : middle r=[] := by
      have n75 : r≠75 := by intro eq;subst r;norm_num at small
      simp [middle,messageResult,n64,n70,n75,consumedEmpty r small n64 n70 n71]
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩ := ih middle next
      (by simp [middle,messageResult]) (by simp [middle,messageResult,next])
      (by simp [middle,messageResult,next]) (by simp [middle,messageResult,consumed,status])
      (by simp [middle,messageResult,consumed]) middleEmpty
    have iteration := repeat_iteration (76:Fin 96) messageStep store true
      (List.replicate messages.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using counter)
      bodyTime bodyFinish bodyRun bodyHalt
    have final : messagesResult middle next messages suffix=
        messagesResult store state (message::messages) suffix := by
      funext r
      by_cases r64 : r=64 <;> by_cases r70 : r=70 <;> by_cases r75 : r=75 <;>
        by_cases r76 : r=76 <;>
        simp [messagesResult,middle,messageResult,consumed,next,r64,r70,r75,r76]
    refine ⟨bodyTime+2+tailTime,?_,tailFinish,?_,tailHalt,tailStore.trans final⟩
    · have inputSame : consumed 70=Encoding.sequence messageCodec (message::messages)++suffix := by
        simpa [consumed] using source
      rw [inputSame] at bodyBound
      change _ ≤ messageStepBudget state.1 message state.2
        (Encoding.sequence messageCodec (message::messages)++suffix).length+2+
          messageLoopBudget next messages suffix
      omega
    · rw [Machine.run_add,iteration,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.DagUpdate.Receive
end
section
namespace Counting.StackMachine.DagUpdate.Receive
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def messagesHeaderRoles : FullListWorkspace 79 :=
  ⟨![70,71,2,3,76,5,6,7,8,9,10,11,12,13,14,15,16],by decide⟩
def messagesHeader : Routine 94 := readListHeader 79 messagesHeaderRoles
theorem messagesHeader_executes (store : Store 94) (messages : List (Executable.Vista×Nat))
    (suffix : List Bool)
    (source : store 70=(Encoding.list messageCodec).encode messages++suffix)
    (status : store 71=[true])
    (empty : ∀ r : Fin 96,(2≤ r.val ∧ r.val≤16) ∨ r=76 → store r=[]) :
    ∃ time ≤ 1820*((store 70).length+1)^3,
      Executes messagesHeader store time
        (Function.update (Function.update store 70 (Encoding.sequence messageCodec messages++suffix))
          76 (List.replicate messages.length true)) := by
  apply readListHeader_canonical 79 messagesHeaderRoles store true [] status _ messageCodec _ messages suffix source
  · intro r member
    fin_cases r <;> simp_all [messagesHeaderRoles]
  · intro message
    simp only [messageCodec,Encoding.product,List.length_append,Encoding.natural_length]
    omega
def mergeMessages : Routine 94 := sequence messagesHeader messageLoop
theorem mergeMessages_executes (store : Store 94) (state : Executable.MergeState)
    (messages : List (Executable.Vista×Nat)) (suffix : List Bool)
    (source : store 70=(Encoding.list messageCodec).encode messages++suffix)
    (poolAt : store 64=(Encoding.array Encoding.node).encode state.1)
    (edgesAt : store 75=(Encoding.list edgeCodec).encode state.2)
    (status : store 71=[true]) (counterEmpty : store 76=[])
    (empty : ∀ r : Fin 96,r.val≤73 → r≠64 → r≠70 → r≠71 → store r=[]) :
    ∃ time ≤ 1820*((store 70).length+1)^3+1+messageLoopBudget state messages suffix,
      Executes mergeMessages store time (messagesResult store state messages suffix) := by
  obtain ⟨headerTime,headerBound,headerRun⟩ := messagesHeader_executes store messages suffix source status (by
    intro r eligible
    rcases eligible with ⟨lower,upper⟩|rfl
    · apply empty r (by omega)
      · intro eq;subst r;norm_num at upper
      · intro eq;subst r;norm_num at upper
      · intro eq;subst r;norm_num at upper
    · exact counterEmpty)
  let ready := Function.update (Function.update store 70 (Encoding.sequence messageCodec messages++suffix))
    76 (List.replicate messages.length true)
  have readyEmpty (r : Fin 96) (small : r.val≤73) (n64 : r≠64) (n70 : r≠70)
      (n71 : r≠71) : ready r=[] := by
    have n76 : r≠76 := by intro eq;subst r;norm_num at small
    simp [ready,n76,n70,empty r small n64 n70 n71]
  obtain ⟨loopTime,loopBound,loopRun⟩ := messageLoop_executes ready state messages suffix
    (by simp [ready]) (by simp [ready,poolAt]) (by simp [ready,edgesAt])
    (by simp [ready,status]) (by simp [ready]) readyEmpty
  have final : messagesResult ready state messages suffix=messagesResult store state messages suffix := by
    funext r
    by_cases r64 : r=64 <;> by_cases r70 : r=70 <;> by_cases r75 : r=75 <;>
      by_cases r76 : r=76 <;> simp [messagesResult,ready,r64,r70,r75,r76]
  rw [final] at loopRun
  exact ⟨_,by omega,headerRun.sequence loopRun⟩
end Counting.StackMachine.DagUpdate.Receive
end
section
namespace Counting.StackMachine.DagUpdate.Receive
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def messagesInput (state : Executable.MergeState) (messages : List (Executable.Vista×Nat)) : List Bool :=
  Encoding.frame ((Encoding.array Encoding.node).encode state.1)++
    Encoding.frame ((Encoding.list edgeCodec).encode state.2)++(Encoding.list messageCodec).encode messages
def messagesOutput (state : Executable.MergeState) (messages : List (Executable.Vista×Nat)) : List Bool :=
  let next := messages.foldl Executable.mergeMessage state
  (Encoding.product (Encoding.array Encoding.node) (Encoding.list edgeCodec)).encode next
def prepareMessages : Routine 94 := sequence (ofProgram (unframeProgram 93 0 64 69))
  (sequence (ofProgram (unframeProgram 93 0 75 69))
    (sequence (move 93 0 70 69) (pushBit 71 true)))
def preparedMessages (state : Executable.MergeState) (messages : List (Executable.Vista×Nat)) : Store 94 :=
  Function.update (Function.update (Function.update (Function.update (fun _=>[])
    64 ((Encoding.array Encoding.node).encode state.1))
    75 ((Encoding.list edgeCodec).encode state.2))
    70 ((Encoding.list messageCodec).encode messages)) 71 [true]
theorem prepareMessages_executes (state : Executable.MergeState) (messages : List (Executable.Vista×Nat)) :
    Executes prepareMessages (inputStore 94 (messagesInput state messages))
      (5*((Encoding.array Encoding.node).encode state.1).length+
        5*((Encoding.list edgeCodec).encode state.2).length+
        6*((Encoding.list messageCodec).encode messages).length+12)
      (preparedMessages state messages) := by
  let pool := (Encoding.array Encoding.node).encode state.1
  let edges := (Encoding.list edgeCodec).encode state.2
  let source := (Encoding.list messageCodec).encode messages
  let initial := inputStore 94 (messagesInput state messages)
  have first := unframe_canonical_executes 93 (0:Fin 96) 64 69
    (by decide) (by decide) (by decide) initial pool (Encoding.frame edges++source)
    (by simp [initial,inputStore,messagesInput,pool,edges,source,List.append_assoc]) rfl
  rw [show initial 64=[] by rfl,List.append_nil] at first
  let pooled := Function.update (Function.update initial 0 (Encoding.frame edges++source)) 64 pool
  have second := unframe_canonical_executes 93 (0:Fin 96) 75 69
    (by decide) (by decide) (by decide) pooled edges source (by simp [pooled])
    (by simp [pooled,initial,inputStore])
  rw [show pooled 75=[] by simp [pooled,initial,inputStore],List.append_nil] at second
  let parsed := Function.update (Function.update pooled 0 source) 75 edges
  have moving := move_executes 93 (0:Fin 96) 70 69 (by decide) (by decide) (by decide)
    parsed (by simp [parsed,pooled,initial,inputStore])
  rw [show parsed 0=source by simp [parsed],
    show parsed 70=[] by simp [parsed,pooled,initial,inputStore],List.append_nil] at moving
  let moved := Function.update (Function.update parsed 70 source) 0 []
  have flag := pushBit_executes (71:Fin 96) true moved
  rw [show moved 71=[] by simp [moved,parsed,pooled,initial,inputStore]] at flag
  have final : Function.update moved 71 [true]=preparedMessages state messages := by
    funext r
    by_cases r0 : r=0 <;> by_cases r64 : r=64 <;> by_cases r70 : r=70 <;>
      by_cases r71 : r=71 <;> by_cases r75 : r=75 <;>
      simp [preparedMessages,moved,parsed,pooled,initial,inputStore,
        r0,r64,r70,r71,r75,pool,edges,source]
  rw [final] at flag
  convert first.sequence (second.sequence (moving.sequence flag)) using 1 <;>
    first | rfl | (dsimp only [pool,edges,source];omega)
def finishMessages : Routine 94 := sequence (move 93 75 1 69)
  (sequence (move 93 64 1 69) (clear 71))
theorem finishMessages_executes (state : Executable.MergeState) (messages : List (Executable.Vista×Nat)) :
    let next := messages.foldl Executable.mergeMessage state
    Executes finishMessages (messagesResult (preparedMessages state messages) state messages [])
      (6*((Encoding.array Encoding.node).encode next.1).length+
        6*((Encoding.list edgeCodec).encode next.2).length+12)
      (outputStore 94 (messagesOutput state messages)) := by
  let next := messages.foldl Executable.mergeMessage state
  let after := messagesResult (preparedMessages state messages) state messages []
  let pool := (Encoding.array Encoding.node).encode next.1
  let edges := (Encoding.list edgeCodec).encode next.2
  have first := move_executes 93 (75:Fin 96) 1 69 (by decide) (by decide) (by decide)
    after (by simp [after,messagesResult,preparedMessages])
  rw [show after 75=edges by simp [after,messagesResult,edges,next],
    show after 1=[] by simp [after,messagesResult,preparedMessages],List.append_nil] at first
  let edged := Function.update (Function.update after 1 edges) 75 []
  have second := move_executes 93 (64:Fin 96) 1 69 (by decide) (by decide) (by decide)
    edged (by simp [edged,after,messagesResult,preparedMessages])
  rw [show edged 64=pool by simp [edged,after,messagesResult,pool,next],
    show edged 1=edges by simp [edged]] at second
  let pooled := Function.update (Function.update edged 1 (pool++edges)) 64 []
  have clearFlag := clear_executes (71:Fin 96) pooled
  rw [show pooled 71=[true] by simp [pooled,edged,after,messagesResult,preparedMessages],
    List.length_singleton] at clearFlag
  have final : Function.update pooled 71 []=outputStore 94 (messagesOutput state messages) := by
    funext r
    by_cases r1 : r=1 <;> by_cases r64 : r=64 <;> by_cases r70 : r=70 <;>
      by_cases r71 : r=71 <;> by_cases r75 : r=75 <;> by_cases r76 : r=76 <;>
      simp [pooled,edged,after,messagesResult,preparedMessages,outputStore,messagesOutput,
        Encoding.product,r1,r64,r70,r71,r75,r76,pool,edges,next]
  rw [final] at clearFlag
  convert first.sequence (second.sequence clearFlag) using 1 <;>
    first | rfl | (dsimp only [pool,edges,next];omega)
def completeMessages : Routine 94 := sequence prepareMessages (sequence mergeMessages finishMessages)
def completeMessagesBudget (state : Executable.MergeState) (messages : List (Executable.Vista×Nat)) : Nat :=
  let next := messages.foldl Executable.mergeMessage state
  5*((Encoding.array Encoding.node).encode state.1).length+
    5*((Encoding.list edgeCodec).encode state.2).length+
    6*((Encoding.list messageCodec).encode messages).length+
    1820*(((Encoding.list messageCodec).encode messages).length+1)^3+
    messageLoopBudget state messages []+
    6*((Encoding.array Encoding.node).encode next.1).length+
    6*((Encoding.list edgeCodec).encode next.2).length+27
theorem completeMessages_executes (state : Executable.MergeState) (messages : List (Executable.Vista×Nat)) :
    ∃ time ≤ completeMessagesBudget state messages,
      Executes completeMessages (inputStore 94 (messagesInput state messages)) time
        (outputStore 94 (messagesOutput state messages)) := by
  have prepare := prepareMessages_executes state messages
  obtain ⟨bodyTime,bodyBound,bodyRun⟩ := mergeMessages_executes (preparedMessages state messages)
    state messages [] (by simp [preparedMessages]) (by simp [preparedMessages])
    (by simp [preparedMessages]) (by simp [preparedMessages]) (by simp [preparedMessages]) (by
      intro r small n64 n70 n71
      have n75 : r≠75 := by intro eq;subst r;norm_num at small
      simp [preparedMessages,n64,n70,n71,n75])
  have finish := finishMessages_executes state messages
  refine ⟨_,?_,prepare.sequence (bodyRun.sequence finish)⟩
  simp only [preparedMessages,Function.update_of_ne (show (70:Fin 96)≠71 by decide),
    Function.update_self] at bodyBound
  dsimp only [completeMessagesBudget]
  omega
end Counting.StackMachine.DagUpdate.Receive
end


