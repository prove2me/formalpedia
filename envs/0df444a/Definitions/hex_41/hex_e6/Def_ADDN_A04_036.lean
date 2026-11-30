-- Prove2me | Definitions.hex_41.hex_e6.Def_ADDN_A04_036
-- name    : ADDN_A04_036
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T16:26:28.389724+00:00
-- url     : https://prove2.me/theorems/41e6706c-185a-5253-8026-bec49b68919f
-- title:
--   ADDN library part A04_036
-- statement:
--   Part of the formal library accompanying the paper "Computation in Anonymous Directed Dynamic Networks: Exact Worst-Case Termination Time and Network-Wise Intractability" (authors' Lean development, github.com/gadiluna/ADDN_lean), ported to this Mathlib. It contains the modules `Counting.StackDagAddCountStep`, `Counting.StackDagAddCountLoop`, `Counting.StackDagAddCountFlush`, `Counting.StackDagAddCountBody`, `Counting.StackDagAddCountFinish`, `Counting.StackDagReindexHeader`, `Counting.StackLexLoop`, `Counting.StackLexComplete`, `Counting.StackDagCompareKeys`, `Counting.StackRealizabilityArcRead`, `Counting.StackRealizabilityArcPoint`, `Counting.StackRealizabilityArcValues`, `Counting.StackRealizabilityArcItem`, `Counting.StackRealizabilityArcLoop` in dependency order, each wrapped in its own section, and imports `Definitions.Def_ADDN_A03_018`, `Definitions.Def_ADDN_A03_033`, `Definitions.Def_ADDN_A03_035`, `Definitions.Def_ADDN_A03_043`.
-- source:
--   https://github.com/gadiluna/ADDN_lean (modules listed in the description)

import Definitions.hex_ed.hex_df.Def_ADDN_A03_018
import Definitions.hex_22.hex_bd.Def_ADDN_A03_033
import Definitions.hex_89.hex_e2.Def_ADDN_A03_035
import Definitions.hex_f3.hex_17.Def_ADDN_A03_043

section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
def processEdge (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (readCurrent extra w) (processCurrent extra w)
def stepScratch : List (Fin 20) := [6,7,8,9,10,11,12,13,14,15,16,19]
theorem processEdge_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count i c : Nat) (pending : Bool) (suffix tail : List Bool)
    (source : store (w 0)=edgeCodec.encode (i,c)++suffix)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (flag : store (w 4)=pending::tail) (empty : ∀ j∈stepScratch,store (w j)=[]) :
    ∃ time ≤ 110*(index.bits.length+count.bits.length+i.bits.length+c.bits.length)+160,
      Executes (processEdge extra w) store time
        (emittedResult w (Function.update store (w 0) suffix)
          (Counting.DagUpdate.addCountStep index count pending (i,c)).1
          (Counting.DagUpdate.addCountStep index count pending (i,c)).2 tail) := by
  have reading:=readCurrent_executes extra w store i c suffix source
    (empty 6 (by simp [stepScratch])) (empty 7 (by simp [stepScratch])) (empty 19 (by simp [stepScratch]))
  let read:=Function.update (Function.update (Function.update store (w 0) suffix) (w 6) i.bits) (w 7) c.bits
  have readEmpty (j : Fin 20) (member : j∈actionScratch) : read (w j)=[] := by
    have n0 : j≠0 := by intro eq;subst j;simp [actionScratch] at member
    have n6 : j≠6 := by intro eq;subst j;simp [actionScratch] at member
    have n7 : j≠7 := by intro eq;subst j;simp [actionScratch] at member
    have original : j∈stepScratch := by
      simp only [actionScratch,List.mem_cons,List.not_mem_nil,or_false] at member
      simp only [stepScratch,List.mem_cons,List.not_mem_nil,or_false]
      tauto
    simpa [read,w.injective.eq_iff,n0,n6,n7] using empty j original
  obtain ⟨time,bound,processing⟩:=processCurrent_executes extra w read index count i c pending tail
    (by simp [read,w.injective.eq_iff,query]) (by simp [read,w.injective.eq_iff,increment])
    (by simp [read,w.injective.eq_iff]) (by simp [read]) (by simp [read,w.injective.eq_iff,flag]) readEmpty
  have final : emittedResult w read (Counting.DagUpdate.addCountStep index count pending (i,c)).1
      (Counting.DagUpdate.addCountStep index count pending (i,c)).2 tail=
      emittedResult w (Function.update store (w 0) suffix)
        (Counting.DagUpdate.addCountStep index count pending (i,c)).1
        (Counting.DagUpdate.addCountStep index count pending (i,c)).2 tail := by
    funext r
    by_cases a : r=w 3
    · subst r;simp [emittedResult,read,w.injective.eq_iff]
    · by_cases b : r=w 5
      · subst r;simp [emittedResult,read,w.injective.eq_iff]
      · by_cases d : r=w 6 <;> by_cases e : r=w 7 <;>
          simp [emittedResult,read,Function.update_apply,a,b,d,e]
  rw [final] at processing
  exact ⟨_,by omega,reading.sequence processing⟩
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
theorem edge_sequence_append (first second : List (Nat×Nat)) :
    Encoding.sequence edgeCodec (first++second)=
      Encoding.sequence edgeCodec first++Encoding.sequence edgeCodec second := by
  induction first with
  | nil=>rfl
  | cons edge rest ih=>simp only [List.cons_append,Encoding.sequence,ih,List.append_assoc]
def processEdges (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  forEach (w 17) (processEdge extra w)
variable {extra : Nat}
def loopResult (w : AddWorkspace extra) (store : Store (extra+18))
    (index count : Nat) (pending : Bool) (edges : List (Nat×Nat)) (suffix tail : List Bool) : Store (extra+18) :=
  emittedResult w (Function.update (Function.update store (w 0) suffix) (w 17) [])
    (Counting.DagUpdate.addCountPrefix index count pending edges).1
    (Counting.DagUpdate.addCountPrefix index count pending edges).2 tail
theorem processEdges_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count : Nat) (pending : Bool) (edges : List (Nat×Nat)) (suffix tail : List Bool) (B : Nat)
    (source : store (w 0)=Encoding.sequence edgeCodec edges++suffix)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (flag : store (w 4)=pending::tail) (counter : store (w 17)=List.replicate edges.length true)
    (empty : ∀ j∈stepScratch,store (w j)=[])
    (bitsBound : ∀ edge∈edges,edge.1.bits.length+edge.2.bits.length ≤ B) :
    ∃ time ≤ edges.length*(110*(index.bits.length+count.bits.length+B)+162)+1,
      Executes (processEdges extra w) store time (loopResult w store index count pending edges suffix tail) := by
  induction edges generalizing store pending with
  | nil=>
    have counterEmpty : store (w 17)=[] := by simpa using counter
    have sourceAt : store (w 0)=suffix := by simpa [Encoding.sequence] using source
    obtain ⟨ran,halted⟩:=repeat_empty (w 17) (processEdge extra w) store counterEmpty
    have same : loopResult w store index count pending [] suffix tail=store := by
      have s0 : Function.update store (w 0) suffix=store := by rw [←sourceAt,Function.update_eq_self]
      have s17 : Function.update store (w 17) []=store := by rw [←counterEmpty,Function.update_eq_self]
      have s6 : Function.update store (w 6) []=store := by rw [←empty 6 (by simp [stepScratch]),Function.update_eq_self]
      have s7 : Function.update store (w 7) []=store := by rw [←empty 7 (by simp [stepScratch]),Function.update_eq_self]
      simp [loopResult,emittedResult,Counting.DagUpdate.addCountPrefix,Encoding.sequence,s0,s17,s6,s7,←flag]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,same.symm⟩
  | cons edge edges ih=>
    rcases edge with ⟨i,c⟩
    let consumed:=Function.update store (w 17) (List.replicate edges.length true)
    let first:=Counting.DagUpdate.addCountStep index count pending (i,c)
    let next:=emittedResult w (Function.update consumed (w 0)
      (Encoding.sequence edgeCodec edges++suffix)) first.1 first.2 tail
    have consumedEmpty (j : Fin 20) (member : j∈stepScratch) : consumed (w j)=[] := by
      have different : j≠17 := by intro eq;subst j;simp [stepScratch] at member
      simpa [consumed,w.injective.eq_iff,different] using empty j member
    obtain ⟨bodyTime,bodyBound,bodyFinish,bodyRun,bodyHalt,bodyStore⟩:=processEdge_executes extra w consumed
      index count i c pending (Encoding.sequence edgeCodec edges++suffix) tail
      (by simpa [consumed,w.injective.eq_iff,Encoding.sequence,List.append_assoc] using source)
      (by simp [consumed,w.injective.eq_iff,query]) (by simp [consumed,w.injective.eq_iff,increment])
      (by simp [consumed,w.injective.eq_iff,flag]) consumedEmpty
    have nextEmpty (j : Fin 20) (member : j∈stepScratch) : next (w j)=[] := by
      have n0 : j≠0 := by intro eq;subst j;simp [stepScratch] at member
      have n3 : j≠3 := by intro eq;subst j;simp [stepScratch] at member
      have n4 : j≠4 := by intro eq;subst j;simp [stepScratch] at member
      have n5 : j≠5 := by intro eq;subst j;simp [stepScratch] at member
      by_cases n6 : j=6
      · subst j;simp [next,emittedResult,w.injective.eq_iff]
      · by_cases n7 : j=7
        · subst j;simp [next,emittedResult,w.injective.eq_iff]
        · simpa [next,emittedResult,w.injective.eq_iff,n0,n3,n4,n5,n6,n7] using consumedEmpty j member
    obtain ⟨tailTime,tailBound,tailFinish,tailRun,tailHalt,tailStore⟩:=ih next first.2
      (by simp [next,emittedResult,w.injective.eq_iff])
      (by simp [next,emittedResult,consumed,w.injective.eq_iff,query])
      (by simp [next,emittedResult,consumed,w.injective.eq_iff,increment])
      (by simp [next,emittedResult])
      (by simp [next,emittedResult,consumed,w.injective.eq_iff]) nextEmpty
      (fun edge member=>bitsBound edge (by simp [member]))
    have firstRun:=repeat_iteration (w 17) (processEdge extra w) store true (List.replicate edges.length true)
      (by simpa only [List.length_cons,List.replicate_succ] using counter) bodyTime bodyFinish bodyRun bodyHalt
    change Machine.run (step (processEdges extra w).program) (bodyTime+2) ⟨0,store⟩=some ⟨0,bodyFinish.store⟩ at firstRun
    have bodyLimit : bodyTime ≤ 110*(index.bits.length+count.bits.length+B)+160 := by
      have currentBound:=bitsBound (i,c) (by simp)
      change i.bits.length+c.bits.length ≤ B at currentBound
      omega
    refine ⟨bodyTime+2+tailTime,by simp only [List.length_cons];nlinarith only [bodyLimit,tailBound],tailFinish,?_,tailHalt,?_⟩
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
    · rw [tailStore]
      try funext r
      by_cases a : r=w 3
      · subst r;simp [loopResult,emittedResult,next,Counting.DagUpdate.addCountPrefix,first,
          edge_sequence_append,List.reverse_append,List.append_assoc,w.injective.eq_iff,consumed]
      · by_cases b : r=w 5
        · subst r
          simp only [loopResult,emittedResult,next,Counting.DagUpdate.addCountPrefix,first,
            Function.update_apply,w.injective.eq_iff,Fin.reduceEq,ite_true,ite_false,List.length_append,consumed]
          rw [←List.append_assoc,List.replicate_append_replicate,Nat.add_comm]
        · by_cases c0 : r=w 0 <;> by_cases c4 : r=w 4 <;> by_cases c6 : r=w 6 <;>
            by_cases c7 : r=w 7 <;> by_cases c17 : r=w 17 <;>
            simp [loopResult,emittedResult,next,Counting.DagUpdate.addCountPrefix,first,consumed,
              a,b,c0,c4,c6,c7,c17]
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
def flushPending (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  branchRoutine (w 4) (emitNew extra w) (skip (extra+18))
variable {extra : Nat}
def flushResult (w : AddWorkspace extra) (store : Store (extra+18))
    (index count : Nat) (pending : Bool) (tail : List Bool) : Store (extra+18) :=
  let edges:=if pending then [(index,count)] else []
  Function.update (Function.update (Function.update store (w 4) tail)
    (w 3) ((Encoding.sequence edgeCodec edges).reverse++store (w 3)))
    (w 5) (List.replicate edges.length true++store (w 5))
theorem flushPending_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count : Nat) (pending : Bool) (tail : List Bool)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (flag : store (w 4)=pending::tail)
    (empty : ∀ j∈([8,9,10,15,16]:List (Fin 20)),store (w j)=[]) :
    ∃ time ≤ 14*(index.bits.length+count.bits.length)+26,
      Executes (flushPending extra w) store time (flushResult w store index count pending tail) := by
  let consumed:=Function.update store (w 4) tail
  cases pending
  · have skipped:=skip_executes consumed
    have branch:=branch_executes_false (w 4) (emitNew extra w) (skip (extra+18)) store consumed tail 0 flag skipped
    refine ⟨1,by omega,?_⟩
    have same : flushResult w store index count false tail=consumed := by
      funext r
      by_cases a : r=w 3 <;> by_cases b : r=w 5 <;>
        simp [flushResult,consumed,Encoding.sequence,Function.update_apply,a,b,w.injective.eq_iff]
    rw [same]
    simpa only [flushPending,Nat.add_zero] using branch
  · have copiedEmpty (j : Fin 20) (member : j∈([8,9,10,15,16]:List (Fin 20))) : consumed (w j)=[] := by
      have different : j≠4 := by intro eq;subst j;simp at member
      simpa [consumed,w.injective.eq_iff,different] using empty j member
    have emitting:=emitNew_executes extra w consumed copiedEmpty
    have queryAt : consumed (w 1)=index.bits := by simp [consumed,w.injective.eq_iff,query]
    have countAt : consumed (w 2)=count.bits := by simp [consumed,w.injective.eq_iff,increment]
    rw [queryAt,countAt] at emitting
    have branch:=branch_executes_true (w 4) (emitNew extra w) (skip (extra+18)) store _ tail _ flag emitting
    refine ⟨1+(14*(index.bits.length+count.bits.length)+25),by omega,?_⟩
    simpa [flushPending,flushResult,Encoding.sequence,edgeCodec,Encoding.product,Encoding.natural,
      consumed,w.injective.eq_iff] using branch
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
def processAndFlush (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (processEdges extra w) (flushPending extra w)
variable {extra : Nat}
def bodyResult (w : AddWorkspace extra) (store : Store (extra+18))
    (edges : List (Nat×Nat)) (suffix tail : List Bool) : Store (extra+18) :=
  Function.update (Function.update (Function.update (Function.update (Function.update store
    (w 0) suffix) (w 17) []) (w 3) (Encoding.sequence edgeCodec edges).reverse)
    (w 5) (List.replicate edges.length true)) (w 4) tail
theorem processAndFlush_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (index count : Nat) (pending : Bool) (edges : List (Nat×Nat)) (suffix tail : List Bool) (B : Nat)
    (source : store (w 0)=Encoding.sequence edgeCodec edges++suffix)
    (query : store (w 1)=index.bits) (increment : store (w 2)=count.bits)
    (flag : store (w 4)=pending::tail) (counter : store (w 17)=List.replicate edges.length true)
    (output : store (w 3)=[]) (lengthEmpty : store (w 5)=[])
    (empty : ∀ j∈stepScratch,store (w j)=[])
    (bitsBound : ∀ edge∈edges,edge.1.bits.length+edge.2.bits.length ≤ B) :
    ∃ time ≤ edges.length*(110*(index.bits.length+count.bits.length+B)+162)+
        14*(index.bits.length+count.bits.length)+28,
      Executes (processAndFlush extra w) store time
        (bodyResult w store (Counting.DagUpdate.addCountEntries index count pending edges) suffix tail) := by
  obtain ⟨loopTime,loopBound,loopRun⟩:=processEdges_executes extra w store index count pending edges
    suffix tail B source query increment flag counter empty bitsBound
  let result:=Counting.DagUpdate.addCountPrefix index count pending edges
  let scanned:=loopResult w store index count pending edges suffix tail
  have scannedEmpty (j : Fin 20) (member : j∈([8,9,10,15,16]:List (Fin 20))) : scanned (w j)=[] := by
    have ne0 : j≠0 := by intro eq;subst j;simp at member
    have ne3 : j≠3 := by intro eq;subst j;simp at member
    have ne4 : j≠4 := by intro eq;subst j;simp at member
    have ne5 : j≠5 := by intro eq;subst j;simp at member
    have ne6 : j≠6 := by intro eq;subst j;simp at member
    have ne7 : j≠7 := by intro eq;subst j;simp at member
    have ne17 : j≠17 := by intro eq;subst j;simp at member
    simpa [scanned,loopResult,emittedResult,w.injective.eq_iff,ne0,ne3,ne4,ne5,ne6,ne7,ne17]
      using empty j (by simp only [List.mem_cons,List.not_mem_nil,or_false] at member; rcases member with h|h|h|h|h <;> subst j <;> simp [stepScratch])
  obtain ⟨flushTime,flushBound,flushRun⟩:=flushPending_executes extra w scanned index count result.2 tail
    (by simp [scanned,loopResult,emittedResult,w.injective.eq_iff,query])
    (by simp [scanned,loopResult,emittedResult,w.injective.eq_iff,increment])
    (by simp [scanned,loopResult,emittedResult,result]) scannedEmpty
  have final : flushResult w scanned index count result.2 tail=
      bodyResult w store (Counting.DagUpdate.addCountEntries index count pending edges) suffix tail := by
    rw [←Counting.DagUpdate.addCountPrefix_flush]
    change flushResult w scanned index count result.2 tail=
      bodyResult w store (result.1++(if result.2 then [(index,count)] else [])) suffix tail
    funext r
    by_cases r3 : r=w 3
    · subst r
      simp [flushResult,scanned,loopResult,emittedResult,bodyResult,result,
        edge_sequence_append,List.reverse_append,w.injective.eq_iff,output]
    · by_cases r5 : r=w 5
      · subst r
        simp only [flushResult,scanned,loopResult,emittedResult,bodyResult,result,
          Function.update_apply,w.injective.eq_iff,Fin.reduceEq,ite_true,ite_false,lengthEmpty,
          List.append_nil,List.length_append]
        rw [List.replicate_append_replicate,Nat.add_comm]
      · by_cases r6 : r=w 6
        · subst r;simp [flushResult,scanned,loopResult,emittedResult,bodyResult,w.injective.eq_iff,
            empty 6 (by simp [stepScratch])]
        · by_cases r7 : r=w 7
          · subst r;simp [flushResult,scanned,loopResult,emittedResult,bodyResult,w.injective.eq_iff,
              empty 7 (by simp [stepScratch])]
          · by_cases r0 : r=w 0 <;> by_cases r4 : r=w 4 <;> by_cases r17 : r=w 17 <;>
              simp [flushResult,scanned,loopResult,emittedResult,bodyResult,
                r3,r5,r6,r7,r0,r4,r17]
  rw [final] at flushRun
  exact ⟨loopTime+1+flushTime,by omega,loopRun.sequence flushRun⟩
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
variable {extra : Nat}
def AddWorkspace.lengthEmitter (w : AddWorkspace extra) : PowerWorkspace (extra+15) :=
  (⟨![5,18,6,7,19],by decide⟩ : Fin 5 ↪ Fin 20).trans w
def finishEdges (extra : Nat) (w : AddWorkspace extra) : Routine (extra+18) :=
  sequence (ofProgram (ListPrograms.reverseProgram (extra+18) (w 3) (w 18)))
    (sequence (emitNatural (extra+15) w.lengthEmitter)
      (sequence (move (extra+17) (w 18) (w 3) (w 19)) (clear (w 5))))
theorem finishEdges_executes (extra : Nat) (w : AddWorkspace extra) (store : Store (extra+18))
    (edges : List (Nat×Nat)) (output : store (w 3)=(Encoding.sequence edgeCodec edges).reverse)
    (counter : store (w 5)=List.replicate edges.length true)
    (empty : ∀ j∈([6,7,18,19]:List (Fin 20)),store (w j)=[]) :
    ∃ time ≤ 40*((Encoding.sequence edgeCodec edges).length+edges.length+1)^2,
      Executes (finishEdges extra w) store time
        (Function.update (Function.update store (w 3) ((Encoding.list edgeCodec).encode edges)) (w 5) []) := by
  let stream:=Encoding.sequence edgeCodec edges
  have reversing:=reverse_executes (extra+18) (w 3) (w 18) (by simp [w.injective.eq_iff]) store
  rw [output,empty 18 (by simp),List.reverse_reverse,List.append_nil,List.length_reverse] at reversing
  let reversed:=Function.update (Function.update store (w 3) []) (w 18) stream
  obtain ⟨headerTime,headerBound,framing⟩:=emitNatural_executes (extra+15) w.lengthEmitter reversed
    (by simp [AddWorkspace.lengthEmitter,reversed,w.injective.eq_iff,empty])
    (by simp [AddWorkspace.lengthEmitter,reversed,w.injective.eq_iff,empty])
    (by simp [AddWorkspace.lengthEmitter,reversed,w.injective.eq_iff,empty])
  have countAt : (reversed (w.lengthEmitter 0)).length=edges.length := by
    simp [AddWorkspace.lengthEmitter,reversed,w.injective.eq_iff,counter]
  have targetAt : reversed (w.lengthEmitter 1)=stream := by simp [AddWorkspace.lengthEmitter,reversed]
  rw [countAt] at headerBound framing
  rw [targetAt] at framing
  let code:=(Encoding.list edgeCodec).encode edges
  let framed:=Function.update reversed (w 18) code
  change Executes (emitNatural (extra+15) w.lengthEmitter) reversed headerTime framed at framing
  have moving:=move_executes (extra+17) (w 18) (w 3) (w 19)
    (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff]) (by simp [w.injective.eq_iff]) framed
    (by simp [framed,reversed,w.injective.eq_iff,empty])
  have codeAt : framed (w 18)=code := by simp [framed]
  have outputAt : framed (w 3)=[] := by simp [framed,reversed,w.injective.eq_iff]
  rw [codeAt,outputAt,List.append_nil] at moving
  let moved:=Function.update (Function.update framed (w 3) code) (w 18) []
  have clearing:=clear_executes (w 5) moved
  have counterAt : moved (w 5)=List.replicate edges.length true := by
    simp [moved,framed,reversed,w.injective.eq_iff,counter]
  rw [counterAt,List.length_replicate] at clearing
  have final : Function.update moved (w 5) []=
      Function.update (Function.update store (w 3) code) (w 5) [] := by
    funext r
    by_cases a : r=w 18
    · subst r;simp [moved,w.injective.eq_iff,empty]
    · by_cases b : r=w 3
      · subst r;simp [moved,framed,reversed,w.injective.eq_iff]
      · simp [moved,framed,reversed,Function.update_apply,a,b]
  rw [final] at clearing
  have codeLength : code.length=2*edges.length.size+1+stream.length := by
    simp only [code,Encoding.list,List.length_append,Encoding.natural_length]
    rfl
  have headerSize : edges.length.size ≤ edges.length := Nat.size_le.mpr Nat.lt_two_pow_self
  have combined:=reversing.sequence (framing.sequence (moving.sequence clearing))
  refine ⟨_,?_,combined⟩
  change 2*stream.length+1+1+(headerTime+1+(6*code.length+4+1+(edges.length+1))) ≤
    40*(stream.length+edges.length+1)^2
  nlinarith only [headerBound,codeLength,headerSize,Nat.zero_le stream.length,Nat.zero_le edges.length]
end Counting.StackMachine.DagUpdate
end
section
namespace Counting.StackMachine.DagUpdate.Reindex
open Routine EncodingPrograms
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def headerRoles : FullListWorkspace 23 :=
  ⟨![0,4,5,6,3,7,1,2,8,9,10,11,12,13,14,15,16],by decide⟩
def readHeader : Routine 38 := sequence (pushBit 4 true)
  (sequence (readListHeader 23 headerRoles) (discardBit 4))
theorem readHeader_executes (store : Store 38) (edges : List (Nat×Nat)) (suffix : List Bool)
    (source : store 0=(Encoding.list edgeCodec).encode edges++suffix)
    (empty : ∀ r : Fin 40,3 ≤ r.val → r.val ≤ 16 → store r=[]) :
    ∃ time ≤ 1820*((store 0).length+1)^3+4,
      Executes readHeader store time
        (Function.update (Function.update store 0 (Encoding.sequence edgeCodec edges++suffix)) 3
          (List.replicate edges.length true)) := by
  have starting:=pushBit_executes (4:Fin 40) true store
  rw [empty 4 (by decide) (by decide)] at starting
  let started:=Function.update store 4 [true]
  obtain ⟨time,bound,reading⟩:=readListHeader_canonical 23 headerRoles started true []
    (by simp [headerRoles,started]) (by
      intro r member
      fin_cases r <;> simp_all [headerRoles,started]) edgeCodec
    (fun edge=>by simp [edgeCodec,Encoding.product,Encoding.natural_length]) edges suffix
    (by simp [headerRoles,started,source])
  let read:=Function.update (Function.update started 0 (Encoding.sequence edgeCodec edges++suffix)) 3
    (List.replicate edges.length true)
  have clearing:=discardBit_executes (4:Fin 40) read
  have flagAt : read 4=[true] := by simp [read,started]
  rw [flagAt,List.tail_cons] at clearing
  have final : Function.update read 4 []=
      Function.update (Function.update store 0 (Encoding.sequence edgeCodec edges++suffix)) 3
        (List.replicate edges.length true) := by
    funext r
    by_cases r4 : r=4
    · subst r;simp [empty]
    · by_cases r0 : r=0 <;> by_cases r3 : r=3 <;> simp [read,started,r0,r3,r4]
  rw [final] at clearing
  have inputAt : started (headerRoles 0)=store 0 := by simp [started,headerRoles]
  rw [inputAt] at bound
  exact ⟨1+1+(time+1+1),by omega,starting.sequence (reading.sequence clearing)⟩
end Counting.StackMachine.DagUpdate.Reindex
end
section
namespace Counting.StackMachine.Lexicographic
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def streamLoop : Routine 14 := forEach 13 streamStep
def loopStore (store : Store 14) (value : LexState) (counter : List Bool) : Store 14 :=
  stateStore (Function.update store 13 counter) value
def streamLoopCost : Nat → LexState → Nat
  | 0,_ => 1
  | count+1,value => streamStepCost value+2+streamLoopCost count value.advance
theorem loopStore_counter (store : Store 14) (value : LexState) (counter : List Bool) :
    loopStore store value counter 13=counter := by simp [loopStore,stateStore]
theorem loopStore_update_counter (store : Store 14) (value : LexState) (before after : List Bool) :
    Function.update (loopStore store value before) 13 after=loopStore store value after := by
  funext r
  fin_cases r <;> simp [loopStore,stateStore]
theorem streamLoop_executes (store : Store 14) (value : LexState) (counter : List Bool)
    (empty : ∀ r : Fin 16,r=0 ∨ r=1 ∨ (4≤ r.val ∧ r.val≤9) ∨ r=12 → store r=[]) :
    Executes streamLoop (loopStore store value counter) (streamLoopCost counter.length value)
      (loopStore store ((LexState.advance)^[counter.length] value) []) := by
  induction counter generalizing value with
  | nil =>
    obtain ⟨ran,halted⟩ := repeat_empty (13:Fin 16) streamStep (loopStore store value [])
      (loopStore_counter store value [])
    exact ⟨⟨1,loopStore store value []⟩,ran,halted,rfl⟩
  | cons bit counter ih =>
    have one := streamStep_executes (Function.update store 13 counter) value (by
      intro r allowed
      fin_cases r <;> simp_all)
    change Executes streamStep (loopStore store value counter) (streamStepCost value)
      (loopStore store value.advance counter) at one
    obtain ⟨middle,bodyRun,bodyHalt,bodyStore⟩ := one
    obtain ⟨finish,tailRun,tailHalt,tailStore⟩ := ih value.advance
    have ran := repeat_iteration (13:Fin 16) streamStep (loopStore store value (bit::counter)) bit counter
      (loopStore_counter store value (bit::counter)) (streamStepCost value) middle
      (by rw [loopStore_update_counter];exact bodyRun) bodyHalt
    change Machine.run (step streamLoop.program) (streamStepCost value+2)
      ⟨0,loopStore store value (bit::counter)⟩=some ⟨0,middle.store⟩ at ran
    refine ⟨finish,?_,tailHalt,?_⟩
    · change Machine.run (step streamLoop.program)
        ((streamStepCost value+2)+streamLoopCost counter.length value.advance) _=some finish
      rw [Machine.run_add,ran,Option.bind_some,bodyStore]
      exact tailRun
    · simpa only [List.length_cons,Function.iterate_succ_apply] using tailStore
theorem streamLoopCost_le (count : Nat) (value : LexState) :
    streamLoopCost count value≤ count*(60*(value.encodedLength+1)+2)+1 := by
  induction count generalizing value with
  | zero => simp [streamLoopCost]
  | succ count ih =>
    have body := streamStepCost_le value
    have rest := ih value.advance
    have size := value.advance_encodedLength
    have product := Nat.mul_le_mul_left count (show
      60*(value.advance.encodedLength+1)+2≤60*(value.encodedLength+1)+2 by omega)
    simp only [streamLoopCost]
    nlinarith
end Counting.StackMachine.Lexicographic
end
section
namespace Counting.StackMachine.Lexicographic
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
def prepareComparison : Routine 14 := sequence (ofProgram (Unary.lengthProgram 13 10 13 12))
  (sequence (pushBit 2 true) (pushBit 3 true))
def finishComparison : Routine 14 := sequence (clear 2) (clear 11)
def compareStreams : Routine 14 := sequence prepareComparison (sequence streamLoop finishComparison)
def comparisonResult (store : Store 14) (left right : List Nat) : Store 14 :=
  Function.update (Function.update (Function.update store 10 []) 11 []) 3 [Executable.lexLE left right]
theorem sequence_natural_length (values : List Nat) :
    values.length≤(Encoding.sequence Encoding.natural values).length := by
  induction values with
  | nil => simp [Encoding.sequence]
  | cons head tail ih =>
    simp only [Encoding.sequence,List.length_cons,List.length_append,Encoding.natural_length]
    omega
theorem prepareComparison_executes (store : Store 14) (left right : List Nat)
    (sourceLeft : store 10=Encoding.sequence Encoding.natural left)
    (sourceRight : store 11=Encoding.sequence Encoding.natural right)
    (empty : ∀ r : Fin 16,r=2 ∨ r=3 ∨ r=12 ∨ r=13 → store r=[]) :
    Executes prepareComparison store (5*(store 10).length+6)
      (loopStore store ⟨left,right,true,true⟩ (List.replicate (store 10).length true)) := by
  have lengthRun := length_executes 13 (10:Fin 16) 13 12 (by decide) (by decide) (by decide)
    store (empty 12 (by simp))
  rw [empty 13 (by simp),List.append_nil] at lengthRun
  let counted := Function.update store 13 (List.replicate (store 10).length true)
  have opened := pushBit_executes (2:Fin 16) true counted
  have openEmpty : counted 2=[] := by simp [counted,empty]
  rw [openEmpty] at opened
  let marked := Function.update counted 2 [true]
  have answer := pushBit_executes (3:Fin 16) true marked
  have answerEmpty : marked 3=[] := by simp [marked,counted,empty]
  rw [answerEmpty] at answer
  have final : Function.update marked 3 [true]=
      loopStore store ⟨left,right,true,true⟩ (List.replicate (store 10).length true) := by
    funext r
    fin_cases r <;> simp [loopStore,stateStore,marked,counted,sourceLeft,sourceRight]
  rw [final] at answer
  convert lengthRun.sequence (opened.sequence answer) using 1 <;> rfl
theorem finishComparison_executes (store : Store 14) (value : LexState)
    (emptyLeft : value.left=[]) (empty : store 2=[] ∧ store 13=[]) :
    Executes finishComparison (loopStore store value [])
      ((Encoding.sequence Encoding.natural value.right).length+4)
      (Function.update (Function.update (Function.update store 10 []) 11 []) 3 [value.answer]) := by
  have first := clear_executes (2:Fin 16) (loopStore store value [])
  have openAt : loopStore store value [] 2=[value.unresolved] := by simp [loopStore,stateStore]
  rw [openAt,List.length_singleton] at first
  let erased := Function.update (loopStore store value []) 2 []
  have second := clear_executes (11:Fin 16) erased
  have rightAt : erased 11=Encoding.sequence Encoding.natural value.right := by simp [erased,loopStore,stateStore]
  rw [rightAt] at second
  have final : Function.update erased 11 []=
      Function.update (Function.update (Function.update store 10 []) 11 []) 3 [value.answer] := by
    funext r
    fin_cases r <;> simp [erased,loopStore,stateStore,emptyLeft,Encoding.sequence,empty]
  rw [final] at second
  convert first.sequence second using 1 <;> first | rfl | omega
theorem compareStreams_executes (store : Store 14) (left right : List Nat)
    (sourceLeft : store 10=Encoding.sequence Encoding.natural left)
    (sourceRight : store 11=Encoding.sequence Encoding.natural right)
    (empty : ∀ r : Fin 16,r.val≤9 ∨ r=12 ∨ r=13 → store r=[]) :
    ∃ time≤100*((store 10).length+(store 11).length+1)^2,
      Executes compareStreams store time (comparisonResult store left right) := by
  let initial : LexState := ⟨left,right,true,true⟩
  let count := (store 10).length
  let result := (LexState.advance)^[count] initial
  have enough : left.length≤ count := by simpa only [count,sourceLeft] using sequence_natural_length left
  have finished := LexState.iterate_answer initial (by simp [initial,LexState.Valid]) count enough
  have finishLeft : result.left=[] := finished.1
  have finishAnswer : result.answer=Executable.lexLE left right := finished.2
  have first := prepareComparison_executes store left right sourceLeft sourceRight (by
    intro r allowed
    fin_cases r <;> simp_all)
  have second := streamLoop_executes store initial (List.replicate count true) (by
    intro r allowed
    fin_cases r <;> simp_all)
  simp only [List.length_replicate] at second
  have third := finishComparison_executes store result finishLeft
    ⟨empty 2 (by simp),empty 13 (by simp)⟩
  rw [finishAnswer] at third
  have run := first.sequence (second.sequence third)
  refine ⟨_,?_,run⟩
  have loopBound := streamLoopCost_le count initial
  have outputBound := LexState.iterate_encodedLength initial count
  have rightBound : (Encoding.sequence Encoding.natural result.right).length ≤ initial.encodedLength := by
    unfold LexState.encodedLength at outputBound ⊢
    dsimp only [result]
    omega
  have total : initial.encodedLength=(store 10).length+(store 11).length := by
    simp [initial,LexState.encodedLength,sourceLeft,sourceRight]
  rw [total] at loopBound rightBound
  dsimp only [count] at loopBound ⊢
  nlinarith
end Counting.StackMachine.Lexicographic
end
section
namespace Counting.StackMachine.DagUpdate.Key
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def keyComparisonRoles : Fin 16 ↪ Fin 64 := ⟨![4,5,6,2,7,8,9,10,11,12,50,51,49,13,14,15],by decide⟩
def compareKeys : Routine 62 := relocate Lexicographic.compareStreams keyComparisonRoles
theorem compareKeys_executes (store : Store 62) (left right : List Nat)
    (leftAt : store 50=Encoding.sequence Encoding.natural left)
    (rightAt : store 51=Encoding.sequence Encoding.natural right)
    (empty : ∀ r : Fin 64,r=2 ∨ (4≤ r.val ∧ r.val≤13) ∨ r=49 → store r=[]) :
    ∃ time≤100*((store 50).length+(store 51).length+1)^2,
      Executes compareKeys store time
        (Function.update (Function.update (Function.update store 50 []) 51 []) 2 [Executable.lexLE left right]) := by
  let localStore : Store 14 := store ∘ keyComparisonRoles
  obtain ⟨time,bounded,run⟩ := Lexicographic.compareStreams_executes localStore left right
    leftAt rightAt (by
      intro r allowed
      fin_cases r <;> simp_all [localStore,keyComparisonRoles])
  refine ⟨time,bounded,?_⟩
  apply relocate_executes_frame Lexicographic.compareStreams keyComparisonRoles store _ localStore
    (Lexicographic.comparisonResult localStore left right) time rfl _ _ run
  · intro r
    fin_cases r <;> simp [keyComparisonRoles,Lexicographic.comparisonResult,localStore]
  · intro r outside
    have n2 : r≠2 := fun same=>outside 3 (by simpa [keyComparisonRoles] using same.symm)
    have n50 : r≠50 := fun same=>outside 10 (by simpa [keyComparisonRoles] using same.symm)
    have n51 : r≠51 := fun same=>outside 11 (by simpa [keyComparisonRoles] using same.symm)
    simp [n2,n50,n51]
end Counting.StackMachine.DagUpdate.Key
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
def arcReadRoles0 : Fin 7 ↪ Fin 32:=⟨![0,8,12,25,26,27,28],by decide⟩
def arcReadRoles1 : Fin 7 ↪ Fin 32:=⟨![1,8,13,25,26,27,28],by decide⟩
def arcReadRoles2 : Fin 7 ↪ Fin 32:=⟨![2,8,14,25,26,27,28],by decide⟩
def arcReadRoles3 : Fin 7 ↪ Fin 32:=⟨![0,9,15,25,26,27,28],by decide⟩
def arcReadRoles4 : Fin 7 ↪ Fin 32:=⟨![1,9,16,25,26,27,28],by decide⟩
def arcReadRoles5 : Fin 7 ↪ Fin 32:=⟨![2,9,17,25,26,27,28],by decide⟩
def arcReadRoles6 : Fin 7 ↪ Fin 32:=⟨![3,8,18,25,26,27,28],by decide⟩
def arcReadRoles7 : Fin 7 ↪ Fin 32:=⟨![4,8,19,25,26,27,28],by decide⟩
def arcReadRoles8 : Fin 7 ↪ Fin 32:=⟨![4,9,20,25,26,27,28],by decide⟩
def arcReadRoles9 : Fin 7 ↪ Fin 32:=⟨![5,8,21,25,26,27,28],by decide⟩
def arcReadRoles10 : Fin 7 ↪ Fin 32:=⟨![6,10,22,25,26,27,28],by decide⟩
def arcReadRoles11 : Fin 7 ↪ Fin 32:=⟨![7,11,23,25,26,27,28],by decide⟩
def arcReadValues (store : Store 30) : Fin 12 → Bool:=![
  RealizabilityVerifier.BitGraph.bitAt (store 0) (store 8).length,
  RealizabilityVerifier.BitGraph.bitAt (store 1) (store 8).length,
  RealizabilityVerifier.BitGraph.bitAt (store 2) (store 8).length,
  RealizabilityVerifier.BitGraph.bitAt (store 0) (store 9).length,
  RealizabilityVerifier.BitGraph.bitAt (store 1) (store 9).length,
  RealizabilityVerifier.BitGraph.bitAt (store 2) (store 9).length,
  RealizabilityVerifier.BitGraph.bitAt (store 3) (store 8).length,
  RealizabilityVerifier.BitGraph.bitAt (store 4) (store 8).length,
  RealizabilityVerifier.BitGraph.bitAt (store 4) (store 9).length,
  RealizabilityVerifier.BitGraph.bitAt (store 5) (store 8).length,
  RealizabilityVerifier.BitGraph.bitAt (store 6) (store 10).length,
  RealizabilityVerifier.BitGraph.bitAt (store 7) (store 11).length]
def arcReadSize (store : Store 30) : Nat:=
  (store 0).length+(store 1).length+(store 2).length+(store 3).length+(store 4).length+(store 5).length+(store 6).length+(store 7).length+(store 8).length+(store 9).length+(store 10).length+(store 11).length+1
def arcReadPart0 : Routine 30:=sequence (bitLookup 25 arcReadRoles0)
  (sequence (bitLookup 25 arcReadRoles1) (bitLookup 25 arcReadRoles2))
def arcReadPartStore0 (store : Store 30) : Store 30:=
  let p1:=Function.update store 12 (arcReadValues store 0::store 12)
  let p2:=Function.update p1 13 (arcReadValues store 1::store 13)
  let p3:=Function.update p2 14 (arcReadValues store 2::store 14)
  p3
theorem arcReadPart0_executes (store : Store 30)
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ 100*arcReadSize store, Executes arcReadPart0 store time (arcReadPartStore0 store):=by
  obtain ⟨t0,b0,run0⟩:=bitLookup_executes 25 arcReadRoles0 store
    (by simp [arcReadRoles0,e26]) (by simp [arcReadRoles0,e27])
    (by simp [arcReadRoles0,e28])
  change t0 ≤ 6*(store 0).length+7*(store 8).length+16 at b0
  change Executes (bitLookup 25 arcReadRoles0) store t0
    (Function.update store 12 (RealizabilityVerifier.BitGraph.bitAt (store 0) (store 8).length::store 12)) at run0
  let s1:=Function.update store 12 (RealizabilityVerifier.BitGraph.bitAt (store 0) (store 8).length::store 12)
  obtain ⟨t1,b1,run1⟩:=bitLookup_executes 25 arcReadRoles1 s1
    (by simp [s1,arcReadRoles1,e26]) (by simp [s1,arcReadRoles1,e27])
    (by simp [s1,arcReadRoles1,e28])
  change t1 ≤ 6*(s1 1).length+7*(s1 8).length+16 at b1
  change Executes (bitLookup 25 arcReadRoles1) s1 t1
    (Function.update s1 13 (RealizabilityVerifier.BitGraph.bitAt (s1 1) (s1 8).length::s1 13)) at run1
  have source1 : s1 1=store 1:=by simp [s1]
  have index1 : s1 8=store 8:=by simp [s1]
  have tail1 : s1 13=store 13:=by simp [s1]
  rw [source1,index1] at b1
  rw [source1,index1,tail1] at run1
  let s2:=Function.update s1 13 (RealizabilityVerifier.BitGraph.bitAt (store 1) (store 8).length::store 13)
  obtain ⟨t2,b2,run2⟩:=bitLookup_executes 25 arcReadRoles2 s2
    (by simp [s2,s1,arcReadRoles2,e26]) (by simp [s2,s1,arcReadRoles2,e27])
    (by simp [s2,s1,arcReadRoles2,e28])
  change t2 ≤ 6*(s2 2).length+7*(s2 8).length+16 at b2
  change Executes (bitLookup 25 arcReadRoles2) s2 t2
    (Function.update s2 14 (RealizabilityVerifier.BitGraph.bitAt (s2 2) (s2 8).length::s2 14)) at run2
  have source2 : s2 2=store 2:=by simp [s2,s1]
  have index2 : s2 8=store 8:=by simp [s2,s1]
  have tail2 : s2 14=store 14:=by simp [s2,s1]
  rw [source2,index2] at b2
  rw [source2,index2,tail2] at run2
  let s3:=Function.update s2 14 (RealizabilityVerifier.BitGraph.bitAt (store 2) (store 8).length::store 14)
  have execution : Executes arcReadPart0 store (t0+1+(t1+1+t2)) s3:=run0.sequence (run1.sequence run2)
  exact ⟨_,by dsimp only [arcReadSize];omega,execution⟩
def arcReadPart1 : Routine 30:=sequence (bitLookup 25 arcReadRoles3)
  (sequence (bitLookup 25 arcReadRoles4) (bitLookup 25 arcReadRoles5))
def arcReadPartStore1 (store : Store 30) : Store 30:=
  let p1:=Function.update store 15 (arcReadValues store 3::store 15)
  let p2:=Function.update p1 16 (arcReadValues store 4::store 16)
  let p3:=Function.update p2 17 (arcReadValues store 5::store 17)
  p3
theorem arcReadPart1_executes (store : Store 30)
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ 100*arcReadSize store, Executes arcReadPart1 store time (arcReadPartStore1 store):=by
  obtain ⟨t0,b0,run0⟩:=bitLookup_executes 25 arcReadRoles3 store
    (by simp [arcReadRoles3,e26]) (by simp [arcReadRoles3,e27])
    (by simp [arcReadRoles3,e28])
  change t0 ≤ 6*(store 0).length+7*(store 9).length+16 at b0
  change Executes (bitLookup 25 arcReadRoles3) store t0
    (Function.update store 15 (RealizabilityVerifier.BitGraph.bitAt (store 0) (store 9).length::store 15)) at run0
  let s1:=Function.update store 15 (RealizabilityVerifier.BitGraph.bitAt (store 0) (store 9).length::store 15)
  obtain ⟨t1,b1,run1⟩:=bitLookup_executes 25 arcReadRoles4 s1
    (by simp [s1,arcReadRoles4,e26]) (by simp [s1,arcReadRoles4,e27])
    (by simp [s1,arcReadRoles4,e28])
  change t1 ≤ 6*(s1 1).length+7*(s1 9).length+16 at b1
  change Executes (bitLookup 25 arcReadRoles4) s1 t1
    (Function.update s1 16 (RealizabilityVerifier.BitGraph.bitAt (s1 1) (s1 9).length::s1 16)) at run1
  have source1 : s1 1=store 1:=by simp [s1]
  have index1 : s1 9=store 9:=by simp [s1]
  have tail1 : s1 16=store 16:=by simp [s1]
  rw [source1,index1] at b1
  rw [source1,index1,tail1] at run1
  let s2:=Function.update s1 16 (RealizabilityVerifier.BitGraph.bitAt (store 1) (store 9).length::store 16)
  obtain ⟨t2,b2,run2⟩:=bitLookup_executes 25 arcReadRoles5 s2
    (by simp [s2,s1,arcReadRoles5,e26]) (by simp [s2,s1,arcReadRoles5,e27])
    (by simp [s2,s1,arcReadRoles5,e28])
  change t2 ≤ 6*(s2 2).length+7*(s2 9).length+16 at b2
  change Executes (bitLookup 25 arcReadRoles5) s2 t2
    (Function.update s2 17 (RealizabilityVerifier.BitGraph.bitAt (s2 2) (s2 9).length::s2 17)) at run2
  have source2 : s2 2=store 2:=by simp [s2,s1]
  have index2 : s2 9=store 9:=by simp [s2,s1]
  have tail2 : s2 17=store 17:=by simp [s2,s1]
  rw [source2,index2] at b2
  rw [source2,index2,tail2] at run2
  let s3:=Function.update s2 17 (RealizabilityVerifier.BitGraph.bitAt (store 2) (store 9).length::store 17)
  have execution : Executes arcReadPart1 store (t0+1+(t1+1+t2)) s3:=run0.sequence (run1.sequence run2)
  exact ⟨_,by dsimp only [arcReadSize];omega,execution⟩
def arcReadPart2 : Routine 30:=sequence (bitLookup 25 arcReadRoles6)
  (sequence (bitLookup 25 arcReadRoles7) (bitLookup 25 arcReadRoles8))
def arcReadPartStore2 (store : Store 30) : Store 30:=
  let p1:=Function.update store 18 (arcReadValues store 6::store 18)
  let p2:=Function.update p1 19 (arcReadValues store 7::store 19)
  let p3:=Function.update p2 20 (arcReadValues store 8::store 20)
  p3
theorem arcReadPart2_executes (store : Store 30)
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ 100*arcReadSize store, Executes arcReadPart2 store time (arcReadPartStore2 store):=by
  obtain ⟨t0,b0,run0⟩:=bitLookup_executes 25 arcReadRoles6 store
    (by simp [arcReadRoles6,e26]) (by simp [arcReadRoles6,e27])
    (by simp [arcReadRoles6,e28])
  change t0 ≤ 6*(store 3).length+7*(store 8).length+16 at b0
  change Executes (bitLookup 25 arcReadRoles6) store t0
    (Function.update store 18 (RealizabilityVerifier.BitGraph.bitAt (store 3) (store 8).length::store 18)) at run0
  let s1:=Function.update store 18 (RealizabilityVerifier.BitGraph.bitAt (store 3) (store 8).length::store 18)
  obtain ⟨t1,b1,run1⟩:=bitLookup_executes 25 arcReadRoles7 s1
    (by simp [s1,arcReadRoles7,e26]) (by simp [s1,arcReadRoles7,e27])
    (by simp [s1,arcReadRoles7,e28])
  change t1 ≤ 6*(s1 4).length+7*(s1 8).length+16 at b1
  change Executes (bitLookup 25 arcReadRoles7) s1 t1
    (Function.update s1 19 (RealizabilityVerifier.BitGraph.bitAt (s1 4) (s1 8).length::s1 19)) at run1
  have source1 : s1 4=store 4:=by simp [s1]
  have index1 : s1 8=store 8:=by simp [s1]
  have tail1 : s1 19=store 19:=by simp [s1]
  rw [source1,index1] at b1
  rw [source1,index1,tail1] at run1
  let s2:=Function.update s1 19 (RealizabilityVerifier.BitGraph.bitAt (store 4) (store 8).length::store 19)
  obtain ⟨t2,b2,run2⟩:=bitLookup_executes 25 arcReadRoles8 s2
    (by simp [s2,s1,arcReadRoles8,e26]) (by simp [s2,s1,arcReadRoles8,e27])
    (by simp [s2,s1,arcReadRoles8,e28])
  change t2 ≤ 6*(s2 4).length+7*(s2 9).length+16 at b2
  change Executes (bitLookup 25 arcReadRoles8) s2 t2
    (Function.update s2 20 (RealizabilityVerifier.BitGraph.bitAt (s2 4) (s2 9).length::s2 20)) at run2
  have source2 : s2 4=store 4:=by simp [s2,s1]
  have index2 : s2 9=store 9:=by simp [s2,s1]
  have tail2 : s2 20=store 20:=by simp [s2,s1]
  rw [source2,index2] at b2
  rw [source2,index2,tail2] at run2
  let s3:=Function.update s2 20 (RealizabilityVerifier.BitGraph.bitAt (store 4) (store 9).length::store 20)
  have execution : Executes arcReadPart2 store (t0+1+(t1+1+t2)) s3:=run0.sequence (run1.sequence run2)
  exact ⟨_,by dsimp only [arcReadSize];omega,execution⟩
def arcReadPart3 : Routine 30:=sequence (bitLookup 25 arcReadRoles9)
  (sequence (bitLookup 25 arcReadRoles10) (bitLookup 25 arcReadRoles11))
def arcReadPartStore3 (store : Store 30) : Store 30:=
  let p1:=Function.update store 21 (arcReadValues store 9::store 21)
  let p2:=Function.update p1 22 (arcReadValues store 10::store 22)
  let p3:=Function.update p2 23 (arcReadValues store 11::store 23)
  p3
theorem arcReadPart3_executes (store : Store 30)
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ 100*arcReadSize store, Executes arcReadPart3 store time (arcReadPartStore3 store):=by
  obtain ⟨t0,b0,run0⟩:=bitLookup_executes 25 arcReadRoles9 store
    (by simp [arcReadRoles9,e26]) (by simp [arcReadRoles9,e27])
    (by simp [arcReadRoles9,e28])
  change t0 ≤ 6*(store 5).length+7*(store 8).length+16 at b0
  change Executes (bitLookup 25 arcReadRoles9) store t0
    (Function.update store 21 (RealizabilityVerifier.BitGraph.bitAt (store 5) (store 8).length::store 21)) at run0
  let s1:=Function.update store 21 (RealizabilityVerifier.BitGraph.bitAt (store 5) (store 8).length::store 21)
  obtain ⟨t1,b1,run1⟩:=bitLookup_executes 25 arcReadRoles10 s1
    (by simp [s1,arcReadRoles10,e26]) (by simp [s1,arcReadRoles10,e27])
    (by simp [s1,arcReadRoles10,e28])
  change t1 ≤ 6*(s1 6).length+7*(s1 10).length+16 at b1
  change Executes (bitLookup 25 arcReadRoles10) s1 t1
    (Function.update s1 22 (RealizabilityVerifier.BitGraph.bitAt (s1 6) (s1 10).length::s1 22)) at run1
  have source1 : s1 6=store 6:=by simp [s1]
  have index1 : s1 10=store 10:=by simp [s1]
  have tail1 : s1 22=store 22:=by simp [s1]
  rw [source1,index1] at b1
  rw [source1,index1,tail1] at run1
  let s2:=Function.update s1 22 (RealizabilityVerifier.BitGraph.bitAt (store 6) (store 10).length::store 22)
  obtain ⟨t2,b2,run2⟩:=bitLookup_executes 25 arcReadRoles11 s2
    (by simp [s2,s1,arcReadRoles11,e26]) (by simp [s2,s1,arcReadRoles11,e27])
    (by simp [s2,s1,arcReadRoles11,e28])
  change t2 ≤ 6*(s2 7).length+7*(s2 11).length+16 at b2
  change Executes (bitLookup 25 arcReadRoles11) s2 t2
    (Function.update s2 23 (RealizabilityVerifier.BitGraph.bitAt (s2 7) (s2 11).length::s2 23)) at run2
  have source2 : s2 7=store 7:=by simp [s2,s1]
  have index2 : s2 11=store 11:=by simp [s2,s1]
  have tail2 : s2 23=store 23:=by simp [s2,s1]
  rw [source2,index2] at b2
  rw [source2,index2,tail2] at run2
  let s3:=Function.update s2 23 (RealizabilityVerifier.BitGraph.bitAt (store 7) (store 11).length::store 23)
  have execution : Executes arcReadPart3 store (t0+1+(t1+1+t2)) s3:=run0.sequence (run1.sequence run2)
  exact ⟨_,by dsimp only [arcReadSize];omega,execution⟩
def arcRead : Routine 30:=sequence arcReadPart0
  (sequence arcReadPart1 (sequence arcReadPart2 arcReadPart3))
def arcReadStore (store : Store 30) : Store 30:=
  fun r=>if h : 12≤ r.val ∧ r.val<24 then
    arcReadValues store ⟨r.val-12,by omega⟩::store r else store r
theorem arcRead_executes (store : Store 30)
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ 500*arcReadSize store, Executes arcRead store time (arcReadStore store):=by
  obtain ⟨t0,b0,run0⟩:=arcReadPart0_executes store
    (by simp [e26]) (by simp [e27]) (by simp [e28])
  let s1:=arcReadPartStore0 store
  obtain ⟨t1,b1,run1⟩:=arcReadPart1_executes s1
    (by simp [s1,arcReadPartStore0,e26]) (by simp [s1,arcReadPartStore0,e27]) (by simp [s1,arcReadPartStore0,e28])
  have bound1 : arcReadSize s1=arcReadSize store:=by simp [s1,arcReadPartStore0,arcReadSize]
  rw [bound1] at b1
  let s2:=arcReadPartStore1 s1
  obtain ⟨t2,b2,run2⟩:=arcReadPart2_executes s2
    (by simp [s2,s1,arcReadPartStore0,arcReadPartStore1,e26]) (by simp [s2,s1,arcReadPartStore0,arcReadPartStore1,e27]) (by simp [s2,s1,arcReadPartStore0,arcReadPartStore1,e28])
  have bound2 : arcReadSize s2=arcReadSize store:=by simp [s2,s1,arcReadPartStore0,arcReadPartStore1,arcReadSize]
  rw [bound2] at b2
  let s3:=arcReadPartStore2 s2
  obtain ⟨t3,b3,run3⟩:=arcReadPart3_executes s3
    (by simp [s3,s2,s1,arcReadPartStore0,arcReadPartStore1,arcReadPartStore2,e26]) (by simp [s3,s2,s1,arcReadPartStore0,arcReadPartStore1,arcReadPartStore2,e27]) (by simp [s3,s2,s1,arcReadPartStore0,arcReadPartStore1,arcReadPartStore2,e28])
  have bound3 : arcReadSize s3=arcReadSize store:=by simp [s3,s2,s1,arcReadPartStore0,arcReadPartStore1,arcReadPartStore2,arcReadSize]
  rw [bound3] at b3
  let s4:=arcReadPartStore3 s3
  have final : s4=arcReadStore store:=by
    funext r
    fin_cases r <;> simp [s4,s3,s2,s1,arcReadPartStore0,arcReadPartStore1,arcReadPartStore2,arcReadPartStore3,arcReadStore,arcReadValues]
  have execution : Executes arcRead store (t0+1+(t1+1+(t2+1+t3))) s4:=run0.sequence (run1.sequence (run2.sequence run3))
  rw [final] at execution
  have positive : 1≤ arcReadSize store:=by unfold arcReadSize;omega
  exact ⟨_,by omega,execution⟩
theorem arcReadStore_flags (store : Store 30) (i : Fin 12) :
    arcReadStore store ⟨12+i.val,by omega⟩=arcReadValues store i::store ⟨12+i.val,by omega⟩:=by
  simp [arcReadStore,show 12+i.val<24 by omega]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
def arcFlagRegisters (index : Fin 12) : Fin 32:=⟨12+index.val,by omega⟩
def arcFlagCells : List (Fin 32):=List.ofFn arcFlagRegisters
theorem arcFlagCells_mem (r : Fin 32) : r∈arcFlagCells ↔ 12≤ r.val ∧ r.val<24:=by
  simp only [arcFlagCells,List.mem_ofFn]
  constructor
  · rintro ⟨i,rfl⟩;simp only [arcFlagRegisters];omega
  · intro bounds
    refine ⟨⟨r.val-12,by omega⟩,?_⟩
    apply Fin.ext
    dsimp only [arcFlagRegisters]
    omega
def arcPointValue (store : Store 30) : Bool:=GraphExpr.eval (arcReadValues store) GraphExpr.arc
def arcPoint : Routine 30:=sequence arcRead
  (sequence (GraphExpr.compile arcFlagRegisters 24 GraphExpr.arc) (clearRegisters arcFlagCells))
theorem arcPoint_executes (store : Store 30)
    (flags : ∀r : Fin 32,12≤ r.val → r.val<24 → store r=[])
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ 1000*arcReadSize store,
      Executes arcPoint store time (Function.update store 24 (arcPointValue store::store 24)):=by
  obtain ⟨readTime,readBound,reading⟩:=arcRead_executes store e26 e27 e28
  let read:=arcReadStore store
  have separate (i : Fin 12) : arcFlagRegisters i≠(24:Fin 32):=by
    intro same
    have value:=congrArg Fin.val same
    dsimp only [arcFlagRegisters] at value
    omega
  have contents (i : Fin 12) : read (arcFlagRegisters i)=arcReadValues store i::[]:=by
    dsimp only [read,arcFlagRegisters]
    rw [arcReadStore_flags]
    have empty : store (⟨12+i.val,by omega⟩:Fin 32)=[]:=flags _ (by dsimp;omega) (by dsimp;omega)
    rw [empty]
  have evaluating:=GraphExpr.compile_executes arcFlagRegisters 24 separate GraphExpr.arc
    (arcReadValues store) read (fun _=>[]) contents
  have outputAt : read 24=store 24:=by simp [read,arcReadStore]
  rw [outputAt] at evaluating
  let evaluated:=Function.update read 24 (arcPointValue store::store 24)
  have clearBound (r : Fin 32) (inside : r∈arcFlagCells) : (evaluated r).length≤1:=by
    obtain ⟨lo,hi⟩:=arcFlagCells_mem r |>.mp inside
    have different : r≠24:=by intro equal;subst r;simp at hi
    simp [evaluated,Function.update_of_ne different,read,arcReadStore,lo,hi,flags r lo hi]
  obtain ⟨clearTime,timeBound,clearing⟩:=DagValidation.clear_selected_executes arcFlagCells evaluated 1 clearBound
  have final : clearedStore arcFlagCells evaluated=
      Function.update store 24 (arcPointValue store::store 24):=by
    funext r
    by_cases output : r=24
    · subst r;simp [clearedStore,arcFlagCells_mem,evaluated]
    · by_cases inside : 12≤ r.val ∧ r.val<24
      · simp [clearedStore,arcFlagCells_mem,inside,output,flags r inside.1 inside.2]
      · simp [clearedStore,arcFlagCells_mem,inside,evaluated,output,read,arcReadStore]
  rw [final] at clearing
  change clearTime≤12*(1+2) at timeBound
  have execution:=reading.sequence (evaluating.sequence clearing)
  change Executes arcPoint store (readTime+1+(121+1+clearTime)) _ at execution
  have positive : 1≤ arcReadSize store:=by unfold arcReadSize;omega
  exact ⟨_,by omega,execution⟩
theorem arcPointValue_fields (store : Store 30) (size : Nat) (x y : Fin size)
    (atX : (store 8).length=x.val) (atY : (store 9).length=y.val)
    (atXY : (store 10).length=x.val*size+y.val)
    (atYX : (store 11).length=y.val*size+x.val) :
    arcPointValue store=RealizabilityVerifier.CompactGraph.fieldsArc
      (RealizabilityVerifier.CompactGraph.fieldsFromBits size (store 0) (store 1) (store 2)
        (store 3) (store 4) (store 5) (store 6) (store 7)) x y:=by
  simp only [arcPointValue,GraphExpr.eval_arc,arcReadValues,Matrix.cons_val_zero,
    Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    atX,atY,atXY,atYX]
  rfl
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
def arcTables (store : Store 30) (i : Fin 8) : List Bool:=store ⟨i.val,by omega⟩
def arcCell (tables : Fin 8→List Bool) (x y xy yx : Nat) : Bool:=
  (RealizabilityVerifier.BitGraph.bitAt (tables 0) x &&
    RealizabilityVerifier.BitGraph.bitAt (tables 1) y &&
    (RealizabilityVerifier.BitGraph.bitAt (tables 6) xy && RealizabilityVerifier.BitGraph.bitAt (tables 3) x)) ||
  (RealizabilityVerifier.BitGraph.bitAt (tables 1) x && RealizabilityVerifier.BitGraph.bitAt (tables 0) y &&
    RealizabilityVerifier.BitGraph.bitAt (tables 7) yx) ||
  (RealizabilityVerifier.BitGraph.bitAt (tables 2) x && RealizabilityVerifier.BitGraph.bitAt (tables 1) y &&
    RealizabilityVerifier.BitGraph.bitAt (tables 4) y) ||
  (RealizabilityVerifier.BitGraph.bitAt (tables 1) x && RealizabilityVerifier.BitGraph.bitAt (tables 2) y &&
    (RealizabilityVerifier.BitGraph.bitAt (tables 4) x || RealizabilityVerifier.BitGraph.bitAt (tables 5) x))
theorem arcPointValue_cell (store : Store 30) : arcPointValue store=
    arcCell (arcTables store) (store 8).length (store 9).length (store 10).length (store 11).length:=by
  rw [arcPointValue,GraphExpr.eval_arc]
  rfl
@[simp] theorem arcTables_update (store : Store 30) (r : Fin 32) (outside : 8≤ r.val) (word : List Bool) :
    arcTables (Function.update store r word)=arcTables store:=by
  funext i
  unfold arcTables
  apply Function.update_of_ne
  intro same
  have equal:=congrArg Fin.val same
  change i.val=r.val at equal
  have bound:=i.isLt
  omega
def arcRowValues (tables : Fin 8→List Bool) (width x : Nat) : Nat→Nat→Nat→Nat→List Bool
  | _,_,_,0=>[]
  | y,xy,yx,count+1=>arcCell tables x y xy yx::arcRowValues tables width x (y+1) (xy+1) (yx+width) count
@[simp] theorem arcRowValues_length (tables : Fin 8→List Bool) (width x y xy yx count : Nat) :
    (arcRowValues tables width x y xy yx count).length=count:=by
  induction count generalizing y xy yx with
  | zero=>rfl
  | succ count ih=>simp [arcRowValues,ih]
def arcTableValues (tables : Fin 8→List Bool) (width : Nat) : Nat→Nat→Nat→List Bool
  | _,_,0=>[]
  | x,xy,count+1=>arcRowValues tables width x 0 xy x width++
      arcTableValues tables width (x+1) (xy+width) count
@[simp] theorem arcTableValues_length (tables : Fin 8→List Bool) (width x xy count : Nat) :
    (arcTableValues tables width x xy count).length=count*width:=by
  induction count generalizing x xy with
  | zero=>simp [arcTableValues]
  | succ count ih=>simp [arcTableValues,ih,Nat.add_mul,Nat.add_comm]
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
def arcItem : Routine 30:=sequence arcPoint
  (sequence (pushBit 9 true)
    (sequence (pushBit 10 true) (ofProgram (ListPrograms.copyProgram 29 29 11 26))))
def arcItemStore (store : Store 30) : Store 30:=
  Function.update (Function.update (Function.update (Function.update store 24 (arcPointValue store::store 24))
    9 (true::store 9)) 10 (true::store 10)) 11 (store 29++store 11)
theorem arcItem_executes (store : Store 30)
    (flags : ∀r : Fin 32,12≤ r.val → r.val<24 → store r=[])
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ 1100*(arcReadSize store+(store 29).length),
      Executes arcItem store time (arcItemStore store):=by
  obtain ⟨pointTime,pointBound,pointRun⟩:=arcPoint_executes store flags e26 e27 e28
  let emitted:=Function.update store 24 (arcPointValue store::store 24)
  have nextY:=pushBit_executes (9:Fin 32) true emitted
  have yAt : emitted 9=store 9:=by simp [emitted]
  rw [yAt] at nextY
  let steppedY:=Function.update emitted 9 (true::store 9)
  have nextXY:=pushBit_executes (10:Fin 32) true steppedY
  have xyAt : steppedY 10=store 10:=by simp [steppedY,emitted]
  rw [xyAt] at nextXY
  let steppedXY:=Function.update steppedY 10 (true::store 10)
  have copyWidth:=copy_executes 29 29 11 26 (by decide) (by decide) (by decide) steppedXY
    (by simp [steppedXY,steppedY,emitted,e26])
  have widthAt : steppedXY 29=store 29:=by simp [steppedXY,steppedY,emitted]
  have yxAt : steppedXY 11=store 11:=by simp [steppedXY,steppedY,emitted]
  rw [widthAt,yxAt] at copyWidth
  have positive : 1≤ arcReadSize store:=by unfold arcReadSize;omega
  exact ⟨_,by omega,pointRun.sequence (nextY.sequence (nextXY.sequence copyWidth))⟩
end Counting.StackMachine.RealizabilityCheck
end
section
namespace Counting.StackMachine.RealizabilityCheck
open Routine
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
def arcLoopStore (store : Store 30) (bits : List Bool) : Store 30:=
  Function.update (Function.update (Function.update (Function.update (Function.update store 30 [])
    24 ((arcRowValues (arcTables store) (store 29).length (store 8).length (store 9).length
      (store 10).length (store 11).length bits.length).reverse++store 24))
    9 (List.replicate bits.length true++store 9))
    10 (List.replicate bits.length true++store 10))
    11 ((List.replicate bits.length (store 29)).flatten++store 11)
theorem arcLoop_executes (store : Store 30) (bits : List Bool) (counted : store 30=bits)
    (flags : ∀r : Fin 32,12≤ r.val → r.val<24 → store r=[])
    (e26 : store 26=[]) (e27 : store 27=[]) (e28 : store 28=[]) :
    ∃ time ≤ bits.length*(1100*(arcReadSize store+(store 29).length+
        bits.length*((store 29).length+2))+2)+1,
      Executes (forEach 30 arcItem) store time (arcLoopStore store bits):=by
  induction bits generalizing store with
  | nil=>
    obtain ⟨ran,halted⟩:=repeat_empty (30:Fin 32) arcItem store counted
    have final : arcLoopStore store []=store:=by
      funext r
      by_cases r9 : r=9 <;> by_cases r10 : r=10 <;> by_cases r11 : r=11 <;>
        by_cases r24 : r=24 <;> by_cases r30 : r=30 <;>
        simp [arcLoopStore,arcRowValues,r9,r10,r11,r24,r30,counted]
    exact ⟨1,by simp,⟨1,store⟩,ran,halted,final.symm⟩
  | cons bit bits ih=>
    let consumed:=Function.update store 30 bits
    have consumedFlags (r : Fin 32) (lo : 12≤ r.val) (hi : r.val<24) : consumed r=[]:=by
      have ne : r≠30:=by intro same;subst r;simp at hi
      simp [consumed,Function.update_of_ne ne,flags r lo hi]
    obtain ⟨bodyTime,bodyBound,finishBody,bodyRun,bodyHalted,bodyStore⟩:=arcItem_executes consumed consumedFlags
      (by simp [consumed,e26]) (by simp [consumed,e27]) (by simp [consumed,e28])
    let middle:=arcItemStore consumed
    have middleFlags (r : Fin 32) (lo : 12≤ r.val) (hi : r.val<24) : middle r=[]:=by
      have n9 : r≠9:=by intro same;subst r;simp at lo
      have n10 : r≠10:=by intro same;subst r;simp at lo
      have n11 : r≠11:=by intro same;subst r;simp at lo
      have n24 : r≠24:=by intro same;subst r;simp at hi
      simp [middle,arcItemStore,n9,n10,n11,n24,consumedFlags r lo hi]
    obtain ⟨tailTime,tailBound,finishTail,tailRun,tailHalted,tailStore⟩:=ih middle
      (by simp [middle,arcItemStore,consumed]) middleFlags
      (by simp [middle,arcItemStore,consumed,e26]) (by simp [middle,arcItemStore,consumed,e27])
      (by simp [middle,arcItemStore,consumed,e28])
    have firstRun:=repeat_iteration (30:Fin 32) arcItem store bit bits counted bodyTime finishBody bodyRun bodyHalted
    have final : arcLoopStore middle bits=arcLoopStore store (bit::bits):=by
      funext r
      by_cases r9 : r=9 <;> by_cases r10 : r=10 <;> by_cases r11 : r=11 <;>
        by_cases r24 : r=24 <;> by_cases r30 : r=30 <;>
        simp [arcLoopStore,middle,arcItemStore,consumed,arcRowValues,arcPointValue_cell,
          r9,r10,r11,r24,r30,List.replicate_succ',List.flatten_append,List.append_assoc,Nat.add_comm]
    refine ⟨bodyTime+2+tailTime,?_,finishTail,?_,tailHalted,tailStore.trans final⟩
    · have bodySize : arcReadSize consumed+(consumed 29).length=arcReadSize store+(store 29).length:=by
        simp [arcReadSize,consumed]
      rw [bodySize] at bodyBound
      have tailSize : arcReadSize middle+(middle 29).length+bits.length*((middle 29).length+2)=
          arcReadSize store+(store 29).length+(bit::bits).length*((store 29).length+2):=by
        simp [arcReadSize,middle,arcItemStore,consumed,List.length_cons,List.length_append,Nat.add_mul]
        omega
      rw [tailSize] at tailBound
      let S:=arcReadSize store+(store 29).length+(bit::bits).length*((store 29).length+2)
      have bodyLimit : bodyTime≤1100*S:=by apply bodyBound.trans;dsimp only [S];omega
      change bodyTime+2+tailTime≤(bit::bits).length*(1100*S+2)+1
      change tailTime≤ bits.length*(1100*S+2)+1 at tailBound
      simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
      omega
    · rw [Machine.run_add,firstRun,Option.bind_some,bodyStore]
      exact tailRun
end Counting.StackMachine.RealizabilityCheck
end


